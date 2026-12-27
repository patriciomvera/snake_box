import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s43166 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 7305703374689027883040) (lf 90117)) (node (lf 10805829783) (lf 94566456066088) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1117010363788755030) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 1130522265537675312) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 900799099506311300) (lf 3539301) (lf 891806191687614506) (lf 900799099506311300)) (node (lf 22542605918217) (lf 8412526040109193527340) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1130507969201946632) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108012517094375590) (lf 6272559592575707807752) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 918836587893719098) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 98964503003188) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1130525562193559572) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990128) (lf 8191020978444014092300) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3825377289) (lf 8412490002516081475612) (lf 3825377289) (lf 3825377289)) (node (lf 12819259559) (lf 8486484168583169130568) (lf 12819259559) (lf 12819259559)) (node (lf 118211661586583) (lf 1130534359092019232) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040481) (lf 7969786154746709934100) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1138823) (lf 3211583) (lf 6789194542823244169252) (lf 1138823)) (node (lf 88521290514576) (lf 1035937872303685672) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907571876035) (lf 1080989262411497568) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610177982622) (lf 1103490773108179006) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 42333143932933) (lf 3359091) (lf 7969849224932702535736) (lf 42333143932933)) (node (lf 57727649128457) (lf 9150539918246993887276) (lf 57727649128457) (lf 57727649128457)) (node (lf 50032947060803) (lf 1130485979237498892) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738633) (lf 720650714149552136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 1026937272601968724) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 900822186498523194) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 1130504671606538262) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 6789140486433576091660) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 9150422815860589019164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 9150666034429723279432) (lf 8120639529) (lf 8120639529)) (node (lf 66526426882121) (lf 1103500666968145956) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 6493974572352735019030) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 7305676356389798494246) (lf 1409392645)) (node (lf 55528088969251) (lf 1026938369496236072) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670170696942895236) (lf 9150666049822886068324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 134703328591940) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980976582794) (lf 9060483083) (lf 7969885260326791331908) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 8855473077860397006892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 1130512367516958732) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164155175485482) (lf 765686710423339016) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 99516339626131) (lf 7114326027) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 9150548933142830039098) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 1130496975293464602) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 7305793435686459179020) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 963856090620674076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126002723126591642) (lf 1117004866230616140) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762026697) (lf 1130514568285077542) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 6494019608349008805910) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3424599) (lf 909818391173873702) (lf 188423)) (node (lf 1026919682631049378) (lf 125352782102568) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044291) (lf 1130485978969063432) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1130534361910591562) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 102263641554984) (lf 8781623067663315697738) (lf 1302667)) (node (lf 97318390243469) (lf 8486421107193269551156) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1130493676355878932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 8191327221019652587528) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14429642899) (lf 810733698323644444) (lf 14429642899) (lf 14429642899)) (node (lf 99517816152213) (lf 1035930177333149754) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 1130496975696117792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905573990584) (lf 6789122476433113088020) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 990879889489084564) (lf 1116978477548781596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819308705) (lf 116556689129556) (lf 12819308705) (lf 12819308705)) (node (lf 122610245001371) (lf 1103500667370799146) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 7969903249436533407766) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 7453376406470775062560) (lf 155659)) (node (lf 12819095707) (lf 1080962874132037672) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 119855223930970) (lf 15235375299) (lf 15235375299)) (node (lf 52232909938767) (lf 138000521297968) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 109960827576452) (lf 3359083) (lf 999892582744703018) (lf 109960827576452)) (node (lf 57727649128487) (lf 8043618180232095678508) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 1130512367248523272) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755045) (lf 7969660047360073564168) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187981) (lf 981886982677020730) (lf 1187981) (lf 1187981)) (node (lf 11879702699) (lf 9150611980239078457396) (lf 11879702699) (lf 11879702699)) (node (lf 16174932169) (lf 1130534358286712852) (lf 16174932169) (lf 16174932169)) (node (lf 811091) (lf 6051207673089068548108) (lf 811091) (lf 811091))) (node (node (lf 5972959241) (lf 7527082315773431414812) (lf 5972959241) (lf 5972959241)) (node (lf 16577454231) (lf 1117002666804510792) (lf 16577454231) (lf 16577454231)) (node (lf 8191327264458147414166) (lf 1130496975964553252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1729451534196801632) (lf 7231979442191768993812) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 1204363) (lf 3350935) (lf 7305739405685070168100) (lf 1204363)) (node (lf 2886000675) (lf 109959619084328) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 126452293746784) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338137) (lf 1130522266477199422) (lf 6510338137) (lf 6510338137))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 891813888269008952) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 9150548925446248644652) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1130493675819008012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642281) (lf 7231862342004387381256) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 1117010364661170262) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795094032) (lf 7896125300132025040954) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586579) (lf 1130514567211335702) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 6789149493632830849036) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 9150485866255372320796) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 954875277631717452) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 1130534359360454692) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 720658410730946582) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 792724800862027814) (lf 4630814725)) (node (lf 55528894341157) (lf 1117012562409111592) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 9150666050922397696102) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 1130514570432561222) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 837755301926486044) (lf 972885278631592004) (lf 647185)) (node (lf 837765199679471754) (lf 1116987273641803820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980293) (lf 1130525561656688652) (lf 13758980293) (lf 13758980293)) (node (lf 15906676941) (lf 7305739390291907379208) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 9060728928) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466531) (lf 981886980462428218) (lf 1466531) (lf 1466531)) (node (lf 1531270608053633044) (lf 1130507970409906202) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040055) (lf 8781541968785162420236) (lf 2040055) (lf 2040055))) (node (node (lf 1279038238836817932) (lf 981870489130188828) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1432179320012783646) (lf 963886876946251860) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1117012018962530504) (lf 134701315325990) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326231) (lf 7969759134248457289750) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3473755) (lf 6789194546121779052586) (lf 1237127)) (node (lf 1026919682631049348) (lf 126452293746728) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 1130491476527284232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 1103512765085892696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 119856096297000) (lf 1071975465952804952) (lf 1433735)) (node (lf 792728653582860428) (lf 954862083492184116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1103478675661520916) (lf 7449731147) (lf 7449731147)) (node (lf 131957436235950) (lf 5682263784414951669772) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1543675913) (lf 981870486713860124) (lf 1543675913) (lf 1543675913)) (node (lf 9002839869819446395028) (lf 1080966173606936634) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1130504672277626912) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056413) (lf 6493992585651732906004) (lf 2056413) (lf 2056413))) (node (node (lf 1302559) (lf 1116978477951549468) (lf 1302559) (lf 1302559)) (node (lf 12752191648) (lf 981902372954128470) (lf 12752191648) (lf 12752191648)) (node (lf 9224371956933029609626) (lf 138000118644778) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 8191327228716233981974) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 6494001601647080685604) (lf 548883)) (node (lf 14966841503) (lf 1035930175722176552) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 8855473103149164445786) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364418639) (lf 1130514569493037112) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 352267) (lf 3506539) (lf 7305793455477668479024) (lf 352267)) (node (lf 31339370061861) (lf 7822320301741961707564) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564270277) (lf 1103503963624030216) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 6124994647185017716744) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879587985) (lf 102263910383674) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 1116991671688314932) (lf 11745452199) (lf 11745452199)) (node (lf 16174882961) (lf 1103472078725873686) (lf 16174882961) (lf 16174882961)) (node (lf 2023669) (lf 7305586270103599759372) (lf 2023669) (lf 2023669))) (node (node (lf 32437539397651) (lf 8855247889082935050268) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974287270038) (lf 9150611991234194735176) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798001593970114710) (lf 1130504672546062372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 8781541973183208931348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3342661) (lf 891802893152731172) (lf 1597587)) (node (lf 15235063971) (lf 112158642372648) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 1117024657037197408) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 138001460822078) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 3539321) (lf 8781560007372927746104) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1026915279752134700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 1103478675124649996) (lf 120410416455883) (lf 120410416455883)) (node (lf 108807751456828358694338600) (lf 6494001586253917896712) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7748434236364146507923) (lf 119853881704455) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 9150503897146556252218) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 1130525562327777302) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 918820094346887196) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 981896877409255500) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120901717) (lf 1103483074916057126) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 7231862349700968775702) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 7453313359374526644262) (lf 13221568645)) (node (lf 99517413499043) (lf 7114326056) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 131949851967594) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727093284) (lf 138001997692998) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647199) (lf 1035913685531148316) (lf 8191264204709729747014) (lf 647199)) (node (lf 24741897609229) (lf 8855274923874838855732) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1130534357749841932) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 8781478916191355863048) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954848892909928580) (lf 126452293746699) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482805) (lf 1080966172667281466) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 1130522264061280282) (lf 121510599237829) (lf 121510599237829)) (node (lf 2039929) (lf 5903633724897170210836) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 1116978477548699676) (lf 121506840682651) (lf 121506840682651)) (node (lf 11732696719070832476190) (lf 1080980466318442580) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 52232909840411) (lf 1130500274902138922) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7453313350578433622038) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1140924421) (lf 3318163) (lf 7969822195638356869162) (lf 1140924421)) (node (lf 10847144904496058220550) (lf 1117024657037197352) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933166964805) (lf 1130494775062216712) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 1130534363252768862) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695919) (lf 131948911853579) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 954862085505450036) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 1103486372243030036) (lf 1695947) (lf 1695947)) (node (lf 131407076245678) (lf 6272559594774731063308) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3825475607) (lf 1116978477548240924) (lf 3825475607) (lf 3825475607)) (node (lf 12416606375) (lf 8412670170690432434248) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748119) (lf 1130511269347491872) (lf 119311441748119) (lf 119311441748119)) (node (lf 137455329968348) (lf 738671709728833556) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 6375612447) (lf 963864884028997672) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 981902374967394390) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 1130507971886301232) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 7969759136447480545306) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 6789167521225479897124) (lf 1138821)) (node (lf 53328528777233) (lf 918844280247222312) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926090784102505085681668) (lf 1080983765792981082) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 138001058168888) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1400971) (lf 3285391) (lf 8781541988576371720240) (lf 1400971)) (node (lf 57728185999397) (lf 9150503889449974857772) (lf 57728185999397) (lf 57728185999397)) (node (lf 972888033719779464) (lf 1130534357481406472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731273269289) (lf 6051252706886319079432) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1543675923) (lf 102263910547514) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1116991672091082804) (lf 16040452263) (lf 16040452263)) (node (lf 131955221430416) (lf 1130496975025029142) (lf 131955221430416) (lf 131955221430416)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 7527109337371195686940) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 9150620998433449492552) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1130511269615927332) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 972858890352525332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3260743) (lf 972867686445547556) (lf 872488965)) (node (lf 12013887651) (lf 1035944469373550632) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 8855473108646722584676) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181492323) (lf 1130514570298343492) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 3383707) (lf 7453376422963449479230) (lf 112711552966797)) (node (lf 96218878664867) (lf 94566456492076) (lf 96218878664867) (lf 96218878664867)) (node (lf 981897982156300426) (lf 1130507969470382092) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630363545429098570) (lf 747672311913824264) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3556941829) (lf 119855828156506) (lf 3556941829) (lf 3556941829)) (node (lf 1080961229026328720) (lf 9150539925943575281722) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569923) (lf 1130534358420930582) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 7969786150348663422988) (lf 8523817079) (lf 8523817079))) (node (node (lf 8043618171440365453450) (lf 9150539909450900865052) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 9150611993433217990732) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 1130511269750145062) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 738672809240461334) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 8781478932684030279718) (lf 11074183301)) (node (lf 125906229502117) (lf 1035953265466703912) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 1130480481410842632) (lf 118211393167559) (lf 118211393167559)) (node (lf 1099008066820260004) (lf 1130522267282505802) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1187975) (lf 94567060045864) (lf 8781623065464292442182) (lf 1187975)) (node (lf 97318390292645) (lf 900818887963639860) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 1130488178797658132) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324303) (lf 7969885227341442498568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087519248516) (lf 136348502573176) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11363446580124630417428) (lf 9150611983537613340730) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9003002018649834406084) (lf 1130534358689366042) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905708437720) (lf 6789077440436839301140) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 121506840682645) (lf 9150611967044938924060) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 8855464092651374805076) (lf 1564847) (lf 1564847)) (node (lf 1558295504352788506) (lf 1130511270018580522) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 7969876227838769135638) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899282953) (lf 3391845) (lf 7969876238833885413418) (lf 4899282953)) (node (lf 15503581351) (lf 7527082324569524437036) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 1130500272620437512) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 5534689829625983565832) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 1116987273641295879) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 1026919677798645812) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1130512368053829652) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 7231790286609372577804) (lf 16175194349) (lf 16175194349))) (node (node (lf 5973155863) (lf 7379472334386467536924) (lf 5973155863) (lf 5973155863)) (node (lf 16577454265) (lf 963880277863219272) (lf 16577454265) (lf 16577454265)) (node (lf 119311441649815) (lf 1130522264463933472) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826438225983) (lf 7231889370199221420052) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 1035922479140667432) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 9150611998930776129622) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 1130512369932877872) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 7231862355198526914592) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 7453313356075991760928) (lf 155653)) (node (lf 12819112095) (lf 98962489376808) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1026940568519573594) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701915) (lf 1103503966308384816) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 900799099506311300) (lf 3359079) (lf 8781541985277836836906) (lf 900799099506311300)) (node (lf 57727112241189) (lf 9150395803058917769260) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 1103489669972656136) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 6493920521460625080328) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731940489) (lf 954865384912748602) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8486529193584326639668) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 134700107366420) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 666609717644263436) (lf 974947) (lf 974947))) (node (node (lf 5972860937) (lf 8486276978811053899804) (lf 5972860937) (lf 5972860937)) (node (lf 12819259543) (lf 981894677043822664) (lf 12819259543) (lf 12819259543)) (node (lf 122609976533143) (lf 1103473179177041956) (lf 122609976533143) (lf 122609976533143)) (node (lf 991345) (lf 7969822183543728963604) (lf 991345) (lf 991345)))) (node (node (node (lf 1204359) (lf 3244351) (lf 7969786163542802956324) (lf 1204359)) (node (lf 1335331) (lf 109958276907048) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1117018059967332448) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610177917086) (lf 1130512370872401982) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 42334217805837) (lf 3424627) (lf 7453367412465659838520) (lf 42334217805837)) (node (lf 57728185999369) (lf 954857687458938924) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979623499) (lf 1130488178260787212) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738601) (lf 6125057697579801018376) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 900822187169611834) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 1130507970141470742) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 7305649320498383061004) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 837755301054070812) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515701) (lf 1080973870188331080) (lf 1515701) (lf 1515701)) (node (lf 5973401673) (lf 1103503965503078436) (lf 5973401673) (lf 5973401673)) (node (lf 3227913) (lf 6789122477532624715798) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 8781415882289246978086) (lf 2483134469)) (node (lf 29140078370853) (lf 1117010363385823272) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 1080989263351119972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 138001863475268) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980775231620) (lf 9060728843) (lf 891820485338775620) (lf 7527046286980775231620)) (node (lf 783720904639398026) (lf 9150620983040286703660) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 182524098199620) (lf 1130514566540247052) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175177957) (lf 6789194527430081380360) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 136348502524000) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 963872583295090746) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 1103478676064174106) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798679) (lf 7453376395475658784780) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 981870487116922908) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 963886874932985940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117012018962530504) (lf 1103500667102363686) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227927) (lf 6789167513528898502678) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3359067) (lf 8781559997477323096102) (lf 319495)) (node (lf 1026915284114751620) (lf 126450951569448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023109831) (lf 1103466580228128776) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 1103503968992739416) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433739) (lf 102263909990440) (lf 999910174930747466) (lf 1433739)) (node (lf 130304007577765) (lf 9150503893848021368884) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1103473178103300116) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 972852293282758664) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14429708439) (lf 900805692213231644) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 1116994970223198266) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1103478676466827296) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7969714097152671875092) (lf 2056411) (lf 2056411))) (node (node (lf 990879889489084556) (lf 85770363551772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819243169) (lf 9150666041026793046100) (lf 12819243169) (lf 12819243169)) (node (lf 120410684874907) (lf 1130522265135022122) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 8191264178321450680342) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 8781541979780278698016) (lf 286731)) (node (lf 14966579355) (lf 1116991671687872552) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 9150612001129799385178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 1130534360165761072) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1138699) (lf 3391851) (lf 7305739412282139934768) (lf 1138699)) (node (lf 31338833174537) (lf 837764095804915756) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270279) (lf 1130514566271811592) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 666607518621007880) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715081) (lf 102261024309259) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 1026919679543509044) (lf 11879702695) (lf 11879702695)) (node (lf 16174915785) (lf 1130488178931875862) (lf 16174915785) (lf 16174915785)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059))) (node (node (lf 5973155873) (lf 8412526031313100505116) (lf 5973155873) (lf 5973155873)) (node (lf 16577257623) (lf 109959619280968) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571222) (lf 1103478676735262756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3547567) (lf 828752498369429540) (lf 1335435)) (node (lf 11208532131) (lf 954875276826345512) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 131948912394336) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018337) (lf 1103503967247908926) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 8781541992974418231352) (lf 81000834017453136398098442)) (node (lf 32438747488291) (lf 963864886713696300) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291179273090748661770) (lf 1130494775330652172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 8191093033839028895752) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161207443) (lf 117656200593419) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8043699252721969889338) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 1103500666028621846) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 7305658327697637818380) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 900805695837372444) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 9150539935839179931724) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 1130496976098770982) (lf 6510288981) (lf 6510288981)) (node (lf 3195149) (lf 6272631657866327261206) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 7010591501604692099110) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 119855223881768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 1080990362862747750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727339076) (lf 1103500669249847366) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 253963) (lf 954848892238331932) (lf 8781623064364780814404) (lf 253963)) (node (lf 1417261) (lf 94566456573996) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 134699570495500) (lf 14832738507) (lf 14832738507)) (node (lf 15906676909) (lf 7453313342881852227592) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 8456503307) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466515) (lf 9150566947541339553850) (lf 1466515) (lf 1466515)) (node (lf 1531272257522401300) (lf 1130511268944838682) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781975) (lf 7969903243938975268876) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305586188) (lf 1026906483659112476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1432213954964701230) (lf 9150566961834990714964) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 136354006221000) (lf 137999850209318) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162395) (lf 7305703369191469744150) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3490139) (lf 7305703380186586021930) (lf 1368199)) (node (lf 1368103) (lf 131948912394280) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1103472077786349576) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 1130534362850115672) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695879) (lf 9328918568) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 954862084163272756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 1130500273425743892) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317645164718) (lf 5903624713299868942348) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3825393685) (lf 1026906483658653724) (lf 3825393685) (lf 3825393685)) (node (lf 1098977826827436180) (lf 1116994970625966138) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 1103486373048336416) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 6789140490831622602772) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 810742494416699432) (lf 2214846491) (lf 2214846491)) (node (lf 12752126112) (lf 8412697199984778100822) (lf 12752126112) (lf 12752126112)) (node (lf 9224362949183415074970) (lf 1130534359763107882) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 972859989864153110) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 6789149506826970382372) (lf 548899)) (node (lf 8191210140627843104918) (lf 102261695397928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 1035947769519194202) (lf 55530505183301) (lf 55530505183301)) (node (lf 105784551419033653416149022) (lf 1103500668310323256) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 614411) (lf 3539307) (lf 7453376415266868084784) (lf 614411)) (node (lf 26940786647049) (lf 9150485875051465343020) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 1130525561388253192) (lf 13490495625) (lf 13490495625)) (node (lf 62129454243881) (lf 6789077433839769534472) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1319057) (lf 1080966174479351866) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 98964503085108) (lf 12819226795) (lf 12819226795)) (node (lf 131955221430472) (lf 1130493676490096662) (lf 131955221430472) (lf 131955221430472)) (node (lf 2056437) (lf 7453160222693544607756) (lf 2056437) (lf 2056437))) (node (node (lf 50029725442067) (lf 9150395794262824747036) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107986675349635222) (lf 1026930674659786824) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 1103486373316771876) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7969903248337021779988) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3162439) (lf 8781541981979301953572) (lf 1597603)) (node (lf 11476983971) (lf 963886874261880872) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 131949851967584) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1130534361105285182) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 3187075) (lf 972878681561825336) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1035922479141093420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 1130500272888872972) (lf 120410282221763) (lf 120410282221763)) (node (lf 108807751488355205487591464) (lf 6789149491433807593480) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1220629) (lf 119856096428122) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 7896161328929044070458) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 134700241584150) (lf 14698602707) (lf 14698602707)) (node (lf 2007269) (lf 7969759128750899150860) (lf 2007269) (lf 2007269))) (node (node (lf 6862900449933387776138) (lf 954848889352650780) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 112157300359244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 1130504672680280102) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7305649325995941199894) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 7969822193439333613606) (lf 10000375941)) (node (lf 125905692565667) (lf 131948912312360) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 136347898544234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 1103512763877933126) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647215) (lf 85771235967004) (lf 909835983359918150) (lf 647215)) (node (lf 26941055082509) (lf 9150422829054728552500) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1103464382010146836) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574827) (lf 7305793433487435923464) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087519248530) (lf 136348770959466) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339638464533) (lf 1116994970223116346) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 1130525562596212762) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121032761) (lf 6051207677487115059220) (lf 8121032761) (lf 8121032761))) (node (node (lf 86322065875085) (lf 85770363469852) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 1117009263874277460) (lf 1564859) (lf 1564859)) (node (lf 1558297154224275530) (lf 1130504672948715562) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 7969822184643240591382) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134925950981) (lf 3408225) (lf 828755796904312874) (lf 40134925950981)) (node (lf 10847144907794660253702) (lf 131949851967528) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729259987013) (lf 1103475376321282056) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941383) (lf 134706147213416) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7600842271574581133446) (lf 837764092583575559) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 963869282746941492) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 1130507970007253012) (lf 1695943) (lf 1695943)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385))) (node (node (lf 5972959255) (lf 85770363011100) (lf 5972959255) (lf 5972959255)) (node (lf 12416606359) (lf 9150539933640156676168) (lf 12416606359) (lf 12416606359)) (node (lf 122610110881991) (lf 1130512368859136032) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523735135) (lf 6494001592850987663380) (lf 8523735135) (lf 8523735135))) (node (node (lf 2080595991) (lf 981879282806915112) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1026938369496318038) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 1103489672657010736) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 7969822186842263846938) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 7305676355290286866468) (lf 1204357)) (node (lf 10625756950164884652048) (lf 954873077803057192) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926681079912863791333380) (lf 1117012562812010586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245099679) (lf 1130534360702631992) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1663115) (lf 3309935) (lf 7969903263730184568880) (lf 1663115)) (node (lf 57727112224777) (lf 918828890439909420) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 6789122469836043321352) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 1035937874518523976) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 7822320309438543102010) (lf 16040583343) (lf 16040583343)) (node (lf 131955221397648) (lf 1103478675795738646) (lf 131955221397648) (lf 131955221397648)) (node (lf 2056439) (lf 7969687071156861091852) (lf 2056439) (lf 2056439))) (node (node (lf 85231410240267290920763402) (lf 8043618171436002656284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639465) (lf 1035937873914544200) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 1130512369127571492) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 6051252714582900473878) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 999889284209819684) (lf 1409359877)) (node (lf 15235113123) (lf 1080980466318344232) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 9150621013826612281444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 1103500669115629636) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 8191264200311683235902) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 9150611975841031946284) (lf 102816082665643) (lf 102816082665643)) (node (lf 981896882577490058) (lf 1103489670241091596) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1630363545429098538) (lf 8781397851398063046664) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5704687637) (lf 119856096591962) (lf 5704687637) (lf 5704687637)) (node (lf 1466419) (lf 954865384040333370) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1130491477735243802) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 7305739392490930634764) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618172539877081226) (lf 954848891365916700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078634) (lf 1026932873683042380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 119311441764553) (lf 1103490771497566246) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293455) (lf 6494001593950499291158) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 7453376409769309945894) (lf 13221666949)) (node (lf 125905692565637) (lf 125351439925288) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 1103463281693196296) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099004218327990436) (lf 1130525565817438282) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302673) (lf 94560953106443) (lf 8781650087062056714310) (lf 1302673)) (node (lf 97318390292621) (lf 9150485879449511854132) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738445) (lf 1103469879568367636) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324271) (lf 891787499989942280) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 136347898544139) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 1026922978078392378) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406036) (lf 1103472079396962336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437688) (lf 7969669061156398088212) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506840682637) (lf 1026906485403975708) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564831) (lf 9150611997831264501844) (lf 1564831) (lf 1564831)) (node (lf 122610379350219) (lf 1103490771766001706) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 7453376400973216923670) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605864921497911300) (lf 3424613) (lf 882798992432857130) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 7822230229749414133804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 1103483072902791176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846534) (lf 5903624711100845686792) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 98963160825908) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1130514567077117972) (lf 14966972619) (lf 14966972619)) (node (lf 132507192107185) (lf 7305577262904345001996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214764553) (lf 7527046286976412385308) (lf 2214764553) (lf 2214764553)) (node (lf 12416508055) (lf 9150548940839411433544) (lf 12416508055) (lf 12416508055)) (node (lf 135804250415255) (lf 1130525562998865952) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884494345342271550) (lf 7305676346494193844244) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6375596055) (lf 94565113888808) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1026938371241181270) (lf 13624713411) (lf 13624713411)) (node (lf 995415378645057692) (lf 1103492971191943216) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3457325) (lf 738678306798600224) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 7969822190140798730272) (lf 286725)) (node (lf 14966595743) (lf 1026919677798285352) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 1080983764853325914) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701911) (lf 1130525564072607792) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 109960357789828) (lf 3309929) (lf 7969903260431649685546) (lf 109960357789828)) (node (lf 31339370061863) (lf 810742499382820908) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512069) (lf 1130511267736879112) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 6789068426640514777096) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 963872584167505978) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 1026919678201331764) (lf 7449468967) (lf 7449468967)) (node (lf 13893214409) (lf 137998642249748) (lf 13893214409) (lf 13893214409)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 5973155861) (lf 9150359765465805717532) (lf 5973155861) (lf 5973155861)) (node (lf 12013854871) (lf 981894678385999944) (lf 12013854871) (lf 12013854871)) (node (lf 135804116066455) (lf 1130494776941264932) (lf 135804116066455) (lf 135804116066455)) (node (lf 991329) (lf 8191183112428646236180) (lf 991329) (lf 991329)))) (node (node (node (lf 1335431) (lf 3277119) (lf 8191147092427720228900) (lf 1335431)) (node (lf 2617548835) (lf 1080973869248479272) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 125352782102624) (lf 125907840311491) (lf 125907840311491)) (node (lf 122609909481630) (lf 1130514569895690302) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 882806689014251576) (lf 80999653353768227677749252)) (node (lf 89464347826477860678565896) (lf 8486466138791496826924) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 58829979639883) (lf 1130491476795719692) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731139051561) (lf 6493992579054663139336) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161191059) (lf 1117009265149542484) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 900822188511789114) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 1130511268676403222) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 7969732107153134878732) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 900805694495195164) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 1117002667207360584) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1130525563267301412) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 7231844335302459260950) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 6789194543922755797030) (lf 2483200005)) (node (lf 55528357437477) (lf 1035947767908483112) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167501956) (lf 1117018060370149476) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1035953273856082082) (lf 1130534361507938372) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 253969) (lf 774704907143184412) (lf 8781541999571487998020) (lf 253969)) (node (lf 837765199746654346) (lf 1035922480751755308) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 182524098199564) (lf 1103500665357533196) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175177933) (lf 7305703361494888349704) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 136347495694347) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 981886979791339578) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 1130500273828397082) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 7969885229540465754124) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 8486484144393913319452) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 8412679184486756958292) (lf 1564735) (lf 1564735)) (node (lf 119311374647496) (lf 1130522264866586662) (lf 119311374647496) (lf 119311374647496)) (node (lf 3277079) (lf 7305676347593705472022) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3391835) (lf 972868785957175334) (lf 581639)) (node (lf 1026919682161262724) (lf 1080990361923141672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7896134315035445444742) (lf 1130488177992351752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616103) (lf 1130525566756962392) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695883) (lf 116557292929064) (lf 1071967769371410506) (lf 1695883)) (node (lf 130304007577741) (lf 918833288486420532) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1130494775867523092) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 1071931485487693832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963857191810515078) (lf 954848888546983964) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1098979476296319140) (lf 102263037968442) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232775721031) (lf 1130500274231050272) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 720657311219318804) (lf 2056379) (lf 2056379))) (node (node (lf 990878240020267148) (lf 9150666010240467468316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416589985) (lf 1080980467258097748) (lf 12416589985) (lf 12416589985)) (node (lf 9224371956933029675210) (lf 1130525563669954602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 909809595080851478) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 7969903254934091546656) (lf 548875)) (node (lf 12819095703) (lf 98964502642728) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1026940570264436826) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 1103489673193881656) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 106507) (lf 3441003) (lf 7969822198936891752496) (lf 106507)) (node (lf 57728185999399) (lf 9150422824656682041388) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512009) (lf 1103500665089097736) (lf 13490512009) (lf 13490512009)) (node (lf 57731273498665) (lf 5903633718300100444168) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456905) (lf 1026922976333217799) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 9150620987438333214772) (lf 12819243183) (lf 12819243183)) (node (lf 13758963857) (lf 1103469879702585366) (lf 13758963857) (lf 13758963857)) (node (lf 679987) (lf 6493929530858903093260) (lf 679987) (lf 679987))) (node (node (lf 5973155849) (lf 8486313007608072929308) (lf 5973155849) (lf 5973155849)) (node (lf 855785096216887446) (lf 8486529204579442917448) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076770979996205891734) (lf 1130500274499485732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 8191237155624174780436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3178821) (lf 7453376408669798318116) (lf 1597579)) (node (lf 11476967587) (lf 1026932871938015272) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 136347495776352) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338081) (lf 1130525565012131902) (lf 6510338081) (lf 6510338081))) (node (node (lf 95118293082253) (lf 3449251) (lf 7969903268128231079992) (lf 95118293082253)) (node (lf 58827831894059) (lf 8486484153190006341676) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 1103475376589717516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500509225) (lf 738665112659066888) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013756563) (lf 1035947770123173978) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 918836585679126586) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 1130522263792844822) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 6789167508031340363788) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 918820092333621276) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576050203) (lf 954875279644983372) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1103478676869480486) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 6493992586751244533782) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 7231952430489609371686) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 125351037239336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1117019159881777254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339044) (lf 1130525565549002822) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 253959) (lf 963856091493089308) (lf 1071964470836527172) (lf 253959)) (node (lf 26941055131685) (lf 1080958477025542188) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 137998105378828) (lf 15906480331) (lf 15906480331)) (node (lf 15906480301) (lf 7969822176946659196936) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 9329164384) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 981886981804605498) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 1130512368456482842) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 8191264172823892541452) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397525) (lf 85769021292572) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732696719070832476190) (lf 1026937269984690260) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136354006204616) (lf 1130534359494672422) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 7453277321781414592534) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3539291) (lf 7969786166841337839658) (lf 1630343)) (node (lf 10846892702916925472774) (lf 136347495776296) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466157489704943750) (lf 1130493675550572552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 134705073422430) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433759) (lf 126452897726504) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 8855392017465150701620) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 1103483073708097556) (lf 7449731143) (lf 7449731143)) (node (lf 131957436039342) (lf 6051198665889813790732) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5972877333) (lf 85769020833820) (lf 5972877333) (lf 5972877333)) (node (lf 1098979476296204436) (lf 9150503904843137646664) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151174) (lf 1130507970812559392) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007261) (lf 7231862348601457147924) (lf 2007261) (lf 2007261))) (node (node (lf 2214846487) (lf 837764092583575592) (lf 2214846487) (lf 2214846487)) (node (lf 104465954111648) (lf 981902373625217110) (lf 104465954111648) (lf 104465954111648)) (node (lf 9224371956382669815962) (lf 1130504673351368752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 7969714100451206758426) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 747687705076613156) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1116994970222805032) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1080983764853407834) (lf 55531042054213) (lf 55531042054213)) (node (lf 105785658228184424664121374) (lf 1130525564609478712) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1155211) (lf 3162479) (lf 7969885249331675054128) (lf 1155211)) (node (lf 57727649128485) (lf 900814491930394668) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502109321) (lf 134699302060040) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500755017) (lf 7969669054559328321544) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1450129) (lf 1116994971498381370) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 9150666023434607001652) (lf 16040452267) (lf 16040452267)) (node (lf 113263389507728) (lf 1130494776001740822) (lf 113263389507728) (lf 113263389507728)) (node (lf 2007267) (lf 7969669056758351577100) (lf 2007267) (lf 2007267))) (node (node (lf 50031738724379) (lf 810733703289798684) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974287171734) (lf 1035937872572366920) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287348821) (lf 1130507971080994852) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 8191264177221939052564) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7969903257133114802212) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 116554675683368) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 136347898544224) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479093893) (lf 3219847) (lf 8781623057767711047736) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 94565114314796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 1130504670935449612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205353373736) (lf 7305658325498614562824) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3557007381) (lf 1117012563684425818) (lf 3557007381) (lf 3557007381)) (node (lf 132503030833297) (lf 8043735281518988918842) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 137998776467478) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 6789194529629104635916) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 954848890023739420) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 1117004865827766348) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 1130507971215212582) (lf 6510288969) (lf 6510288969)) (node (lf 3211535) (lf 7453223278585886048278) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 8191183122324250886182) (lf 11074117765)) (node (lf 125906229436579) (lf 136347495694376) (lf 125906229436579) (lf 125906229436579)) (node (lf 118210990497987) (lf 1117024657439916144) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307497435301) (lf 1130534361642156102) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044590002182) (lf 1116978478823964700) (lf 8781560015069509140550) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 837768495193604148) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14832738501) (lf 1130485979774369812) (lf 14832738501) (lf 14832738501)) (node (lf 69826572574823) (lf 7969876220142187741192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954862087049461892) (lf 8456585227) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387139475112869924) (lf 102263037886522) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 134700510019610) (lf 119311307415701) (lf 119311307415701)) (node (lf 66527500640313) (lf 6272568606372032331796) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572230797) (lf 1026906484061798428) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 116556689047636) (lf 12819325103) (lf 12819325103)) (node (lf 1558297154224275482) (lf 1130507971483648042) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 828744801788035094) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 8781478934883053535274) (lf 2751602697)) (node (lf 10847144907794593103878) (lf 136347898544168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1130496974085505032) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 138004682096744) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 837764098019508268) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 9150548929844295155764) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 1103489670777962516) (lf 1827023) (lf 1827023)) (node (lf 62129856913457) (lf 6789068428839538032652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825393673) (lf 6641602571436743295004) (lf 3825393673) (lf 3825393673)) (node (lf 12819308711) (lf 954873080621727816) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881943) (lf 1130514567882424352) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523735103) (lf 6789149498030877360148) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228112411) (lf 94564442800168) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1117010363385905238) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 1130511270421233712) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7453376403172240179226) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 7969759141945038684196) (lf 1335429)) (node (lf 10805829789) (lf 109957605818408) (lf 10805829789) (lf 10805829789)) (node (lf 97926681115941660810297348) (lf 1035953265466703968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610177982670) (lf 1103489673596534846) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1155085) (lf 3342703) (lf 972874283515314224) (lf 1155085)) (node (lf 31339370061833) (lf 954857685445673004) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033081294923) (lf 1130484879725854732) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454227529) (lf 7453205256490795139080) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812127763) (lf 1117004867103031372) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 7896107285733515526202) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131955087179920) (lf 1130500273559961622) (lf 131955087179920) (lf 131955087179920)) (node (lf 2023651) (lf 7305631306099873546252) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 837755299711893532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279119913) (lf 1080973869248757832) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769431) (lf 1103492970386636836) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 6125039690877872898070) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 1071946878650482724) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 1117009263874179112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 1117018059967381604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 1103503967650562116) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 3539327) (lf 8781623061066245931070) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 1026915281496997932) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982089117834) (lf 1130511268005314572) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630363545428901930) (lf 6494019600652427411464) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801187861) (lf 125351037239307) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 8043744288718243676218) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 1130493676758532122) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 7969822179145682452492) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 1117004865827848268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136903762043093) (lf 1130512369261789222) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326223) (lf 6789149499130388987926) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 891803992664358950) (lf 13221798021)) (node (lf 125906229436549) (lf 1080989262411497512) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 1130484879457419272) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 138002266128458) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433745) (lf 94567328481320) (lf 1071965570348154950) (lf 1433745)) (node (lf 95119232770189) (lf 900818889976905780) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480269) (lf 1130491477332590612) (lf 15906480269) (lf 15906480269)) (node (lf 110620845065368920025317422) (lf 7969903241739952013320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256777031044682629126) (lf 136348771008632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387139475112755220) (lf 1035930175990972474) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9002984002601856041108) (lf 1130493677161185312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 675621314945531924) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506572181645) (lf 1035913683316555804) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 1026937271729553492) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350171) (lf 1130512369530224682) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293473) (lf 8191246163922941165590) (lf 3293473) (lf 3293473)))) (node (node (node (lf 110510650499205) (lf 3457381) (lf 7453376411968333201450) (lf 110510650499205)) (node (lf 26940786663461) (lf 8043591158634331406380) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 1130504670667014152) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846502) (lf 6051198663690790535176) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731785) (lf 837768496066019380) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 1080962874132398132) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1103500665894404116) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 7453151215494289850380) (lf 16175194289) (lf 16175194289))) (node (node (lf 3825475605) (lf 7822194192156302082076) (lf 3825475605) (lf 3825475605)) (node (lf 16577405095) (lf 963880279876485192) (lf 16577405095) (lf 16577405095)) (node (lf 122609976631495) (lf 134700912672800) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040505) (lf 7969759133148945661972) (lf 1040505) (lf 1040505))) (node (node (lf 6375858207) (lf 1080958476085461032) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1035945570495938646) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 1130514568956166192) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 6789149504627947126816) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 828750299346173984) (lf 548869)) (node (lf 10671579287) (lf 98963160465448) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1117012562409160794) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701903) (lf 134701986414640) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 109960827576454) (lf 3342697) (lf 972870984980430890) (lf 109960827576454)) (node (lf 26940786663433) (lf 7379535393577343860780) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125765) (lf 1103490769484300296) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454243941) (lf 7453151213295266594824) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456909) (lf 981886982408585274) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8855464075059188760628) (lf 7449600047) (lf 7449600047)) (node (lf 16174932173) (lf 1103512760522489876) (lf 16174932173) (lf 16174932173)) (node (lf 974899) (lf 5903633720499123699724) (lf 974899) (lf 974899))) (node (node (lf 3825475593) (lf 774704906270769180) (lf 3825475593) (lf 3825475593)) (node (lf 12819161239) (lf 1080973869248675912) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571270) (lf 1103475378200330276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 925793) (lf 828743702276407316) (lf 925793) (lf 925793)))) (node (node (node (lf 1597575) (lf 3309887) (lf 792723701350400036) (lf 1597575)) (node (lf 2885984291) (lf 1117002666804314152) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1117019159478976608) (lf 125908377182403) (lf 125908377182403)) (node (lf 1004422578034032798) (lf 1103500668712976446) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 7453376419664914595896) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8855401020266358947884) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 1103472078054785036) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642313) (lf 6789140484234552836104) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403111059) (lf 981902375571374166) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 7822338323837052616762) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586627) (lf 1130512368188047382) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 8191093036038052151308) (lf 2056371) (lf 2056371))) (node (node (lf 102814874558611) (lf 8855337961075482624028) (lf 102814874558611) (lf 102814874558611)) (node (lf 2039993) (lf 8043735291414593568844) (lf 2039993) (lf 2039993)) (node (lf 53332287332425) (lf 134701181108260) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 7969714098252183502870) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 7305703377987562766374) (lf 4630683653)) (node (lf 55528894308389) (lf 119853881704488) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1117019159479009382) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1103492972668338246) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 810733704162213916) (lf 909834883848290372) (lf 385041)) (node (lf 837764100167843978) (lf 1080958476085968940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495237412451287052) (lf 1103503963892465676) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177901) (lf 792708308187611144) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626117) (lf 136348770959456) (lf 99516339626117) (lf 99516339626117)) (node (lf 1532083) (lf 8486484160886587736122) (lf 1532083) (lf 1532083)) (node (lf 12544182333624451366932) (lf 1130504671874973722) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 891789699013197836) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279039888305635348) (lf 981870487788011548) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216705567) (lf 9150548947436481200212) (lf 69823216705567) (lf 69823216705567)) (node (lf 136354006221012) (lf 1130525563401519142) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122439) (lf 3440987) (lf 1071947978162110502) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1117019159478976552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1103469878763061256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 134704670769240) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302663) (lf 116557561364520) (lf 999917871512141912) (lf 1302663)) (node (lf 130303739076749) (lf 7896161325630509187124) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 1130496974890811412) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235982) (lf 5534689831825006821388) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2214780949) (lf 963856087935942684) (lf 2214780949) (lf 2214780949)) (node (lf 1098979476296319124) (lf 9150666026733141884986) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232775720983) (lf 1103483074513403936) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056429) (lf 6125057704176870785044) (lf 2056429) (lf 2056429))) (node (node (lf 990879889489035404) (lf 1080949680932519964) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12752191664) (lf 1117009264277127252) (lf 12752191664) (lf 12752191664)) (node (lf 9224371956933029675162) (lf 134701583761450) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 8781559988681230073878) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 972865487422292000) (lf 286739)) (node (lf 14966579351) (lf 981886979388424232) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021443) (lf 1035947768177016922) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364451359) (lf 1130512370469748792) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 221195) (lf 3457387) (lf 828759095439196208) (lf 221195)) (node (lf 57727112241161) (lf 837764097147093036) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 1130522262853320712) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642343) (lf 6051207670890045292552) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187977) (lf 102263641948218) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 1035926878798266420) (lf 16040468655) (lf 16040468655)) (node (lf 16174915729) (lf 1130491477466808342) (lf 16174915729) (lf 16174915729)) (node (lf 1666396739890462770) (lf 6789077436038792790028) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269787) (lf 810733701947621404) (lf 1269787) (lf 1269787)) (node (lf 1107989974287270054) (lf 8855464086054305038408) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061472918) (lf 1103483074781839396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 7453376399873705295892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3195205) (lf 7969885242734605287460) (lf 1335443)) (node (lf 12013838499) (lf 1117004865827602472) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 8456585312) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315872) (lf 134702925938750) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112710479126669) (lf 3473785) (lf 909828286778523704) (lf 112710479126669)) (node (lf 58827831861283) (lf 9150566939844758159404) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 1130496974353940492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807456308923179341512744) (lf 8781388844198808289288) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161240211) (lf 1035947770391609434) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 8855355991966666555450) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 1103503964563554326) (lf 14295916739) (lf 14295916739)) (node (lf 9224480056518695862450) (lf 7305676342096147333132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073901723) (lf 9150503880653881835548) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 963882478899740748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5973385289) (lf 1130500274633703462) (lf 5973385289) (lf 5973385289)) (node (lf 3260685) (lf 6789140491931134230550) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 7305739406784581795878) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 126450683084840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1117024657037197418) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603336999258325028) (lf 134703462809670) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385055) (lf 981870490002604060) (lf 7969903275824812474438) (lf 385055)) (node (lf 26941055131661) (lf 1116987274044571692) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 1103512759985618956) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 828737105206640648) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 126452897923174) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824083) (lf 1035930175722487866) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1130514567479771162) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023639) (lf 972854492306014220) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397517) (lf 1080949679992864796) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432213954964602910) (lf 116555346870356) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1794139) (lf 1103478677137915946) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 7969786155846221561878) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3277151) (lf 7305739408983605051434) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 8456585256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1103473177297993736) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 138003608305758) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695903) (lf 126450682626059) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 9150539922645040398388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 1130504671472320532) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317645164718) (lf 6124985642184786214924) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214780937) (lf 1080949679992406044) (lf 2214780937) (lf 2214780937)) (node (lf 12819308723) (lf 954873078608461896) (lf 12819308723) (lf 12819308723)) (node (lf 119311441748167) (lf 1103489671583268896) (lf 119311441748167) (lf 119311441748167)) (node (lf 1941725) (lf 7969732111551181389844) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 954857684640038952) (lf 4228128799) (lf 4228128799)) (node (lf 12349472928) (lf 9150566962934502342742) (lf 12349472928) (lf 12349472928)) (node (lf 14832853205) (lf 1103486374122078256) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 6789149501329412243482) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 8781397866791225835556) (lf 1106053)) (node (lf 6509830173) (lf 102263037575208) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 119855224012890) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658223678075989245982) (lf 134702523285560) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1269899) (lf 3244399) (lf 891809490222497840) (lf 1269899)) (node (lf 31338833158153) (lf 918828888426643500) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270217) (lf 137997836943368) (lf 14564270217) (lf 14564270217)) (node (lf 66527500754985) (lf 675614717875765256) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1204243) (lf 102263642112058) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 1080962875072053300) (lf 12819226791) (lf 12819226791)) (node (lf 1080977173958426768) (lf 1103475377260806166) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2007251) (lf 6051225687487578062860) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 7379535384781250838556) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989973884518550) (lf 8855473093253559795784) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 48934106603593) (lf 1103489671851704356) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 909808495569223700) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3227975) (lf 909817291662245924) (lf 1089541)) (node (lf 15235080355) (lf 1026937269984591912) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1035953265735155812) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 1130512371275055172) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552835717) (lf 3416479) (lf 1071957873766760504) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 1116987273641721900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 1103486371706159116) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 7969741112153366380552) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5704491029) (lf 119855223881735) (lf 5704491029) (lf 5704491029)) (node (lf 16174686353) (lf 8855392020763685584954) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1103512760656707606) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 7010555458514021908492) (lf 2007221) (lf 2007221))) (node (node (lf 8043618172539944263818) (lf 8855392004271011168284) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 112158642536524) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 1103489671985922086) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 7969732112650693017622) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 828753597881057318) (lf 13221601413)) (node (lf 99517413499013) (lf 8456503336) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520195) (lf 1103458883646619656) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099008066820260036) (lf 1103500669518282826) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187979) (lf 94560953106439) (lf 972886378143219782) (lf 1187979)) (node (lf 1351104630041640972) (lf 7822320306140008218676) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906480325) (lf 1103466581033435156) (lf 15906480325) (lf 15906480325)) (node (lf 69826438324327) (lf 882780300735184904) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822230220957683957892) (lf 1117024658312331376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112869908) (lf 8486529196882861523002) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330671253) (lf 137999044902938) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543862660726840) (lf 6493929535256949604372) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521223348365) (lf 8855464061865049227292) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 8486529211176512684116) (lf 12819325087) (lf 12819325087)) (node (lf 1558297154224209946) (lf 1103489672254357546) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 7453367393773962166294) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899086345) (lf 3375461) (lf 7305793452179133595690) (lf 4899086345)) (node (lf 15503515811) (lf 6862999537914772619308) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745223) (lf 1103478674856214536) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 5460866824533992112136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 94567328989228) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 9150566944242804670516) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 1103490770289606676) (lf 1958095) (lf 1958095)) (node (lf 7584210993) (lf 7010429357724455305228) (lf 7584210993) (lf 7584210993))) (node (node (lf 5972877321) (lf 6862963500321660567580) (lf 5972877321) (lf 5972877321)) (node (lf 12819308695) (lf 8043744296414825070664) (lf 12819308695) (lf 12819308695)) (node (lf 135804250415303) (lf 1103500666699710496) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523604031) (lf 6789167512429386874900) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375596059) (lf 1026915279751708712) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 117656200675414) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 1103490772168654896) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 8781541976481743814682) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 8191120070829955956772) (lf 1597573)) (node (lf 10805813393) (lf 1026930672914726952) (lf 10805813393) (lf 10805813393)) (node (lf 117111478853827) (lf 125351439925344) (lf 117111478853827) (lf 117111478853827)) (node (lf 1004422578034032798) (lf 1130511271360757822) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 42333143965709) (lf 3482023) (lf 8781623053369664536624) (lf 42333143965709)) (node (lf 57728186064937) (lf 8855392013067104190508) (lf 57728186064937) (lf 57728186064937)) (node (lf 58829174317131) (lf 1103464381473275916) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454227497) (lf 7969714090555602108424) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10134659219) (lf 1026937272333533268) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8043681238323460374586) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1103483073842315286) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 7969714092754625363980) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897477251082) (lf 8855274910680699322396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639541) (lf 109959619362888) (lf 8120639541) (lf 8120639541)) (node (lf 6510288983) (lf 1130514568150859812) (lf 6510288983) (lf 6510288983)) (node (lf 3178761) (lf 6272613643467817746454) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 6789167522324991524902) (lf 4630585349)) (node (lf 1351717) (lf 117654187327528) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 125352782151780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 1130525565414785092) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 3178881) (lf 7453376426261984362564) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 1035922479409578028) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 1103490769752735756) (lf 1679437) (lf 1679437)) (node (lf 1630361895557480490) (lf 6789167505832317108232) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 83418980840616371454885892) (lf 126450683084811) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 8855401027962940342330) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 1130494776270176282) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 828739304229896204) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 963856088607408156) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998013082) (lf 112158642618444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136903762043081) (lf 1103492970520854566) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227925) (lf 7969741119849947774998) (lf 3227925) (lf 3227925)))) (node (node (node (lf 73735) (lf 3539285) (lf 8781541983078813581350) (lf 73735)) (node (lf 810742502000967812) (lf 1117018059967332392) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118211393151171) (lf 1103464381204840456) (lf 118211393151171) (lf 118211393151171)) (node (lf 1099008066820014244) (lf 1103512764146368586) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695889) (lf 102258474024967) (lf 8191327257303536304202) (lf 1695889)) (node (lf 130303739125925) (lf 918833286473154612) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 1103472078591655956) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567638062) (lf 909801898499457032) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671546515) (lf 774704900767809564) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740197) (lf 9150620990736868098106) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1130494776672829472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 7969687075554907602964) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 720662262378037388) (lf 1035913684658733084) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819308721) (lf 9150621005030519259220) (lf 12819308721) (lf 12819308721)) (node (lf 121510733373595) (lf 1130514568553513002) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178789) (lf 8781541974282720559126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79174032212100) (lf 3506533) (lf 7969885246033140170794) (lf 79174032212100)) (node (lf 31338833174565) (lf 810742497369554988) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 1103486371437723656) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071983720075411622) (lf 6124985639985762959368) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473609) (lf 954862086377865268) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1116991671688233012) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1103503964429336596) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 7969660049559096819724) (lf 16175177905) (lf 16175177905))) (node (node (lf 5972959253) (lf 8043555121041219354652) (lf 5972959253) (lf 5972959253)) (node (lf 16577405079) (lf 981894676372734024) (lf 16577405079) (lf 16577405079)) (node (lf 122609976631447) (lf 137999447556128) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040497) (lf 7231916391796985692180) (lf 1040497) (lf 1040497))) (node (node (lf 10805829787) (lf 1116987273641295912) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 117656200757334) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 1103500667773452336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 7305676353091263610912) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p43166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27c64f887baa3c71da43b28095012e078c46982a9119147863b2876323bf025c0db51bba376070404a8cd0a3bb1c9c38d806900d60e4a8ebd1d700ce32641f091db1b01475e1f091d707be382a8ebd12d1bd6032c1668da9059e33446c091d71932476e1bb91d982de34e28ebc05523ab040c03f51d38412468a8e8c07f1931473e3e291c591321fa254ac8b30f3d032e8e283a3238a0f7c70580cb152a09046d4827d06ea37328e2c0cb152a386c8e282411b520a6473a51c59c36032c54a87270e260d941b3805904c608ac6e68285051632648a58e0aa37b013c03f515b897e12a2896c76504d302641344a7d899e12e253bc09b225927c613688d98f321faa065c7630e4a1c6c50089f311b2032c10882091ce2356430585d113e239848a385909117012c03f40cd916e222a065c8d91a72032c70d80cd081f05c46c040cb93f61d944f688dd081e37ac15688d711b6032c1f083df1b02382c08091c309c646f246cc76513da237446c876313e61da4106878b1ab20654066895f03c607840298a7706ee0fba53bc20d061a041c07980bf0a0e0ce23dfc7eb01aa1e643dd478b8eca1d8c8e2440f8eca09a618982c484c3180c4fa413f8ec6188a066c76313e628044fa8603220e39c2065c765019a033c0658d5903e634e409f91cf0ffe0e1c3c68dcd0fc609b48e482231bd623748ad413fa39a36040658d5903e634e41f08e1b00d22a548b4813f070e373413f828b1b52326402c91a6827f1c9c389813f06ce0906130801d04d104fe3b287630e4e1c4c6d4836b048e29f40cb8a76819747346c081e9019a032c0628a9522d21d943b18097036e06ec0e681bd039e006c0178117024e34246688d39008202943d487ab0f5a1e343c887950f1620043df91cf04c636a41238241027e00540b68169081e39ac64c8e45092a2a928e7d1cd1b02033c06283e30646382a8e6c1e90eca1d8c0f581ed1ab234e48e5c0972389472606780cd238f08a413651c5824e06ea8e1c323238303548dfc7ff11661eca8dec76302020c8c3ff878d0f6603548db86231ce146ee0de81bf0382342466891b980a602ea8dbc76309d6139c8dace55228e39828d9c9ff0efa2802552c06701092a563b387230e262a9454a8c9900ce2b0c04284950cad2a5654a8aa50ece1c8c38d87130cb2195c3ad805d06ee0e9469c825f005e05a468491b18aaa05528d4c06b062e08ac13d5197821a0fba561c7670e461c4c02780510cb92a5655287670e461c4c32c86571586465c248877d1529465e02e91b11cea1c8c38d847b1caa188433e8375070e386c0ba8d3895871c8c38987670cb2195c02e8e750e36465c54989ff22021a6464c8ac3054619f41ba8e1aa32f23ec3b18aaf159210ac2109196954b1d9c391871b0e2639ac55291a90cb2195c3ac8e7500ba2a4c24191b1a20232628d7c06d07f246528d6c01f0066097a8d5c051220146a63b387630e461c6c38986570eb210ac2108ac9155e23ec8cbca990976128c7304aa59cd62a941bb9196a34b1da439287132349469e085807ea34b10b42ac51a38eca1d8c8ccc09703752a968cc8e6b0ec61c94391871b1a7239d433e8aa52343162c8cfc58d233b08448cdc4ff0c452a963b18aa50ace15a47388e55042213fc3134aa5954a1a5c4f851999cd60dd48cbce1b0eaa39d28cac7250e36119c23484ff0b15464e391871b0cf9464639a84290bea15628bfd17f1029463e11a82370e5d02be2fc80aea31b1cc42e08758a31706540e351899152202e45b880aa30f1cdc8c3456d8e8611242b65187867e0d9a8c2c74922dd460e8988034a3030154131517f917220228bec5230a8945ee2f887709147228c38751798fae216645688588fab218c45c87d4a2ef1cc43ad517582260fba8b9c85522e322e4431516f8e621d628b6c765077a0efc1a682c2a2d74584397516995621e0455e51678fae2036456880ca2cb0cdc19780f2a2c714942ea5161805e00c4322515f84760c5416140af843e02bc0f1515d8e461c5487a515b86260b0228ec3110585144e28980df0a39456639986570ede15628abc59722ab14842a15153803600c421e5151845e08b41e0514f877a0f048a6c099045a0c4c161457d8b0615f4098514b80ce043403f514986c2048c0a7458f8802163a8a3c09b09f2100425e5145864a450e3f188b30ffd0f063b283c0a283160c30f481f9166207a89fc0df01de088289ec06d08ce1d2c232513b80ce042c0405139907244de44c87c4a26b0d041b2513381ca03ac01a5131845e08c4397512f80da13e4232512d89f612f2895c7470c3944a61b1814ea24f019c08984970101449628180f28a7b049429e51238e3a1ca42c5512189ea447e102861e8ebf1d143af511d8216446e1008220a233042c88bc06700fd44562e791072215444e08f81508ec31cc43b0511189ea146a887c067021a020a886c30f0ddd163e04d84f9096916262c7871f0b11442e64585d1192544261028220a1ff026c1fd90fe8c4313cc036848507f2119a30ec62101de1872883c205220b13d4311510380ce13cc2468466a203019c0878493010143fe26484f1096943f6279848d08c943ee12e8255006943e636690f78e4a1c5c87ac5f90ee143ce18a82c4a1e308cc1604879916e21e2877c4a30bb143b62978531006943ae2ff85250ba5) (q (ReplayFast.packedGroup 6 0xdd43c883ee91ef35348a38d4e8f231e440658a0706ea47c4896831700d6080c1c388f7196a328490382cd195208ac90551bd821646f2905c7670e461c4c0ba8c59009e440432b8262a40f044c90388dd13f603cc35b84f11985481e14f8ccc93fb489c06a48f78ece0b3c47b89fd222b348403592210522042c8de8d1291ef0b3c180809100d6481c0f9811d247a485414e829102260b3c88a80f30032026c47b86b7241544560b5922309e64452911c07f009a013c670521580c203ec16783010122485408980f309c603543db87950f86057427a84f31c2a15ac7075215813623dc35b8e10a40f01ac3938713240e351c8d191e1039a006c01781bd043e0d9c03f825f24763642903c06b240e48f414e921518ca34f4085804f244548f63b389fd93f62804369870113f9481e3938713234647840e6801b005e06f410f836700fe097c903923b81f6010c8fe9239814a0c8c91bc7ab243322d440047918196281c1ba831700d632cc1f78203070e1e4489dc763220d1e4668e8ded0602024470284ef0f2235148f081cd24311e460fd8061023a44ec3e187910f2a070c3db8ceb01aa03d407b8c79246b013403f513b83f601840ae856b0ace05ac0ba8df91c0233ac63c848f009a44ea3c8c7c10f861e443ca87cd0f6e067406a85d101ea37f4919c09b246313c40794a0786ea281c917c20307dd48b645287c2a4531f0c45287b6a41b48a463e829f192d281e18b8a5b140e0254035920d01e548ae391871b09e619ea914c29d0542386288ac7630e4a1c6c6448c7509e213d488a8c8b0b22324c35b856b17d9489e3dd8327244b1e6440352239a8e351414e807f18c94886690829d18c1487e90e8d5303f6342a90ec1f303ee34c290bc00708994836115806b0e461c6c279867b04f5481635b8d28a3e7023c0488d40940f0c5c04a840f00d6032c3b387270e4a1c4c1758a07241a0dd41c3836514b60fbc0799203240a47e409891f3242e27ac90f83531ba634846f68d470602487290fc7270e4a04c46758cd519b20bec90ec1f3011e138c04a87250e4601848e180ff243e05ac90e8c7ca43f0254392872318ba487602584f109e602fc89984d90815486e6a081f31a3147ce3b382eb07de47e490d91f3242d486e68e8ded243305ac67551f9812a075c8dc51f3812a0b3468c8dd323f202ec02991f2a42f1d9c17580951a26364490b80bb03ae481a90bc053240f05ac670520586ea481c0259204a42b351c1488d44a427012c908c06b00fd483e2b5815ca41b080c1ba83ee940f00749038a068fa322643e8520b80fe322a903c06b06ea296c03f9205a3fa36346c8829d18d947f68fe8c79052e37b28fec293052231f2503c01d0ece0c5c04a840f05d601ac06587270e260dd41c3827706ca386c50391d11a32374c52d80bb07de47e60eb91f382d6339a52dc10507dd281e70d8033003a02543b387230e26298c5378a070daa29ac08480bf0a16141c26c808308ce288c32e91f30492296a8f9cd9918da11d46cd51d18eca0aa450b86d71421386e4fd8a010dae27e2207c7651c35032e3b38765019647cc04a91d1239a0c5c20782eb1c3708cc164440fa39a0f7c70d83871a720f8c20751ef844e024426c84cf1c8a398402483f5002947368e88da923e647bc6e691cd050248128e6d1d11b523734112806301960b2c8fe80c5019e47346c083e323f2382a8fed1d11b523734112806323e602548f780cb23fa382c18682db1bd6024417e920724160f7c13687e7114a47743db80f309c60352905c0cb23e60b6c6f582fd0122018c1088e71236e03543db92098f2a1f9c8e35207a3e647f470583e31b0247bc07e92059932012c88b51fda3a237348f9809523de032c16587670eca1d8c39387250e360c7c175831305920074012802f23a6356404791fd23b6040407f8d811932080c1f09107224e03cc1c984f30b0e05928fec765062647cc04a82c9004a47bc27191b701e6084473851db85ee018c8e151d1a3e647bc06582cb05ba0b8402a8deb1c16024417a91db01ce07a4108820d040639c469c8d81236e018408091fd1b9a470c14391d0a3fb476c1068d39040636041ba81711c352a5654a87e2a3f70c5c1c951dba3e6476c6c092031ab2032c1708e0b23f6326407f805f05ba37ac17a8091012a47bc16583d907c2386c8ee829d23fa03cc3c684e30fc6470c8e381f31b9a0e1c69c5203839e47828fec29d01fe47f28fdd1f300aa019c8fd5201859647e28ffc7e30f1a47f63ff8322a3f747bc03f51f98646450c13651f791661f8a8edc21523e6032c170805523de0fbc8ed9117193147ce065876723e602648fb51f381961d9c8f991f785de032c8f883e31b020f7c70d817d030e342464c8059229547d645a87cca3e7032c8f8830d0eca0b64164801d005e08cc6e691d31b52032c8f883e30e4e1c4c1ef8e1b06ca09fc6688d810ed235640f181c112c20d4c0a78d08a3e31d9c3b282ed05e2026418991d6a3df032c3b3876501ae0374198810905da479617891d7845a0b22065d12d1bd6032c8f283e31c160b3c6688105225a37ac8f283e31c16032c1678cd1012a0b346d4805523ae477470d80bb03ae342402a818123a147b64598832a3d703543e691e9916a1ed28f3c4fb0c4547968eb8d8123ba386c0be81871a123264026919700fd) (ReplayFast.packedGroup 6 0xd5c4098809105622e444988bd102a0ebc1d882f5032e470430684a50ef61c0c35c51c9845649f28dcc0db01c246e270dce1b239232740df8ca2a39307140e08cd89c37337469d81c31949298e70d91c914c60f84896831f0ed21c4c39292870036012c026804f00a24a2c8e9837703c6157c08091ff23e609f48ed51ff99c2059c68951dba25a476c4af89ef026e339a70dd1c914c60f84896927f1c36006c8e991f306ee4a5c8ed8287253231a4630805902ce317270dc377225a47fc8e991f314c60f8493f91c9252e386c8ed529798ea4a1694a8d60a3b70c6c17b806323b6138c37886ed0cc21bcc8a2923aa4fb0d8c12f51ff806200a40178a6306360f8493f91c905ee09ac031912d0ec60e8c12f929913e627ec46d91c309c6129437886ed097a19843798ac11bbd47261f082f7225a1da43b1876503d2031455f83770746366404b91a3036e00bc011801b0242079c12f91d5253247fc8e44a638f1a07a45318067250a468c00d91a70f1a298c94281e92346048400d80970ec61d940db80670ed249f2946cd7503da34a2942c3e106ee366293ed1d503cd298e53189fb1c370a1c9594a638f1a07a406582f704d6018c89687630e461c6c1f08abf0d6e0ddc6cc91a3005e006c1d1825f2532298a6ccd27d1a1607ac6874abf83d235840f581ed1a821e2c68c4a639c36280433086850da6451c560478d863e1e323f8c8b30fe11e36065808500c60bec3c887230e36298c08092a925722afc04980d50f661e343d492850d0a4a3401b804b009e01448f8912d24f2386c13e8ca91b3213040545279a52e49e4657528da5524a1e033928ca50b019c946848d003e019c3c887230e36021c06f867d08cd2afe95492ab010a1e4438d87230d0a019c06587670ec6043c03f8019003e012c02791f10e024a1c55f9285257713c425e52b98ec6138c27784ed2556393495bc2110c454aae033810f091a021a954ca63019602141bb92a9255613a4276808aa557032c042837714c64aa408092ab18ea02443ca92b38512325a955c76501320c4c16282c9059647c416e802f2532474c8ed808f18c94aa60808765050e4aa404c8313058a0b248f88025005e00cc8e992ab255a023c0b78d0aa5571d8c27184e909de12f472d8109042203ca954d2ab255213a427692b3256b05bc69452b38ec6451c958c16f1a4d4abe3b18ddf228e3772955c09125294aa614381010f2a4a560b78d188f2b018c17d80d50f6e1e543f387b30f1a1ffc91d91db0cc247449544a63810a018c06582fb0f221d8c391871b252a0f8493f8c69050e4aac6ba91470d0a35cc276866911de298c53492ad0da635848e891c0a557018c17d809309d203543d987b70f1a1e543ff87e725563584956c09906261d9416282cb23b54aae03182fb0d6e48ec954ca6f254f1b5419452a58ec612e494084bf0072029a951c2290cd209d2950c063238e09cc3348ddca53f22943f3529d81fe03ec62c5285a50a367a94dc7230e3619f470d529984fa0a1c636529785a60b3c6c4529587c2019c945928d821e01fa945c7690036012c027804d23a647c465281e31aba337469d81c305a609f44af5223914a1e8a045c7631916451c644408586ee1e44045928d1a2a02140f6928a81171d94045808f012234fc6d5820924454a3607a80ff18e2019c94640858f22345403080cb25220bec06a87b70f2a20dc042928b87c2357a042c061252205bc0b3817318e233946e28067009a02142478495222e36f46dc80db01be372c1f9928b0cc6114a949c6b71b814a463b184e909da4a3e6e091471b7948a603080d524520572946c0ff01f631c44458caaa5171d8c2b1856b0c4e371a944c8b910294a1e33286691ca14a1616582cd225a377a941c0ff01f629f462c52818ec6026c8a384b9099e330293fc10101fe31a293ec1ed03e634ea90cc7f324320c9293dc56717d949e61668ca8a4ef1c9c38d83e1072549d66e086691c9149ce45a87aaa3834704192527194fa32aa937c7631a7e353c33491471a9949b63b98c16a4d70424934c0550175498e049926300c608348a08de503ee49a48e1526380d203d407f80fb18ea498c6575269841a45046f281f70126018c3c582cb24d2035407a80ff01f631d46579257091a4952934c06324cf1edc3ca87e704e5499645a87f2a4c7012c2468080a4c3018c91d514189fe450292fc6d318252b066e08c8b247603fc8a24abf957e2b143698ac0a4bb07ac0e080d5014e496e3d988b30f51496607d82d30649495e04a804b01754956034808124a71da4928c04b009a079253ec4f114f9493e27484ed1c911e7641e80d50f3a1ef23ccc7e30fd61e343cc879f1076485a926c79524971edc06a524981aa1ecc3db878d0f2a1e7c41b9217a42e01ea923c0d5089a1edc922c8a5106d48fe106878b06521ffc3c687b30fc60354139923ea4871fac438883aa483018c0328dbca47f065c69f523d84460b2291dc22904dd29f604a876314f9489e1fb856b08a545063b19140a447468c189802f0591488618982c8a42b480c6b2520b8ec613a42768cb59bfa451c6fc4ac78d6e0fdc2e884ae8f17025c3c54ac195822b1c36b8acc940f451c7264791940e47c4896806b06ea1e446e983ef070e34640ba8c75021632d2903c117023a474c6a04cb582d601fc0268ce68f23))) (q (ReplayFast.packedGroup 6 0xb7497bc22d04bd4bd63da80d4a5e737441d68df0a5e3026420752d58eca026416c82c695d705a45754d79a5aa35e2977c0590456097a976c3ad03354bae0b48ceea5d303f407b8d651aba49a465252e7a4461eb2972c3ad05614b8e3c28b8aa5a714942ff85d48fbb17fc612421b81220ac20dbc1b710c6086c3c580970e4e1c6c3b381ff24064b043ee8390a4571b8c9154601a34604840f341b790c61e2c30092d31a26086c04b87630eca07fc0db81cd02d23382969c863012e1d8c3b28a5125a6097c10d81ff036e073496f52d38f161c9c38d802f0456474c1cb4cd9830605dc66a4a51812e1da43b187650036016402a81b9037607fc0f347dd872e103c1f282ec8c03218c04b8a510e261d8c3938765047e180410d81ff036e468c90181cd005e0dac5888b1304862b2a300c77d14a208fc431878b012e01bc38987630e4e1d9410d81ff036e468c90181cd005e0dac30087dd04862c441d38ac896231d9c3b282f105de255618482c88fbb0e9c58846018e4e1c6c1c883e323f9103e3b292e28437017c431878b012e29443b187270e361d9466c80ed01de07a4104820b072e103c03a92d3182e2554972817b02de33549618d311a32048417f81b9079e06f441388710f761f7406a860104354b9602f878b012e1d8c3b28d0f1ada35ec6b0816905fe33741e78121104e06e443881bd0f761ec406a84e709d64a946ba52d384120fac10580ef01da4b4c6b68d7b0ef24b6e9678d80a5a71e2c10483eb041603b40b792c31a624b6c3bc86fd1a71336646b8862902f22dc40b48d7812e1d8c3b281b70ed2468c09081e7013a1e2c46b8cd515d705ec687486394a22bac6a292d310c6319414e82871a8e34fc4dac37507d5218e4da886319b14b4e4da8cd925a63194970c067009a469a969caeb1a8a4b4c5284aeb936a336457592b380ce4aca575ca5118ca2bac1ef92e095d71c9c38d8aeb1a160e441f2816f1a752bae5288aeb14a20dec970cd470546355a964c7f910e21ec2934c095020e0b8493452c787c63512582c77d16252bae69f828f1aad26d60998a5125be4b841d38aeb162226d45828d5695d72bac63292e10266294409a89b51a7a091c96480670ed20f9408681e100fe2b0c4ea49b595d63194970813325be4b1c4da52e384660c4416449b5936a44648a583ea95d74b84528816902f6342c69d837b07ca34fc1438d44936b04cc3b487130e4a017402a855f03ca26d45758137131d26d609a813b13694b8609992df14a2351c1cd8d4714a21c4c38d83a10eb62c4296fc7130e4e0e8c1b352dd8ff200544388796a5b71e2c077820b0dda34c43bc8d388fdf227c3f752d99a3a0a8469a51dba3b6314a96bc1e703714b5696a8d0f0312318296ac17702e631a26bccd2d1af205bc64752d38542355a968c0db01ce48d2967c6fd0dd94b3610183e30e261c9c38191d324060d9c017801b23e2097a965c0970ec61d940dd81b70ed200bc00d812104be0b840f34085810a36ba964cd45052a355a57dc78115f5219645b8864960b1c4c39187670d46196458252c799b20f8469d816706ee342a528ca5114dd22ae45688aaa58b1eec06a52c39a921e2c69152c187c647c295fcd0b0e06335295ecd210f16351a42bc8b710ad29463c08a50a5730cf41ab43b1867a0ec2959c10d24694aa625e8e24a5370b246ea5297856e1fd43f988a5116a1f9c400928fa4764a2e330923f86521bcc373522f8f063142907c33d06a9481e71284e91c6547fe04b8765058e0b1401780ed234547e6240803f00f5476e3c28c2ea36744541f7478b840e1e2a8cbc0970ec61d9409081d30371445608291f891af05bc0b48cdd24063272130c31f11ae032c3c8826125350a466a086b71a9d098618f88d70f220a4418f88d70f22098488a4aa98216465a46bc2611552235c14891159b6609f41438d91221631f2148c28505220a746c28c712217013c9434aaba216319246ece15050a371a46bd12d23fe1c6c393831b0eca098455483930f1647cc4fd831f07de47743b18a0113da27cc46e88d709ee1bc437680f30cc21bcc07a821f247e257c311860d032a354a307c1970c1e354a554c31b04c20e1c55484f70de12aa618f83ef0e261c6c39286770eb644ec2c891b3222a476c5548aab0ad6394414f8e0e955344ec8ed87250e361644389875b0ec61df4557860b155147fe130831f245d476e70a829f1cdd298e27b80f293f70bd417b8daa91b7140c31148bd80c237946ee920703f6483a3bdc16f18e9098653182610ef60dd44318c7111770a846e54863809a4a1a42ac4eb09ce4a3a3bdc37707c20dd468a8d5f02ce3392130ca6307c209843bd820923a61e2c00d8375250e34546af816f18e11dee3b189f30eca27b41f0876903c2257c0ca877a902b040c92b426194c60c7c04288150ec627cc3b289ed07c21da4381826100a61dec0f1819512bd20563b189f31402140c1ba89f50c06371a130c76313e61d944f68a63063e021418d87030ef606544af82610dd91dee1ba8d3e8e0704848e94261863e298c04283e1250e49fc09988d711b627ec3b189f30eca27b450086cf07320f1438d86f30e0627ac0a5837713de366429188630a8a217442a8875117222ec130877b0e0e2052431c5930b6245bc4ff4815902a218c1d785d305ea12948e04703867a) (q (ReplayFast.packedGroup 6 0x1d946ea82c525fe0b2c96d8cb8a6d301c410081e901de039c391871b0c2e18542b1862b26d237746f1848b26d719f4235536984d603b43b4876325fe078c10b89c8995313bc98981e900be023c06a87b7114a20dc039935d0f7222644378071041a1c8c38d84470d0a32a46da8dc126cf1de42e8862d0c2932a627781e900be023c06a87b7114a1f9c3d988b30f5203b407087650cd24d8c16482c525fe4b5411182cb04de0a0496d8ca8a6c71d8c6ea8ddf0ef21744609535d81de03b4070805f0ec61d9424d84bd00660fc41fd82c91bb236ac9b092ae80e713bc98981e900be023c06a87b9113220943db88a50fce20dc3d988b30f5201c4100820d01de03843b1935d228e12e425e84bf07e20fec53e936326ca01cc66081c125494d960478db9195600fc0e080a680e7023c02f866924761134039847524ba32f29b1c05f1abe35cc6b893618cd24b629aec1e90ec64d749ad8e24a6bb1de49acc3ad079920ce3b18765106635b298ac6b716914c4e0388201041a4c5c13580ed0ec61d9407e80ff01ee34ec6b68d7b1b02359465292ff14fa3584419cd75075a1adc2e88b4880e34c5c038826b03d203b4070805f0eca342c68a8d31011e4d6498988331a320b241168d1305024d7469c830526c24d5c07f80f7262a34729b0c6651a694d76038826b1a164c5c69880e101de1d9407688331a320b2468a822d1a260a049899359011e07a402f86f10dda19849af935705ee4d729abc7bf04dd20ce03893171a624c4c68a935904d6342c04781e901de03b402f82fd106634e437886ed0cc24d5c13787eb10e21eec06a935f81fe4d7637e8d1c906701c468a82fd262e34c4989826b1a161d8c4198d2926b71744936c6b724d920ce9ac826b1a16023c0f480ef01c2017c3b19147097212f469384bf0062007c1f883fb0cd2349401f8475089a20cc41a8837116622d4452882d0f1e1edc20c801501aa14fc08d80fd01ee33546878ca103ae054298bc071041e345498b9357851e34d298bc071041e34549ac826b1a16023c1088d230606081468780fd03d203bc076805f0ec64c5c137866126b61bc468e8d390cd2349c8a38d2909d203543d987b5116622d43d487f326ae34641d686b7056d4d6e18f83eaa6b303b40708765044608a41648d18a62f084410283eb041e01c41028d0f01fa09ac685808f1a2a0844691830303d2017c3f588710f7603543f388a510461fd43d880ef01da4d5c68c8229075a0f3415b86d9262d4d5e135820f1a16023c1028d0f01fa03b40708765058a4bfc16592db194101c6393871b02b601c41e28396a6ab087493453538ec613a4276931ea68f4d1c139535181de03b4967407180e2056c9a1534f8d6e37529a5c2f701de03b437886ed0cc21bcc1379347a2860ca2038c0ed02b605bc3e2934f268e03bc93b934b00e20bdc17e83051aca35846c0912d06661bb2038c26b00e234ea8e2c2c91ac11f1610282111ad91e5e233846f00f501c602f811d0f8a35d42e884e7011e056c0f480ef01ce01bc99287eb10e21eec3cb87c70fa603540ae819d24fe01c46bc85630ad606f46b992e90916089423283f100291f160f480ef01da03843b18765228e12f46b980330ad60b240ae8d610f8a0bf48e291c6a69f38b493b8d7aa69b0b2c158534b851e35fa9a4cd53040a34ea9a3c16f1abe056c93b93438e4e1c6c1cb5341850e4cfe1478e08a25301648945337875a0f22997d22310054a6e07680e10eca088c114929aa5b700e40e080a4a42f37ac96a8da895d71bc4705426b83fe09ac90b933703fe082407780ed25e24cfc96d8aeb09de46dc37686fd07d54b6e048808d012632bc66eca7d1bbd2bae575921703fe4bc49974aeba42e07fc104878b03d2038402f87630eca4b6c0ba8aeb02de35a46b6934319ba0bfc01c812101aa06e43d981bd11661ea405282cb05a24d046ae52db83fe01bc07e927f01ee4b6c6b2534585fe0bd46f85343994a465c66e52db831e06dc0ff80ef01da03f46528a7d25b635d29a0c22b14a249f299fc20b242e07fc991533d81de03b427284e91c9a39c499dc6770de14ce635b8e5aa66f05bc6af48558ec6215299ac3071bd54b6e35b92daa66705bc6ba53318ad62d0a997c16f1ac14cb60b78d80a5b311d422652178f16082c69893130412348c1358d1525e2346417f81ff1a1e03f40f4805f012203543dc8899104a1edc45288370f6622cc3cf92d9242e4c7469c532b8cc209ea90bc0ef01da017c37886770cc2349c69a847b242d4b663c592d90f16082c69893130412348c1358d1525e2346417f81ff1a1e03f40f4805f012203543dc8899104a03bc0769317265307a498e426b84121e2c393871b04d60e5a993c1ff07d54c9607680e10eca471c136923d1ac14c8e0b78d7aa64313bc8db531f9aea451c6b9531d8ef20f3a98dc89910494c666b092d51ab94c5e9678d38a62b4bfc65053138ec6139c2758d29228e349a988c16f1ad947a600a80d523d21e3a987c7bb05621fe643887f8a3af1d946c68dd10132475a985d30b1ab14b5611692d4a61b01a4107857502c94c2e1d68deaa61312f46fe52fd83ea023c97e530784ca4c1611682eca6070c246d553018f7a114441ec82910794bfe04a876505b60b1297ec3c90336209c97dc8710fa546268c4920ea4b7496c06a52f980aa) (ReplayFast.packedGroup 6 0x15ac72e845307e212f29adc2a108f649229a4c26b00e24bc48f982f903d2017c06a87b5116a1f340778d4d1c9a37746938e51075a047415081a12382174416792811c912a1e3b3807125e209ac07780e10ec61d949a48d4d1c9a377472884e7075a392425c928114fa43fc28582cf05da38dc2408a86a6931d9c03892f104d603bc07087630eca13ac27293491bca39bc72d83ad08f612e453e850b19920bb49ad4d7fa6020be407780ed236e1bb43b380710de219dc330807304d64bc48f981e901c21d8c3b28d3b1ac235fc6b983ad054211ec92484e51aea12e453e850b05da32949adc2cf150d492602f9248a60346dc03880ef01da1bc433b866100e609ac97891f303d2017c3e2935b1ac235b46bf8d731af60bd4106847b09d6343c06a856b26014d6e03987c5236e01c407780ed0de219dc330826b25e247cc0f4805f0402080c69193131c62388c716847b0ad613ac3ce8450a36f01cc135807125e247cc3b18791262646dc3e28d6d1a9238cc6ea8e2d0402348c08e935b249d46de03892f10f224c4c03991b726a64dcc1f5535389d24d4a9b9c20500e601c43c892f1262646dc13591f303d2017c06a87b9113220949b9877926924cdc6f2537384d601c497891f30f224c4c0f4805f26db03543dc8899104a0f3a8dbc26b00e24bc48f981e900be360498582051ce246dc9b4c0d50f72226441283c8a5b303bc070805f0ec6396c8a384bd1c9a0fc41fd92d8a6a71d8c9a984ef09da081450352a9a28e396a927c1e926ba1d8c71291471c4615ac914497980e24bc46ea826b23e603bc070805f0ec600f4113801505660fc435b92a880e7085403880ef01da01cc376879107d501ce3b380730e0122ee9278e5509ca39823bdce2d041e348a039c8bb00e60b2c3bd82cd059e25e298bc7b301a925e6038818712f2083c1bd8e14a39329f4712497982de05ec0c38ca11a263354690805523911dee03888bb25e201bc6f2820f0ef63462039c76700e203bc07686f10cee22ec379826b25e247cc0f4805f12f20bb453e80731bca37a46ee8ddf04220a842729313238101ce3b3807125e225e41768a7d11761bcc10a82f500e6084498b407380e203bc07686f10cee09ac97891f303d2017c0398e4d1cb613948e05317842a0faa4bcc21504c20faa45dc21500e24bc413580ef01da03843b487630ece22ec27784e709d623dc8db92af0de219dc7248e51097229f487f92810a16078c1768e3703820b3c240897891771bcc2fe821504d601c497891f303d2017c03988bb237e4c4e9a282f91ba947163ff8328917708542fe807100e609ac97891f303d2017c45d82f5237f46fc06a48bb80e20834978929480e701c4135806f241a0dec1ba821280e309ac0f480ef01da017c98b8071040201cc37686f32626471469f8d5f1b8e215404780fd01aa1ecc45987ff26d236bc45d8328a6d303bc07692cf00e54716076807300e2080498b80e100be1d948e28d7b01fa4da49a88e052696088c11482c91bc9471698980ef01da01cc378866100e2080413581e901c2017c3b1876526d2471469d80fd11ee4c7c1648033044612f49ab80931a9d4c7e8f98d4104524d5a47bc76309ce13ac47b51c5a6d24c4c07780ed00e61bc433086ed00e208040f4805f0ec6023c9b691c526e24d5c27384eb263d4dc607f86fd1ac9471607680e10eca088c11491c4a6db023c9b4931301de03b403986f10cc21bb40f480e100be1d8c391871b0eca03f43408447228e4db4111822905924abc2739267a4ce03529b7c2170c294db6379935704de139c3f188b30dfa1ffc1948dfca37f46fc194536980e60a1c14793511c114d763b184e709d63894992d1471c454c4e07780ed00e61bb4038820d26260c0c17b86fd1be14c4e07780ed00e61bb4038820d1b6a0be437e8dae80e701c41068073049b093418283071b6909366e683031c6501ce98980710402083498b826b03d203b4070805f0eca01cc6e68d591b0238cc73891b7011e03543d988b30f3e1f7c9928deb05920b14111822d059636a4140803d26ae01ec126868b1ce94c961358d59011e07a402f91b701aa1ed445a87f30f9a03bc06d80e10ec60eb411482b1059646ec0cd819f0006174473084b9097e497496dca7d19a101ce9898071041a4c5c135876300e6371c7168d5325b637941d6932509d213b4503ca071cb54c9696d8de5045209ac6a9808f03d203bc070805f0ec603543da87b7116a22943f98837056e1adc72d9147097a39341f883fb0cd24b6696c8e3ea5b709ac6a9808f03d203bc07680e701c2017c3b18765059200cc111822d097a369472d8281007a13a49ab80d50cc219a43d98e4d11661e5a039c0710402083403983ea995317446fe407389de4c4c13581e901de038402f876300e606dc69f8ca923e6350414880d50d6e451c25e87b724de35341f883fb114a352c41b92d8995309ac0f480ef01da039c070805f0eca0b2497f92d50066088c6518d3d011a00e414080d526ae1ecc3308669116635343cbc79f0f2d01ce277931300e208040f4805f011e03543db88a50fce01cc6548d5f26320a049924ca989de4c4c0f4805f011e03543db88a5106e01cc9ae87b9113221bc3d988b30f5201c410680ed01c21d94654936d0ef24da42e88ddf058a4bfc16592db19854db604780ed01c2)))) (q (q (ReplayFast.packedGroup 6 0x13a494092b4856b07040698193032a1d9456391bb19a2129424e82cb05c22cb415a8da923de1fd445287929a274abc2748dea8f8b3484107821100e24bc48ec87c519ab32f49c247c59a42083c8ec8195037a0644039826b00e24bc48f981e901b6038402f876301aa1ed445a87cd0fe6210499191b9228e33546c087c51aea129c35b84ab056a12fc05182cb0182329266ac195037a083c039826b00e24bc48f981bf038205bc66a8ca124d2344a8dcc1bd1ae606fc0e08cf9198249a48dc92d91b354c8e03892f125093486690933d264634c299ecd210ec617449589147256a35d2958c1911a494766038819101de03b499d8d25a56235ca690c07100e606448da92f1083209ac8f981e900be1d8c1068979075a0bfc06a8d250f6a22d43e687f326a2066c00782b71a423934738914726713486135807125e247cc0f4805f01aa1ee444c8825032234828dac0ef01da1d8c96793211c9a4cf49544d25837a01c49788191083208344bc82ff075a09ac8f981e900be1d8c06a87b50f7222d444c87f3104a4d446928e4d1ce235ec8a381bf0382396c6808cc90d6e46e416582b49a4b25e417f83ad1a4317449c08ac78ec646d24bcc7631c4638b48a385d11c49106695785d11bc90646135807125e247cc0f4805f26a247640c88d591a824dfc18080d4832310649a8807125e21d8c3b28d21032234945a48ac704223754719897927071adc7124ac78ec634840c887651a4a2d245a68ac726a2111c13587230e36084c06586d70cf62d1a692cac70832349410887c5261305bc6914d259a422b1c8ec935104d601c497891f303d2017c692930901a934966928d21958e10649a8844700e24bc43b1871b0e4a08541018205236e375471989791a4616442b58e250d6e17445f6419183222b1c20c91d926a209ac03892f123e607a402f93891a4203549c384470ec61c6c392859104264e0c0654d21958e1064039826b00e24bc48f981e90f6a22d43e6819d023a348c6908d0ea7132b1c20c91d926a209ac03892f123e607a402f8d2501aa4c249c3c211270b37541808e32a61301c4978826b0426493e06583012509349620c8d250bfa08446bf87c49a4b2b1c039826b04260f7c984816f158e476403880ef01da039c07087631a62174469484bd0a7e0fec6924ac7883247649a8826b00e24bc48f981e900be056c106877b1baa38cc18080d50f6a22d44208979158e38924bcc26b00e24bc48f991d903d2017c20c93511c66375418080d501de03b407380e10ec612f429f83fb1c3d064620c9351088e09ac03892f123e61d8c38d8725032a06444bc82150402080c10291b71a4616446ea8e330ad60c045f686b7249d4e0e1808d191bca15ac5f686db17e125e64bc820d00e60f7c575d30902de2baa4bcc1bd083247649a8807304d601c497891f303d2017c6ea8e331ada0c040df81c101aa33cc65c87b524d246e445a8d9505961e3c3f98978a7031de41e8537fa3b24d44038826b01de03b407380e10ec64de425e853f07f6352a9a6c5550b994cc625f84b89a2734646508d1323724b66113934c883309ac03892f123e647640f4805f26a232f406a87b9113221bc20c937926fe37ac6ef92d9266235829bfd35108324de41d6826b00e24bc48f991d903d2017c65e9368a6fb34c46808cc9023a070c0cd537b8e4a17f438d84470b221d8c3b28b4d168617442b58d28a6f301c4978826b26ef06dc9bac2911ab14d9e6618cd10ba24cd635b84aea6634a549b38de4a52b01c49789294a6571d8c3bc85d113914b660f48201040a34646f2856b0ef2174430b4cbd85fe4cd220cd1d926a209ac03892f123e607a407780ed01ce038402f8763093612e425e84c914fa12fc20c8deb1bb20c1c29f80d488330fc400f8031006647649a8826b00e24bc48f981e901da039c02f82ff01aa106429f8e451a9632f43bc83ad00724b6492e82011ae14b662fe84470e361d9439285912662349229fc7b7114a20dc1f8803300be11d4995844c883309ac03892f123e647640f4805f05fe03543db88a5106e03b40738419040a4cac96c441984d601c497891f323b207a402f82ff01aa1ecc459882d0f521da40f193751ae2329401f84750832029c29f81511c354dd617f91d904d601c497891f300be4ddc1078d531c7e4dd4664537785fe4764135807125e247cc02f816f1a4a32846859375807e49728ecd35109da13ac7388205041e47646c05351a6a201ca94ac20f25294dce25e8ddea6930834984cd69260305d468751b78f8a38b41018d7a9aff05bc3bd4d2187be2bae0c38d2080e701cc5758df1040608346b2816f1a392bae03892f100e637441358d4501de03b407087690ec61d941d68aeb2416382c376933b1c1237e423d84eb09ca38146fe8205097229f46b2850b03c632cc0e0899695d701c497880731ba209ac6a283ad01de03b43b1876515d637e48a38dfd2676382c69ac6b70eea2d92253c2ff075a004400981a1094e0ada575c26b00e24bc48f980731ba20bfc0f4805f01aa1edc452883701de03843b18e0908f62bac22683f107ee4c22575c0ef01da19843318aea950f15ac3bc8b4280e709ac03892f123e607a407780ed01c2017c3b18073236e1bc437686610cee1bcc98082f91afe08041028a8701aa1edc452883726924d6c7378d35244e) (q (ReplayFast.packedGroup 6 0x80c10282b5250220cc5438aeb163e38b472d8e71075a4c5258fcaeb106601cc07b80ef056a4a040c882030ec61d945918b49169a2c7c3bc9382963f20cc3b2876316462d3458f8b3d0c0a2d1258fc0711066064410080ed01de01cc07f82b5150e395410287630e361d94392858b091601dc58f4b2395d603b4077807100e603fc15a8a87106603dc9408191040a080c10087630e361c941d68d231c66389435b8b230b1649ec7144b238322080c07680ef00e201cc07f82b5150e2bac1d68e3301ee4a0471286b71972388c41980db0ec6122c5c1851509b2387c2408e3095d703b4077807100e603fc15a8a8710660644102820304024bc407387631baa377468c8de51bd61de45758bf10ace378c2458b8508ca0fe46ec84811bd12bae07680ef00e201cc07f82b5150e4bc46f58191040637541028de50ef208046ee88330ec61c6c392858b091601dc5c24a878dda4cec37e8df8906701cc07b80ef056a4a040c882050406080407f807125e203b438d87650e4a25e420c8ca1075a20cc6908a871cb61de4575858b1cb2159c5a14aeb856a064410280ed01de01c403980ff01ee20cc690820312f24a045438e5b0ef2330c72492f108320eb406d876509162c9428a84d91c72120472e4a87856a064410280ed01de01c403980ff01ee20cc69092f10832080c4bc83ad040232842e886b71c9a2a1c0bb8e64950f01cc10280f7199203bc06d876509162c8c28a84d91c7e1204737483390661bb215ac191040a080c100807301ee01c497887630e361d9439284470b222bac15a8d7f236a0eb45a48b3d169a46ec35b87791aba2a1c69851bb9ce215ac69c51b58e4a1c6c22385910ec638b46918e33197215ac53e938317d935fe392871b088e16443b18dd51a3237946f5856b0ef22fc215acaeb0e4a0644102871b0402111c2c8820300e603dc07f807125e232a46508cdd075a2a1c6ae85d1056a3812543d2db150e35c653e8cc8950f1d945434d5d9cc2396c3bc937a856b01c4978807301ee06441028ca9040633741d682011942047457580c704d647cc1fb85d11ce2332435b82b526aa369266ece2d197217448e44ca1a40a29f46504ca99bca32bc2e88cdc95d71c940c882050e3608042238591040601cc07f807125e203bc07687630eca1bb49af8aeb0dfa4bcc7028b2d8ad62cf2575c07301fe03bc07686ed0322081407b88338dfa32cc7028a7d19511f1637e8dd0832301cc07f80fd1aca06441ef9348832301cc07e80f7194a29f46ba807125e235840c88d810d6e1d8c3b28d6d0f8a0eb41fa8b491ae2128426c8b2c8f8b01cc07e80f7194a29f46ba807125e235840c88d810d6e03fc6b280c704d647cc3b487270e3635b441983ad1af6083c687811d056a4ba46ae81e104560b8402a927d07210ad602f803d044e4b7415b419180e603f407780ed26e21bb2039c07104d603bc0768763032201cc6a6914726764de2039c19100e609ac03892f123e607a407780ed00be0ad45758201040608143e291b501aa1ed43dc88b511321f343f98841104a46e499d87632372451c8dd8d7f25da04740d083ad1c5a47669368e249aff34e46bf8e32a37737546f2931d1bd546e66938ddd1c4635fe08e83ad03412bae15a819104d601c497891f303d203bc076805f0ec61d945758211041e1f1492791b91afe451c8ec91bb0f9a22d43da91ef01a946ee0ce819f023a0eb469151b9a49e2bac1078211056a064407787630eca4ac48dc91bb228e47be8f79207075a2d345a486d9265946ee6b988bb03824a028dcd2b1249e03b4077807103222bac10887c5041e0ad4039826b25e247cc0f480db00be1d8c06a87b5116a1f343f98841237646e48a392ed023a06841d69310a5db348c69492d9894e4cd28dcce23075a46e2958d1d915d5493e07680ef00e22bac99d8d7e95d7064403892f101de03b49a88aeb0f8a08349274aeba6a201c40398191236a0ad413592f123e607a402f80d525620f7c1068aeaa5631ee444c886f0f6a22d442087f30f9a47cc0f480ef01b61d8c958819f033a004495a83ad1c4638cc8a393351c494ad63dc889910de1ed445a88411baa37749578d611bca37ac2548779097e18543158de309161452958c1e901b603843b181bd0f7a46ec9588e231ada451c0df81c11c4a33cc65c86b700a612b425f80bca5631d8c3b283ad23722d345a49147252b1de499c51bb9b0238cc8dd83ad0596068400782b08f7b37546b08de51bd61de49b7449d8f7a035215ac19100e609ac03892f123e607a407780ed00be1d8c15a8203040a25e43e28419236a03543dc8899104a4d4424e91471a420eb469a93811cb534d61d687651a69481669885d11a51348673885d1158d12769788419075a39549c08e4c856b064403880ef01da1d8c6908211041e1f1415a8d7f228e4cec8f7816f093947be69c84e91a5135fe10792b08f8b1f1417f83011c464cec71947c5a5e237546ee933b19790ad615a8d21041e08440c8826b00e24bc48f981e901de03b402f876301aa1ed445a87cd0fe61f148a3933b23b235fc0cd800f023a0adc9028d389aff34848ec82110bfa0eb46bf8d6ca3b301c497892951ac11f166938ddd1c46047497642b59a42083c3e291d9056a12769a98d80856b01c497881911a2601cc13591f301de036c02f81c1056a) (ReplayFast.packedGroup 6 0x17444718ddf0f2e0bcc0108e61264207dc047805f075a1de4728830b1bfa03fc5c1cb8301a9394601085d11cc21de44718ddf075a1e5c179932103ee023c02f8dc10452328406a805f07a2208c45287e700ea09b2650c779075a07dc5c1c7b9122f226441283cc91c70084990808f03ee1e5c179805f0ba20c246fe80ff01c6103c6e08e61062638943bc88070cca3972403c0d50f7621c444d86f70dc11e5e01085d11cc24c840fb808f00e2017c3cb8ddf0602238c48b8e2513e203543db87b9114a22643f388251ca2201a4f8c0fd01fe32846ba49179bbe1d941d687791232245c07981151705238e01085d11cc21e5c6ef8301264207dc047805f0eca037c47180d501fa03fc07b8d751bfa330c1f18e25075a1de44f883e51c220ce450b82e1052e367a4f8c4f31c921d949158e5d0cc62d82471c0210ba239843cb8ddf06021edc45287e711c638944f88e511b81238e3dc8899104a238a3face610e461c6c3b28e588f2f00842e88e61264207dc04792050fea1e5a902c0ff01ee37f497f8cc2a37737046fe9143850e1e5272cc68524ea2d82728c791070e0f8c9999204900f0c046e0880713e238923cbc05f0eca026420782c91b8200940198223045a0c146cf80d5050200f43d99357116619843cb927493e3017c8e3828b050e38441ef8dfc91c73984403c3ad03ee0c049c047f581ca00842e88e61264207dc047805f0eca103c1648dc1044608b41828d9f01aa0a044f84021811e01c402f87630042201c471809b228e13f43e284bd1c9a37941fd8e3f007e11d453e8cc901ee390c179830f063238146e382cf04520a1c158807b24461fd2721c09b09fa1d8c25e8027106720cc37648e3900e0084047805f1cb613dc47182f3061e0c6418d83151c0a371c7168de501fe08a414381f51c86393472884a5252d394602f80d526ae1ecc33088b30c421e7c71f91f91cdd390e27293570cce39ba471c4f7100e396c010808f00e21d9437686fd1c0a1e4c73782a11bca390c90e81eb00d235ec08988e301e5390e17a82a101fe1bc4330805f1c6e393499d8dc7045248ec9ab87e7094a22943fa82b69c6f03fc272935a964b2c943d94b21850e0ca48a191c6900f023c0fb880705e60c3c18c831b164225e46f88db51cca38c2590c807062a0c6418782f301e2038c2e881f70042023c3b191bb228e12e453e84c9097a0fc471491ef1cb2142c5908e431c6e12047284e4388f611d47214e5980be1b9c330924f1b7a37e41438e58a49f017c275924d239147be07f80f71965472602f88370fce113423a8db91bea08a4143826e9c5317440fb808f00be32a46e892af1b56376407b803909d60a1c71451bb862a0c6418782f301e2017c6ef8dfd1b8203fc1438e590de61b9472e8e651c92188471c803f090201ec3d1c7a3114a46d640183289ccb03fc275866726b5396611486e70cc209bc9ab87e70c1a229441183cc9c5311d4039c07301a9357623a9248964b22cc37387ff15d5201e2e881f7011e01c402f84f70dda1bc437986fd0cc21e4c47a8ddf1bfa397407f82f505420ca44018807114a21c43f387bb247603546e084eb2676392247ac76311e92c863b28b250c062c82650c3e31bf923d604d84bd004e20ca470c07109ee1bb437e87930eca37f45c18e5d054223d447080f291eb37f43b3876511e91e4e3b28099059200943c948f5812a330c17682cf11e92e0e1e28b1f82260faa419c76301362c7c25c47938ece1d9404c82c5059203cc11688328557112c0ccc56302c900860cc82ab004203a418d87931c59008669880211c5a05bc6bd83e102ea3852575c6f3065100863b283ad0f263794012802105910aae0ca8197011e017c1558aeb05e60c3c18d831519ba37549ae8df101ee00e4167925b01492bae27b80710ec61bb4575809b097212f42878b23804e03ca575c4f70de2198437686fd055617440cc8197011e48147128dfd1cba03fc0b78d7524ee4bc499d8ddf1c920bd4275935a856b0b3413042ab8ba21d8c3b283ad056a0094010802701d203ac16493728333017c03481990f2638b418d83771c2a0e1c6e3828b09ee1bb437886f30dfa19841558e048f2701c43b38765075a379404c8315058a0b2411684f715d50666034805f0ec6174415a819912f20c6c1c384f7168a1bb437891471cba1bcc37e86611b820a3c6fe82ab81fe0bdc9a3419980d20ad42e88199032a065c047805f0ec6111c2758b2309ee2d1466e8e2501ee00e404d84b9097a12fc1f880a70f5a1eac45288b50f261ed400a82ab01a92d1627b87230e360c6c37883870d012d0e114828b13e20352591c06900e21d8c27b826b1bbe375404d84b906361bb458fc50f01e5296e0838a5a856b174403887670eca0eb415a841901320c5416282c9045a1f1472484f315d71bb407986fd1067042417847c58eca026418a82c900661d8c27e84bc856b0eb42e88195032e023c038805f0ec6111c27582b5022613dc1358ddf1952026c25c80f7007203cc25f80a705e6496a15ac4eb088e1744047805f0ec613dc1358ddf1ac232a404d84b901fa00e425f925d05e60be43e286ec84d713dc391871b0132103c18a81918d021bc2039c7b7244601ea038c0ed01de09ac03980ff01ee01c46a28ca314fa4b3c9bc407180e603dc07f807101de03b43b187650322))) (q (ReplayFast.packedGroup 6 0x23741358ddc91bb111c272826b1bbd201e17c83031b5d1e5618a879283271d8c46d40ab823a48a2010c7630e461c6c3b28021015639c40c991471c9a201c48b890f1c5a1bdc0f581971af60f8c1f08e050f2223746e386850cd2284237bce710f2a0c04276808f00be08a437b8669142e4d5a487c917011e07d4487491781ee35c2487ce7106021d8c8a38e4d09da026c02f80d50f6622cc3d4890f1c0a29f42788b231991243e3b191471ce23934276830100be03543db88a50fce245c73883011c9a017c9518dc6900f00840558e710ec6064c8a38e4d09da026c0478de5081e371c1828669121e128471681f5100d243e0558de5032603fc90283091c09201e04d840f1b8e243c3b191471c9a201c9248a17850e3812487c763228e393423a90ff1c7d201e03883091059064e01080ab1ce201c4391871b0eca396c0c980f501fa03fc07b8d7b1c0a33241f180951c5a183c6f286b7075a243c403830b01e613cc726867b1cde198c5ae48079ce2371c40386651cdd201e391871b0eca19f45ae47bb9b8e39c4391871b0eca393434287978cd22d72307c30925fd064e01080ab1ce2396c27481931c5a12846f286b70c1e1e566e3879107be0f8c70a81871af5183e01080ab1ce212846f28301011e063c3b286f71c0a0a1c53787950c1e284a37bc08f00be0f8c6bd83df03d62d0c70a44a1811e017c3b28099081e0c4c8968dc705920b2c1828223045a3694140826d0fd61f8c43888b30f761ffc06a832303d638141f18d7a832700840558e7103264bc469a8de4832700840558e7109d2023c0fa805f060e03543da88b50fe6371c0c98de50d6e0eb411482b6832702ac6e380211ce213a404781f500be0c1c06a81931c0a0a1c37b8307237d064e04c87b5116a1e3c3d988b30f5202ac047805f0eca0c2497f82c50592332416582230072396405284a103260052055c02100e21e5c0558ca9100e285c07b8cdd062e20b43c84a17815600843cb8ca9100e1f0c180809b264207dc047805f0ec603543d988b30f52285c3c88df11c663372591c2cf1c51285e3cb8ca9122f01c4185882c900f07dc04783ad142e0c2c4038a1706160bfc990805f01aa450c3dc8779122d285e59180f725b61de43b28075142d2c8e17f932100be03543dc8899104a2c8c9c09143a6420bfc02f80d50f6622cc3d48e0b01361d8c96d8e33859e13c4714d3311cb132a60558797004232a47148e3301ee337418688069c6700843cb80ab195238a43e1809b0ec603c425e83fb07e20bcc8a3932103ee023c02f80d50f661edc45988a50f3e20dc8a1830d1c66493c3348daf010a36e46d9803f08ea0a7403d514380421f0c02f89791b6a4d8470f4e2981361d8c07884bd07f60fc4179871b228e1c8c342932103ee023c02f8765075a38a406a80f725024b6c3bc8b610cd249c2714c2f303ee1ee444c8825270238a2728c6631b9538a63dc8899104a1edc45288372642017c72a8e4507a211d4305844a99531e5c0388ca9105a201a654c0ab004232a43e183010ec61e5c8a3809b264207dc047807100be03543d987b7116622943d48e291c6629f487f84f1097212f425f802707e203cc8e481130cd24d946af4e338f8636f48a18df89c532c8c3cb4d5d9abe061c6d9482d81361d8c4164ca980421c6c3b18797228e1c8c34280ab03ee023c0388765075a32a43bc8b6116ca1b445b488f589e223d2654cca901ee4b6a654cdcd04520bfc3b1914701364c8402f80d50f661ed445988b50f3e1fcc1588b231c1632f416783fb19a2134425d4b238ec6026c038882d89e2045429fcb23097902ae01080ab0a7e4bc46ea8791070e0f8c942453f804202ac3e1879701364c840fb808f0ec614fc41680f105e60c4c18484bd12f236d46f883fb0cd203fc1438d5d1c3d20b629f879701361d8c3b291ba8f87032c719453f81561d8c3cb914700424c840fb808f00be37ac6d58dd5060a14fc902924d083114fe0108deb1b560c140558dd50f2e026c3b180f1061a12f41fd8e2888331f9c3e18305254222f41458d1906ee374a055c7970136008499081f7011e017c3b187670a7e03c417984b9097a12fc019801f07e20fec05592f1061610646ec8dd1007e11d407f8ca901aa02743d982ed11661ea441680a9083649e4471c64704c502ae3cb809b0ec614fc07884bd00660bcc3b288e306120b1c055880794fa47ba055c2cb00421d8c3cb9147013612f41fd932103ee023c02f80d50f661ee445988990f3e209465e877914fa0f44047805f01aa1ecc45987a901361d8c25c84bf032a02ac9528cab196619a44034cbd80be373472a8e0b1c8a0a1c01f847500f5238e0108deb1ca203dc654453f8f2e026c010932103ee023c02f8763240a238c03592f1083232f406a90ff09e2376429f84bca40b026c038876501ea03dc65482c9004a48c2471c021078a09343b1879701364c840fb808f00be1d9406a87b311661ea44718e5123770b2401992ba9cb300e40544e518ef20084990808f03ee0f14126805f01aa1ecc45987a90e361d8c3cb91470e461a1404d8765083236ac3348b61032a32a427880392662029a471c09b011e1d8c3b28deb058a0b241658033045a12ec6d484bf099e00f40548cd08f2f1744010932103ee023c730879711c6377c7288e25062e0c344f891ba9ca3) (q (ReplayFast.packedGroup 6 0x1d941d6877916991d6e27b84f31ca91bde2798ddc8db724bc978802100e21d6c1c38e0f259e032c5f686db027e1bda707c75b125e0e1c978802109ee032c5f686db09ea1bda508ca1101a91b6e223871b0e4a17f42c886da97db1d6c497807106160e1c9788021011e017c68c882d060234a406a8d5d14234d1c3da46db811e1d8c08e856b17da2fc436d92288eb724bc18592f10042023c038805f14224b3c66a80d50f6a22d442093151c1e023c02f892f25e20c2c50892cf19aa0354035802100e21d8c3b2875b26130eb44849308942324bc978808f00be284427b8cd501aa4c6427a8e2ca6331ed445a884109ee24bc97884f5121d2846497830b25e20084047807100be13dc66a80d50f6a22d44208a11262b37543e1882d1aba3892508c08f00be035401087630eca4d4c3adc7b9113221bc49792f100421c4c3b1871b14221de430a862d0f0a358460d83e50eb549b69818e24a47b4bc401080710ec6188c7264e339bba160c2b98e331a3139363b187651c9a37947389147075a4c5472d4e118c4638b2707c7b5116a210449792f100e21d8c311890f8042023c7388de5121e396c6aec3f726691bde37b8de4927307d40fb8e2c925f01c4393871b12720f7c1c9892f247a0c34065932109d220b445d91411cb524be49c830d00e20f7c8ee80210ec635744978115105a4b3c0798dc10196026449986b71b5524be6ae8939061a01c41ef91dd0e361c9c1c983e300421d8c39192cf0196383c0f5926d0c4e160c08a8d730d0a03cc334892e9c1f24e40108d5d259e032c186807107be47740478763264a4c647079147022a3844079809912661adc6e953259aba24e4186807107be477401087630e461c6c2238e5901961a14334892f261304540794d5d92720f8c6ae84f524d9357649c84f701960f7c0478d5d26124c642798dbca633017c18280d50f6e22943f3818725294c262798e0e894312846f2529587be0f8c02f8d69051609b48e382252631357627b893901960f7c1f18d5d12720f7c047805f060a19a4933828f05163862936c1f703d635ea903c2fd238d24e601080710ec624e408a926d09c64b3c90392a9264949b649c8115004201c49368e2d256213d496792a91c464504984526d9272045401080710ec607dc94a92cf0f864aa4711806d228e389498180f3061249b2981c76301324d3c49952a98f8636d43b187230e361d9422386690d0a24b44978c0f168e304c07986d3061230446ea832d05522ab294ac9391b6a023c02f84f109e613dc7128e23049a1f0c1fb866901aa1edc4528837089a11ec7184939804201c43b1893909c6188c2718763247a4c8473884ed09d24aa499e523d89c64b3a49cca17004201c43b18765247a4b3c94a8dc71b9a1de408a8b4d127224ec07983ad26054a560fa808f00be48f4967824d01aa1ee444c886f00421d8c3b29339088e451c9aa935f075a2d2494a8b4ca6bf01b4038935f26cb37949b0c11526814d7e03681f5259e008403887630e461c6c3bc9311127618542b1811501e60c249af846f26d54d7e01087630e362e142458de322de167460d532b83824caa9aac1f5011e017c06a87b5116a21043f987cd00421d8c3b28a11158e04541d68229094e12a4484819f056212fc05181bd059603046685339804201c43b187230e361d94342933d26aa19a44968c0f168e304c1d687790da6379499c8c10a59f0c3c967523d89ee093491e84f325fd48f601087630e461c6c2238685247a371c6e68e518ef23944609523d83ea023c02f80d50f6e22943f380f101ca00843b1876526be19a45a38c13075a1de46f2923d04e94d7e0fa808f00be03549aac0210ec61d947388a1126a70eb49a8c77716994d2641a9347916a21029a0c099061203ca25cc09b09714cf63b187230e361d947268e550d0a1de46098b4d182e24e436883ad1832377499cc30926614cce02f80d50f6622cc3cf807b000a4d5a998c76501320b14996c33501e54c8e0888220a4db49b46ea53118ef2185a97fc0210ec61d947268dbd1caa1de45a683ad1bba4b546cd828114954ba66d5860f19554b766e686671ce94b6e65c860f1ba94ac63b192b0a54b111c95241918e461c6c1798190a563441c6b652a58e461c6c0c852a1831e07ac6cc83871ad94a5e186882ca4f71d8c938c09b0979493e8ee80f2a49b0bec1828daea43b01ac18580f2a42f1d8c8838d64a40b1d8c8838d610c1e32928e4cdeb0c1e334272cc7230e3639628ddc319267546c63b1807109c6188a8a1c05f0cc24d049ab40ab83ea023c0554e59861e064271fc76300e2479a719c1771bc538a6038813e9b8b01c43b18dbd228213fc68a86270ae605dc6e24db9858e0b2c19147df9c0205dc68e424b81321ed445a878f0f6622cc3ef879f011e017c3b282c505920b2c00e802f044608b46c2803d05260054125807b02360d4423c847519ca37148d88db899530fdc02f80d50f6e229441b80710ec632a26d2c763233535c602f866905024d5a66ec307011e07d402f80d50f6e229441b80710ec6377c6d58cdd1bba450427f8b439686346266ec07100be1d8c1fb8ca98cd2114c2b184f50c4d008650b80209687189c08e8a6f8ac648a250bc0710ec64412508c7b7114a1f9c6f58099081e37341e2824d00be485c140822504d9064e0388192922f) (ReplayFast.packedGroup 6 0x1d941d689090342003c15882cf09ee390c37880f311c219840848ccd237638dc660419186324bc427b86f1237619846ee935b1bd102ae13581990042023c02f87630322093406a87b50f6e22d445287cd0fe621043f3851701561f7c7118db50f86451c1438e2524764cd433083f50c42387a3efc021054e4c54126826b011e1d8c3b283ad1692068400782b1059e4a043ef92931b991f7e02f8793850e471a055c51704d6023c02f8191049a03543da88b510821ecc459879f03321b6c01080710ec602ac7118e0f1b6a37548a38793050e389406e91930c42387c01f83f500f612a423784bf0a2902ae28b81910db600843b380ab1b9a371491e8dc68157145c135808f00be064412680d50f6622cc3ff819900421d8c1438b1f01321f7c60a80e901e2198405592a7149502ae0cc8287011e017c06a87b311661e7c5638e552612188403d8e4508de11fc23580ab1cd52c7e28b81910db600840388763063a37ac9578ddd262a126c0368cdd1c9a1de449d8b1f01e5305604c80d50f6622cc3ff876526ae088c6dc47df813206643b287de8a2f09ac047805f0322093406a87b7114a1f9c3da88b50fe61f343d988b30f3e06642238517182a0eb46da87c3050e19a491d4c158e361c8c34286db0042023c3b1876516922d3448481a1033e2d1c007811b037a1b5c1588d09197a0b2c167805b19a22d1608480ba8a2f1c6c0c88723088e1a14126826b03320084047805f0ec61d9428b8db51baa1f0c14380990cd2303c9ab8c1304461b4c575c2c70596470228bc02103221c6c39184470d0a09ac047805f049a03540cc87630a2e37346d5824b1c5239446e3424b81e213c412583f71b81145e0c8826b011e017c12680d50f6622cc3ff8199050e145c575871b0e46111c34280210ec62d14334925f18212d1604781991c5239c47328e748a2f064438d8723088e1a14135808f00be093406a87b5116a21040cc876501ca03c427a84f10a2e1f7e3ef82c48a2f37ac487866926c5064613581990db6023c02f81910a2e4d1406a87b311661e7c5a28e231b6a0a1c11491430c42387c8fc8e30968b023c02f80d50f6a22d43f987cd09ee066436d80210ec61d941d689090342067c00781bd05620b2c16782cd168a017c06a87b311661ffc1439143247d145e27b86db00e2145c3ca8dd48a2f09ac0c884f703321b6c047805f05f203543d988b30ffe49b49578dab182a0a1c2378aeb011e017c06a87b5116a210427b86db00421bb437380dd2286145c009915a84d707d40f592b1127106460c886db268a0664010808f00be1d8c3b280d50f6a22d43e687f304d636d41d689090342067c00781bd05620b2c16782cd168b32ac9358d8484d71edc45287e70f6622cc3ff84f700be0a1c9474191888e066427b826b032237540fa8c1508f637a23efc2cb2541066636d802100e21d8c0cc87df1c161e446d78a171bf232d4556c4f3150e4c646e84a8786261e4a50bc7911b5e382c3b187230e361d9c3b284470cd21a146078b47148a0a0450b82a70d6e0aa46fe8aad14fa0bb250bcdd10626475a3efc1990db6023c038805f09ee0c6c70487930de2374433087df150e36bc714828f05fa38140fb92668fbf0c6c27b86f10e461c6c2238b450d0234741ba81751bd9066636d8021011e017c6f881f50332382c18380d50f6a22d43e687f31082285c6fc8cb50fbe4bc496c8dd08fbf13cc6f88e0b00421d9c3ef8e05247b1de43808763182e1c8c38d8c190da219f46094a178db637c40fa808f00be0664705830701aa1ed445a8841004201c43b18a1725e2374491e9105121d285e50b924c83331b6c6f881f509ee4bcc9788319150e37440cc847b1c114bce36d84f71be207d4010808f00e2017c3b18765100e03543da88b50f9a4c946fc87950fbe4bcc9a88e04a64b1b6c6f881f50042023c223826b1ba24bcc0cc81a1033e11e423a8117023606f47008df519d6016c2aa8150996b1d8c65a4085853a0a1c0428db2a6331adc99f8a468157158c2bc80ab1a714c26047805f01aa1ed445a88410f9a008401b8007000600e4254819d2542334425f81bd0596030a950c08f2517017c14391c28fbf01c43b186270b0615cc3ef526d80e21e5292fd25f181d4936223871b0e461a143b18df11b5e382c70289078ef219a46094199811e017c36d934501aa1edc45288370f6a22d43e682a7004201c43b1876525e6241c0d081170022047422581991a393056047805f01aa1ecc45987ff1b560a1c9459332917b111c6f28ddf1a320fdc45e856b0f9220f42254c118ec6306460a86d7182148f66f88bed1c154806126924d2399349607880e50eca0b24162893384464802497c9fb05fa36ba36dc02100e21d8c18f892f00d64bc418586db09c63494543923d0f860454079893b0db224ca91ed321004246c47264d2589c60c2c223882d259e22ea36dc92f0db607d495083e3227624e236dc92f06164bc4035831f0042063c03887690ec61b6c91e83e3070e349454380cb250a045441680f3012a24cc0f186b7119e35d40e08cc29a4b13cc692523d8db624bc18592f100d60c7c0108071262a2a1c936923d26124c62936c7c3022a20b493680f2a6131d8c3b29308a6331d8c6f58dd50ef2045449d80f2a62b13d427b86f70eb6383c5f68e4c9c1f13cc7114bed8ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc6b848bd917a349a556c021036e27c452386b710a92a1e35b8d18948f34e450bc1691a11215642a8d28941f34c40b48d00940f37ac3348daa93e3103c68c493b860636aa496c6671aad243e9618d490ec61d9404b807111d306ec090816919e5210e04b91e10376008c090884301e523866a6878b0376349c09088bd82d233e242ac16919f5210e083811103cd1b6e3c58d190ec61d9404b807103760484207c16919cd031e8f6879e815713dc967408583f207f4698878b1aa5008603887630042021407a80fd01fe02ac06391ef1aca025453e89f10332032c3c88a171b5e2ab46fc4199863613dc1f0924e818f02ac04280f701fa032406380f50042023c038830d07c64a5c6ba8ca507be025430791dd1ad203cc6b084f309ee35cc0658d5d108622943f392951abe0e1c98040ab881e008404280f7015603f43b18199256232e43e18e2d14fa476228bcdb50f861d8c391871b0d0a388c20cc669181d06663b2876300420664207c021010a03fc05580fd0ec610648f792171be2382c6e880951c0a103c3bc8daf1496021407f933e8833008404280f7015603f43b191c9240a4b6c20c92f11bca1de403a8a4a8833021407b92e901fa481405591c900e2008407a87630832127c99e806d26ca1de449d80f30612292c1478de8893f1d8c391871b088e19a4342892d18261de49b24419804202ac3b187230e3613cc34292ff0cd2304c20c877908f639ba20cc763181e304c5c086d30a123042055c4f7259e021407f80710eca1d8c01080ab033237c2125d1f5106906661d68a0f00ea021601080710db6021427180d30332127c0658791049613b49488a871a260a1c20c449f8332021427186db004201c4037876306361bb4379849f1c862154035837507de044c88380f30a2e4834474485581a6138c71485170db221546e346d980be2c8228bcdfd09ce381224fc31b09c601c409f8e431bbe139c7148de48333021436d80210ec61d940cc849f264222f41d68b49169a1b6428b48bd810a127c99091b11c59127e0cc808509c601c445e806b23760c64721849f1c461394712449f89c61bb40388e4300421d8c3b283ad11c22d24484849f01e6143c59548bd810a138c038806f0ec6243c45e935d1c5a388c31391070b0615cc6bc48bd8db61d8c2508a070eca1d8c0108199075a22f46e38287141d281e04288bd10aa0a1c0cc83ad0eca00843b18a0e921f22f40cc808509c601c43b184eb1c22021427584e50db600841d691b1054e1d8c3b387651cb629f41768cc911bb0b3c54448bd8db602143b188bd196a139c2508e04917b021436d84e509d637f471f8e048333021436d819926421ecc27684e923621f7e3b18a068f671d8c28bce710943441c1f5424ba416382a0ccc0850db601c409f8199255e139c0c98de4833313ac46e8e3f1bc904fe271879481571e546e840858db600840cc80ab027e032c3c892010496021420cc05f00de1d8c391871b0eca283c5258a470dae0aa435b86d3148a2b048a3868484971b6c055813f0f22480406581990042023c0c7807100be1d8c391871b04962a1c6d582871496291c36b8a450d0a111c95792632436499a125c0ab0db604fc3c892010196023c02f84f5049603540fb84a0849702ac0cc84f309ea1b6c09f87912402032c3db88a5083212b41258dbc895b017c1438d24883310646d5413f8156066436d802100e201bc3b1831b09ee04fc035837507de4834474811301e504fe055831b033204fc17a84ad09ee1bb4379808f00be38a46e58dc7054207dc8df44ad833204fc17a80ab04d70c6c02f8287238e1f8c45987ff06521bcc0c8c4f70dd904fe03880ab06361b6c02f84f71c862a1c6f4819126760e1c09f8ddd08f622f20c8c19900e21b6c055831b09ee2a1c6f482a10de219847218ddf011e063c02f87230e3636ac714868113f6499c931921e8157066436d8021011e01c402f876304d602ac978931301aa1ed445a87cd0fe621040c885170f661f7c3e18e23228e389498186b7266a12b40088013097e067415981bd05960b3c65c810901811f7e98a931304d6023c3b18765075a2d2448481a1033e003c08d811d037a0ac416582cf059a4a0456392ed17da1adc72691411c911ece28b819104d6023c02f81990db602ac978931301aa1ed445a88410f6622cc3d480210ec61f7c3e18d5d1c4a026c53e84f1164632e23efc517032209ac047805f03321b6c05592f1262603543db88a5106e1ed445a88410fe61f3401080710ec61d941d68b49169a24240d0819f0022003c08d81bd05620b2c16782cd0fbe2b1c5f686d7121e114c58fc5630c4d2b1e6848cd11b5201645a247df8eca1d8c01083ad12122d3404780df09ea13c448793670ef202ec68480591b51145e0c8826b011e017c0cc86db01564bc498980d50f722264437802100e21d8c3b38deb1baa0f9c28b93150fbe189c72687790e0237a437a8c188fbf37ac01085631c664c4472645178a2e02ac978819104d6066436d9313004201c4978808f0ec60dec5a18d7e8a2f02ac9788dd5032237ac135808f00be066436d931301aa1ee444c88250f6a22d442084f5263a243a0c8c26b011e017c0cc86db01564bc498980d50f6a22d43f987cd0632064428b84f70de246ec3308e2326b638c228bc31900d6008404780710ec6) (q (ReplayFast.packedGroup 6 0x1ecc45e87928f670a4403887e3252e2c8a3c9c7b3081e0aac3b191470522008402f87230e3634fc6a68d45050e0bdc3c980cb0d0a13b4334931f11de4ab2207c291081e2384381829106ea23a40ba92ea91d30a441c3837500424afc0c092bc91af01c414883e311ad2386148840f117b0e1c1ba80211a8e05d4685440f85221c9c38d840f0fc61e2c591885587be0e4a3f1c0ff01fa0a4401092c71a75103e14880710ec61c9c38d8765081e0bcc3f180970f1606ec93b8393005e0f7c164892f25091f8e14880211a7e0bdc6a283e307be34ec0c38d46881f103c3d9c0710f160a4493b88d6881f0aac0108d451a9e34fc20784e309ce38a46a9440f850e00846a780930522017c06a92ad0f6e48246a042ab85220084393871b07c60f7c1c9815b0f164af40c38d3a852300844878291004201c43b1840f0f6601ac978875b10660aac8f3808485571d8c8a3809b004201c43b282ab0fc63532155c763013601c43b282ab0fc60084038805f0ec6351468591f31ab203fc27680d50f6e229441b84f124f60fc41fd8d4b08ea112c2b1856b0c4e354a155c02100e2017c3c58d4523e6356407f84ed01aa1edc452883709e249ec01883f107f6352c23a82aa906701ac27e831910651ece20780210f66021427d8b2a8f671d8c207914701360084038876511c20a442078763013601c43b287b30fc706ec01892ba8f67201c3c9849b0042017c6ac8d451a7e49bc27680ff050e13c493d83fb1a9611d49998799001609ba3c9c763228e0084038805f09fa1f1493d803107f6468c6a58d451a9a34fc6a0803f08ea03fc143807b0f3e22cc3f1892d2475103e3c987b325e220b43b18765012e01c40dd81210f1621543c987b325e220b43b18765012e01c40dd81210f1600840db92f1081d1ece45e87930522008403887630eca093450780970f1606ec09087b303f2021469384ff0c4e15cc66c8d2c8f670a443c988bd049a283c3b18765012e01c40dd81210f1621543c9824d052222f45078a1711d2139c27487b291d347fc3b18765012e01c40dd812116461e2c5238aad012623a2523cd1d02d233aa50bc7630eca025c03881bb02421e2c5908a46941f00840388d59105a35146a78d4d1a7e024c2748a0f03f202148a08d0a941f0a1c07f8099004206dc02f876501aa1edc45287e724ce09b4368822315d522f63c988bd25e22b1c416440f941e103c35b8a16941f2a1c69c49f19bfa374435b8e0a917b1e4c148824d117a253e3c5934291d30b2c94548bd888e1c6c3918685117600843b18d591a9e34fc4a78669012600846a2828701fe32a46a987958ef229a23c9c02100e21d8c3b284f70f261e5403583192376353404b91e1037603cc09088e88f2b13dc59584f70ec601c4311829109ee1e4c3ca80970f1601c43b1876503760484556829109ee1e4c3ca80970f1601c48f08b230ec61d940dd802302422c9418a8031100e27c445e8b43141e21525a1c71b0e4a119c236848b0b15283e11480912286139c5074b2580e203cc474c76916851e56403802100e21d8c6a78d4d1a7e1e5431385830ae6342c0bb8d508f2b008403887951a8208a40498d45050e03fc02f80851aa623dc06a914316491e4e27b80710ed21d8c3b288e9012e47840dd802302421e4c18c80f31687044c08481e68f2713dc474878b16560a4459187630eca025c03881bb02424a9418a879310a92cae01080710ec6188c0424b2380e203f407f921523dd1e4e1fb84e50126201c3b18765012e01c40dd81210f16017c06a87b50f6e22d4452878f0fce1b6c3c98aad9a2a05a467247938ec61d9404b80710376048408b805f0452005401d879319d523a627b829100421d8c6a28d4f05f2024c47483190de219846ab8e37129f07bc04291071a7523a614880211a8a01c43b18623004234fc04982f9010a354c7328d568eb74d149898dd08523008403887630eca0a446a492c3012e23a2148c0ab00e21d6c4a792f10616210c148494f8eb6008403887630eca253c556809b228e12f46a6803103752ab64a780ab049a1d6c0388aad10860c24563c7630eca025c03881bb02421e2c563885516431d8c3b2809700e206ec090878b004206dc35b89f0958f1d8c3b2809700e206ec090878b148d2ab601081b700e2017c6a68d591a7e353c416806d012613a496a860f06124cc46d28d3d194602146a98225050203dc3bc93570da229ca4a7c75b0ec601c4311871b01561c8c2238685049a1d6c010807100be1d8c042894f0936026c25e803107e20fec8d18d4b1ab2354c937847509da1de42268951106e22943db80d501ee29f4651494f8e3602ac3ad8727129e1e2c1cb494f8e361c8c2238685004201c46ac8d3f1aa620b408a87790cd20264184894f01e5210e3b487630eca210a416c02126ed1d6e01081b700e203c455692f1158e1d6c37b86b7105a13cc7244ac781e203ac05592f105221d8c3b280e500e206ec017827b0e461c6c223867a958302449144291804206dc0388d59105a0a42556c02109ea03c407280ab00e21d8c3b28ac1158e1e2c0dd802f02420b244168aac958f13cc6a64ac181e201c44168021010a02ac12680f101ca01c43b1876515821e2c0dd802f02420b245564ac189c603c40728021036e1d946ac8d3f1a9e0a4404992d50c1e0b2469e8ca30446) (ReplayFast.packedGroup 6 0x2fc88a80812202449c8c88ceb1bea38042a08b348fc7008463a81130442494c88c47df8f7203523dec04b22311eee1659257222a06f4680811b03351ece025806723a91dee3b382ed0ec61d946598cc90ba22a2493c8517809e4462126c3eb00231c9c38d87650022038407681e9049a35246a78d3f0126018c18180ab097a356496a860f058a0b242748d3d19460b2c00e80430a2e065c07c8d3b0c2f08041cb45178042319426091011a95093600880ed01c20084391871b0eca093428b8c8101561dec30b8dd48ef7145c05587c30022389412687270e361adc1cb80db0402083c06746f7809e452a36dc04b2295185e16480330c2d145e28b824d00424aac64545178e4e1c6c28b83968c2f19f4881451781560934223801101b603b407087650402083c24f848d24aa145c00e804b059212b228bc0db01ce020a256c7630eca12b41d685171c9a2fb44cd86db1b01145e3b285d11a4235ec66486b703822672256cdeb195e35849958de4893f00843b48c991556324c6348bed18ea183c0f1932b18b10936047801103d203bc9208e591176093424f8e251b6a1f0c711929b07ee19a42568d23023a145c35b8dd525b64b546ca8043002a1e3c45a87b5106a035491380f9236d145e38d8db501de39643e18e230cd2008464087230d0a1da43b2851716ba17440ca8e2d13ba081496881e0895b36d40778e590f86388c334871b0e461a143b4876302b608043bd8d6d0ba2145c35b8dd525b6183c0e081e31389127e38d80110e4e127c1cb80ef1cb2398493a871b0e461a143b487630402083c72d87790fea304c1d681951bbe277c30781e2893f1c6c3938397002203bc72c80ed01c21d9410784ad093e185c0dbc1b71bc9004600880210f663202008c7650022026418482c9004a1bdc3dbc11509e603ca3d9c01101321d9418486178c2e0b2237bc7650022026418482c9004a1bdc3cbc1150f2313d407946f781561d94008809906120b242568617821a103a256c71b0e461a14010876318e232646448aab120e324a207c0250523007403f4197a4b602a2008c7230e361d940088291097a07d40f989391c4a36d46ea87c31a46450435b86851c46145c334819716b90a462078d4903f202141488d0a881f07d40f989391a460a468a0879280231c9c38d8011072d033e0108c81088e01b43b18979091a020c026804b24a6386c4e34011881e004405584bd095a185c8a08447091e043406787630dee38946b689790f861adc24692550522271c0e08cb88def450422384bd23e61bdc69a8dc11aea1f7c03193211942123406a829101f2330a37bc3ad2282111c08687630eca3604690848d24aa0a444cd86db83823342207c7270e36103a30bc71b0e461a14247810d00d21d9430b8e251b6a388c3e192a90cd21adc5ae819513ba494c03f46178ec60eb430b8e610fea1de43118e5a8c2f1d8c311849f875a1d9424f86b716ca1de43dd449f8e361c8c3428e551ce2174424f44bda6ea218a256c0ab002213d427984ad1c4a396c73083ad0ef21fd2256c4ad1c5a39c41d686b70f7512b638d87230d0a174498a849f0a2e1adc3e1449f8ec61d941d68bed25ba2d1a247c0210ec61c8c38d876518e232046458c99075a1adc5a48aab22821a143cb8c88881f0f941c742ab8ba200843b1876526a63202008c011004231d403491a724a64472135cddf1bd613a46d580630ec61edc3dc88a5113220dc43782ab04d63792155c02118ea377c6f584e91a8237543bc85d1036e185430b859f223a378c2479254836f37ac391871b1bba1a1450393628023377c0558deb09d236ac031802118ea04346a08069019e47cc6b081b70022035407c888b195d0a46025810d00d2020a008cdeb09d236ac03187630f6e229441b801104d745043138ddd0ac60fdc503845280231ee444c886f0f6a22d43e68deb09d2008463a810d1b5637546f285d10f7a067424f8011256906de6f587230e361bdc27a84f3140e3794342936281130144044419380964752067c0cf05fe0bf46da40cf92763752038c2b1001e08a40d08dc10ba2371a010c0710522103c0108317070e033c0c983e31b321ecc27d88428327033c010829100e220ca067c291004201c41ba92f1019e064c1f7920323e206dc13092cd24f106de010829103261e4403880cf012e0c5c03591e106ea0fbc10f80f30a060e1c2078d1d03f638120c9c0cf052200840388317070e4bc41f188430fc61ecc28180ca819f0a4445e8021852201c43b187650326026c010878b037600c425e84fb24ee1eca010c19301360aac20780c5019e0a4401087630eca34fc6a281b71a820c4c1648033095a12f20dbc2ab0042351469f82870ec6064c8a3849b052206dc391871b04d6032c342926f23a227e453e91f084d7103c06280cf05220c6c27e86ed0de61b620c9c29100e21d8c3b2826b012e06ec017922104d601c43c582ab052200840db8193019627c43f1920323e2098436d86b7059e330a3f1c40f004206dc55f86b72519064e148878b24ee064c3d9c78b081e1ecc0b781fb1af51ece68781f11a6109ae155840f018a033c148802100be1d9469f8d45050e09ac04c912d062624cc164426b8042103c06280cf052220b41358d408f27140c72c440f852201c420787b30f261f8c419c8330f211f8e46b840f0522))) (q (ReplayFast.packedGroup 6 0x324c1058da503764b2c6448117024231b41fb8c5d044e011400a42b18eca2552126c94f0021033e04b87690ec61d9403f888b0036013496b407180c2018c68a401180224bc40388d4f097a06dc6a6806509ca033c1f58d451a920f9c0108c6502164bc46a082ff23e601ac28b807f1a7a00dc0258051059a0dec6518d4b1a1603ec26081f9032d033e038801125e2020605584bc80e3020400880cf00e237c40108c8102164bc46ea8e2500d61da43b3851700fe3654175804d0096494c02882cd19e632e42568e1e80e30084640810b25e201ac3b380708103033c040810b0fe60eb400892f1093e1d6c0fa806b0ece1d9428b807f05d601340259253049a4cdc41088b5056237f467d8cc324f2070c4bb42b19a6a382c6d4822705610936040801100d6033c085849f07ce01fc561804b009a0074043846f0ece4bc428b82eb0fe60eb43ad81f523e60c640db827b049a19841bd913b266e208c4138825114a21c444c88370fa61fdc9be84a71b3e089c30644a783ea129c27385d1089a46e2040c7f3075a127c067801125e2020400887f507cd020601087631932441c04047f5804206dc64487630e361d94392837b227631845558c930b222cb23f9c49f002201ac97880cf004231d40858ddf1ba21da43b3851700fe0bac026804b24a601446738caf24f23764256c4e1038613044bd449f819e0044978806b0ece044405587f5100e01c6256807102220c2c03587270e360ce424f83e50fe5201e0108c8b1a6a32623fac0cf02220044978806b004231d4445801125e232bc0108c751bbe033c3b487130e4e1d9c1f28dd3095a36241b2849f009a494c0288ce71bb213840e18353098226223f9c01d003209ec1c8922b0f87080407947bd8066110a256c06b2379127e0889210819f033c1f542ab8456098a067c01125e201ac01087130e461c6c3b3830b019e02ac1558c811c4a37543e186b7095a388c33d8e3104f6198c00e822b2202365432c8e1f0c9230da155c0ab019e004418592f100d6008438987230e361d9c3b282ab1916377c73083ad095a392433d8e5d04f6198c00e822b2202367c32c8e390c922d5a155c0ab019e0044185806b0ec61c8c38d8725093e0434256867b04f6007401580830f2e125c15544ad89ea04343b48767091a020c025805109c21452252c45d0b19127e9788021193234d463a424d8eca019446f890d11e609146cd40cf80224bc48f9806b00421d8c49c824d190238946ea8d6d1c5a043427385d101561f0c66a86b71262033c7118d5d108222d43da80d501f2222c65c424d893e396c0558e610ef200449788ddf1aea008464587690ece093437b8cc303c60bbc6cf81c105a2261a24fc0110156127c086830b25e201ac3b487230e3609340f184ad088e19ec148827a849b043490941b78a0246ea038c88b05dd0046038824d0022129425e8021036e3192252c7630f79004612680711a9e024c0088d491a7e201c6a480851a8a018c6a988f70042319403385171a7a09f425281931945185e04c90f280e300443b180711c4a093488386168f7b081446d46179b6a38b42e88df10042320428b8d9504fa06dc6f88d950ec61d9c6ea82eb059a27ca247c3150de109ae033826a85571874107858c84d7013c04140718ec609348838070836f042c03380990eca145c0db807e8103008463a8aab17da324a038c24d0556004440381f5011e00840388c8b1b8237f472d80670a2e018c9908d9f04fa12940c98cc280e300441f3824d055600843b1807104d602046388dc700ce17443bc89370326123a040c26b0102018c24787bd00422aac64987790ec60e8c52592f92531123e27480810132201c0fa808f0ece1d943dd80e901ba123c28b82f105220b1a252c2d301f6470a247c02119264a743bc936c84d7020440381f5011e008464c8e7100ce145c990826b03263342135cda901f60b4c3f94081813200843b28c790216145c04081b7803a012c58882c68103008488b8c7880e3004412682ab004202043fa8617036e31c46d58dc7094a01c45f641b780220aac12680810fea1c9c38d8397049a13a41358105012a0aac008831d0ec61d9403480f3036e123c1d686b700e22d220dbc4f3036d09ae0318011049a0204155880703ea023c0109343094a32bc63a81b701f6042c279826b01a91fd601087630ece1d9464c8deb261639c428b85d105d636a41668a88810302046e847f39b9a36a4031827d23851f8e35b8e708f9b48d470d47bb81321d9c3b291e505890ac61d6808f0fe634d415882cf19a10aae30b876700220aac04c83150eca0b14164822d05e20934082802514c51dee031934a85570aac30bc7270e36185c12642ab8022201c0fa808f00420aac6458dc11bbe018c11483ad07d61ef4306cddf1bfa1d8c3b3876505da330c16780fb15120ac454787f3116a1ed406a860d220e396a155c0110ec6093488387e3010212943de82aa80e30eb40898763220e201c0fa85d100e222d4410880703ea4cda038c08f0f9a1fcc3dd807085571d8c88380210556324a252c3ad0022201c0fa808f0ec61d9c3b282ed0fea1dec16780fb151223cc54585d1094a371c06a8229261d1fd601087630eca2aac46e8c5881030eb40898763220e00843b387650e4a31e470280670ba2242428b82eb1b1a2a241688cb30096) (q (ReplayFast.packedGroup 6 0x9f4469c0fb00860b4c46948ef872a0592474c1130a292386027911691bf047c89443958e9e0e3a1c6c38d0e420e5246ec27311af490c22648d3811a48e20cbc08d032d23460319356919f018c93348bf812638da45cc2f71cc91b6617b86d88f3301943cc408180c6020245bc09125c922d617c83289167024c99a48ad812635720ccc2030331229627793109147019495148a189ce489a44fc06d232922763b2914e8f6f01b43db489b80422aaa44cc05924f901ee02f807a8337023c0cd426d80c609b2054c08d01510ace04882b2833b023c0ce41a1811e0682227c065089d1136032844c814b023405244ab812612aa225c0650895114e032845288a30194228419f811e067a138c06304e109d6031827484df018c137427380c609ca0aec06102b912a604984a8814f023405342b781220ada257c093095d10663988418912b01a491a488f915a228a430c8ad10c121ee456887a909722dc42547e1914a1f8243ac8b3262d20fe4598894905722cc41f481d90562072409c82b10251ff641587fc8fb720ac3ed486b90ea21aa42ec87510b9214643a88508fb321d43ec4889913e223a427c89f109d21f644f887c8e1f22e4387488791722222441c8b9110520a6414889c910b20a44434831905220c2438c871113521be4388884905f2264437478f916a1e3a3cdc8b5105d1e2645f87888e1f228438740158f3600523c7c78f002923161d681f505fe0f2245ec063240d22ee48b88ba911702648af451d813214723afc7310ebd218e02c914890ab01b487e48478226444225ac09b0969030e04a80c2817f025405f46598e6619621b4c73706d10dae39b836a896f026c25b44bb813612ea13dc06b04f50b2604c82c88583026416042c381320b0a162c0990589210e04c90f0858f026416343bd8eca0ef22adc7350ab5179e3b185e68bd31d8c2f445eb8ec617aa2f2c7630bc9119e0368466810f019c04340bd812a02f205dc0950175030604a80c082cb01a40b246578e66195a32fc7330cbd196e399865a8cbb1ccc32e45618e6a15822aec7350ab9156639a85588abf1cd42af408380ce020a1b3c73706cd0db639b836c86cb1cdc1b2475d8e621d721e1c76507850efe3b283be87771d941dd41b5812e06d20d9c097036506e604b81b88bdb1d8c2f6446980da11a2235c06d08d5119603684648083126c02042b181320ac2042c1f50109022e010808a90831cdc89a4837880244ba419c04f221d20b60108c98904f008464948258042323a411c0211915201e0108c888ff7008464247f5804231f23f9c02118f11fae0108c748fcf008463847e3804231b23e6c02118d11f2e0108c608f73008462e47b5804231623d5c02118c91e4e0108c808eb7008464b475989ba1dc2307c31b14c5183616b84bd901e227c3fd44ad837a0882236c6c90ee110662df87470eb10f4617c810106450a46305860917050936036846c837748b441141938c46189429985ea81ab21c441340458606018c0fa9337008a471a055d2fb0fd5020618181f5075a471c1e880458fce2294411404180221c9c38d80410f162152020c1bb23ba0104086804501320a44158404580820434008830d0e361c9c0dd8393041a47741f187690102078c02280ab246a386c30640ab87c6218c3b481e3021a477438987630e4e48d41b38e1b131e271c4b685d107363852040d1dd03250116008871b0e4e06ec1c9820d23ba0f8c18687690e46078c02291410f261a1406584bd0d6e36ac6b08caf1bba070433488d10f2d0116040876900220f8c0f18041021a0c340dd91dd0ec6011405580d51af502ae3b481e3021a1d8c05580d58ba21f3446740ab81ca3794256824d1991011600883e3008a358435b80ab239901fe4148846808b0044020871b0e4e06ec1c9820d23ba01fc00881bb23ba0104086876907c6078c3b187670eca035491a8e1b13360aa4022897e81ab1d8c6d58dd3195e07044b4828d1bd101fe186810d01e6138c04985d10946371c6f28cc900c60bf407c925d006e01fa020c011061a1c6c39381bb072608348ee83e300421da43b18c6518fa31a4638804101324b54307912d18da078c62c80d506660cc413f81c101e625cc4b4896f15561b4c2818c9880830044186871b0e4e06ec1c9820d23ba010406a809501561e5c00880cb004231c418687630e461c6c55587b719121a1420c40d580220f8c0108c6918ca0c343b481e318b203540e08aab0c1b234c3cb424d8dda070419991e3118906ee1ef801081ab008463488630ed21d8c0f18c590382271a067c8b30f95011637b82ee808300843064011808a004404b80210ec61d9406781ff0376008c00d91a71916320404981ff23c207340de92030f1600843b18c7918c24a7462c8c5d05f201840fc8041049a02943d588b50f6a035427391071925093601082cb059e47fc63a40cf87d60116008878b0e4e1c6c02283e507210116126806b0022008402280cf1901011602283e88c1b31d405586b719310116126806b00220114067c10d019d12b63f18de4894f00c42214045849a4bc40088021191631d40558c9909d20bfc010878b18c2018463481ef0126011406a816701f231748cb8c58893f025c1058796808b1ee444c88250f6a22d43c782ff00421e2c630806118d207bc04980970ec61d941d183cf0ef2) (ReplayFast.packedGroup 6 0x152c42d885f10fa204c327870b06b1388e31a864a8e0f1c143838e228197032c18d86e8a22b1dbc888c1e303c2014c05f510f8c76195a880c4c321fb214443f4d398cb2195c02e8d38a1e71d3c2c350f1868a05141b550e18d9a02e417650df884210c401a44a78036129a821c05701853cde759904d08ea413a78fc6350c9a34d669a88809ceb04cc1ac4e71812a0264365825905dd2a5654a807a9213232c4844e6fa0e63cfc167908e9cd7091432845bf8b7e37e2732c09b012e17cc2f44e618e8a45da3c4c8750f11397619c83ee9cab1d1c8bb4e518d861dc2726c64d1c9321f44074e11812a02641998e10894b1d2c25248718dc221c496248eb8f0a23aa722ce371c29390e07280e10136025c70086250bd138fe1228e398c6a193271bc7850efa2532719c6cb04c938c625186b89c5b128c2e94e1b8b7a23fe3a3916e9197026c04b85ef1c35231e4638137026a23fa463c8c70276232a714c5210b361512712c5230b5604ec711c54506ae387e409885e91ef02540148019012e23dc0ef4e1b8a5a17aa70ac9470f022572708c6c705d9206e444881a9c1f09146a94c8b89ca322a705c02b04c5382639b87709c0b180c2ea4e018136025c6fec5330bd537e63a3875c92271e0c4894df583863c7a6f8c79d089537b6188823304f537ae240829b0c92287a6f2c30b1bb9378e02b80be945728dc51584131435377e11c823b0e5d3776115827a9bb3189406d8518895f13941fb8453269212ba6eac1150a31374e27483f70cd2114a6e8c66908a1352625b92710be235226e6c2a1050a415a6e5c30303fa492a6e3c581080609326e2c0531b83041c16d80be9b7b08241db81b29b7304446dac20301e536be088820501e536ae280846a9b530c241614da586120b6411682c0853b00c46b690ed02a10a161428ec705164122142c29f050a0a7475c4c4b8efa312a6cfc6a10d362e5a625c7831895366e34786950d122e3a6cac455006933ce2998cf29b1b18d43274d899dfe05dc7734d858ba212a210dc2cf0435360617d90429aff01640aa421b814a4b2410d4d7b81320c4c0794d75823204747744d738f1e1e826b8c05d006935b63208d698e9a1cba6b2c3310d9a02c41764d6189da198c226495189f225426afc107017d35761f481d90ee1355e1e9834707752c1e2fc80b903cd28265048b0714161a7c5844b078d521a6c5024a09962a28243518b069aa718cc3264d518a4216542a24883910621da6a5c74922ed352629985e682b304840d9415382b2006c0a94d478a5a15624a8c40108cd24fe4a88781127d351643d888c99f318fc1298658888b33e4263443b8876007c2224d3d821202fa69dc05709a234e61fd843c9a6b204c1aa4d318e561972696c5ef0a5a156a694c3410781349e42b88790c961c242a14d258a5a157a691c25906d53486219855e9a3b1d3c2c84d198e9e0e4268ac42d1a2714ac2ae4d0f91121afa1fec7290cb2195c02e83fd0879342e295855a9a1310cc32e4d01a2fe4ae267dc5f319e533e6443884899e706ac2f34ceb885a4562673c63f006933960a4855e99bb18fc31e803499b314b42f24cd5865a4cb2668c14b06d5333609e81c899930ccc1f54cc3867a0eca660c315197b08b41614cb98126024465a486b90d632ca65ac6350d7d32ce29185d8995f018c41d924511b2492c005826e9957024c27488749953025408280f2994b006c12f4ca38be217aa650c3f9090e119264cc0570179325e1b1805904c9324e9398834991f0a84645c3f708f632262268c85818e01ea640c2fb060e3cda63ec20502261e4263cc0610ad6228489c815c98eb0be41e44c718e6e1ccc1324c6d807e03fc150848100f531a618786fd09ee1baa632c6190a661792630c207024e06ca62ec6cd09c1316606f80dd0dd930de2b885e4982b04840ff81cd036527ce1fc858313e524ce16682271265304e24b8086969b15e42458b4d138d304637e851a981f173c30e4bed8cda19cc3974aad8c8a1cba172c3e5022244540eb805305ca0b8405e8aad170717d439a8770970317dc3b84b5d8bf202fa5a6c37306fe2d2620284030e5d2a5654a826e968f136c0ed80bc91ef23dc0aa4b45891611aa503c88f10ce174a138ca0704e12d0e19f836492af1e1c4ab4b2d87f22cae2bc89c6964b00bc0a74b23a5ce029a590c01b222d1f0e03487c296231bfc3b84aeb81e21452563c3ad03ea066a561c3d701e52afe36290f4941f08445074aad82a205640918364955716ec295919095170fcc2254a898ac60592307c20d00d2183a543c16500621192525c90d0881291e42784c2942f0e241c1872e8dbb0bdc33286f50db9283e18d9124940f490c22849f389fe11924f8d0e109de437a4eec6f30d69271e2798464938b13cc28a499d8212077426d80bc933700cc21f498990ea12743cf883d1311263e8988262931301ec003844a92ff1cc43b8497b85ee199437a914504dd1ac613787e50fda1e6c41e8885083a113c2cc86b092f315ac0ae4977805e099a4b7c0bb017e07743ac496d80f625a654a88bc92ab199c1f9844c929f13cc126493b863624de28080f292670bd490c82b292631234135492f88561b248ae8656925b136c3b849178212136405f490f82260882486c3ff07fa1cba173c2e70ee1241e026911691ef17dc0f148f385ee)))) (q (q (ReplayFast.packedGroup 6 0x12fc16581b107720edc15e87710e621ccc97492bd006a03d401b811502261324087850d0a1e0bc4954823f00b2065c5048ccb12c6269405487ad2446269c0e28964934f35bc6b18c6d18cd269665b8c57198e333c6588c8103fa017c15089d692c71cc409e89a513aa18d435f888d10f6193c20a8963134e1aa44d44ccb99fe33c462d8d0719d207f402f82a1060e275e27786f52381065e6be8e2f1cda332c7038c951ce607c417c805f09de065a4b2c96513721aa44db49d58e661cc494689d6934b1ccc39889d5134a1a844f052e98e2201a40358396a47312c416d80b1013648e2973cbd30efa2f5291cd2b124714b963be89d2a59b1df458052bd857606bc07952b1862636f4104802301e54aa618a86eca47348e41f552778b52165457a52538b4e16a456d523983fe0882910c0e70ee1086e17c821a9b9b01bc6e64c8f89ca323a8f9c4fd1a91475608580869b97018c6e54dd989ea376263cc1fb18f146c617f935892f70a244bd46d981fe1b62861c0432185468e14591d4a273018c9294949a47225226e8c1f7236136e639a91389b3f13b46e84d598d12367a6a7c30d1b7135361028624916f0bfc45b4d41820222d2459c4e9116522b627288ac8333044c0cc48a583fa2292451c3011145228603288a09a7f17cc9664cf38bde4aa24afc20b12bd32e61008164968f1a1c6a9499d8be633ca4a0c105168d249e04787630126353c8a38d4d012235049788d3f0f8a3564391871b256103ae3b18765037200c48ef80ef24e2082400840e78eca009407482c90046039c8d191f300d2019c3e587ab023a01b440380270ec603ac938882309ca488403587e705ee249c41386270ac607cc0089277127b49fc914490b80a62672421c3111085206e49e890b12824af440d8cb8a5bb4aec96b80bea5b713c425c52d987f6157a96bc01d003e4b5616180f1096d4b3e3348798a59b06ac2f452cb803e4b1e27884b6a5871dbc95fc1ab0bce1cb41e052bd811e024466152bb81ba037c1618033096d4ad6281831501e54ac63348685127d328627f857319414abe1db83eaa55b092416b52a98356262a953c347071d38a609d8e28a54b16ec2ac4e0f8d1a383a951c02f00360992950c72b0d014a6e1a083bca52f0fcc2275295821203021e8c2cd07a11bae27e83150dd51e660028798a527140c95b5191845246427f6c05902ad2d5e34d868f16ad3c6e85790b70d6e41ca73cc4171b1937d678d8df51fd91aae3a1873d0e823132353c1851cf11a7634e86aa8d231a7434886a718754a465ca8b9b0da22e7a5cac6d50da62e52947c74d0c7619ea745cea11d2e059c745528d8d562e443548a1e8d571aac3538a5e9433105c20a8a18a5171a1c34e869b1731366e5c88d9b17194a161168262a50301e453a498b8a5a179a4c0c72f121a25ae321803492c30fe44e3451d846614724afc4fb0bc2188a374c6e912be25d4123898092bf090c122898a8dd3257c4b5824912c11b9e37380f10dd149f6185827aa4f33a240ba8f5aa377166c2cf85a517a52d7633491ba802f036400b8b5d017549d639a926f8e621732936c5f50abd49ae38b87110b21499e0e780bca4c7148c2a152618b9e187a92fc25f0cb93c6e0e281bf1e3549763948680a4af132428a5255a4e60292929c09104521e3a927c74f072d49362fb8d0aa47f195c91ec7290abd48ee2fa852b0abd3af617b8ebc924f17f407580e700da01a4033802700461c9438d87630f9649ec8d185910ad6226c4934ebd85fa3af2861c2d301514306361910e90bf217c409835c9da71cb4390859088fb11dc23e8ed29293252486084832185252623f8948a47311d423d8479219148d611488d08ca309241ae8e490ca1435e17e92609daf3b6c2388ed69db3435c76c522180ce48843f942b5856a1faa913c023002e1cdc39a8154a44303ac0358067004e49ec90dc0411045486636490f4a1af3b542398ee29293120486b49439a96250c3be8948a42f18ec32c52158e521c742c64ec79d8e3ae2909c73721e925669a387e48d071e044ac467f8d061c7433f5211a0de0b3c845520d8a5617d4690520b81d6009c64444a987ee12a2644c6c5096d00160098005191148263618656a40f106c3cd87a0a40b0ccc1f752038be23822900c39b1f09324e64980a6a3ff05ec7d451f98d961dc269acd351aa547be9978324a3cf3a340bc8e9aa3cb05c473c51e382ce3a4a7a8cf51030e05bc0bd8f589ea3478c7b081751ea1478e0b481811f45478613a91cf02b947762a987709a970e9c6a54ec784fa3b1a752c2891d4947662f98770a3af04ec95c881110ba38a28eac287050240828e8c6cb0cbd473631d868098eb07bc63a47998f3209ba8e4c2c9238f0d1c1de51bf8be6079a8dec22523770c1413751b98bee15628adc04b22b546de89984668ff3140423347af81be037437841c38236070c0ce421b875a0b3c3d7819b0006003c10d47af8fa61f443fc87af116e001405251b18ba206828d3c1fd060e4e0210dc2f5043546560f9811d02b9464e204872ea3230bf413a516f83a605628afc1f902b931962f884b118c9456e0818082a29f13f420484b6a29322244345145910e20228a1c165072d45060348165005203ca89dc7650ee144e629591358e9e1cba4a7c94f093144be0268aa4a24f17048c85125882a) (q (ReplayFast.packedGroup 6 0xa9c89d8e230e2e33dc6718cff193632d42f3806509d60234449818f076e1f6c0e38cf10c5a03e40f8877706061e22711c76512fe44ec55d8bb91627028c64d4adf95be2bee57d8b1295bf126c53c8cb51122214456f8417098e028c582ca850f0229fa56fcae50f022b7a53ccb0b0f022be24f5c2a7093627ac53c8cce95030d1c1e983bc94f30a9c3c2877d184a32d4446887b15722edc1248e7893d72c144f5877d15ca2c2c222c0a3082e111465a49eb950229e420b8cb5111a21ec71186a313d54bee0d5815503c9269e4d382c2a5ab00bc01892d4a5cf21442634c21a5ae3084019925f88120fec92f4c21896e4bb4899462980aa02f2074c0e909a618a461052d990fe2204409885d25634ac41ad4c2186660bac176805518414ac638685489843042405e46298eca18a46108f8da5ce343e3c0878517cd18a63b28629184325fc2ef82bd0576343a4b2c4090c8918a631480e9057a308419989648c5318a47c4cccf1acb314c6a9c7811859333e3c2877d185d18a615e82bb01d2134c27884b70062007c1fd8157199e3394314813d1a0f27a43c089d08c5312dc1fd82a7093618a46118bb5186a105c7c687771f120edc68746298f0231145e08cb5082e22347c688590c52152a672cb190f022bfa667c2bd05761e143be8b01176e274c6128417027a33d489d85df1a1d30866108031258d308631d86590cae096c1fd9133096d306629d81b10bcd2bf61238d5292cb1c04278848e91871d2c33d48c18eca0d1c6b6481b880213e425b46c1996a1b0458544d38be60ee60d58cce832f02a40cb80e9815217c489d873301d106a60c785d6832f1d9419982eb05da141c26982e724e21c6401883c1077608240da40e98be212c43b2809b0ee20ccc6b287170e320bac17685e7077602dc0d783d501e6009413240a9835203a40d485f10ec60ee405488c1032e06a42f8876315fa25fc98c881a9183065c0d485f1015244ec398931f26321df44a2419791824ac446081a90be21d8c3b883330e2e179c4b284cf032d23060d484b10152026c15d8d07035e143c07988c30f022302602c6ad0d2a29625f5c74b0d092d462789270962b026c01a814f25b121ae3028bea8573007c1fd82b8903b17d421a8ce48573157c090814e815302a40d4c1a90bf202e415c92eb262a466498b81e4857317e43b282bb0ee21cc415c932483534c0c99381a926060a9c24d8afd162a4bec4358c21196a224c40e8b510efe2d546048c1913a52d465a889cf180a30660ca8cc290d71e043c389e718322da4621819510d632d2981c1a926052f965f2877f0efa2f8a5f2cbe50f062f9a993d3270efe1e045e8532797ca1e1c5ea41a98eca06a46289325a6324c8698f877f0efa30c298fd31918661e0c61a53198f021e1c3c28c5498a3132c4bf4b15962a1e043c38c5095fb4c6457e877f16014c663c08787162d4c5e6bf815505e2007418482c8a62b00bc01882c901e249c2975c0ed01de4baa989c88919694c4600f8264a61f35fc8cc81e4a617143407953098a6a00d215cc2b90a0e009c93842b98bf2026c283850f0572068c079488f8c721cfc4475303a5fe1c0418484f125d54c0642e887ea5ff13f418a92eaa5f74bb416480f124e24bce20483fb0cad21ae4358890a5634ac4976c23b045a1962975c2c9006649c2974c7290e3a161a95ec42b221d48e61c89173840e049c0da50f99152202c42b83570e1a15126a2c1130a35343e1e991c899ab13f437647d58faa072a640c80d06b92e5e36986d7172d2e7629b872e96af148c5ab8cb290bf217c2a44b57a2e6150a5a7cd450c952d1e29b81611a392696687886883530aec04d83330a0e49c401380310352132c15cc7650ee21c642878ac3077906a61db9327036902a605480e9a1f203a44ea8cd5017217c425884b30ec60a9c04d849b25d64aa4976821f043a26949a092e905e20ae411f8b9d031e06a495e923904b64bcc5a3897f0ee245741f38711073245fc33e8b3716762ce45ab86d31ce52d1e05c82f1047e25fc3b8915d07ce1c441cc917f0cfa320431a86bf111a21ec5a387810f0a2daa5a3cb51168e2d3a979c76312fe32da976c0e9017217c458392bd03c526963b185f112fe33544d252eb81d20c4c9748209043a078a074c02501d20b2295ec1a9034a4ba415c8309257a48e2974c2c901e608b44eb52bd80b20bc266accd5173b17c45ce4cd5813612c487c80b9034a3354958c2c9134f0c244d34c8196b604ec640517f998645fc9074d459a8a1afa66ac025045a335417850f98be206ac5ced0f90bcd223e44786c18c721b5c36040a98152341a5cacb95173948e616480e9006948be215865c9a0f17c4667c5e70e2e1d8c3b84ccb886e331e12d865c996f32dc3bf877d189d32de9178c52990333fc67887791a0d223e447888c985707fc07949a5934a1dfc3c18b18984330943bf8c20962b30bc3bf8c2a93af0cc417849638b4e16a45c840a9815248e44b147478e8e17124d3c3150e01258e04d84b112c64ac42f88763134d27561198311059126a6245867e934f259463087710e321c44399819706120b241198396934b2c5c3be8b1492cb007400d82c901da06ca4b1c0dd01b60b2401781b287731ccc3b841c58b4e16a42ca8b7a832f0bc41168264815348e42f884b109661d8c153809b0936) (ReplayFast.packedGroup 6 0x68c0b2838ca3b70ef41df80992249464e04b8099077d069e0d38b02a2d316942dc8b78a287037c30f5125869a0d3c01a50fd812e02540f24e4d81e2037c19c4b5196a213826b2c88b0e5d354e3998e509a4f0fec25b4cff8e661d941a6863f0e5d33ce19d835499cf0f4c1a3914299cb18fc31d91b698a31a0433e850108c930fe076821122d9307e36492bc983344c412f47539aae0f4c3a94bf387f612ea587c6c722752ad627892f3096d0ae63b28ab4815302a415c8adf25b521ae301886a857302a429685ef0bce2c3c67982b9258d2eb61248bac979f092453c4bbf86161c025ddcc070f02306a5c9c031003e053a5a7c74d0c861cba589c60b0c062fd2587cadf01512c1628e83ba96070f041de8ae186260b0a56fc7350d8a17d489d4ab5868e36e2559c60b17e52806406887b06b628043274a9b8e961cba53ccd651b19280620681330abd27e6726835c93031d344c049eb8bde14b44d9c05d00b2157a2f1c6c3136502a62f186c501521d9462846bd8586131e1eb83ba815302a47c640e9909e222473c90fd098d02a605480e90d8a4b6a054c0a90e621af42f1898309962b7a4c1c76521e902a635e80e913061ccc05489b3097644ec2fc8c8093071af407480a90eca320442892db0bf21dc427890ff0a1649c4019801f04ce260c5ee81c70492365c20a89cb974a1e045c449838efa1e146128b8b1572092420a8d9690a3224c67240a9866603a427880a909711e2602e8440832f105c69340a9832e02a487046bd9396224435e87890efa354a3c4d1db0d7b178c4fc85e313961af43c4876513061e04265850b12fe4b945c48851038d260e2f189cb0d7a1e24265898325c91af63c480e9139627ac35e89f98e66132c89d46bd8f0a1df44f58c251572092435e841525a927ae25c84bb01e200cc1618d56939706f4074819725b5260e3b284cb0a1625fc5df8ba510a3092420a86bc8f131d9444985e30996497a2f1c0e925b50d5e38887150cf503a607486c706ae134e4488f8c888b0a9c65a435781d21b14363849b09a60d5c4e586c50ede2bec22285e319fe2c4a374c5af2249178e3618c3f0f02307a222c6c715690d5e22283570bc61ba412484171cf221fc440885d102604ec95846e981d21b1c36284d30d861e2407486c70dd21df4448885090a721bc41d48518d86071a374c0e90ede11141ab85e30936028c4298411027a1b0c5c986e9188a10646128bfb1aa22f3c42d46e981d21b0c360c7851849178e222835701d2178c36388910efa1b143bb45e38d8a1b0c3638bbb0492178c4488bc08d7b04f496c8d8c8bc718d424d89eb10ee221c966435781d21dbc22286c70d8a134c2f186c30d8e126c36086e906ae260c35e898686af1b1c24d813d10a21df43c08bdd06ae21dc44389ad15650d5e20b86c71cf2091c1ab888d135a27e21abc80d10b2152c2a485930e1a1d841cc835690a31b1c24d8ac510a2224456748c1848e2802448c3471aae0f4c3a483a70a3a0e3a428c4170c6a355c34482a7169d1ba636286c715351b0636186c722d11af64d6888d10f61ba2222c44501d21b1c362876f0bc73064905876b0e9a1d9404d8a811aae178c96b8ddf118200d2222c44501d21b1c58244d38ede134c961444581d21b1c24d8347088a2a046ab83d303560a9c28e86bd111a224443d88510d822b8453c8b0f0efa2c32570c749074e0e3a53cc63914f2105c32584c70d12028c4c94a798d8a2636572877d15c51b063618a78888b1b143618a811aae06ac15386c115c22c0c222898c8d831b5c3608ae516162654448841701464b9a07cc65f0cb210dc67340e981d203e42f8876512fe3e326b2ce4906b9341e3a6839281d303e42f880e907731ccc89d40e981f217c407483b915bf2b7c640c5df1a0d03a607c85f101d2333c56f8d648ea7147495340e981d203e48c985f10ea64b7409e849b25ca092489d8d5707a61c44153851d196a4a9c446839919014b9656f8bdca5bb17c456f81c68ea704f43be87850ea6309296ac50b17151d4e31a87850efa2ae412492d5101a21ec1ae87530c994b5624d888d259b32d495fc2a71aad497e4bf8ce4a327224c2f88adf19c943f61688cb49c47131c87e864e99ff105c051885299ef090c5264cf1873245da671c055018533363a88f8c984317cc95f4ab595961e0455a4be1880e464a5eecacf0f022ada5e7c84f09892efe56f8c4497670d1c1e04bad848e27d207cc0f91aad2b7e398913a90a704f4263884d10a621643ed8549199a147c0c785e695372a6c3c08a9693d719343518a30939b16a45f949b38066007c92f49ad8c721b5c35c48938f0a4b32269d2d525ae4b7497d42d78e2e1dc207cc0f905ae134c4dd878113650b5e07c80e925aa30844d682d717c21e045e742d7854e126c4e68cb511261ff44f5824905ae028c5d68781175127ae5518781153927365ee8781179926b607c8af10f022ba207cc0e925aa3084153849b01f2134c4d689cb93c61e044e649ad89a61e2465a888d10f626b4374c6e91cf126b64d8878113591e264ed87811395177e3c292e481f303a496a8c2125ae4b7428e82a7103606f40ab89eb15be04f407c85df0f112c4e5d98781177d1e263b2897f22762b245898bbc81f304f4379849b01f2177e2ef8a808eef2ed43c08bc0838f31143c08c2281f3))) (q (q (ReplayFast.packedGroup 6 0x43cc3a793138e5a0e3a97ecba517ce169c61a52dd8b5a16a45c54b1d8b5a2c7295fd04523463b0a95dc05b087a055419f890c966b058c68e429f9666182c59a4285850a0a8c14f828d1d61048e09181250e5d368e6d19045051e3b0a958c5f918b946068cc81dea28b17cc2f24e79815a078a5fec73b17f92da63be8b689b470a241508eb295870f545614a918b6216e45484ad980522b626c9c4cd0ee134fe124824713fd32ce31a86b8987f1a2c6244a258d421a8c34d8a2497ab22a43ab4b6d8e9a19f24b5c41712d52b6600c815521f926961cc836492d710545b648918a4614945e345d58bee156a012c025257617544488c230efa3092446c22d230121662c8845d0b9917563c2802511224aec0e344d397aa0d520d4c11b25f903a68b283ee815f118433d4025868e00944488f88804b02bc01285f709a603a4448863503521df42ea852b26424d4455c839f15be09244068bb7111a128c95f86be8bab06a43be863501d202bc01288911aae2a04153818f26422fdc9a88adf0a4a2edc25189a521dd06a631a80af004a17dc26980e911222adc60382490baa14ac61a932115be2ed425181a9101a1dce1cd8a548353219c44686bf0d720a9c3b981a9078117560748891015e00946038bf50a4a355c54082a7031e30d49908b1315be17545da886909464c4a316c74b0e5e1116320896a815f02bc44884450b623e32222c0af09a60d440748891257618b43be9321088a2ae49b382490482368428585cc89a721643be8ad8804b00942694b05969e00d256cc0e915b22c024cec6a314ad2276211855e90b303a44488ad915fd210602e843f034f00cc13140e98f0a03a43b280af1082069c29583d31aae1d3c6dc8b05054e18c41cc8781015e17dc39a88911632314c460880d111a1afc98c84a326ce1dda406c87b101a0d741aa81330e164d642af41a7908222440d38d57150214740c781a319ce1d343c08c01159e3134969886710f6383c53a4841912221045dd8025a56206ac44e8b030782147401248418f0222440578c1b09a714b461f40e989a603a235dc5bb1a15134e0a583a306cd03a63c280af91224aec0e38891015e2adc0748aff049230b461a84d325764c843168a81031e4d546ab82a707a62adc57f8249185a1c4458283990482364c09d877506ba451435d462d83562a02057c8910c5a2f72012c1ab078208ec01983bd07ae17cc4ce85330c3217ac01280af096d18b61a384d301d222444288f89049221045dd8a81031e18b43bb8e79196518b654081a311224c6442892bb26ce0904316813b039a337a316d3671ab618b46d185070c452106448931901d206ac2f98b03267206ac1e08b03047614741de83d7113a4ac40579367004a1c5c6328c3e81d3224426987371f122f7431a935b26424d9c5da841710824d442518859031e03a496e484186821cdc0d5929b0782227469f8840a6b70d044488f890e6e134c3c0931926da306c9b3935b17814d569b38bb525ba39e69aa8e7895b30d040d38ad8a6db0d0439b8765035617cc94d83c1113a21041f08d3f03c61374909520b8a6a35b256ccd5707a60e8c28e8b050e9e482a074c86710d221ec07448598682494c61683c1113a0a9c1b586bf0266223442c8ad8a6d720ac3d44a4f8d121a8c52753678d8a260a9b2ce1f0a9111162228c2e9183092446053638b822e125eace491b19184e3ef882f0c251ba609d86e8960b0d1c58292a6888b30245db844517a9069e01781a68a7f026c29f535f8b7a342a1a7c34f160525de02c897691832304542535d8e920e948bb535b8b5611129acc40d0c9d4d5e362897e8d7718d435d4c3f8be606ac67d85eb187e4af2985c2491e3d452608581e68a0b14149854b57a2921ae249bc06d126d1116251841724c62d5c42d818f111211141e05355a2e221da9a9cb4904994d46604877d1775466e2c5919b0b194ce600e802f26714d3e0f081e325af014c0aa52bb91224b5a88ac65700ba097a69fc5f303561d941eb83e12276445406f92bb032634fa9a5c5b516e54d160778514a68714d487d533f89f612e299ec5350e5d4cee0a3825d06d51d1e8bb87470ec14ce60aa8e04a66f381402b81e4a66b437c32b53318a3a4cbe1ba83baa65b10c432d532b89f612da8abc41122ad4c9e2998c50a63f18ec461531797761df43c28c08a5af4c5c399931f25ae4c62523ca4710d14c7e3998c350efe4b5c61853178efa1ccc98f92d78d864b5c89d484f8e96213a96bca8107a64b5c6ab5303845a36a297dc63b0cb5230e22e88c2a5cf1b0c90b52e58d86197a427c45d0d01130e29184a30b4e10442a184c3109e216a96ecbb524a6301c8778c2c9c0b07840f28105017d32ce7028cb31782128c62952d9803a00cc21e52d7a5da07446d483ea9ad31ccc31d8d689c0b148c70252d5a28e161a5bac5ab0b5e2e222d9cbd50b662dd2966c5b717a9494e603852317a52b662a48bd295af2b5c56d8aff0b4e2bba56bcad924a616cc56b4ad995b216b457452c3971230d46168bf5184e112436b90d8987f038461f52bd89f618925b7c0d701ca146a2cbd12507750096012823d057e03ca0e2c597038a16dc8dd8bc68b2f2dbc95e859696df2f0c5e985a116dd4af62cc85ad16f14ac604b802b1605165e5c4859717e9497e7e98ecd02d23e0a905ca8107a6) (ReplayFast.packedGroup 6 0x79c76e870311320fa20d4c353043e17e4361935903520d4c0ee81d103b217e42f981bd07ca0f8c8c385b31b4a173467288bb096a1e043b9c77315fd34e60c0925e99cb369425a8ca58efa223a52dc72b045e445225acff320e23e0c9c690a083530d4c10f85f90d8606a4012438986820d9a0c0d279030205ac74a435383ba005c3618a5b06a60ccc129913905d90d4e2d985f90be61da40ee86c3194a095412e85cd07460fa41f7832f230e0d840a083db096a0ff46b4827b19ca1b0c1fe8d6911760fa41ed83ef04ba1ccc21e890d005a009c1c480e90dfa0d4a25ac2550b9a0974361877d07fa35a413d84b519cb195c38e863d19ca0e4c89981650c4643ca25ac6c304ba2a942e686531a7212d26bcc7850742295a575c0dd15d534861049198994b07745ba8d7f03ba2dd452d85f3002e077c8cc80db040e09ac2e681d496eb00bc6524a5b804a0ccc4d2c3d307d50d4e27984f50b120d4a0eec0170d861ccc02381dd22761dc4391865d01ce087c2e68087104a1ed43f18a9105a60b443f987eb065e0b12073c0e703c6079c04b8edd02421c0c02d801105670fec01a41dd8d8607740ec82b306d61cac32c42b383ba074410f85f90be6005c159488f873e0e8450642b38d86011c361921715024b6c2d98087111e173415941dd802e0772159c4b5117507763618047004a0774159488f8f021df46168b53156e2bfc9298bb5184e301c154833d111d22ee5f388bb1869077636192170f5e17e42f986590cbe4d6431e9153065e10f40ee86f0856717e42f986c30cb2197c380863d22a6045428a843d03bb03bc02d918083ab07547b18e8902de3d6a023c33305e1005e02380170d861ccc2fb814b0ee21c94393855f26760dac2198a5a802f011c8ad86c30e66077400b81d703b64b7c3b8401784b201543618733002e1dc43e685cd104a0acc0c587f485671ccc361877106c605fc3dc4017812a17e400b80bf01b6037c1d180e883bb2dd402381dd0d861ccc3b882b30e4e26920eec04703ba0cfc1b54b75808e1b0c399834122764d9c99d81dd06d6296e12c8d3c83ab075474a817b1f4d07560b381691d3d011e02386c30e6644ec0ea8a809177314c5d28bc10986306a447c4a3111d0d4e3c092c2808f1ccc36180470bee1dc43b1872314b6342496d801122b61f8c45d83e107c6075c3fa91fd0f720d4c53eca0d0efa282a45dc7330d8617dc3b887230cba015c68491d30e661b0c2fb877122b6208c04980110e46197421387e3242e1bcc1ef87f324fe0ad416582eb235e0a9c6f68edd06ee1f9c9c98d9900e2227c17b88bb13f9296e39986c3008e17dc3b8872522b62dd41cc8d2114b629f41f181d70abe10cc9ac4a7d80aa48141f7825f045629f490d4d218e661b0c2fb87710ec61c941f4801103ae348496d4b758e661b0c02385f70ee2456c3fa8b7507be0f843f9939727260ddc6bc539780aa1c942fb86c303a63b742af825f086602b49ac53938f9a1d8c38d87250bee1eac0f081eb0aaa0ddc2e5878d21824e2494985010b212dd639986c30bee1dc453e8010808f1b0c023839927262dd42fc81db240a0fbc0838de30cbd12d63c284b4a72b1ccc3b887230cb14e4e023839900aa2dd42fc81db23a748146af83ee96eb1ccc3618771008e456c2e6882516ea1d543ad40478d86011c15985f925ca015c21e863d0cb146be19982eb22730fac69dc313059116ce2d9877d16e90ace361921722b61ccc3b887230fea1f8c32e8d3b00220f7c1f087f3056607841bb9138856b09a415a51398e361c949a68825038a46bc2c642b39a7600448e98edd22a602e416382b483331adc159404780aa1b0c02381990bf210f4019913904bd06660cc8916808f456c36187332182011c0ee87710e4a1c6c2e68d7f104a00c408f81c5113e1632023d15b0d86011c2fc9391227302b40d4c33326b1011e97c80550d861bcc39987710ec61fec3fa87eb0f72011c0d4825f059602e419992db0fe6004441182f506ea0f841fa87e703c249fc8e98327022e44e440041a98f7206f411587e705fa3b740f087ab07c206a43c94edd806600bc3b1919923a603bc604d27b002112d652b8b8b181201e476e4407880e12d29c8c0551a794e3e1c9838f041a05929a1c73327061ccc9ba9342a287036c8a1538d85fe06a29c5c31704f54af695e85ea83530eb40d4538986361bc29c3c4ff08cd4dde9bb8acea70b0cfc4775383867e44d2477c8ef07194e0699585ea943b06942f342e78f0228720cccd3b012a1b0c39980b904b20b8417391530e0200448e98199269d4afe87d9371257d4dfe3a6936f0e5d4afe0a0836697372e6c34b8a28a3474afc75391a3202545a62db9168a6fb090c907537b87264de6095872ea6ef314c1548b6aa6eb1d3c5ce5373828200d29b8c343068a00d29b7c34926dd245e02b891695270dcc39745a795262adc2d38aa0a6a315ec2b8872ea28b14cc8a24a9195222dd295fd351257d4dbe1a58034a6db13d428a535b863209ea9acc51509ee1c02382c7050a854d2e3028bee96eb2dd49a58bd2a6ab43c41b58343006930266178b63976e128c6044b5f96c61b5c5af5351852609f4759533982960db2990cecf211e0a1c82b52fd8e9e14dc1a5872ea5bb17dc87680350286156a2d9d2fd25ba16ca927d2930c461874107924ea633)) (q (ReplayFast.packedGroup 6 0x140c372851101e5506e399873516e211745eb54198e661cd45e286a31465505e3a68396a82b16442c585bb0ff10ece19e82a90765504e0ff932297031cd45c054118ae620daa07c735071e0e4c106937b1b7205921d7c3c5075d50366ef82c2933700744cd540b80a6030aa04c6cb04b2485a92fc6cb0cb141262fa84330ab1409e92f80349b5f140c6d74da584163692203c533080d3b1e8138ec71d59409e82482870502409a824d01505264122a03c22b192d501639a87630bde1dc2a01c76f05d94ece2fb93b28207012c081540198120fec00853ff80b61562716c5251c594ff628193e8a7f71b2432f53f9899e014c69e53f78bee157a952c52b25494fd604c8315264d4fce1818272a6271c7c98948dd8cce0c0c46e53f184460b0a967c4ed259d481e01f83f50982481c9f7c0f700f5468e18a82c8a1cb0a9c0c783ad077e2ce2831c4f308d5418614291a29ec717d42b0464b8826192a7afc20f0c4d23f647e906121a619a487248fd91fa416c331906291fb199c33290d491af240c09e88fc8d27007c041468f9dfe3d7c0e08f6288e33be47778efb09da08941f9847111ad1a1e347869314be29c43438a6694cb297c505824913fd2966121824516111a3e9f78a6514ba1a3c52c4a658d121a6c53253ef8d2e1a8c3548c388d274fbc620869318754fbe346869f18914fb63528c40a7d70d8c1f753e986361bb274ad3e91d2a05cc0b88ecc9d2b4fa4749818b1d294fa60c4818702de3f4a9f3cb75029d0df613d837d231d4f96016843ea7c7377c1604f5d82de3d729f0c5cf03690c8e16782f506454f7e07587aaa7bb0ea43b053d7851e199c3cc4961890a2582693c4f11a4d479600d93d682fb05f48f253dba44a35028f2c2151ea2479474d53c180ba00d421393c0a7b3194c9e053d7806210fa609c10f18254f563658656a20b083c88240e7824e039a9e9c04d02a94f4660e8bd70b5230ea9e7c4f9080209329e6c24105564f2e19f83a300b20d9a8dec665237a1fb444286aea79332bc22693c7801a004c46853c58d8e0baa9e1c0ff23de01ea9e0c05d04cd4efe13b825e952f2a643c28a96a77b19042308680a777052c8c353b98e52179c2f5840926554ede39687210b154ed655085ab156d2a762db85b11539406639b9018a76743b42ac46118c221f7a9d8c5370b194ebe1d19186a75b0e8c5a152038ec6480a96aca7725a90ace02e82b2a2db01a48ed8127006942a633486652151260e1de8719077e02644c186cd22d94eae63e84f30b0d48c60ff8097022648c297fc1ff036545ee0e981b480e7017c03946fb8f8a4eac97f86fb0e2e1db42f346fb8df60c5427e92ff059200cc8bd84b6a7574a6c05453a9821e019c1088790a74f026418880f2a74b13941fb844aa74712144f9497983f625e24c5c5ef13154e8607f807aa73f10b4365910e8d07250c3c28682a73b10b490446839286352c341539b82d2059c75053998e561c741c9470f867a1c3a6b9cd7300f54e5e36383330e014e4e361938d885a443a9bac67726b546c60fa91b0a56302e49584ccb8d9a332a684c6c91a11430e07d90c299f31b2c67c4d478bde351a9b3c11f19713b763b28edc853b00cc14e5329860e4ca246bc66911ae2d729a5c331065603ca9a2c13525714cf60268082a677016c21e53278226298a987d18b22ce4ae28bcc523026e15148bc918a9b5f0c3c6d752eb85e20bbc19582c8a5bf355c1e982d907d5275e05689d6a58703b407786eca57f025404d84e09db3252476c529d82c216349c3858aa4f305841c9525fa6de4dd2929c71f0e4204c2081c103017d490631e84270cad086e07d821aa3fb0f8c00851e38e561c741c846758cea1cba8e9c4f10a2946063a68680a27314b42989198a26b2a943fa512d83fe466288ac1e703c604846bf50a180b60552603cb132696301a846c0ef20db12e400850698c7e0212205c53508152ff63a7933c8d571aac5fe502385de0bc419682c8a03b097495f5019867e35b25d4c5b717513fce1bf872e85ab0aa416a4f3da0563cfc16890729e73016412f4e9b9ea23a6c8f18e8484c31fcc13087b49e67112460048b1902622c43ab4f2d884e14bc2af4b9d8e962e72792d06920320b4c7964dfda0e242341678f3c8567026c1594da584220ef2548c76315213666672906d1e720b448114ce599ca0b341698f3299cb3c94167901c95234dbc30042b58fe6004415a87e294d337f42f488f589ea189245dc71f264d2266356869514d11e4e18482c48c0314cc89a45e38ee218040f144b58bc612da1a9c0511549077606d934483531ebc38040e7840e0592042c6c30cb1005e00b86c30de61ccc0d485f722761dc43b180e705960ccc02391f105da096c129801125e20b243e29315154a126c8a392eb09e24904179882d23321fcc3c9808b0c4613b4493929d010a27f2073c7330d8617dc3b887630e4a039c10f821d010e1ed40ee87f304c2004496d84f1086649c42af814b0bc509868968261059e1faa0eec32f07c623d400840e78e661dc4391913b01ce0d4c32e41a9802e1b0c39981dd035244ec3b88763096a096419991f105da00449759315261d12d61a9821d0b9a12d428b88250fe61ed454882cf0fd614fe11682c6896b1d8c38d872510660cdc19783e3002220948a3853f038a13ec2c3435383c6) (ReplayFast.packedGroup 6 0x199c3328efb12763c12a26c5171dd9478637a8f02801707e40308009249648a494f800f04e90026004800b23c1512e179830b1dde08a4a24c275239e4652a23c1ed03de511677383871ded4de60949378a88705bc73b54419cee0444a1fc16f1dd550f61c383751dce05d477a543b88f63c0aa1cc113021e122c7758e7703123bfaa1bc2110c4950d61ef8ef4a86705cc77f54318cca3c0aa17c067021a03ca589c77d162550b60f782f910e94d8604882ff24950bf617b82fd1de64d84778485588022152a15c2a31e0535c64868d70a853083c0b254278cce3c0aa12c10f081d27de7788eed1de60ba4166829513ed508e207827aa83f0f9477a48538cc63be466384731ac2214c35753538e5a1c7c64e8c9b0cc2198c9a98efaa46b024491a51b5821e46d4237826aa36b46d408085171dd546d678186f5060a5084a0f91b4a8430a24781541f8cd213b4922929f089a004c5ae4d278992349a8e0c4c91df12b86362870092f71bd4332828915c20244047800b1de23ba44bd83b706260b2c1624ae185ee018c46891c1044608a41658ae11de13a8e33280011d45506e27c806d0cca0a246bd8ef10452435c4bd91f7059a1e7c776881b09923be463689311ced2a560fe81f51e02178477440018002002c54a484780da318c63e86e52836211aa0ecd891ced506e10284ff08ba1892a0ac83b0f4a3584003807aa76b13b47828a0f229e143c62c532187c23bda8f3cf03202b0a0c37b8eeca00b19a41f984ed08a5340668083b09f5b0d948c38fa780b205427d1c52b28293dfe7c68f7990a204f46404f6d9eda3de41668f7e8aef15dc2b7872e9ea305fc0b98f589d3f3d4474f900502ea3e9a7a8d1e702ee06347d14c9f9a220b4464f4f0d97ba1df4784c78515713b1e76382d1059a3c32763cf09059e3eb254eca9d27693ae69b78d1894f7058c4bec74f0b1525d653d897d027625d253dc135026e29ea50ec5f314393ac629285d29d5f0fcc6b04ea78f0a2932752c05d0885055e02d81568f7b1ccc39a801d0f793a8e182828f26651ec604a8b5705dd0f2e39887350e6e1ec41e585950b3a2bba1e5c7b10e621cdc75183ca8f631ccc39887b107961664611824714a91ec639987310e6a16542ce87b09d47166457f4e9b9b4640ac82b82811d9d368e6d1828f05063a9a6d1d01305363aca14bc297202a0a8c7514297852e0a6475c4285850a368c99045dd841617748ef4995827604dc4ca4e8d94b6090273dc283051e3aba721c6231c8603ca639c12d036505f6763817d1d4a31ca0becec7052a0a6c1418eb082d73d4474d817d1cf605ac7464089821a0222a0cc10d010d4abe02d811f02a938c631c8e30a54314ac54d50fd829617dc87e52118d92484278cc263275937d604d80950132025c0518f311e32128c0ca89108d1f37d43474c639c6e318a91ec785129948462fa8433257d45fe21692a496af0064015826492af255c4a345d389462d5c2e9511f8d9a43d2872c7210e5619ea808c0390d6a4fbc44287a69d4b0a3c150829b2021255e7088956897b12f416a4bb38132025c5d94d29a4223cea67bc7212541331e77686491df131ce7528ea298c7352c70a4bdf8aaa1102450c099012e34a2125c8a1049637425ebc5330bd903e636480f8979b1b2432b4bad8d8e25fa5b8c5f5086648f46844b0da55e0bb2584c6cb0872331a57cc2ef020e02f257ac63f04a634220c2c7330e6e061256dc6f707dd2b5e09d8a3c956314043e14a7f8e621cd42e449238bc2447a48fd21d0cf91ec65ed824714791ea65018af9048a29fa34dcbad19ee2ac20c2c2e1048104e634d817f1afa1a6c09c85b10b6e061456b83cb8e661cd439b8bcd146a091c57441858d36060c64a4139830605fc0c281330e621cd439b891f12462bbc09c83cb0eda2b6c0f343cb8e6a1cc439b8aef0e662f6c51e824715ae31ec63583e107ca31fc1e581cf25f2318c8728c72879731dc17c87370e661cd43988aef17b628f41238c6b04820b2c0de876d0ed6079462b82ed031e03ec15380a522fe1ea43d8881f244a0f2c3bf832695af145c6d3491f95ae247a56dc7b318cd2b5e39887370b6204ec09b899294371cc499249b98212136464c4963890a3902490c9d1027a2f4a463c921118e1c4438b93ab01e5169e39b87310e6a2b5c39985a704922f6c4b18c2292471cc439b85ab02762bfa490c7110e2e0814100858a923f1cc439a873715de04d44dc48e5937204ec4c948c78e221c5c034806d0b191a6e34d891f11ca231a48fc7310e6a50645e348e58e661cc439b88e502762bd2472c6a31399231e3988735146616c4521469b8b261a6c2d888c70b261a6c39887370276282a463c5930d361ccc398873711ca1a3435186a5123e2484463813b1411231e388871508ba19ec38b85870a06163410786e50a22231a490c7310e6e04ec586491f8e621cdc09d8ada91cf1b9438048e58b261a6c39987310e6e239409d8b0891cb164c2d8869a918f01a4099876d0e6a1cdc07990fd118d1a6e39987150e221cc439a87170d3623944908bdb123e1a5c35686a917ae2dc4a0d941d17b1239638a87110e621cd438b868d0d461a9434f8bdf124624945b9941f17c51a6e39987150e221cc439a871711ca28dc4738a3d0d361a843448a3b143628e4a0fc45d283b163433d8587041e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e633886790e5d27b61d582c892ab044c087893ba8863baa17ec02f04f5092e17e824b1e0a0c0477889d5060e0f4c77b424b89ee092a46ec34b024e0e1c1de424b85fa0bcc014802f001e092c1648ef105ea0bfc7798ef7285e2902125c02905e6008c17e8031003600bc64e8c9b224a092c13d86758cde19d2125c03107560bf41798117001e04ac29d812f0a6e3b9c9388ee91dfa1bc433086771df6092c3138f0085fb3bbc01183051e0a003c27b82fc90a7003c0b24829a85e51040794577860a15ac33494488ad30a1c9d04565869604ac7f944958a02003c1878c63285d124e1878a6283330c040cc4451821e021a138c8d92321088e1478f0280ef11bc24a8f0312aa3be2007c2231dde003c73b8f030aee3bcc80a800f1cee11dc77582711dfe01dc0b98ee680ef15dc779800f1cee01dc78182231dde036c10686f71dee3bb488b8303044a007c228826e84e315dc779800f1cee125ca0c40778fda20f403b8f03001e39dc1118eef08de125c24684931dfe3bec77c8667252e15942b482711e0115de781800f1cee11dc77582231dde07a414482f7020201dc2378497091a124c77f8efb1df2199c1f993c913da13ac3f68f01107a083c22785691dcd1146330866722063bea03bc00f00ee39da138c20f1dcd01de06d8086801f3c0c1118eef1052003c07e8eeb04023b9c1028f0104063bdc1388efb01fe3bcc07780db00ee15dc782848b182109c6147866708f615ac46e801304e1003e41482231dde0a3c0f4800f1df6199c23d93c9060624ec77b400f84463bbc14788531e0220a40f48c9d1936114477e80931aea01dc2bb8f0512763bdc6e5929f001e3b9c1008eeb030e2d3477a400f8606233c1368661001e29bc6d5445188a235d624585769a930a3c1828ea288a310041118eef051e214c07780ed193a326c4a88837227a19842288ef9007e120403d879f23ee435c77891471a9214cc0d78b2d9bbe0b22414c2231dde0a3c4298f0109ce3bf4414846f09022cb2414c0c910a63c042758efb10521e7c2738efd00f615dc01f848b165b114477c49ed81a6088c777866704e520a68fb80d304463bbc414866104e520a64148f0110a7083c10288529277080c1068853846a3baa414c0ef0bfa139c77e895108024f3c2458d89040e3522358c677091615e4831445189920772207c10101fe3bac23b8e7684670bec49d42238446080477582331cee0dec77a818b081d08ce228822390a6088c78280771ced088e77380ed04664dd477d88531cee05bc0ba8eeb1dea07fc10282031dd235d47808ef7044625e2207cc131dfd08ce06d801d222e3b9c73b82331cee08d60b78ee6846708ac1198ef1046a103c77581ff040605d477483c31dee3bd41d683e51de23bb477982e9059a27b2111c7c10f92499441e86b1044608ac1198eed1de222dc16693188d6309ec9ba86611df63c0c275847b26a5103e2078ee701b620a473b9117009e3bb41bd86b11de920a62078ee708a30804775818706f63bd2207c0ed081e39dc03b816f00f23c14775882903fe08141158ddd1aea3c049ba86611df625e42b584eb0f9220f4228489787ca3baa414ceed05363c0a2bbceff1b1206241008eea80ef3c0c2bb8eeb04023b9c6c4817500ee3bd22bbc18703123bd477f80778dc215dc777807706f63b9a370c4ed09de13a477d8f011dfa122ca0845778cca0a3c18281e90aee3b9c1008eeb01fa3a8c237847b09023bec5968ef88aef0c140b78eeb040a080c7808ef704e61fa498d932880ef05bc77582031dee0814780877909de05d477a815b1b12018441480771e0615dc3708897248a4d4c03a8a2909163bea9a9c56b08a120a61018ef7060e081478084ef03fe3ba404781e9093a20a478186e184063bdc18382051e021de427785770dc21bd498c457781de03b464e8c9b0cc2198c13d837106fa3bec11b857726a550f60068ef108a619846f6541b85b20ce249dc6f506511b760368c6301e635ec1798317061a3bc47778ef3045224ec13780ff0fda20a436e86b728363bf2a19d1171ced508e280824c940b318c5028ef705322906a1e8e7685330a644294a0585f20c1c7798f05022a13dc90e48539dce103e23b8eeb182650ca14cd1ab022a0c2c781838506f63bd4207827b2296013c7768cc706d24bec14c8a051a960e7c52f47c3821a0c2ca11475582221f0a358c2991e0511dea2686b11df611dc7818c6300ce304c77f91ab1df20fcc3aa85172232331c00e837b1dce15a4520827b26b60c2c78288531de5290613c92fb18fa162452047559e0651346098eff1dea1d543588efb235611dc28b8cc702f23b9c88c838b003a1d7452f92fb26b6299c3318f04a89b3c0ca288ef505325132a28cf030a2e3bb414a931987ca3bca558c31915611ac608586b08d27123434991029b5f22f43f6883d0ad24a5a23bceef1e06042c6d78f0508ee3bcc37b8087222e3bb4028828318263bfc246847088ef11dc77d8f030dea0a2408580870a2e11bc24491bd9dda331c8de4daf9dde042c6d78ef308ee3bec358c48d010d11de781828918263bfc8d58ef907e611dc33382f70216445c28b80371dda331c11286b09b5f304c1878c6302160f941f1838d1562019c1c682012232006400d8daf26320592429c6f510a5513e237848108ce0fe477c493b98c6) (q (ReplayFast.packedGroup 6 0x4dfa111d25321ca19ec3948130833b13cc00d819d04462a9473b4223833a01d4773800f193a326c0b78eeb0226146c28a8abf0441067603a819c80030a3c00088ce833b122c246941c81ab473c8c840ab81aa1f4a03ac24b022e00c40938ee9011e067437780751e0a0c3c18d831506323bcc77b8ef11dde103c1d680630156088c77d87971e021fdc77e8dd109ce47aa111c19d00ea3c1418c8eef04460c5477882290496006c06e830f1de60934a13826e849b0a1ca194223833a01d478283191dde018c0938ee906363bdc18a8ef1075a0c3c779840f0dde03c4047824b022e00c43f2929f23ea2d6c92540ab833a01d478283191dde0c547788229061e3bcc207831b1dee03c40938ee9025604a41258c9d193619845f68efb1e060a246ba80ab04dd01d60ce83cd1de60c241858ef11dde1abc3f280750cc2435c8f382231ced01d635787e5033a0f34779830b1dde018c0938ee906123bc411486ef011e092c52092f5049a3bec5ae91e700ea39da126c19d079a3bcc1858eef024e3ba41868ef706123bc41d68129078603c4018824d0afa3c0478187790cca2d82357c1271dd206741e68ef3061a3bdc1848ef1075a0c2c77782290dde03c41258117006249948fa82b703421adc53743cd833a03c409581290062327464d86af1dde0f3477d867902c209321e6c117024e3ba40ce86af1dde0c5c77b83111de20eb4377840f011e092c42a8e7700be13b43ef87d10342173c98d831f06f60f343bc83ed220e3c0246ec2a11e0521560ce80dd16411abea10840f0dde06740938ee9011e092c3578f0109de215473b943108ee3bac031840f258a489491a8ef10626291477b48558dde049c774808f049625ec377819d01e2003c402846f150e3c0c2bc84831dfd20166a48f028d5f103c1258031003600bc40284ed09d2290477d8efd0cc2160c4e393a310aa11bc77c8e771e061bd463691bd0f4a489443783250d5e0b2c471480580c6103c37781271dd2023c12592c5244a201477b88dd1cee11dc7758a45a3c2350246ec6ef024e3ba4047824b033a03c401888dd12f73bec33488ce91bb160c12684650cc211bc9994805881e25ec78146ef833a03c406e81271dd204ac12580230052031406881f703d607d47808eeb1dee283c23b8d4f062e3c1473b8ef31dde0a1c10c8efb259e11bc23c84751dfe3be49b685750992328c7af4219801e1b74781419d804600a4007821901e621144028efb033a3c140148023001e086407980310dde13bc7808583138e14142888dd88ddf049c77481eb11ba3bbc0ce8f052862237477781271dd2023c12580290046003c10c80f301ea1bbc4674805833a3c1437780290046003c10c80f301ea237477781271dd2092c33484ed100906760148023001e0864079819d1dee04ac0948031193a326c9c486ed0cc22fb477d8a451dfa143c25b4a458dde00a4011800f043203cc07a88dd1dde049c774824b09ca201640281eb108b044c7754805811e233a377c0290432237477783c594c63c0a10cc19d1dee2374777821928423bcc8f38e77051650d210cc3c504323bc427180df033a3bdc46e8eef024e3ba4125802909e6183c27a8efb1e0a3c0433481f724690f160ce8ef711ba3bbc093812b0c2a13d427885ed078a3ba42788efd09ea3c042e884f31e0a19fc77784f31df619a452243c586ee3bd41468f028433049c77483c503ee08621e2c4f1024e3ba4047824b09c6237477780630fbe1f4408b802f1dfa0b241d58dd1043313d4780419d824e3ba40948117005e0f140ce86ef0fa2086428184fd100a3c0210cc6ef0fa2067430a81271dd20f1446e8eef025604a4014802f193a326c422866117da3bec7818a63043235d60fa824b022e00c41d6923516b706842728a6f8b9e49c477e4a63801e0a241478ef3285e39da422c6f10339201677e8dd1075a08623fcd271096e17c42f347f7a3e6508a3cbc58328451bbe0188129025606740938ee903ea023c12588dd1dde018c30a87df0052008c00784e301e61fdc78088050fd20f140178797021e3bcc73b828706521bcc377866121ae08623fbcc9d193613ac77d8bed28721fe230ac0230052003c07a8a62833b049c77481f5078a04a408b8023005200bc0078f050fee03d407984f309ea13c477d8f011dfa1de42e8819d108a22b410cca131de1067627a8f0109e23bf42e880c90fa220bc0ce8615037a086489f8eea8fef3c143fb81271dd2023c12581f511ba3bbc0318a41258a2364a1883c511ba3bbc0948127005e284c8c88ef0948304a409384ef09da13a47808efb1dfa15f49e747f78e9a198478281271dd207d41e288dd1dde018c047812b0252092c08b8031003600bc64e8c9b0e5e18ec5098ef1078608a41d687f7116e0adc16586b71dfa29043ef92350fa2068413185cf1dda29dc1228f010ef22d6a520c129024e00c40118029001e138c27784ed096e3c0477d85050afa271a3fbc08f0496045c3fb92650fa24bd40d084ed09d2173c77d91471df9284e1de82c891bb049c774808f025604a41258c9d19360e1c1bd8ef71dea07d45208efb00ca0bf433a8f0511ba27542768ef1075a284c462d2c501ab03544624a1393aa3bc400d80230052003c07a80f3222e13c473b8efd28561adc5094a41825204ac64e8c9b07161cbc017867104f5) (ReplayFast.packedGroup 6 0x19941848ef121ae1fa4417931b061a3bdc062807f8012003c0b285630b063c043bc91a7114a02041d585cf00fd031607e8eeb081e3bcc7738175283d02ae00780f518c6103c77984931e0a1edc0798efb09e201dc1fb8efc80ff4664774407788f6358203ac00f00d61e949128c6301e6487418c8ef31e0a103c1508232804704542494009833a3bec0558ee9001213ac2728f0112be3bf2004c0751dce008c014800f00123c0406280771e0a140c1e6407780ea3b9c00d815d1de601dc775816f229639da03bc0c500123c040ae8ef301aa01d4773807f1dde01dc125819d1df619a400581f282bb067477d807f1dde19a40048f01018a01dc06a80751dce092c0118029284206840f68c7d1dd5031606a807f1dde067477d80751dce092c0dd80c5049a3c14334800b1dee0c341898ef31de2508486b87ed107a374c8028efd21fe3be2062c0d500fe3bbc0ce8efb00ea3b9c08b80c5081e3bcc187830902ba3c1477887c70cd209c2126c0d500ea3b9c125811706360c5477b8ef103f22b020ddc0d500123c040558ee900ea3b9c12581170bc23bf404981bb049a3c1418d8ef703f248a2126c1bb01563ba40048f010bc23bf42e780d500fe3bbc0ce8efb00ea3b9c1258669001612bc77b86b706263bc20ddc0d500123c0403a8ee7022e03142078ef3061e0c240ae8f051de21f049a3857681ab01fc77780091e02067477d800f0ac6035420780771de603c418783090c3e3c147788669232225642bb40d580ea3b9c2b180091e02008c01480d503da3bac63e80f11a9903560ce8efb0ac601fc77780091e0203541268f050376140ca13824b00fe3bbc01483c5119d093606a807f1dde002478080ab1dd2067477d824b004619a412688cf2842127c779424d80123c040558ee9004600a400780931dfa13ec2f0914301e503560048f0101563ba400780f101aa024c13a8efc81ab035477980dd00fe3bbc03a8ee700c2092c00d924b253e15f478283151de2093445e457d833a3bec1258669284209ca06ac07f1dde067477d80751dce0184125830f06123c14778866901221efc8c8407f80123c0406a83111de20c64782809104960c2c779840f00ea3b9c03083171dee07e424e807f0aee03c408b800f163e48a22bbc0ab1dd2067477d85cf0bc222b477e43c38a06353217ec4fb124509d62f0861e81ab002478080751dce008c014800f18fa13d477580f3021e510a03bc0230052003c07a8790801300247778077062e01d477381fb033a3bec2b580ab1dd2092c08b80d52452024477883b713a9035601780d480ef0024777802f00ee103c779830b01ab0bf4330827a80ef3bdc03b819d1df6045c03a8ee712f248b40048eef03f615ac0558ee9025a0184125922926c23bc418881bb1e0a34643bc892a80ef067477d811700ea3b9c4bc87c9107a48b40048eef03f615ac030824b00ee48a49b0943c80ef02ac774812f193a326c2078ef306160df433082fc801301dc779819d1df609d4782866901aa01d477381fb0ad6092c08b82fd001248a206ac19d1df601d4773811706123bc406a897884eb01dc77980751dce07ec0ce8efb0ad6092c08b830f0c2a06ec91441f387c63bda0ddc0ab1dd200c4017809101263bc40f98efc80ef01d477381fb033a3bec030824b0036103c13a8e7708ee3bac1e18f05037612740b9883d1dfe01dc55241bb805e024477881bb23450f0e20780751dce07ec0ce8efb0ad6092c3349421034106ee0558ee9033a3bec03a8ee7022e0eac1db8ef712f206ec63a4275881e01d477381fb033a3bec2b5824b050e088ea1381a083e713f416481b124e1068665793c708a502ae0ce8efb00ea3b9c030824b011e07cc1118eef04ea3bcc055840f0cc20684780856b09d6127441e935308a611bc00983f311a23be414383531ced06860d08ef7005209d401180ab044601d40c79253033a3bec1e184e51dfa4ed434043c3811e088c77780751dce07cc13a8ef3081e02ac330824b2842233a0d0c27503423bca13ac2751e0a01d477380230052003c187882904ea13dc78240ab84ea3c1427b800f04ea3c1477980ab0052008c3d780f2834302ac207802f03420f0c31389ed1de1068603a8ee7004600a4007857c8157103c13a8f0500ea3b9c0f9819d1df6045c007831b062a3bdc77883ad01560f0c0d084eb0b9e236c78042758aee3bcc20782748aef1abc078819d1df6088c777866900ea3b9c0f98117001e0c241868ef11dee08a4a2583ad0aee158c4518f010fca47d493081a08d5f067477d82231dde19a417e8275833a3bec27680751dce07cc125808f00c2127441e92c511b2088c7778669119e09d4a108013044a3bcc2268eed08de01e44198e7685fb067477d80751dce045c0118029001e03d407984f509e23c0463c8efc844700bc11182fd081e49f477942fd831e1abc17e8311062e3bc41e18ef685fb088c17e46af833a3bec03a80230052003c27184ed09d63c14780831901e60d2c098853b0a6e450a313c0751dce023c0f9824b00c24da21e1c0751dce023c0f9824b00c22312111c18f033a01d477380230052003c1118319078615f627183cd92aa03ca1e1c075033a063c11183190c2a19bc77381f3011e3bec030824b022e00c400d80230052003c64e8c9b0fbe44dc4bc91951e02158c28186270a76))) (q (ReplayFast.packedGroup 6 0x1b400786e11e0a009c78084e71dfa122c91989510dca146a013c6e11e0a001c77380031df6019c2b9848b1276211c6d5400780063bec03680671cee000403a8eef050e00240078c9d193605942c085790b063bfc78084ef09ce3c1477e8f0318c610049198483062a3bc445e91f70f3e15a463680371df24dbc4c0862080070024007800701a2000a003c0671cee000420780751dde0bdc1439427064a3c0a001c0031512000c034802709ca13ac77e80071e01009e00080751dde0bdc0338e77050e103c111400789ea019c73b800f2466001c237847523821452003c00100ea3bbc17b80671cee0a1c20792cf1e0a3c0c18a86671de2435c3f691f7107a1e7c22780070ad1000e00080751dde0bdc0338e77050e103c77381751dea009c3308f0308f60c9445f84eb1dfa3c0449d808126420a1c9f987e923ee44dc3cf915f000615a2040c56322420bf42ed81e52211009e00080751dde0bdc0338e77050e103c0138f050cd213b449f88ce804f3b9c00080751dde0bdc0338e77050e003c78184f70cce11ec49f88bf11723bf4780893b004e3bc486b91f70f3e31b46c48ef90922495a013d3f50dd6009c48d850b265501d6062800100ce39dc03a88dd06323c148f082f306323c141888ef1062e3bdc04080f1081e03548e28091081e019c73b805f001e1fc4415883f10ea1b7c0fe81f5078e3c047748623056e257c2e7801311663bf206ac2f306323c140338e77081e13b477d84851e063be4055c7a318d902060338e77081e11bc35b8efd1a4e3be401f807b0f4a48948f0832880eb03141888ef106323c14000840f00ce39dc78182a10dea01d4776893301021adc4018efd2446349c6368ef880eb000406283191e0a3c0c0338e77054201ac2078009045601d41598ef918da02ac3d24075845600040338e77054203141888ef106323c1407880e300d6002477e86b700ea31b477c805d006a0fe477d847b1445031600080671cee035477d88dd01890356035800f09e6318c07940c580ce39dca1d806b1e06000420780671cee003c63180f309ee3c14a0a80aba44a08ca040c2f50529000677980011e0501fe184941a8003019c73b800f18c6000403f8eef00d606ec2798efb0cc6008c782407f8002318c00786650cce3c1477d830f126d00060338e77000201ac777828f11da0004036806b00d233dc3a6839300d23b9c03381991ced00060338e7700020a3c1518eef1dea068444b400185323c1463180671cee003c1e680c51dde19fc18280ab268203cc7788081061a024486b8ef70fd24a7c98d882f01aa01fc7738d8903f21b8400040d580ce39dc24084831df23bfc65086e11b963c02062c2991e0a318c007921d09c60f4477d84f109ea281477e8f0100ce39dc1fb807710724c6c049847b03e64924062838701a90f461858c63001e1eda1e6cc6300ce39dc00783d11dde06ec1858de51dda11dc22683cc88ef019c73b8009001e327464d80c506f63bd40b2818d0e9e3bfc2b88471a31e09ea226c0671cee00f464584f11df90f4614c8f0518c6019c73b800f060a02ac9a080f31de2020418690d71dee1fa48fb931b105e1e7c1e88efb09da0c921e8c0671cee513c0338e7700f600fc03f8ef91b120fe4243846681570c1463180671cee003c07884e301560c941e6c7b71df50c9623d87988157019c73b80ab10762364139429998c60f320ccc3e5287d019e03383d11de5019e08783250cc20a6477d81991e0a3c0c63180670012003c27b91ab01e63be418c831508e60fcc7778ef118260a2486b8eff0fda36bc41e8ee71512113a192c10f05323bec78183251dde199c0cc8f0518c6019c004800f07a23bcc14484f7235603cc77c831508e63bc460990d71dfe1fb46d7883d1dce2a2494b43d183323c146318067079b003c01143c580a2445a192c1991e0a50949ad4299821e066478284951de614047818c6308ee3bac033800f01e60bcc18c831506363bbc7788ef7051208a4138866104de4a7c40183d112623bb20cccf030332198433182711df50a56166832484e3043c34941999e064aac8d58c131dfe066477782711dda0a0c2384271a5563bec2768f0323563be423983f3089a20ec46c845103323bbc0878067001e46d477982711de2479c86b4271a6820c2416c850906710666138893f08a24aac77d84ed1e0646ac77c847307e6113441e810f00ca318c23b8eeb001e37b47788301288e12742078ef3243a0c2c6f2850904f6066467c833884e34aac3678c6300ce002433f8271009e08ac01a864104eb1d3433d42718d9e4aac33f84511df613b478191ab1df211cc1f9844d248a043c03284771dd6019c0078eed25f6066414c93a71de6142420786f5052a23c4a2382fb2495066678191ab198e3bb422892ab1df613b477c847307e6113441a9265021e318c0078ef113ee089c90e830b09e2142477e833905960662126c00910a5092e0278aa4846b07c477541f383f607f4a2241bb801e48740888eeb0343061c77a837b0469067601e80f5031201ec775829302223bca0aec1650ae215ec54940d5a63a3bda040ce77081e3bcc07a8009001e03c4187830b06123c147778ef10cca0a3c86b87ed107a020477d847b00ee367c1fb83f30ac63bf477c8165099236242488514810339dc2078ef306163bbc147830f1e0a) (q (ReplayFast.packedGroup 6 0x1efe31d8a9a86b70cf41ad431787220e4c18b84708f6f3ff47de816f1d651bbe19f934287a301941e846df80ce19f236ed16507d50a3612082650d8e4c1213fc28d04fd1afe2ba80e681d3140c36e821103c6079c37786bf0dbe4ff4287809701d2459439987310e6a1cdc090837521424f4c6bf851102fa17342d985db1c751b7e37786bf0dba078c0f387030dbe1dc23ceca710f331df453947978efe29d23c8c75126491bbe36e81e70dba0c6c28186ed244e1be491046e18a064e2236fc6f918b11b762f992928d7f0844507809703c617cc46d46af8e560d2c1a490df24111a9e5c9864522c200740a7469588564fea349c6891a691a464be90f302c2365214cc4fb0531187e0d981b9041617922edc5db0c3e28b2334c09d1d8e3eac1698fc08c9702741678f248c5f2d242324627803a00bc0a84625805e00cc96c80f90881187e51585db0822287a30ac3631afd176e50c8a2a8aff0414060457788ea15da2bec4e71b0915de64293a48adb049498444c5867e406458244af8d8e501224fccdd04b20352229c12103fe06d2226c105019b014c05e406b8bde17d4066844d08a6127c03584a3183616f45f8406b8bea0334229806b0bde352c60085bb09264b6c61a8217174a4a046098e9c893f2f042de8bae88a7033403585530bea17bc2b1861d093e2ec45e08bb70bfe114c5728135074e3e141cd8a30893f17bc2b1861d089a03340358553093e12bc25184c5186a17fc875886d042e1f6c99293af10a204d48c58f9501522daa262c5c1171617fc22983a715ba28a409a9200895f4d8c60d449f8ac611bc24acd4b0b95124e89f88e888a70e948c3444d819a01ac2f78593185e305c62985bd17fe085c2ff862f10e62194969818f032a2a045b240cd8ea23e242f785f5019a1e145b140cd8ea201ac2a885530bea17bc3b780cd0f0a4c945c5844d275e2c041cf813508a6309452b8477848e1a8c4fc4453a71a4b6c6148f97089f1a5c52b444d8c6218d49048c24819b17d406684358f0a2eda066c5510aa6164c3c280cc881f0a9c6ab8b54819b1d44992840f184a430461480cd0e761a5431c8ab90146131442688491156221c3ab86bf07320aa45aa8a5707120e7458040cd881e30944a68943086a2c0419990c118521cec34a8639019a22a43ab839d14ad03363b7884b019a131435f809d054e0bb221ac259030101ae4f18c810bea26c42f789c90946274c2a885930b8216f44d589c10a4a17fc875806b0f0e219c20989e710c2276c860856d13bd103e35084130c6a440432541818ede0604698836a852f301c61a428d9d360a3414b400980121a4420786a10d2a30e2207c691081e310213fce9b052e0a2c13f8eac881f191c3488c3e87a33abc276879c879b00bc00d8262878f17d49ab4345868a419c81e82811dc90d1673d8ebb0536405a192ca811aae0f4c0938ded072d0c4621a926c860b18ec99642fda7964eb217dc33f06ca346412b8161006902be32080ae856f091c78f42a388ba473214cc3fb24e10a5614a81370276264214ac9b7026a2bb211ad1bb046a16c42db8bc2849b13c426784b88317062c7a84235a3762fd48dd85ab178d08ce1059198806f34e401b82331eb2060c749423382ee05b47424223a27e189210cc71f0e5a0e420fcc73323f107ce076827a83770bec46941a186660f9a035c4a3148e38b2001c06b0005067674a8e9e833314ac8244181884e10e42ab935481b30d140a08d2281ab1b2c32e40c5831e330a05dce51264902d64ce8c24810305344f5800680eb095c0a6836a80db042405d40698bee02d421a84e080cf1cac38e838e806f06040bc818d0d4d009e18d8db4801f041c02a80bf21ea49a2006c12122f5002e26792cb1a7900266cd8d5925162e82003c34106d5000e1158d708003000c77389550001000e0008115049a000c77d85791dfe019c73b80010226062477540039de6001c77782f700ce39dc143824d0ac600243cf91ed23ee000ca13826f0026113a001c0090f3e3bcc0038eef05ee09342b180671cee11e477f94270aea000c780400980ce39dc77980071dde0a1c1268563000203d406c80d70012327464d874f00163c042bf85751dfe11e40ce807b1dda00fc01b91311ae23be2005c2f700ce39dc143800109d6002c0f888448017000407a8222800f00040338e7703422112001c4eb23da000407a80671cee017c229800d022608d443a4001800e000c77d806d000201d477782f700ce39dc143840f00be003c279800b1e06318c07983151de20244013924b246a488c3308c6d0c423be2013c00b00063bec03684f3001e318c079831b004d002e781800b1dfa3c140018efb09e6001c00080751dde0bdc0338e77050e103c02f800f0dba009c65587ff0465009e77b84f3001e07e40fe8ee71e02160c312400b9e0a001c0018efb000201d477782f700ce39dc143840f004e3bdc00593cf12a211bc2458f031b123a8c2c181fd1e01002e03a80031df6000478280271dee001c77780671cee103c330800b08de201454a9146801701d40018efb00023c140138ef7000e3bbc17b80671cee0a1c20788370ac6002c77385790b063bfc78081fd1e06120c751403780ce39dc0c683731de9009e0018efb09e6001c0338e77000201d477782870431001e0338e77000e362427180031df6) (ReplayFast.packedGroup 6 0x2c063418b0090971a0c42549a38d06268a472c68311c92676341899c92f31a0c4bc48398d0620e23f8c6830fe120fe341883e908b1a0c42246af8d061aba24fc683093d1896341862485f71a0c17d456d8d0615b2222c683088918b6341862c8d231a0c34841818d060602262c68309891b7634186dc998f1a0c9194cb38d0635c2159c6830565008e3418022804f1a0c0134caf8d064dfa655c68319b932a63418e4299471a0c9e04ca18d064eca64ec68327e9165e341859699371a0c9a54c8f8d064c9a645c6832461321634193aa95231a0c5484c7d8d064072377c6830ddd2b0e3418ac298eb1a0c96e4c738d064dc2629c68326a9313e341936e8a0b1a0c2824c498d06476a07cc68301f12c563418b14988f1a0c86f4c418d064d0214ec683053930fe3418d7a98731a0c6544c2b8d0631f2507c683141d3096341916498431a0c87d40f38d0603ca01ac6830069306e34190ec982f039c1c84bd5906e1a12367c6cf1965065e0cb8bd485ab0b5471c4b918d9a02e417742d585aa22025b9c6a30d12288250fc697143d27b6061904300a6157a4b5cb7312d62e422cfc59f13d930463418c2119f60af429c4c05a25a079a5ffc4230fa522de02182d1044e029496488b697fb1a0c0a3937296db09dc5b64bf1823e05925efd37902c92f2612c82f0978f1b145c14b7f96fe0daa5e1c14b19a21cb49fb4bc182963344396855a976309f46374baf8d8a38225d4c16f02ce316a5d0cf731d060a047b44b9982a20daa5c7c36303a92e260ec9204970b17bc69245478a42151a5bfc72d0abd2df605c8b7b8d9a0bc25bbc14b27ee2d96396836696c31b1c7044b5d843e39e25adcc61024e081c6734a678efa01aa345c68b14ce30ec3528b9894cf1a643468b908d17289c52f868b14cd1e663c18798969f1b2421985f5247d29760978e048ac317dc2b049c38e3a1c7c2e08cea8f5318fc11586588d831df4360469b8d361ea24dfc9c3137e182c4e94a25812e30aa356c735038a399a16ac7fd05a91a7634e8a25251a2e3c3568a5c8d3b1a745d093ed14e11a7634e928d0d3e289a203c4f9080e20da59dc2cd1e412cbe9f593ae92e71df44b94b218e9e163490a87250e5a2c0258fd10f0ece35a2582d0ed0abd2c065fe902695db31143bf8c4095bb0194276924689cb13947ed84e71fb9139627584e51fc52b560fa91b1075a20848fa819e95a31e0c5974ac18ec61cbc29cc53b0a7200d255fc76725e20bb251fc5990b5228fa559d25510692a6e26f8c98952b15540a94a938e524ba440d85e49087210c134838e951313f425b4a8781324ad21dac209076a31ca537c0ff054247bc6364a6381b603bc28d4a4795663092522c6030bfe2df2520d1890ead234605488d0945b433483d86b7218d26ae4d59122945722ac5068245048e2a12511c5330b1528760008f7d059e3e0250ccbe70b5630d2502cf2b208e0b3c82049f7841a08041f441df93ee077a4fcc1df03ce17cc69049f7a37e233a048c09105ea492a3f4c1150a35167e2b191690b3e2e22369c6d30fd112a625493492749268e36589a319f2437a4f6d16916f616d45fa49e7a0921ca468449df842e16ac8bc49db8372477c8b9812f006203bc233859093ab082c8ef48b191624ae24e2d0c3246e49624ddc4f70a3526de00c93e4936326e417849a39346195a4cac995137604d4578413182c204c24d5d3872429268e66e825b0cbd267667c933491cb038c9b788e493232b544d1813d1675055e8a9815691cb1d3c8fd8eb8826f239409b813515dd26067b2939b1f5125ee639916b03650ade19e82b692f31cac1a5933492b316c45d44955986216ac5f14943966e267c09e8ad086070c0c17f903e927f29d449dc78114a90d6e2a58e1f06b524de2488621242924ce39087190e4e1cb459649318c3e17aa495c7811801248e6038c1a8fe3044c3f8406b8bee01aa192c34b0649246e39a92a0864703ec19148ad8e5222b210dc1f50435229614388a489531394254486d891621b23f2c1150fc923c63669202815f1d2c057488d85ba223244ec5f5113909868f88260846308c49ec48ed86664f12471c03927dd23763a593bc91b313f495448d38b763452355c7510d55011e363804691a317bc66c444d83ae1132229c1cd08a5233e10391ca918b1c6c39186e70d0214043b1914727d2004214ec02d053923068a992ba917f1b1c8d748bb86964dea45cc6c7204522ce281924e915b14e445d48ab86a22302452c31f1b99225e07f8c8e856b1d9415a48738e6e4e0a300c7630c011aae39c86aa90e30d245a746a18d423012201c3f90806157a436c4f311d121865bb8b850c0a2dfa42ac24104ca08b4a014853890a2712426c10524cd212e02c91829093053c0a9805b1a8d211e170800e908b016401a814f1afe099c21393b289a3015c1fd84d1087d20fe1048d7a907711cc757477983fa1de443848398292050c222482f8d8e2e02415d1270e3e4632414c6c706660a3402348058bee4a92111c205044508f613b823c8fff11743a5852b0b0d1fde366913a8fe313dc01346d588664302369c6d318921b5c62746d38da61b5462347e9989a31543688c528fcb13dc608412d868e04b497f47df8e96163230dc61b14391f6e2d88bc88fa717d42ac47c980b62f7a334c6691d8e3c2a3e3cb751fd9)))) (q (q (ReplayFast.packedGroup 6 0xd0c46d831118e52f6694384989787145c56d4a5d8ede1d9c397812314b929362fb8a4c834b036c0d24a3b82962f0c9fb825d1d45273e1708d5e8fff16ec3ff483197b21a8c51d441d8f06273a00ac01510621072778d31f05460c640c84af38b5216645794eef8b76344a67dc42d25c9291e3b28cfa90d721ac52341af835e165c2f4872d1b49165e0d785ea835b00c400d859718920aec0d680f29ddb1c943b84eeb8b16121c2c84b99988e4822526c14b0d751a5e40d8d2709310d3e0d8834e8d131a243a886971499293e0198031003e098c5cc43b5876a08240ac8366949b293c5264ee986ca0db40a38c729dcf2ff463983668ef313bc3bc4db586ca0d9c1e68fa6954736d43f8c3e70fe20fba3a5c77d15450a8e3a582a29d8f028c7904ebb82a63daa75cc6c5280918a631482ea9d5f04141764e9f9d3e4d62751c25518352e0e3668b829d3f04241764cf78e6a33da74ec4a31d370aa40518f3085cf0b9c5144e938efa3a163c28a569d07047ca144dd58ea2172a6e8c42517992d6e6f68b5a98f3048c0a84c5980aa01640f34c518c7647341fc8c5097a314dc44c4a5b884e296a5e4cc1b0ab116de2d885b717a1049609290a0801f003c3c84bc58d962f225cdc03317352676365899c977f03b406d8338815f1c7439587230e521ccc18b811f02ca03b410680ae973700c400f91ad0d96113a5b6c0dd19312d6e13d830b05d52b1639d8ac496030c2c548c115067128fe06e80f10a3128ce51f8a3294b718ec21c8dd0944709e437649cd8a32044c6ea89b51baa45d428c49bb98b226ea4d8c9b10cbd1ea66ec80108bf74a942dd85ef2341113e6318c471956195a007c00f0efa1e142278c28816b09ec9ad8bbe815f18fc13d8066801f02d40578c630d86443c9738421001e09542fd8bfd275d17ee3a680b5015e142c63186af0e6618ec361910f08624b9c007825515824e4c2fd85090d86443c2888e0911ce0f6ca00400f816a02bc4e686c3221e1084218850925ce4e4c63186af0e66144447383db043a30241f58cc907d2003c12f8b7525ee18543d48d5703be505a4e6c0b50c76273405786c3221e10c428492e70e9a4e4c3a8850b18c61abc28888e719320f6c52d825f14461ea4151823494b71b0c9cb833319f228dc50982ec94471b0c887851119324e4c0a9843125ce1d3412f87a9239a505c22e848716b6446c34785de939b1d3437282790cf922663a7929c8c734cac05446298c520bb21fec72b07f91196395846487fb1c741fe44c5984218f4377446594b6196221ed3970fe206821fec39307221ea49c543858c7a26aa109c50f0a0e03ca057c0af0efa22645cd40af816a1d4486092e700ba18ec3a686610d86318c0578213070a49046288c4f04ee442c7028dd1006a18745f9922b2802208c08b882708ca0e1c4038c790f950e1610990c125ce01743a686c30e66318c21e83fd22a6170c0e283f9239a442c4128d69098a0e041b881a114b5084e86092e70866170c0e2910b104a13546a940afa1824b9c02e863b0e9a1b0c3998c631446084c05792410a5632bca0083db184a239c087810904c102be3a68733087a0ff42e688dd015e11841c285868427430497384330b9a16cc109824b1049084e63190c125ce01742128c4f0e6618ec548874d14461b0c97e8b0100064bb45b688b31aae1b94109850f01e5174e31c85d28b4b16944e68bc49cf7442c24c4c75a2c24bf251cc41f18e91a5e2d4869727a11a2634486a3149e16a451c4e798066007c1314a3789ee1bf42888a2507d51a5e34b8a36983b1e146144a4d983a2932601c52b0b21291e5238c0289f7262c27d8a7a9cef4d9c1c64c1d8d2e3072310c5bb0a564a9431090f2834b08742f981a52221186e299861a96e708741f44a1f8ab612442af46a18d422dcc3508a1e9ca30cfc1d193ad279a0e3a53dc52d0bde24c409085ea94471b8c231867a8b13348c1c9421382c60f6c362874d14f6288c9db85890a6e43dc10c8397037219dc10983e50e01239e6318c2511ce03ca34dc7850d35390e3a6838f072209e40af9140816b1df405a4e1f8e6a1cbc3b4855a9c0b1cd43b1852d0e5d376690d8260816b1e1405a4dd39b9a00d26e8c735183632ba6bdc5090a2203ca519ca330b3a28d214ec01f0539348e19f837702ca047c1b348db829a35ea3efc2eb1a460bb2337c7290ce216421c2c6770cde1f7c0b183850c02236a6e6d3ff0ab536d63b787009b5f1ca42c091808fb716943ed4dab8b4a16dc5fb462f89e618ba6cfc21101e5366e15490709b2b0d1c1e99239150136261d193ba939f1e144e74d859f5a189c0b08b209af7051401a4d7587a60fa236fc7290cf90c363a6830d061e1b7a6b8c0e7072d356613b91809a9f047c1c948bb91764e3a6a4c3db01e5350629a862c939734c44e54d398a464d9495c4d358d8a480a698c77d25c52de643086030c162de2692c0b90bf2078a691c05504c934566ef82c6971b45cc1cb46cf86aa203c44486cf272d22c609a88b0943f287c5c64cfb905e009267bc52b0c5933ae1548cb48a63157c5bf85310a5e095c128803499cf468c1764cdd9e1e3ebc1688fc299b30cf49854cd1a2620992602cc0503c92c162e48e66820f041c06046838d062c12543c683150d28963418a2496431a0c5904ac18d062b0229cc6830a71) (q (ReplayFast.packedGroup 6 0x29b23e9c98102f63d7223eced9129211f476b45c58efa24ea2abcb9d1a8200d226ac97312e10ea623183a884fb39f413e8e7e87530c74079418183022b9a0d3cea714bd001e1d481a7049644bc552808722b6001c00d821f021a27e41f543a9834e13541d487d30b8a155c5bb47d3a7ba13523a3c4d7242502be31d80ae89ab135499245b59dc642cc0c3900e8b130e8c9e6858889ab069c3e985cb0752135463e874689ab13540d387d30b96171443083a921fa052c99c85b506ce21043938bac8fa74f743e948618bee17e421d47d389aa069c430801716ca052c5e087d30ab52d960d3801709aa071421d8825175d218626a81a70bee17e400b843a89ab13540d385cb07522ddc2e244d5834e4f7400b83a3087a4eb426a93cd1cf2162423444d5834e0e8c9ee8b77038a13520d3c3a3034d1f4e392852f00ba2f1c21f41a79eca069a2d1c0e70719155e8bb87610e4215541b343c7a35237941f342e3a4d246ca13ac49307dd069e9d685a3034e0f1c2e58495104a2f1c13a82e31082354c2ab93ae85c7168c0d383c70b961254412827505c6430473c89c709a90f1e3b085a3034e1cdc8bb871b0e420f1c1b385530ee21bfc2498ba285c72d94171814d06c2095405791590e3e306ca0780e31bb9168e13a859f973e3da224ac5a30b3d09d613a93ac87131adc1f6427584ea48140d08203121d09d613a825704a209640d38495071114c68748b9717290b8e9ee868b05c50e269ee868b05c6144c2118b6f0e890b8e6a382e30b462de2171c59f10c21874873427585c6069c1c4833304e90e260d3825104ae026c3a283fb18361f4c2e5838917461d9c1f382030ede14c23e9cd470fa612e489f83ee8e8b31cc7c242758656026c320883719aa09d2171c2e3087b10f490242e385c609443a281a69377108c5b788da8e8b144c4b089bb1d6d0b8e17181a717921d9c3b783e707de080c298c25704a21cdc11080d70c8214c460d83610ab21cbc3a285ca97930b8c12b825117910e260d385cb17461d141f386b7227e080c61c82ed25820e2469d4bc9834e3cb42898ba30bea4afc2e58bc885c709440d3833305c63a4428987e512c23ade2118b6f21ca3e12748c1a724d2138428945a3a2d2168a5b2cb650ab913862fa84e097d317445f441799d6e3acc0bc8e90831b063482981771f7906360c681751f7d28c651886650cce42aa518d04f0cc64162517ca31145d3b9618a82c097470ea41f74acd91da468c9cb41a7834e4eb2538d00f159a3b8a527c32f07be0b0c1dd446b80b611020d3c24b1dca3c142e293dd038a2e8c4128a71034e0d7c23584d59db2272a235c9c709e611ac8608a4e834f01740d38d53121e13540ee4a719e0a2e8c53886c31f2929c67728a711e0a17149ee81c5104a3824487820303ba13547ca91e317993e5619f8db49e0b3b945d1833304a2095c21e83a90b9207144128b611282243c35b940303fe2a041644ee5a75e0d8c53885c5033910f6708843c9dbf132c8e94ec180b244c4397884b0c7a098a514ca290efa289a5c5c4cb258d29ae5358a6c834f069c2204a6b8f0629aa5bcd0631db12b360b78fea954f1e0c3be8acc945b455455346b781ba03b411044758d6e28b423a8f0494e30cfc7a847978f2e29c2522c2d926051fa627987e88b130cfc3a6838f07b60cfc3a6858890c32de44308a4517152e5e9488b9684c309841f346b79dbe3b0435b8ee49daf252476b42e999360ba2782d0dd21a61adc84045b58aaa108c78245a38b6a168c5fa4f65a25e092c1b64e5d8866144a5cfc0f1173d2e1e7b28b86973f037c89f8e5c87131cdc450834107122e7c320c72b0c82190c7c2c8db06cd3dce51784a314912e8e1d193250b8a1d825cbcb9717453da63f48d4507dd3d963c08ba29ebf044c28c4f5186ca0d9c02c91128ce319c41c94f31a156416433390b69e5b44fc6a24b9f8a9a1cba5cacb95173d2bce3b18af295eb32ac6278db894631df4518468396e2484421985f50d923cb45a880550d062bd40364f2b8a5a3c0c1fd85ea888b35b42228cae98a717d439a87f696ff1c242a44b338132025417747b18d8e02643d84b1b8bde45fa579c6cb0e664762574c76323b12b9e7968b7f0872314a2d0cb1b0b422cca2cecaf315ce16745744f0f88662e12785cdd1184203e2782c34306cd3c0e2969381131501d612c842d00e939c631d891a98fb2ddc87e842718f93216043915b225e452224fca77015103660a481431955035673880d9134501d6878849f01aa1cac03a4c1181e232121a1c72d068506b601481ac870b18ec1c2430d86160c32337c71d0cdd1a867328c108d171a8434546258056189277dc7291df503e66e880f8838f1b040e34a3ba1fa28ea092c54f02492f062fb8bc09ba318f46e8489d8a5e22726b9c1d90aa6054a158c76705e20ac4177498980ca262223bc05f1ae50e761ce847681771ccc05d4f01867e3eb2642c0e519093bfe23d93d68aef00fc2bb464b863e192a312c01d0c493bf6080942c9df710243fc437d86160df2463c113118d3be68c9916c893f39c424f4c7d98fa3ba277bc1ff18713bd60a5924c90b321648914ef3803e02dc02d8b5089f729ec25b80ef02b213ea751c90d00b6110a700c72f121a153c99d4d5f82d23faa316c7631c0214cc31642998022451c14c85908687) (ReplayFast.packedGroup 6 0x31840ea42b58086355c6d492d90c7e196a021cba30085093e5e08b84847b0d2411e4043849e1d440218c072649093e12793ad194a0ad49d687e1096a4a540078f3d07f90ad63a882b5264912d657582c487fb189439c8ac486f314ac6858dcd07f90ad624983eb0fc220040219295275a12d41cc800f0ea20ad42e586ab1b32189215ac3db06ee0de436194050e6614ac8cd82b50cb61c8c5338770856b0d4c2a882b51aa5200613489e105891f861e98a8107d61d2e0ff890e8c4b1d5c454880b0efa261c5479345150912d627884b487fb2e4c44c814e80871d440218327802e4c92021c043049f1b2c175824f05e10bd61e98d3a849f0ff45bb871d24bd010e3c88751049e0c9c17a85c300850c9e1e983e6849f0bd4127834707a6355c5408b9f01ce0e5c38e865b25b22d8217acc2705ea1b2c19382ea87fb1b2c193c65f19f22db2190c3fd0cb10bd6613824e80874eb483482c7194a010a127d3ad001e1d442e68153049e1b0c84e8f99052a25d41908798849f4eb40a987510b9a003c32f8625213a3e6482182c719ca25d2021c6f3252a4eb40a9800f0c8e36644ba80011ede3df47c08043044e0bd407d8327100620043f09273049e02945e4874a984f1d3c61386cb05e22dde6ab82bd0d960c945d983d3068e1ccc5ad8b8d16ee015c32f4c278e9e2a046ab83d3068e14741cb91730a6633fc5b04c0d841e262a5f1c751264a4b9c5f14c0b885a4bea603ccfb002d2f8e476939709ee123a5edc51119324b925e4c13d17912f4e20692e497931c1c87c8756978b04341784bc1972613ea5dcc20b01e52ebe1698f3a975b1d3c397858d17570ddc0084ba58ce2033406e82c8971b2e341de4b6da5d62db41644ba3a5ce1e425cfcded265d2e766d483df07752e6667d8790972f16b49314b9597be039ca1480ef096e17a25c4c90d15592de611b8cab01c609ea5bbccab15812dbe015802d0c89279639b898e8d3f1a7c4f24b6781de12da5b2c7b30dee0bb25b0c9e1058511b62f8846c96bf2ee460584a31879109621293fa955b44c45564b51947a2f6c34f8be2939f01544e74af9879a43c24efc9df13b116ae5da85ab1755277e6118c0b13be2f6a26dc6c701ba0cb4189862909b60bb256dca1516ce1a7c5ac48839196351c4418d2c95370ccc363800704b214445e28a9b0cbd28d63c28a3494db148c29089bc8d073c3c3414a6ba5c22b6a525c255145128ce7fd8fb902de3ab22caca3314aa290c2ca8a3c945332ac5cc49e18d6e0faa0d9c0ef036526ee5e98417176926860a68cf692d73ccc5d2466f8cde25aa4cdc99b121a19124c0c5cd1301248e01a856d023e162a48dcb5100a601b22d1c5a30779245601692bf0a16110235ec0ed0d79220e20f88da8fbb399429c85e6817f301405f80db23311ed65af8b6a8cd718cc33588830c9919c657c82ea8cdf19bc5ed8411082a2ee2337c413082a2eaa2edc8fb055224522dac5e7171617b22cfc7dd181914c673b83ec89c3306c63c447d8eee1df421a44758f02309a1a1d2bd0bcd0ace22b890d1cf50a5e33785568517301c14b89230bfe3002082c77d1b55001e1d18f65000d00265a4858c800f001c08283a3277600246a582b280130414004828b26ba005a145c3a3020a4ebc0048343275a0bf4705828a86872e245b0428b820a4ebc0a080070e9e0cfc17e93ad07461cdc1458df905563b042b883928517001c3a7800905fa0cfc08283a327761cdc52593af02824eb42d985cd05563b041c98daf0d1616d48328ee3216643240ec828b175e176a004cb6f05fa0cfc003874f020a0e8c9dd8737275a0d0c12c8a4b03da482c5a48d4b00110d0e08293af0282001c9d6834316de1312233c58107250d0e17e93ad1c160bf419f80070e9e04141d193bb0e6e292c9d78141275a3b04155872907264d442c091852302002637385b30b9a002423e85308567173453641ed9dd2094412b8ee6820b0e8c0f6871b22ee0e8c0f6800706860acc1999205034247c408283db04410ace393836506ce0b8c13087650e4e0d9429f87eb06ce0b8c3da93df05660f8c3e681c10eb6003c4f0898505522682159c72706ca1c6c68c838f1ca200440b0822b1bca0acc8604343874607b4393836515ce09642cf41ed8746001c72a83a308ce10f49d6846704a2001c3a7833f05fa4ebc1d1873703da2dbc2b683431ea20c5a1a1c74f0ce22dda0f6d3ad08ce096434e825103da1b34003874f067e4ebc1d185f51b7226ec95f864106861b9c4b28f2d09c22d94934888d27160a14514847514d5119e00382fd275e4eb40f683a30e9e0cfc39b8b790e6e14ac0a291311d824844131445f9d2624fa1a1c007068625442fa8baf029a0514785845f08ce46dc1288b9e88bf17d42118e7908be3174058851a868711843208343123519c619f873718f23d443384b65871e37941f641ed8746001c72a932503da0e8c72a800683db0e8c003873703da0ccc19b93ad275e0bf419f874f16ca2de62e68f511b6a0e1463c4b77867e1cdc2e68d8496cb1d3c19f87370a56051476084a981ca1452191c4c1095109d647187a5244a0ca41918d8083db0e8c13a41eb83d607b43d5878b0f952b9e34e875a94db3bd42d9882493f33e646af8ee2930316cc0ea4973899a132c3b849498d3a1f4e3e98e8a92770ccc28948419ee6))) (q (ReplayFast.packedGroup 6 0x294c3a493ad12ae098a320c08304fd138639b833f0e5e0bf427093ae868705144d0429d96860cfc885874d0e6e190470288db0c3a0a2c413829c85c71d3448741418556191c1cc93ad056607cc0ce814082eb285c0ba41f3887a4f320ceca17000e0cfc3a78175871e0f646bd4147871a4d9c1f4414185660aac3a48a530c8e0e640a0843d028e0b8a0a0c39905660aac9d68bc3275e1d245298647078e25c49dd8141158a4e142e3823503e605941e9871f02ea17cc1a18c15033905d630e828b1dc205d47f44971800e0b8c90281a10d6e080c6bd42e3a75a4ebc00382fd067e191c9428e791b6a0b8c6ab850b19022f743bb80a31f1213ec5dd861d051612ec2518f4c85671d2499241478e9a4eec00393ad067e1cdc2e38235028e442c0f6882505651a7e34f89708eff29d43468c4c83ab0f4c0ea874d1b290f36550813d13090aae15583cc8e8b4c8c1f343cd8e922142155c74914a60e6c49f41f3867e0aac8c381f304a22d0a1b4c77f0e890aae19f814716ee0da41e6938f235237741c880ed02c9051e19f8b43230e051c0a082ab271d1d263a48cf096ef189c0f9c1f32716353c9c741f387220e3c0f98bf0830f061c74c81751f35285e1ed81630719061e0b881871d1d1e1e2b88a168eff1e1c3bf8a5687fb1d4c3a783fc96e7214409d8f8c96db1e045b54b61869649e210cc163040a086468e4b219726227258ecbe109752bc617682f1045a0bd2506c5bb141a052421793f695df039c1a14ae58e46486c8a38cd517d52b161ed8b72954f039c6068a78950b2bfc93b8aee94f317bc5334a739bbe19c223ac475189925ae4b58c4c94cf14b41a14a038742280a487cd07023e4e3a475c3470889220e1d088ea826314dc0984745921e29ca348c5bb110614ac19f836500b21cdc3a2869108aa44145904a538efa35e2527c019005a110495f4a3981da03bc3784a2987a64a9a506ca391941274e898803493871244859419d971e06722d8c5b1259926f64bd884a93634b0c01149878d8a45724bdc033262125e63238241032d25d63a8893b8a164c92487c78114a51a8e3518e9291e71f640e448b18c0a26f2455c415172d22669cb8240817f02fc975488f8c163ac22a4c4170a91214e0cb93ad19491f762f987dc908f17bc79548038bde3c0a400c03117a11ff61068d22847b190c11e47e189fa3bea3c9c52f17fd1de64e1918c8e731d8c8a3919d00211c3e075897a8e0b0d2c72145fb8a5617ea360c6cb136111ce183877887a311cc1e846218ffe1882356c7310d591aae1a48978830b0614423468f86fa0e5a2d6c5c7046a42ca2d1c1e303ce048469044358b8e384a20ec5ad1791103e39e8756832f003c2d180430efa065c20786c1083a1a3c742441d8ea2291c992440f8efa168c20e8e85086a091c3a88f8d1f12105c09d8a78832f1df42d1819700863a1420786c10d1f091c3a8868f067a3c7c7c4440f8ea24c9447680470576103a347c78516a9103e1e98a81199244fc77b41978efa10d43be841d0b464eb40cb800f0ea23c243c29325081e291c5aa8cd9185d103e2d1841d001e1df44558f090f0a274c051868f11021ff440992ad241e103a347c7511156194671c8f888b474eb44494197886a065c0078f09199a105c09d8650832f003c5068af1150a2b9420b8e6b10fe21742d884170e0a065a2d0cf6b28163c822ccc10f26b10a563c18294883b010c36043178b42166458e42698e9e058429b919a83bf058418b4125868e35c41de40bf80a62e92033c5250e1d010e9d68043083a019c31d92fb060a485c3a6842d24be1dbc01280bf04d208f456c84210e66313c52e8c46817f1dbc3b38421085a1d3431d873315b232bc627812514ba4cdc05f8c470c5a2e5413b839680cf010c5cc806681b31ca406c93f680cf2f8c2d1868f083a010c9d687910d86021428892e520d2019c01280b50e561c746f183e5072e4abc0ef468f883a06f4021800f0ea21a3c2e382350f221b0c28892e520d202d484e90652072378c4798f4e8d1f10740218751264a1ccc36180850a224b941f58ae90922214c88392e88c4b33ec992441d883a168e3a8804307b20f6c9928c631af510760218b99083907566ab8a811bda075220ec0430ea210742d192e71de208d22d1c791083a1d4411a874f00861b0c04292e520d202d43958431072e05843be923d145110765d18751083a4c9225ac74f0b45107602193ad001e02145ed906900ce1cac023841d149e1f82033c6c3010a41a405a8066856b14ac213889902ad010e02185b91a61055e21c842715e9010e3a883271746010c0ab82b50d960cc4195865f193210e492f8cf905de1c741648099064a32aa15ac2b50f210ff61a383d31aae14742d142b580861b0c0ab93ad001e0ff415a841d8efa223c25a841c87fb0e641fe841d0e7212d639d8c1c883b1d443be878510a2177c4588b5487fb1b0c1a38d5725da293a15ac3d31aae2a04a02851d03ab45cc1c64157808624ec0218157056a1e4c08381d5154e4eb40078ca51e79055e0ab93ad056a010c08387330ea20f7c1f2865b02a61ca4391872b0e3a0df41cb8c610b9a1a3c20e81d5a5ca055e3c8875100864b641fe85cd275a055c15a8337065e0d4c13d81d507c60884100838c87fb4eb40ab82b500861d441a985cd07ca075608385df0d1e) (q (ReplayFast.packedGroup 6 0xe0c1a38349067e0e542b18579209645bc0aa83f1209e05c47f78555011e3cdc225924526c2492c81f830723464162087cffd0f763aca07dc8a511c503d60878eb300be04247948039011a044c7fe8115208a036c06b8db11b6606243db817b20a63dd45f8811f0ac615e42ba904f02e241540f8815101ea1e7c91191ed1dfa03ec545844b209640fc82683f10f0e08ec02d803482a3043c75981131ffa062482987b701b605ec7ba8bf10af215ec08f8db11b6611bc79b805b0aaa23040a88747214103d607a88a500f51eee3db817b0aea3a0c7ba45019a0a340c3b843af84920ebc32644bd897a483a1d7ce49241d0b5619e82491c720aa416a8f1f10ee0c7c1cc9289075e0f9a062c1e5054e0312215c67d0d0214049544395989e0e52044c72319961b2c32b842b09b2220c041808901ba1eec1764883899220b60088dd906ea1c6e06587f483d707ac3e647058e3617e4365870527291c6e04d80d701ca384444c47059ba22ddc3828b0702423492382c5f90e661b2c10e851711064384199877107ca326c4d8871b0e461d6c41691fd22ee13e433d8704910702e46e885f90e661b2c16c888301e20c4c604921891334ac4215851a91071ccc3dd877090e741b43b8486b85760bb206ac00701aa2a6a42cc64f10ba2dfa421cc39008d21060128cc903a22c3a298d3af07464eb46f68a450a6120761fa84c10afa4dac053481989ea367a403c55521411c9600e8b248e0b003c36940e9941e025407446dd879a2a0a10fc6dd043e03ca377c2411b4e1af635e8a648dc7316412f44b587a60d1c25a8a288d7b1af452c8d3f15051af652f8a5915751a8e0cb8840884b109402146918a4a182c503468f826a085c987462f84b6094c01a45db8e3a1cac34791e28b7f16c450c459f8d862ad22b6c56d0b3e3b6c1448eb48b3f0a84143905c8adb425c762828f208d0d0e27583428a9f268466444eda41218f4963428d83ce078c09093d280d31a8c3a680688287017402b92ea80d3050c9d780690196191c276854f032e0ccc02e828d105e1ecc3ad454f89da1b1c0a185f70e6a3bb42af44ed80d2032c4bc414380d2191c2b6854f028605240a5873509da167a2b6c14b00d2032c2fb86470ada15643928197105e09022b6c0690c8e15b42cfc14b019622640cb456d8e6a05240a1854d029601a432384ed8dca1b8c27645058eca2ecc47544ed8196065c5ab8241137a25ec4148c09015a3522034c6c5280a261c03484ed0d8a2e02276c50b103a143c041875a80d314bc295872d0e4a1b1439a850b0c5e141c93880691ab238dc60d4335866a21ac5fd44e182e605dc7504455804a14fa202c42b002d0ffe2168a3a87671b2491743a184920cf431a818f22720ecc500881881f703ec048434381fe0bdc77f433590d6167a17dc6c70f66021c19a82f085571ecc5e28086852b1af40da8b0284a3306c2ae41f3808610cc9fd41ed96e2010a0d3c295026d05c682784eb20a905062ed89528197032c6a588831c29032e1558171019605041cc8b43172a095400387630ece307c22e931f221e2fcc623890f00210506065817105560e640a0863b0dde2d0a0a0c0cb02e21d3c15593ad05fa001c22e814113ca4f3492e41418556032c0b8833f275e0d0c1cc8e6105fa4eb439b920b0e9e09440f682fb0aae15b47a883d907b60f4c42c8c2b0282186464d8b2f275905060a081a70742277c5ac40cb87320aac0b881f301960ffa12ccaa9222d032e5a18255067e1d3c12c876510861c8c8c38563000e0f1c535846f16c225c41c787e70fd6482461080cb07e2115440384ed0896490c45143ff87320aac0f98171275a0ace17e825511621bba0f9c17105560e640f98b43067e0d9c00385bf078e29ac0ce86870eb507ce155817107320acc9d681f303390ace0b8874f05560cfc39b814107324eb417e8007275e16fc1e38a1712e20e4c1c783d905663c0427088732262263c42583ff12ca101437392b10a0a4ba49d484988a0b15d48a28b5f0efa0e8453044e18b0215c42828ea317b10ace3a787370a5644c4348417185564ebc00382fd275a0acc19f839905c609e40b881f3149614442848d490e0905c6159839905560cfc9d782e304ee09e4003817117fa115c576826183224a3a0b8c2b307320aac19f93af05c609dc9d6910b000e0bf43a6873715da50240578c1f1582138467187250ece2c7c9c6826117e63d448fe87cb02e21f32576c399056639840a08aed0742069a576c14107320acc7308aec853b0cfc9d782e304ee398414e42b385662e7c5cb8b9907320f1c0a383d917470f6c6bd4b9f800e0aaa5ccd3ad05552e5e155833f07320d9a12cc25916852d7e61d8b5f11f92e560a08d4b038d2d86218842116c2311a5c7c42d01b2195a1cfcded27160eea1cdc39b073d1d163a283e891631ccc39487230c7a077a301c60311612dde67c803504b603e20efc74f189e077c01a4b6182c225c4472827a968f1b2c12d84390cbd280e365863f04a619723b9c7291612306a1cfc39f0ee52686757862887371e043c2839a92e31d3c5b04131869604c2422c73319f614ac46985bb234a2dd48988844873729d41cd8b18873f0e7c50149578e9a43049738c5100ba4efa487d293168d1d2629687630e6a27ac60c471f868e305c1de41418556191c0a0802b0032) (ReplayFast.packedGroup 6 0x23c28d851309e613c427b84bf209e414482c80a707ee1eb4922807720ad023e025800d1ffa00547598db320ae023c240847b209a413c4b0886d0af217e43628fbd02d23dd42aa897f0b99023e02581bd001a3ff40028f29002a3acc01c80f71b6236cc04780a510da12fc2fc80a70f5a488c07d8b112089029682c905718c61bcc0028f29002a3acc07b805f011a00347fe867f1462288414283e3209611cc82a832f1855023e0028f29002a3acc01c80f7001a3ff43f284f7208a23a407d84bf1645012e0028f29002a3acc01c800d1ffa03d4237848b0922318c02586f30a12023c37e8027208a0a1482582f927860b2c16782d3207e1154809408f8a164134827905708de06f40028f29002a3acc01c80f720b220ec41a883d24e61e9c05380a511c613041658da320a213b473c92c680971244826848b209e0fcc82b8c6308de06f40068ffd000a3ca400a8eb301ee023407a808f01f6238c8228da307c6012c03f821d20963fbc1818023039a074482c8f7507a205a40fe8fbd02a24152047c0051e520054759803901ee03d43cf87a123da49cc6b080a720b212fc27b85188097318c82780051e52005475980f7011a00347fe83e3043a412c01181f520b228c41838adc802b304c0068ffd002a4b847ba4015a0a646ac826800d1ffa03d4099816d0a823ef4100911d0ac200542fc85f303a23fbc02590510136331c2788a3f184a2a8a025d053000a3ca42608ba712b217442d5905522561d7200ad1ab026600347fe905302da3ef488e8561209a001479481e5024e039c25a91850ac630142d985cf0a6611bc24690f3209e257c1919050800b001426e800d1ffa074c0ed8db11b661dc2002c00d1ffa074c0eb8f7503b603d46d88db3002a3acc0c1803b20a621b482780050a2a144c27884f71622414482c9057208a198c44b4005801a3ff40e981db03ae3dd400a8eb302d23ef40c1905302a241544368201012a415c002802307c6273c82c8a311352412c13f8794800b00347fe81d303ae3dd400a8eb30306414c436904f092241341f9905708de076c0b48fbd02a205c40e78fef033e080401d808f02360254822828501fe11dc039800505e6323c5184015801a3ff40e981cf1fde023c0eb8f75023603d48ad804b2356040c2378497091a41342b0905320ae413c2a0806507e60054822843d0a32033427b86f520b1074e0068ffd01ea08843d98eb300be26e4826800d1ffa36cc0f481ff040a080c1008fef20aa412c7de808f02d23dd4172844d208a12fc26780ff05f241441fa84e7142215f20a8c20102a1067e0068ffd040207dc82a8151a61a15d40958aef0c39043e08f8806819b16dc3b0895481230c54161400d81ea003475980911f7a059c4838f74802b1bdc6e09013207e01243248227002902460068eb301223dd40bf9053092e0332070c6490669033607a80868123003475980f51129003610a806f02f606243db8f7520a6047c070800d0af2059417180ef1689003603782150f6e27dc006806f042a0624829810f02e2413c070905503e205ec7ba87b7023e03f402f80f51b6236cc0b2874f0ac615c49a880cd1e5202540298cab01224b5c40385bb209a3cdc01f8a8b107a1e9c03d89bd0c81024604a904f1b6236cc1b29131111a263c1708cb3207e41148268f3705220242066cdb31b62047c0b293510ae21d3c7f78171209e41540f880fd007207040a88fef06ca318c06641518072047c0b28563011e017c07a880705b64134545881d248a054482840cd9b6236cc898884b19661024826881d20a1003603782150312414c087817101c241540f8817b1eea1edc08f80fd00be03d404b820701ce23bc2b1800d1e5202340cf81bd042e45cc6de85cf207e184c180860f20b1003604b916f03a600345618c650199067e07385710ac6413c08f806f0072067c8288361100e0b6c82693a50982324a1b0c5630e9e025c8278db11b660d948988059098a32cc4c7904d1e6e0b2c5598a8a833f039c2b8874f012e047c6d88db317c2212c1b2808d01ce158c103811f00be03d440382db209a2a2c9228151a4960bcc66340e180de08540c49053021e41540f8817b1eea1edc08f80fd00be03d46d88db30e5a1c8439581511e52023401c8383068e0d2419f904b100e413416d80e1209e05c41b0819f1fde233c630820701ce331c8a2419fa0aa07c407e81c1033d0d8607682f317be492c2b18291a48a2a2a0cfc18f209600e482a805f05220d8481f8303033d0d8604682c123460b2c82c80a5060e496a070c11f1b6236cc2bc816501ce03847f781c1103a414420093cf109619f480991a3116e40fa16dc11f100e413401c806f08de3cdc2bc8837138e039c8288b931fde06f440e42919fde412c148904d00b615540aa83610682404c45b8933207d0a467f7904b0072023482a805f01ea20745459051106a491493993612496029481f82f9060e0b2c82290590df60ce20a8c06f042a0624829810f20aa07c40bd8f750f6e03f402f8151040e3fbc047820d209603b4029809520aa07c408f834706920cfc6278163029e05541f881bd0fba155416d903f06060eb40cf8b3d0ba24144200904f02e23cdc6f8419f875a023c14883ad011e067c56a87d10c210b6e10a82c105b60fb20a8c053012a1cac390810f0f6e047c6d88db317be))))) (q (q (q (ReplayFast.packedGroup 6 0x7c40c78223029e07244f5804d0fae061c406429d8b824c92054c5c1264a142c2e080a91f11069e09a89d0815316ec2e081a7176a0a9c14e8aff09462fd42e78c35051618743a08691111e0cf43ba8b5307a602a485d429d928e2fd461a888f0746362436b829d08e90a9e2e086310c6a4e7461141a78b7617043c08c010b76170415385ff0f02257442887771c5a219c43d93ad074636240d3823f053a31143bf8e38854f17fc3c085c105ca25743bb8c81094638b41598a4710d231145b58889196a0cf41539377019623b411f86ce85cb17fc3c08217026a17041728777159e028c3ea8e2c85cb173c2dd85c10e6a1b1c96d87770c3a01ac2518e5b0ee10b6e0c788f285af05140a68a4b19f50afe684804285671b0c5c742ab8132127a151c2a309ce13bc86a42a3a1a213a486d4291800e0e6a13ac05927cd09ce46b88c884db0d1c5c6426795f61b5c58c422f8e7a290210dc08903f1085639f8743180107de31e865c83eb0f5c1f541f1805e0d3a0f4c4751486112451341e58e661efa0ecc22d134d02662f886c5077202620e8ca2b14c22af41218b0a8133026436285f103a1074e35e8d8e81331d8c2f886c501321c643b840998132143c28381d283af039c35f8c3683a72b0c1dd41d18032232c48a41af8f26374a04cc5f10d8a074404c87630bc21dc439b80a8813306bc0e885f10d8a12cc0e989a7057e007404c850f103231220e9c76305ae16d20e8c6c50be244ec38b85f10bca165c283850f18822a1c57041af83a21b142f887630ee2354c47887b1035e074c15d821283a70ccc38c87b10d8a0bb41dd80b10a0e2b0a0e8c1d10d8a17c43b185e109621dc438c8da5077a0f042878c3e83a307442f887630d8a0b5c2f241d191e202a20ddd15b0519069e00393af074602bc9ce40c58bf202e40628b90833f00cc00f826682a32d242c3410384960aaa07dcd4b1f1903d634f89d880fb3214146925100fa2892066c69b0d79004e0a882a301c6033420c8733019625c43fa800518c60acc07d8013001e2e6c23a8667033e069c50581031e7603d401a805911a62b5c00041a780260544065800508320a8c00784750cca0334142828f18d23b420cfc15112e2038c63180cd01961fd415182b3173618bc3a7822d058e4534953410382a225c40718c63019a032c3fa82a30566004c5cd862f001e10644ff800508ea199c332864708de040c7648ebf1da2116445e82cf0fda3b0c44289dd2219040e00981510196001420c82a3001e11d4332864708de40440b686f30dce41d207ac74f045e119c898401381f605440658005019a11bc76780f500263cfc0b6907281f7033406587f502a20a8c0718c63056625c43a7873300aa32ac4ce91ad04be313c898839326a2160448b8498802703d406680cb1d9e1fd40a882a301c6318c15980050c8e11bc11692f916c23cfc852803911c62914903879f0f42423c85791f70f360bdc139826d0026106c25f84ed10361bac07d40f581ea058c0a880cd050a032c76787f50546038c63182b312e21d3c08186af134623bc42283e31afe401c0bd8f8681eb054406580cd050a1fd415180e318c60acc4b8874f08324e641c9838d133a1abc1a486ab04be0f8c3b780590dc645fc07a416d92d2238a0a8cc630e66054431d80e30456033406587f525fa307c98f8c47218213dc4e64151878e038e066810325ca021497386c308620544071827f064205845bc40e382a2040c04292e725ca0334071817d06f624da071c16d02a2106434a804302064b9c23a80850e461ca4066873306fa067c07180e512a61bc436b8344833f040c04292e5086232ac08192e7010a1ca4391873306fa1cac38e816102e30f7c1cb416d82064b94973808508621a54021841912ba32ac0b0893682a3106434a8043127d033608180cd25ca10c428891168207106499240fba1523cc207ac1a71f0d033602791170832144499240a581ba0c3c48f408f876e34ea046c57912c101fe26784f90a2901de35488308097167454240158a0603ca006c00f08e900166d9800d1ffa0054759804b20a606340c18f7526ce1d3c00291850b6614ac60888e9178e3512002cdb31b6203d40068ffd000a3ca400a8eb300960634100905303063dd403b904500fe4d9c3a7811f044206f40e68fef011a412c98993850436304481f8f5f193a2aac82c8d7f202641840dd408d801a3ff400a8eb30096414c0c18f7501ea06341008221039a3fbc0ec81bd26ce1d3c08f80051e5200e407b8db11b660f641c18771198e29a4828910720aa188440e904d09ae42847518655168501fe23780f70de6142411081d90ee20f9c14286f9187e09d203bc0151d66012c82981831eea00347fe818d040203d46d88db300ee1bfc11083e31ab901de0068ffd002a3acc025818d20a6060c7ba93670e9e047c10080051e5203dc07a822107c606f40e6904b26264e147f78c1118823d7c81f8aab116e35fc809404b800a3ca400a8eb301ee017c046800d1ffa03d40258221221207a4101820120aa412c7de807708de122c2489057209e05c4826856b07e6112c922883d24961e9c18382f90606238c82c90451b461bf403f4077801a3ff407a804b044236c46d980151d6608047de81691eea001c6b98a6303ba1b143b8404b800a3ca400a8eb3007203dc07a81bd0096) (q (ReplayFast.packedGroup 6 0x1cd404985f501e22d1c0ef40f181ae12a2049c1f90083032c3918769161245fc89a80410ed245fc3918b09016e158c078801106ea0ddc0448aa5104604643e587a90fce486c0498703089a1fcc3d581eb24fe0bdc08e92290f1a138c9c440f181121d8c36592f309750106101876922fe1c8c58480890ec61d9470d80b70e9e032c29585630cc22a943fa8041013612ec2008bf3267e12e401990c1166a164407880df09fa0b241bd837715ca0e3a020c0cb0fea1d94008882306ee0dd402087cb0fce1fcc17b8119269a1c0c50187ab1a76512411487ea8233032c3fa801106ea1f9c41180410fe60bdc1bb87cb01261d8c3dc811907c207ac93f92290f1a139c459882684071da48bf8723161202243b180b7019614ac39a8559084e2fcc0088203226a2eb41bb8463256e25f2101c0cb0a561cd489a80110e462eb41bb889e835f0de40a7417d8c8a2ab40a1c01d14e502de05b814306960d241a3833f02fa16ec77788050406053a0bec17d016f050c1a58349068e0cfc05b81ae82fb05f4119836f1992144a119d2050a2502de2fa86cd257e02dc91d8035029e100495841af828605f41a58349068e0cfc395852b0bea1b3495f80b7247600d40a7840b1a4a12cc119414382fa0d2c1a48727028606bc04a803502ae108c20f8349068e0cfc4bd88bf0a2506be1a7814306920d2c1c1803504ca0cfc1a381af083e144a1c1c383067e0d1c1a4834b069e06bc0a1817d136e23dc0a783ed0d750e0e1a5872718c6055a132c34b0e4e0994708815684cb0d241a388b9067e050c13241af8a5617d436681af24222d5c975434f8e6a1c9c2a881430b760d241a3834f0ee20d2419f8e32869f0d3c975414386920d1c02e842f00ae050c1a7c8b9069d05f61c1817d0e562c24363833307ed0e0e1a3834902fa0e0c05bc52b0d9a02dc188805925d50e0e0be83470692080c2de9324840714ac6e6876f0bee050c6898863017d05f63938b8306920d1c19f83f502fa2e0435b893304ca19c20becc6302fa0d241a58035068e0cfc393852b0ede106458a861f029e44fc1c184030406064c76944198d8e318c3938b8306920284289417d867e386c1fa83490696318c01a87271706032c1b883e5223225ec0cb83f70d8e05f43cb43f786920d1c19f87270e9e14ac39a8b810fbe1adc59643f58d96318c1a58349248200d21f6c76f04ca2cca119c34b068e08cc59a9198873f456c5e280828707058c1c183730e8909a620f8eee81d70de4098820b04d2188c0d881610e9e0d2c1cb8e1b01d61cd41cf853707da10cc0f28aeb08e10fb600d8aa5041600a48f2870f04f2084c615894884d30de4098820b073e03ac1a5802f0e9e03c430c850309fe477c1348d4b1aae0c942e682c31ce20d5c2a887f723c90e7e248839e874b0ef40be439f8e9e05841d2437986f205843a7839f074b12149d8439f89220de60b08031003600a4017874f074a11ac8f287c92762248c39c801b154a1cd40b0874f276205142fa837907da00c4014802f124614dc1a58679072e08441f083d902c2006c552802904260e7c47f869c873f29c4270839e87db14dc1a580cb12e21fd433c43a580362a9429b8161069600c43a780cb0e660e9447289710fea079423843a58e66006c0b0834b006200a4017874f074a054c54a84332762248c1c287391c010e9600d853702c20d2c0188029005e1d3c1d293b11246200439c8d68874b0e949a640b18d9a0bc43ef80b1187d0f4631e840a878f292451e8a151a72282a1e0c4310842313c399845d0c760b942ab421d843a0faa1dec9b507dd0ee67b1842906a50ea66768cef0ee1005610280148643158c4df860506410c76373831c8743054c3d992e105190e7e74b81891f510e5621d844100ae2dea1acc247082e0d64407881110fa21621c7c3a90d090e2e752894e86fb1ecc47082f086cb4a8c30a436185e2013c42a434f89ae144a1a0c4b712610cd61a38b9d07f90cb695c81a486472c8448d43218bfe272213ecba104fa0a4c1438f66861f01744c743078056006412f43038f0a0692180c78103490aae15586388433442c90b420384060862172c6431ab1085639d821484371c4c07587670ed23b7437182e10bc608243b18a5104ca086c84642b5885a0ad2004c535001108ae4ea89da831b09745254179831a05e20f8c33f071e0e4411581f11df106b600d84f7066633240d6894119cd0ace20e80fa855f092c17d42ad9126352c57f42a78d862e3c00b41ef8842443a050c52b1419027e2518195261e340495c81ef101e2024408888922e24a243ec90ef0bae330c0e487090a4e14a415682af0142027c35c84ef23d10a76196886a83430f4c0d083fc849f0f4c13641f186821d9439b839f070e0e2c905871e834b052c6a58b52830f0ccc74f414b8efa2d52054c6fd061e2a42040c5c101522eec14e87630a5a17bc25781871a6a382436180810296287a040c5c1034a02049d692851aad06963bb8bdd1902028c2f7852d127e071c1228f890c6a2be4498849b1c4610345c284fb1cf24eb20c3c5c10bde232c39a8187038e1b0c21682b32276142c12741878b823e2442884af17ba17bc2dd81871902291c75c81a514ce0e845b68b52830f17042dd850b10a204d40de84af17ba092455385ef0a5a27b43bb80a300022e4c5e0880311a2) (ReplayFast.packedGroup 6 0x25ec5564051809201043a7852b0e6a0144898805700c2006c12b805d00b227ac4d9805506224fdc3b7824f0372144c1998af10fbe332435b91c880c3001c295873500a201043a78cd10091015e2958051016e1cd433a8e1b272e4c92028c04900821d3c065852b0e461da4028824b0fea015c340808b280e157a02bc0cb009214ac3b4804104961fd402b940706ea50042af405781960124295876900a202dc020805704961fd401987630e461d9c3b2874f0d0a39648d18c9705da157c26888b30232300a02bc52b00c2015c045c7630e461d3c06580df04d61fd4340837506f60a62030c7690e461d3c065852b0abe015c06f933d0fea501c34040578ec61d3c0658c0924f64adc601824b0231014601087690ec60124065852b0ac6111c2308463228e3024028855f0ab24adc3818579124e092c90f87cb01161fd441387ab06ea139c08e87a90fce486c16e83e11d7a24f43f940518a5601243b489b3008210fc6048763228e032c12587f506ea13643d44049809216ec5558041016e1d3c295873500a2015c6dc80610d7609a42ea876f02f901860288041016e015c6dc8b6f275a01242dd8aab0e9e14ac39a86a70bee02846ef8d5700c2186c9dc8a9322de186417440618a561cd43a7805700a2010405b8db916de01249d686a70142377c6ab82370bee31d42dd8aab163a01841cb858d12fa0f6c69084590325018639a80570e9e012455580b7163a14ac02880411b722dbc9d686a70142377c4768d57046e17dc70d80cb02c6233c5ae889500c2116464d80f307b20c72030caab00c1015e9d680490b762aac05b874f019614ac3b387230ec61da470f85591b9a2fcc0d7801113ae0f6c8cd8895017d014602485bb155602dc3a780cb0a561cd4252845d0ffe014439187631c3e4cfc5d6811915522252028c0490b7614ac2528161275a2aac05b874f0e6a35b4438805100ae0284222884922e63734540876f0285015e02485bb0a5612940b187ff01ca232c31140518d763bbc3b7842f166600d2024c0b70a561cd4024805100ae4fdc91d855f170a1da4438874f01ae093c566851280af01440208e1b016e14ac39a835300ae09dc04980b101af19d49cb851281631d945668ae68127014402b827706a602dc024836b0082386c29587350bea1b34188889d166600d40b080b101260dd426880b9002203ac14b40b181961fd45c1405780a20d4c0208e1b016e01241b5852b0e6a237402b85f506221b3426c809390522b9c3b84057887e015c0238512811f1d3c0b08131011e0e5a028c093170601240208e1b00a1024e05b804900821d3c29587350a261b1c04993f70abe2e143b48db918ea05f400f8aeb03ba19c40da8a811659024e02480411c3602dc04980518d160142049c74f0e6a266c6dc40518a561d9c3b4875b0abe01441cf4061832e1b9c23a86d311fa0d1435140498092386c36393248093010405b874f0a561cd40498049003a007c02982ef25d60ac415c864500c219e417a839680c3012400e80530562024c3a781d68093024c02080b70e9e14ac39a80491b720184058918f0c8a19e406b40b180c202dc0248db9012601043a7852b0e6a0e5c0ef81e50c8a2fb49cb80b71b72010432284631666236c2898a630fd202c20f2c093016e01246dc80610e6a190c8ee89aa83bf024c3a7804903af14ac39a80d7a3ba1632030c0b70092024c3a7873523ba0022024c093073e035c29585630eca1da43f187fb0f961564024806103ae00cc1f892eb232e249c3d59195023a1f043c78225044e1f9c97887ea83af1d8c29581d703be29dc00884f5256d077e3e580cb0fea1d8c3a7852b0b223e8c413914703f600443c6837524361fca0ebc7cb01961fd43b1874f0ac619840eb8591228e00441ba87030fce486c3d582250fe60bdca2441d78ec61c8c3a7857314ee00441ba92930d09035e59980b70e9e14ac2aa858d12fa0fe427f938701ae1d8c95b8c0881af14ac39a8db9088a20e41bc40939666010405b874f019614ac39a81610126155402d839f017e243421f80351bbe2e4400381ae817f1d8c08c83fb25a9024e0208e1b0a56024c06b87650ec61da42ac857903ae007477980be83af1c8c065839f0fea1d6c1bd91810d15035e049874f0a561cd406b8b830287050c05f40d78126058c0b08b3301ae2d0c0a7805305e24c8c6ba40d7816e36e4020874f0a561cd41bd837704da471c1dd85ef1a8e075c6ef857917c2259446d82ab11b219fa049c0cb0a5646e40a48575073e024c06b8b8102332eac3fa40d7873e09342fb816100821d3c065852b0e6a0bbc17880d70572141415e896481af0c244678b2d03c60f943fa4093829217dc0b18161008202dc3a7852b0e6a1d8c70286a10c5a17944c5896522de377c17740418082024c3658b3301ae05840ab865e81af02dc0208db902320e1406b855103f1035e8e88093816e01046dc865304b6046431e863f0a5607940ef8093241a2e14101862f2266035c28a42038e9e0c94115813083bf1b2c5c040938126046405b80411b72237c1c2855303f1046604980b7008236e429581e50e9e1cd4469842d0b762c6c402811911be466c2fd897d040a176c1f54119885a201458d88d3155602dc0208db90c7e14ac0f286cb0e9e2d6c12780be8127004c05b80411b7218fc29581e50c7a))) (q (ReplayFast.packedGroup 6 0x6ac1658143215643640c5803101f2146a0e0c0ed197a08e2018c0330062102416180ed02b903e627784eb00163d2401c80c908de147482f90dd051e01ec3d09273004242ac0c5809b09c649c425b84bf014e06f488d900b047605ec0e08f911fee44a410381fb01f205fc4b241439a4e0b2c0108401228e206c6e393cf12a22e2c2f385790b0a143410390b51a2a20fc62083ab028508be4f890b10546397c5a641ab8e9a06ac115ce690406394a0d5c2cb0a3a008411586df1a2a1fe40d583b7254d06ae16580211bbe06ac68a422b8802102434241ab85960b0c18980dd075636a4693851d028643644d4851a828700845a690cb213e42f48748c6d0f3e207c1e4407f8042139c27584ef00fe3f9c7ef840110362e2c2668d370ee101fe27385fd00fe3f8427282cb01523f347f282a102860c540d54143859602a47e681431fca0a8465e81ab9f8e0b3c117414389160b2c7da82d3059a3c4c7e38917111608ca03fc4eb059601fc0a180a91f95050e165814280ff138c165807f12a2122c7f582371f9e06ac7e482a1045508de37e910c83570b2c11b407f8042032406982cb0bfa1984339867700fe00ec0d58feb1f7e094412b825d00f61e7c8fb90d704b20c547e4425d88de120420384c91fb1096686b826f27e23f2212bcd2b0042162c41b846f00f61e7c8fb90d7049e3f220d5c4e30bfa122c41b856f0356044c6a28edf0dca451c64585e6835717f4010807f0cee19cc33091ff00760084165825102f634347ce81ab049e3e7a0d5c0c90596435c8fb879f00f612047d289171e0e06ac1678fa084a30a3c15080a91f7501fe33686730802026c165807f1fa6347c7ac848b02464fe441b856f1096093c66e407f859601fc7ad93f91e2a06ac7e782cf05a63f246608fb683570b2c054407f891606ac3f28f5704a20004084807e84a30b2c16782d31eaa33047a941ab891620dc2b7866d0ce6100404d82cb27f206ac39a812310961f94334824f862a50320d5c2cb27f2122c41b8401049e206c26584cd179a095c12883150c2e47cc8a381ab0585095e30a836312ed09463b88c9f1a2d093e264933a835706ac313423b89d613bc08f817b1f2108e6862903321ba197c6f54237859e0b3478a80cf1f6d08be1178f1284673ed47eb865b1bd63f92117c9171fae122c7f281c389020b9a0a1c1431f8a33040058fb305a63c420a1c2cb059e0b347888fb3019f01540a1409d813a366416790791a8e31b43cf80cf0386287408f86148387173c6f081c303f63fc2115c4011512185c8a3809906d108a616590cf212a08a47a282d3059e40bc660907e84530b2c005416d890205b2113c2cb11163ffc8049001059e453c2678f1c84231bcc330800f0d65080e200848b165507ee07383730c0105fe017823b047205fa0c5c0db01ba0b0c162802f069a08ec0bfd35102c901de0078136809b2f0c1f78331222e01341b683c5040607ec6a5843d1826062c0bf8a09026a04ec03b83b90ac2065c07a417fa00e05fc859407780ee2d420c5cf871ec23dac7c18283031600141c383e884070cc437b83c523a107ee21e836883f346b45ba834083eb0ecc02141e189ea2ee20c0d2fd02ae17320a0c0ed07ae068c0fa81e103c6260c6e283be80eb01d41ff81811196228490888fb11aa24d448e81411be906060fc842d0302095412e808104a107e616b932483cb03b41ed8ddd0719077e3468afc818b04cc06241d795c6264c0518a82833b2bec571899315ee2b4c74e8a8283270dc4998411982321df408c8785129505f66ab8a8105fa4ebc9428a45111a0b7c2298b0c82c3355c52280d7197905463998a8107a621043a58cc88297090c3064143899e34f2098c211195104666a5895b0f022512075d3ad05fa0e8c6ab83d30a621d3c0f8406982321d4464080cb02621df407587510f0a4c940348c28826303ac6c48893059609243498785067a00940d240eb8efa0464165875101d6009464040eb81d61f6c098800f01961d443c2885102962fdc124822e8263032c07582cb0c8e1d449d683a305fa4a146ab877d0fb61e140a58c2f0b8e366a075c2cb0c8e1d4409893ad05fa098c01580eb264904c608c875119020b2c012800f0ea2224c3c2814b05aa3e2208cc7850efa003c06582cb0c8e1d4452b894d264a30bc71f887d115e0464075811d820a103c5fb41198f0a1df452b800f185e38fc44088130c6a1d4499280cb0596191c156824126fa0e7442981a5027a2b7c7c640eba75a0e8c9e6819c81cb087410f40d787aa278205fc3d9071102de1ec8d4881630cb415640a19f0e05a47ea4093a60a0bc2045cbb70efa2ed2028c2d91a76278416440498d8e0ccc2a740098a5602dc020804900a22aac2dd8009083e022c3b184bb00221d8c3a78093233e3baa049c05d0e9e032c05f837704b1022e0248735016e010402880090e9e14ac89885bb171212940b08cb31196017420f91330ffe058c31140098b761d3c2958735254a3bbc6a3876900b244c40458aad02a24414004408b8b7614ac39a84a50ffe35b40b081632266188a028c0490082386c3a7852b0e6a014402b85f71366001c0458cd080af014402480411c36001c02b808b8d16018202bc049008202dc3a7852b0e6a36e45c486a700ad0186125875a80af012402080b70e9e14ac39a855f0ed2) (q (ReplayFast.packedGroup 6 0x242d840a78f0a003c065877d023902861d1843c813b1e143c1877d013a30ca04fc13b0e0d02763be809d020a1d4406585b90b62272c0048aab148e05840cb409d8f0a003c065877d0ea21d5c39e873b17ee30a40d083a3055a027400480fb16e61c1a04ec7850ea22ae4012806902c24b9c0e3409b8efa2a3a04cc119131101ce08c8072812b04646e5409182321272046c11910e901fe08c924a80df04644fe40558232470a01bcbbd15320aa4598400380aa18ec00193d50cae1d9c9048c63183e1ccc3a68037221601bc22d845700fe0e041c3808d18424bbc7af816a811b048c1b38b7480ff0f9c1f48bbf02224872037c2790c76482413040378c76000c904874d239a19f422d93e90dda0c341f340038e9a45dc2108c630862313c3a687330c76000c17280550196442c3fa83c11ad219542278037085a171a001c0cb0e9a015488587f50842318c2188c4f1ad20f0431d8733090e00dc00188ba80ab318c31d87330e9a021497d9217060a10843b38caf00aa121c2448037188e09dc215823c80ab046402a8c6325f6485c3b384210e6618ec1828caf189e497c5a18c0b1cc2003c60f874d01960b948c08c4715821474097812314ba2c7458180c3033a01bc47c8a991592261436e8aaf013e2a32037c40d019604dc7b58243078d015660f863b0e661d340658e1900de0234172918100aa398497d9217060a302c5a1925f084214746318c47189e32bc097812314ba14ec5818f8701862c740ce8f3d079901560468013019601fc03784f700aa10b424889c30ebe0244494859b12490246065808d00fe13dc02a8431084218ec8858ecf05ca3864399874d188e024465740558c76482402a408d819601bc03f8c1f103642bc33b8c1f08de18ec323848b091a12143af8ecf25f64f5490490a527223cfc90384c1050a24745df802280ff01bc0658c1f0c761d3433e928f1036122c242875f25f64f549048b01272214747378f1b159100de0958123006d01be037931f00fd01be037863b0196460413c808d2166124490481908123032c70c812b02460282046c013020901be00980cb00dd01fe065928f00df122c08290b280db172c00485cc80ab1d348c08a230cf5014e20b824701960d64385870d0c9e4c042a44045a2b60d82019caf717de2d2c8eb8bca80634a8c0da402d805a0b441698dce805b361c1678d8a80533c9432582d12041002e165807f006202a402984eb0bfa139c0148203005a0dfc27585fd09ce00a4101802d06f617f4271802109d6139c0148203005a0b2c019800b008a015434085651472057202ac4eb0bfa138c273802904060b2c019800b140a01bc2b68d27019201b402a906b212e05b4848406d9e8e3cbc7a0803f090225b202ac5fd09c613ac27380290fc2081c093914f097e1024394820300420b2c019800b008a349c04d80c900720b4c167901b210241dc4258c6d1ef61e840bd9273044e029c08984ac808b32fc6ed82cf1bed00ce101888b062a185c161851d006649c4544809923021baa016c2cb211600b4660800b175e40a2016d08b059641bc69482cd019e40a2014c06f0052429c046848b0d62428c14281c3215d00a6010809d212600b4014801b022e04a409581271fea0dfc723802105961cbc445907d059e3d0c084891700da183c85f81bd21722b1c86987cf244631b2016c021013a424c72382cb06ee42e4016809100aa039c1b98cb91fea40241bd837f20b60a1c0bd80451f1e41f430a888b205a1cbc169853d1e86242c2f44055804202748498e470ae215ec07c907d059e0b347a1902d012a01544e940f986ee03441f540d3a69e054a048c021013a391c16580910ae215ec2dd80d320fa222c18a93e302ba298c56f81dc81a7391c16582cf059a3d0c8168095122e4e44425923a81230ddc85c8e470042039c1b98cb91fea40241bd837f20b60a1c0bd80451f1e41f42a68d64805b008404e8e47006600b400f80911836034c1b98165088a28e2069c02d003e00cc60d809d1c8e0b2c2bd85bb01f241f4445815d0816108c0ee40918066008404e82cb01a615c42bd80f9012241f207cc01f1c8e0b2c16782cd1e8640b448b83d1131d034e00f803306ee42e40738cb91fea40241bd905b050e05ec0228f8f20fa055494d8ee4813b122c2bc8a7f1699014e01084e70596027472b909b01a63d2c0298f9302f640340689085059a40d402a939112821d62029c2cb01a63d2c0848e570042014c4b740d385960b4c167903519824212068c2011939027627584e7045203440698e671bfe384c38a82cb228e002c6938cc505a602746608da081a713ac273822901f219dc06940f99036254428586e681a7206c26682cb0016008433980f90e5a093c06940f9903619b4339914700421cbc0958581115a142c961816481a737f46cc835f1d1900c627784eb00fe17f42738021045e08ac018840110362e2c6c9403180fe00c416585fd09de13ac2738021045e002c1158f4921060b3c1689099022a034c19c8973147d034e27784eb20661bfc06992f31cf1034e37f802117161dc2018c5fd09de13ac2738021045e349c11580d101a6138c16580f9028642ac86c803124e212dc644850b013207040bf82c682870b2c28e8021228e206c0a180990e9a1b7c68a40f98bfa138c06980d109de13ac2738021045e) (ReplayFast.packedGroup 6 0x1a6c0a8c00f1b4d046639987310e6e2d645698247142903d6399873101e9029639987150e221cc45df8e4d0672046405286868047043c011411d907a024203ec7330e6e2d5c64d82408047008c388815102c601f438a87310e6a213c34084630af216cc6318e67184a04720a8c02300fa1c4438c839307be505a0a1c7330286317c6338c6b280e2ea20a1c733025234346ad8169280e336a094c7330e6a1cdc0bd816f19a60d946884115822a347a011c02307ca0dec0948d7d025f34cc095c76d0ed605bc0b38c9525661402094c02306f60f9439987310e6e003c50d833304821af46ad8d1102de059c63592b319bd008e03e876d0e661c5439887350ed61cdc70b8c63001e049c1998a090d3a2d44461813b0752054c5628022824f1ccc39887370482074a091cc5b02de336a08ec7330e2a1cc4427869c821335fc09d83a880ef1cc439a87371a6601dc669407d80fa1ccc3988687021201f408b41198e661cc439b86ee822f1cc437386d31ce5045663d816f1acd043e39887370735042603e800f0dce39cc62587330e621cdc08486d70da2310c58b809d115221e40ef879c82131cc465b407d98c60424609807d02121c4438b82710b0e13d461241058d7a337a03ec0ef01da04243b687310e6a1dac39b810522964b443d9839b075201f403b8e16820b058c08287110e3205c2084c7310e6e0e6c399833304820cbc082876d0e221c6439a81090d7a31ac6c783e507be356c1cb817b0312058c66f8da102a6043c56c8d97042635ec337410986661cdc3998241001e369c19987330e6e1a6a082c7c31bca0c2c39a873704f6032c00e802f02aa041463d837b07ca317c5d48c66820b042400781048213032c19987330e621cdc35e8d8f19be05ec0b483e506f63432082c0cb1c2e0dec1f287d28207352c4e540f9833e0e2a06ac1a7055900a6792802916763cd2067c68304ea1b242fa81ed08660c8a05ed20f034902de3c48394811304cc04440b18bde14b48d68b7503f206cc40140898f0a02c2028c321137e180c4e040498c52468c00e80bd0125005600a8e110d961ccc67c939709ee01444d185110a1602dc024405182a233e46a58333002e022402886c081131b2c19982ed0e66061c044892c809306b443940159c221b2c399876315e61dc400a84db174610f457986cb0e661d8c3b8801501aa12bc1f083a706ee040c0a98980802b1d8c399846d019e03e43b1873308da2bcc0248cc91c2214442cf9397062a28dc00a8bd681f31d8c399846d15e601246648e1101f2268c2cf93970a760c5451b83c30bd903e63b1873308da033e5798493199103261568c2d156e12f40d240a9884e07da030c6c30cb220cc2cc402180c21d34010809f81421d4a030c02102a21e42010c0c90ea200840e2809f0d9218ec05480cb013a22a44058303241e08fc32e840d01920d44030870512ae008442b80cf0f0628b454f40cf84861e6204fc0210152027445488571016032c021823f241e027c5938b2922aa1034021823f241e4304568409f8152032c04e88a91016010c11f920f00c2008406488570ea2005c3c18b37167e455c5c3406180420324054809d1152215c405800f01960184021823f241e0c5c04f83550e1a33345e485430822265a04fcb2717922662030c02101921d440e2875100c208fc973809f00422f9204fc6c90c76018411f865d086e103421280a9013a22a442b800f01962f2431d87330a86455428f8a6d119a1d8c6574061819e0184129863b013e008406480a901960274454880b241e0c5c1a887330e9a215c007875106aa0d74386833b04e62b043c18943218226442e1861d081a439c2a1829e80c3008405480cb013a22a4405920f06a24b9c03040cf804202a41a880cb013a22a4405920f0192255c030c35d0f06250a010c0c901520d4431d82bf004201844ab809d1152202c11f80cb06ba483c3c18135133d018605480cb013a22a4405863b057e08fc90780cf0e661d34129877300c21da4679872e819f02744548865242224144888909120238b4305891880c318ec15f8253047e0324054809d1152202c007877300c2033a010c5f70ea2032407c80170c760afc12980a901960274454880b047e483c3a688af0fde003c4898773019e0084082831f054a0da2082c6cb0c7604148f882ed157e00443e28bd4820b456c3ad40cf8c761ccc3a680cb14b6033c39740f9819202a41a889570c760afc065809d1152202c11f920f0f062da2067c72d067639d42af40c9815218ec04e88a91016032c06481f5047e483c18140c98e9a000c06480a1868e0f4c05040c98152032c04e88a9101618ec0fa823f241e215c9cf93d5081a04140648bb3120a455448140c9820a003c36582190eb618ec0f781f504a6027c9cf80030e6632bc4ce85390a7a159400787510b8e27e2054c893014f001c1d1800281434cc4092409f84b6332c0214031950205f4018409d8ea24c94053874f013a0c0c3be809f0142164c3a88785157201a40e386c30e6625342dc85bf139614ac1538199234a2c6c94a8d150bbe2edc9208f8909762d8c74d40a18ea21e1400780cb0efa027c55c8069038e1ccc4a680a7013a0c0c3ab873b185218ec86092e70a7e3e241548de9210e0f040c0409f814e1e1400780cb0efa002407d80a90eae028404f82ac8153)))) (q (q (ReplayFast.packedGroup 6 0x12c7208e2f151607f417c811c809713ac150804b1c3a2a2c0638c6c809713ac07f81fd05f20262005c0ff00be38d47278e2118da07f417c922314de002c03f40278e2e1c4402e8587004e019424c801b0e621cd402685950096362c1508da6804f009c02e8a1b0a1611bc011806500be006c39987350e6e398c6ff8e271c9603fc17c81fd09d602343cf84991cce129c150834300f602646e1803b0ad642841bd8cd280e7006c50d876b0e01009e50d85090a22019400d876b18c61c0430780270156017438b87110b0e03b202ec0651436017403987110e2e162c3988735014a08d473340a580361dac380831b0e221c5c2c585090a1614443b68c63004e35ec10485e70b1e02947018d1b1bfe358c6a18dfb0ace18ac5f440a58e2e1c442c582a1014a02ae695816f1aed029639a87310b2901ce388871700ba162c032801b0e621cd40398def1c4e029471740738e221c5c02e858b0036121403287310e6a01cc4b18df31c760296150859480e7019402e80731cce05dc699407380ba1c4438b858b00361cc439a8073046a37fa039c065007e286c02e80a503fa1c4438b858b0a1611bc379876d0e661cd439b80ff05420be46368a6f00e61e9416584e710de084407c93cf1b3a179407040a59a5e05dc731405d9436006c242802300ca1bcc1bb805d1c0638f47368e2b01fe0a8417c80aa80bb286c37980650a22006c3b5870101de1214284805d1c3a37bc6b58e2f01fe0a8463682012236318c3d2821f244a0bcc194405d94361bcc03280230a22006c3b5870101de056c237839903fa03d401f805d1bfe399c07f82a105f24f0c005807280bb286c00d876b0e02144403286f30eda1cd439b805d1afa381c88d80d115b2379c55886d91b910176032803f1436006c3b587010a1614442378c6301ee358c0688ab100ba373c6d6844d014a034c4b640f7807e07f437980ff05420be463680730f4a21bc10887330e621cd42df86890c0e26ec35a40f5890a006c6f98d6f18c603445588dd70db236da077c48501de062471d40ef803606246ff8e670542318c636860f0f4a4f6c71340778e6a1cdc0a94023943601dc00d83ef02260f9c106876d0e6a1dac39b822115b2008c38040918e621cd40e28563027101de08787110e2e01dc2c5926b0916040c03280910902385a048c7110e2e01dc2c5926b091601943b687330e6a1dac0878d1f1c1a0fe42358169075101de07687310e6a043c21a40658e221c5c0328077191a162c07640778e621cd42e3806524d6122c93a40659922006c63b8a1b0e621cd43b580ef191a171c2b18579190e019427585cd08de144428484910e0232546418c631516183c41e8c7f05f207f4048810118ce080464788e70632003c03b8c6e81df006c63b87310e6a1dac39b80ed0ac604e462d811f25ae35fc62b82f118d60b4c54e40ed8e621cd411a4095803607f404a807f05f236b206fc0df01da31ac1438d8281db0a4c5d840df803631dc6c582811b5900b600d802d1962329c1668cac81b7040c2dc85a681a7006c07f80f71961029600d828f051231da03bc66708e9017600d818319d1013602e801b0e661cd43b58737048225ec638844309b2024a011c7f10037008c00d87330e621cdca0c8c950d3a003c19982410d7a31aa011c04d0046258403b404d8036040c01187310e6a013472784791609013639a801b0206008c398848308f6013203ec48308fe390203bc01b0206008c3988735038a1724028ce3b0902399a026c5c91c95006e631801a80971ccc39887350e6e012c2ca83cb048e16945fc40338f660a3200dc01b07ca1cc439b839b00461cd411a843480370134019800f1afa04bc011876d0ed605945f8801b0a02452c0bd8c94809b1cd4019873700461db43b58717009a003c6be807702a614040978207041e35542f38e6d037e014203bc737001e35f43b6873500ee4d3c103812e80ef003c6be815f025d013607780ed0e221c6402640338e221c6403b80ed01de00cc026c3e507c61d541c8403380ee1cc439b839b0eda1ccc39a80330666090409386bd009a31ac36d83a1051a04dc66f404d9ab61cdc3b6873502f604a466f820702be034a019c07701b61cc403e873707360294019804d07d2083408a40338e661cc439a8b510e6e282409d868700461db438c83df0066505c06f83a102a6050c0a081192572204442e80f51a1a319c14d8177021103d6398813b02324ae4408885d0e6603d462f829b0312042652f8a430c92151a07ac7310e6a05cc0b785c71919037e39987310e6a2d4439b8a090276008c66d8cd302e6171c67e40338e621cdc399873516a2282409d876d0e221c5c1bd8207041e057c092934f0bce2b6c0a980f519ae065401940db8e621cdc3b687350ed635f40958d33040e057c9a78153026e140203bc73100fa1ccc39b80770d7a0ccc19580f301b61a1c08b40db88b613dc1ab40778e621cdc1cd876d0e661cd43b580df066601dc1f28e171b1e28245a892a3021101de39880230e6a08d4398807d00461db439987130e6a1dac39b80db030a4a8c4708d7f222a059403b81370245036e01187310e6a036a06fc7310e6e008c3998735048208d406dc5c71b4101f639887370736008c39980db01be0434088833100fa055409386bd1ab631ac094817b17e2337a0aac7370e66) (q (ReplayFast.packedGroup 6 0x1c4012830280e3003c52980708137224c011800f14a6026c038c0ad0a1601c2056c015013a22a44058a53008608fc0b080698f0a01a204dc015013a22a44058a530ea2005c012892f008608fc907809a81572dd438e863f0e920a52046c0510a5a375482440238ea2008c0e34069817a0ab2011c0cb0ea2003c04e88a910f2008c0cb823f0ca100c654085ef25be07fc0184067970a009a01dc011105d008e034800f01560d444ba810300ce02343c88023007502360348c5300cf019c2f880690d9a1d8c02f4067815602744548865102e202c45384bf00d2009c181808d015a019c29286350c6e1df44f1819522c6330c1d885d90c1207f417f83cf09564d1c41040ad81560274454880b0606483c123881700d20234056800912ce02ac04e88a910164d12056c09d1152202c0558303241e091c42b89750206009c4558a348157224c007809d115221e46678e39047e4eb200dd3ad05fa006a034c77d015601a456540ab813a22a443c800f0c8e38e411f93ad0d3502964c5802680cf1cf4033409382924fda038c03b020501be03c810280c710440814055908e2e12008c06f0ece01c417887b300de1d9c03882eb25e20bc40598b7d05961fcc38d87e30fce018c17b9299044a00440f583eb24fe1e3402a877b027d00463b183e1109a00443d584b9267e4a0c49c84e300a901c63b3806f13ae1d9404992eb00e200741f291170e35024e05c87b301260f9438d40938f6602943e68093232e1e2c3dc81670f95024e3b18027049a226a038c7690ece1d949758edd03c501be03786f70ed21d8c3b2851707d61ecc2d1406f8e361d8c055806f0022093403880110ed21d8c3b3876501260bb498a8c97180901c63b483e505c2078c0f38363043501be3b487630eca0b2c1f085a307be0dd41bb81eb015a02e416e87f300e227ec3c6927f01d2209c46286f325b601bc27388228157005438280ab00220f841ef837503d61fcc462878c81571d8c96d40a58ec64cfc00883df0e350266362805e812f02042e5403d8d8e00f204ac01526490246124835c811b483c95c823f0189002e005830e80ff002c4c7407d8016447a03dc00b161d01de005913a80e7002c6ef4065801644c202fc00b0ee10176005872e80a320ac49d404d96320cf45b5404b82b229e201fc33f07460b8a01ec00b15d100ee3a888510566177a01cc337035100ce1ff8006805b109c21c8c4e804f352c98b402380161b1c05c829d0bf20d1c5d987651622084c870809303460f74509401b874603ac1e9874d03e1003603a80068017002c399876b0e6e0034027824118e208b45b2400d804e002c24b800d003604e42b180ec8037008c005801b0e661cc43b587371b421af43d982f0801b002c3b687350e6e0e843b5801b001a0bc401187330e621cdc0824027804e008c005801b0eda1ccc39887350ed61cdc125915b03760bc409b80770209009e8ea800a8047002c011810b0a2e1df4005801b0e661dac39b837d03a20542011c7350e6e009c3be80231329009e3b6876b004601dc007850080471cd4005876d0e6e00ca006c7b300170034011800b1436006c3b6876b0e0213d42888050801b1c64006804b1436008c388805d00161db438b850b004e17ac34b8575072d009e00d84a100150036005895f001a025c011800b1436006c3b587010a220c540f0400d804e1c54388805d0d021cc40168c8718de003464a402d8e32009c38a871100ba1a0400580730dc20eec01f80970016286c011851103c20bcc28587bd0922082c02e846f0de6006c39987310e6a1dac39b804d0fbe037c01c8917005a4f0c4fa89ef13fe16a46ff4039807600e401e8ca722de337a01fc00b04161c6450d8023004e1c54388805d0d0201cc37083bb007e025c00d87310a220784179805f1bee381c6d6800d8cce003202fc00b11ea158c013805d01fe017c6dd8db71b9236fc1508576807f00ec01f803919ea45bc65d405f850e03fc50d802308de1bcc3d1856880bb286c0118511001613d400d876d0ed61c0418c8051195208141f5404b801613d400d8d4d286e0faa013c01b001613fc0118a1b0eda1c4438c876b0e021444013805100960e5a028c31b0261012e50d801b0ed606dc38040278016160c10788f48047014401192751919008e00587330e6a008c02580271c760fe44f9846b1a5605a467e4027804e002a025c023020612040058e67004f1cc439a85730b85008e01192751c95008e39a810308f649bc733400b8e221cc439a871700ca002c0818023004e161c0e28e4b08f61ab2013c0230016040c03280270095014639887350b65012e03e8050804f012c011800b00ca286c379801b0eda1ccc39a876b087613641fc8961097e293c2358789016e009c02e80db198a33f44e2817b05e6231c6bb405d9b42024466f404b8046002c0818065003637fc2418e06804f0a841498da6804749d4005c02300ca286c379801b0e621cd4013848b0922002c7018e3d1cda03fc63682a10f4a4894025926b0b8d012e00d8e0306ee22d4715400b80361dac38084910916164c285851108de0e6437987310e6a171c2b1926b02b60ddc0058df31bee37bc1f984eb03fa112c41a924523ea012c07e80d31ac6446c068844d037a073c6e78ce91a860eb408d819a8097017c1bd80948017017c07f800b09d6) (ReplayFast.packedGroup 6 0xbc1a69151045a131c9f0400d860202b2005c45f048a3c32004ce1b00160024006842d0866109c1a98109002e410c078802d00ea0394416402d80161b0c295802d1ad20ad42a8805e801b002c006876f0d921b0c8bf8512801b14ac004874f0016003401980350cbe2dd412f814f00ca1da42af4035900a0c9c0054033801614ac21c8093001600cc46980590c4900ce019800b087200d402c93fb0a2500d6019800b241a144a019c00b0066002c21c8009003a023c00f800d0a5626cc1258f391a2617d403c82c701ca01ac021845f00de00d2021c78101a900d67c48e81006e3a1a019c43925c9002e3a780090a5600cc003800b149a05340a293ad019601fc8948bc30fe900ce70d8033005e007429580350ed200242fa85f701861d3c032807300f2355c06f804280670024120808b006a01e42fb874f001214ac04785dd01be31842c581210aa200ca047cd57066a035c1614033806a17dc03c808b018a17d40048eef0066504c0ff812d07ce03849f08d570326023a019c1c707d60cd4a0c80cd18c20444019847c818b0f4c1ed80e0811700d42fa80090bee022c40a857f020e502c64083bd08be214409a827c81232634087809080873c3464080cd0085022e01a85f7190204540e3808b04922142045c0350bea00242fb80791e1a010e0e380431502032c06281a500b7085c09a807122ce0242021c1951e2e03e40518043011500d670d81c700b600d4004813301963c3408b8805081a3e245e78850822f071c065811710a1016e02d8009038e00d409980cb10a23c3408bc091101e21f422f80ff1c7e3e2202dc03500b64a9201ac0cb0a564d7c2af81c7081a045c08e8119006a18c442882490c9e2204409809101aa1e040584119823621440e380cb0231047608b935f0a56157c20681c7019603cc08d885102331e04124804d0231046e0e380cb055a0694124833d0233134c7c44117a6be04560048f0c80171d3c004852b067e001c35d8eef0ed2002c1b54113882e071a071c0e3002d00de251803682233fe4754816f1f6103ce04a802480fb01f402f409580224c92046c1bd10fe22043ec881303920d7407c4071a316072c038808c80c703cc031854a80e3028c04a405d80e204f402e410f931a04d406340b180e204d402e40af81621e0405740fd81fa033a086c0ff08bd04262168e5c820b010403c855a820742b4765818902ee400c9b38fd0813b2c4c04e85ff014d00d63a7803482031a6408140ff8d4a040a079c5af020503a6224810281cb173c25d40e18b9e477a06fc5cf0371009e2f38026812f17ac013407d8be6009a03cc5ef004d01d63b18026807f00fc9d7405b80b606ba036c6f32649015e04b85c680ab032c15b404b9a960a9a023c0cb26f901163bc8074807b001c4ab403b812a263454b8633075d00ce2098102802b12fc24d84a3004e29ec02a4011806200440038103002a071c36382910b9a16cc157882500be00cc7bf81531d1201e453e804b0dd2105411f8f8b008e137c21d40338d8e00c400885b30b9a0abc412805f0206005401e807d10c2009c0748ed500f202f40258a2f09863e22018c4af002200ec02b80310c3a03840138007002a0ccc363803300be011442880cb020601b424a806900f23b82019c007002a1b1c413803305f501a605e80690d1e135203dc68d08bd003e3c0800e8023142c0089396809303bc36b80df01ee0adc05d401180920ccc363850927123324008848f13410046008805f043a076c64e940280931b1c28893970dca384428480f30666142c1ed80e5146e2a04024403180f600546ab8a8107a60aec6648031227e07fc421400f801e248204bc00f012d0136007804c801b003c00640fd801e24aa064c00f0191035600780d4806f003c01b40f9801e075a03ac00f00e90206007808081ef003c13340f5801e07a2077c00f08e903b6007896a81d7003c3bf40e9801e19ba070c00f0515037e00787b481b7003c9bb40d3801e2242068c00f1681033e0078bf4818f003c4d740c5801e2b4a05ec00f14a902ee0078a748173003c55040b7801e2ada059c00f159d02c60078c30815f003c62a40ad801e2daa053c00f180102760078c348137003c5f34095801e2cc2046c00f151902260078b3880e3003c58c4069801e285202ec00f13d1013e00789928097003c51e404381961a3a020c52d004d00d63b2834700b900ce8ad8833009e4c1a011d3ad275e4f340a34021851e3b32007c00f004601c4019863b00420afc02080a716ea0c1c3c890c123561d6c0ab403394a6008c0388035006607cc11f809d1152202c034802300e200d42fb87510eca02ea01ac0710046010c02580eb1aae2a040d881f3119627ac11692f7006a1b2c920404b80461d4404a804b00e2010c04e88a91016008c529808d011207b2046c07111961d8c0118b75235a27ac0588af50119012e02180710046001c9d683a3275e2c6c55381e50095010e05680af013a22a4405802314a6026c021823f00d1026e04d8071019e008a056c0230ea2025405640af80e2008c00383a3275e1e449ce8013015d02b6038802301d60d1c6ab8a8107a607549989173072e1c7415f8b75045a0a5204dc0230ea20252038c751264a008c0078a530ea201c400383a3002616b2038c023002a0274454880b1d26294c449809b26fa))) (q (q (ReplayFast.packedGroup 5 0x2347b881cd009d004607284a3206d003e0008051152e00ec07980908017000400483c5120e019c04e8c0f2075001e7c480ef000200243458469206203d4076806f0dae3ab481e87af010d000e0008009000e014402281c7275a4ebc1d1801b277608fc04a806b1cf203bc319802317860ed43fe800301ca01ec7c481330196000402880090c9a21fc04087d91d2a040c0388015018d0016000804100f23e2402880090042015c0058c81020a1564099840d083e363401382db10fd000e03c8041005d00060368f8d003204ec0018851015e000400180050732004422f8f0d1f1a090c1ae880f1022222442e8f89001e11f40298063038e1444361801316ea23846bf87b900fa148c8be84a300ca16fc4d680ee802702bc00080f3002200141cc8f8d08be003c23e8053038e3c34121835d1022217471480e317a608d41ad80d0801f02bc008800100063c3422f82430d8a01742fc82410026017a000c00302a6000c7bf80af08be000428585cd08a201bc2d98e888003003c01280af002200840158001020e2692015c0af00223c347c6847d00420004821810701860304671801d01ba0b047b68bd30225009605780110afe003c0108000801f000c007885080433c3464080a308f9004e67083a10fc5001605780030022008400287c7004a3dfc0658012804b02bc008800500420582009cf0d1f1214fc0098f76804302bc0088005000609047c480250d860c1c00c823f01962f0c3fa8d5300fa2a8c18f80c9004202e425e8088804338943c0804c8033000c42840058006214422f80af002200141218f0c800b032c0578d91000a00642fc80988033032c0018f8d1ef23aea002c0cb000602bc00880051e1a3e3423e8c811ef2028c2d040058032032c6c880af08fa008436192e720d201f4077902b016a3e24069809d0ba61994002402188fa3e3422f8003038e2dcc029401988be032c00180af00322dcc7b5400f8006003a00cc0cb002204cc7868f8d08fa014c0e380e328163b1c6404003a75a02bc1d180028027036c15483008007004c11a8013275e04cc008802101f602dc05e80cf000614840e393cd00321512010cd0f00264ebc09980110f0202cc05d80a7000635440e393cd0033216c43e8e0f007e03ba001c00700264ebc72280cb0d8609540c68003023e02d42e38bc30b5a00840bc40138022004c039802b00323c62039c013000e00449d6833f279a1d3c0ba40138026001a035c5892759019690b910f047e103442f405d880a261c90440438296011a017c02f004d00d60408558804f025c9958026801f003c02e809a80670044786402f8242187c5b38158805b) (ReplayFast.packedGroup 4 0x1c9928001001233ec00785cb13cd003e9928007000233ec00b80090d8602a4234800b01de502c07e80e900063c3422f885104860084791400b8006002c18380128017000c003932500021b0c0058011085a2d3c22f843908ca021431f8039134e02d4041935904fe2e740074013a64a001c00080030d86002c008842d002e10e45a78b75194608c497b80610026003e99280070006002c007401380ee00b403c400f8eb600045a786c32482003c03c805e801f3e240008009001d00460008b4f0d861194920800925ca4824033830703b203640558f89001f039404e8c0f21c600dc844400b81de0004007800b24121ca42ae80010012015a005c001085a002a007c00118c6012c3928f3919f6002e080845e800f4c9400080311f12000c12080cd001203bc10a81c7000e007c005868b154a3ab403780bb01ea1b5c335400b8002001c29780311f12032c00180cd01de071c319841f001619344408813001e004436b80f700920d7407980b08023071c3198003019a193443b8887000238c403c8034801700440774007800200c40018241019a03bc0e380070016004634685c501d5002e0658001006203bc31980030c9a2204409800f1102204c00080511f1200c400180090a22002c756801100f20104013818f01ce3ee4519816906ba)) (q (ReplayFast.packedGroup 3 0x32c0e38015002e042c00c8004802f44fc35b80010012088c00b8a250032029200ac00100620044001800b019a09040199295002a005c1d2845e80330004004809d181e214481d90251d560a840344017800200241e29117120e007403382c7013a303c7939025059e407a00ac511001d004e06583fd017e0b1401485110181004623e80010062000c00580cd038e3e24079803308be2144065800d008e0cf4154880f09a6010c44484c119d5003e00581c7021a000c00580010062090406680010012172c24a90388017001c00080312726002401e4007812a001c0018001264a002c007830716ea0164025814e801f) (ReplayFast.packedGroup 2 0xd4b264a001c0018001000a1b540288adf1f12071c22f80ff10a2015400640058006002c0008031019a0044003800f038e00cc00480cb0e9a004c18f809f01922144640805b0009004e003874d0006002c00080310482004400780330012004c05080010062003c0088003001603341208033252a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43166 : (runProg 6 (evenMask 217) (s43166,get4 s43166 0) p43166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h91 h94 h96 h104 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s43166 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7437,(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R (R Z5072 u84 84) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5816 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,Z6520,Z2403,Z2403⟩⟩,⟨⟨(R Z189 u76 76),Z3783,(R Z7671 u116 116),(R Z189 u76 76)⟩,⟨Z973,Z5202,Z973,Z973⟩,⟨Z1834,Z5996,Z1834,Z1834⟩,⟨(R Z2663 u116 116),Z6736,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4380,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u112 112) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6160,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6898,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z560 12),Z4931,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u91 Z1378 91),Z5682,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2230,Z6348,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7124,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3608,Z7512,(R u65 Z24 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5133 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1741,(R Z5840 u112 112),Z1741,Z1741⟩,⟨(R (R Z2450 u112 112) u127 127),Z6574,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨Z265,Z3833,Z7737,Z265⟩,⟨Z989,Z5275,Z989,Z989⟩,⟨Z1876,Z6036,Z1876,Z1876⟩,⟨Z2680,(R Z6791 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z418 65),Z4568,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1195,(R Z5525 u112 112),Z1195,Z1195⟩,⟨(R u57 Z2086 57),Z6196,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),Z6949,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,Z4977,Z625,Z625⟩,⟨(R u12 Z1414 12),Z5705,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2250,Z6386,Z2250,Z2250⟩,⟨Z3352,Z7191,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,Z7571,(R u1 Z40 1)⟩,⟨Z868,(R Z5159 u84 84),Z868,Z868⟩,⟨Z1762,Z5860,Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z6622 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z297,(R Z3947 u112 112),Z7799,Z297⟩,⟨Z1070,Z5304,Z1070,Z1070⟩,⟨Z1931,Z6076,Z1931,Z1931⟩,⟨(R Z2745 u61 61),(R Z6827 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z472,(R (R Z4659 u112 112) u117 117),Z472,Z472⟩,⟨(R u121 Z1268 121),Z5557,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,Z6248,Z2151,Z2151⟩,⟨(R u57 Z3030 57),Z7009,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z654,(R Z5028 u127 127),Z654,Z654⟩,⟨(R Z1498 u94 94),(R Z5752 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2282,Z6428,Z2282,Z2282⟩,⟨Z3424,Z7227,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R Z7621 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z912 u84 84),(R (R Z5182 u84 84) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1805,Z5964,Z1805,Z1805⟩,⟨Z2613,Z6672,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),(R Z4134 u84 84),Z7839,(R u71 Z324 71)⟩,⟨Z1114,Z5368,Z1114,Z1114⟩,⟨Z1975,Z6116,Z1975,Z1975⟩,⟨Z2850,Z6878,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z535 91),(R Z4905 u84 84),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1322,(R Z5580 u127 127),Z1322,Z1322⟩,⟨Z2188,Z6304,Z2188,Z2188⟩,⟨(R (R Z3123 u116 116) u128 128),Z7072,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z701 u94 94),(R Z5052 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u96 Z1638 96),(R (R Z5785 u117 117) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2336,Z6478,Z2336,Z2336⟩,⟨Z3491,Z7279,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,Z7468,(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R Z5085 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R Z5822 u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2412,(R Z6528 u116 116),Z2412,Z2412⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3801,(R Z7685 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z977,Z5227,Z977,Z977⟩,⟨Z1848,Z6004,Z1848,Z1848⟩,⟨Z2668,Z6744,Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4392,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1158 71),Z5406,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2062 104),Z6168,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2945 57),Z6903,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z564 12),Z4941,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u91 Z1386 91),(R Z5691 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2237,Z6356,Z2237,Z2237⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7137,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7524,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R Z5137 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,(R (R Z5846 u112 112) u127 127),Z1749,Z1749⟩,⟨(R u64 Z2460 64),Z6588,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z270,Z3859,(R Z7752 u116 116),Z270⟩,⟨Z1032,Z5283,Z1032,Z1032⟩,⟨Z1893,Z6048,Z1893,Z1893⟩,⟨Z2684,Z6798,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z427 65),Z4616,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u32 32),Z5533,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2102 57),Z6212,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2961 121),Z6961,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,Z5000,Z632,Z632⟩,⟨(R u96 Z1433 96),(R Z5710 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2254,Z6400,Z2254,Z2254⟩,⟨Z3372,(R Z7200 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R Z7586 u116 116),(R u1 Z45 1)⟩,⟨Z882,(R Z5170 u84 84),Z882,Z882⟩,⟨Z1773,Z5866,Z1773,Z1773⟩,⟨Z2576,Z6632,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z4068,(R Z7813 u116 116),(R u7 Z306 7)⟩,⟨(R Z1075 u117 117),(R Z5308 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z1951 104),Z6092,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2815 126),Z6841,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,(R (R Z4670 u112 112) u127 127),Z484,Z484⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5562 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6260,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7021,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5035 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5760 u127 127),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2292 u76 76),(R Z6442 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3430,Z7234,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3738,Z7633,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z916 u84 84),(R (R Z5186 u84 84) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1815,Z5972,Z1815,Z1815⟩,⟨Z2632,Z6698,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R Z4160 u84 84),(R Z7851 u116 116),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),(R Z5375 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z6126,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6885,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4913 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1338,(R Z5585 u127 127),Z1338,Z1338⟩,⟨Z2198,Z6312,Z2198,Z2198⟩,⟨(R u126 Z3198 126),Z7084,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z705,(R Z5056 u127 127),Z705,Z705⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5789 u112 112),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2345,(R Z6488 u116 116),Z2345,Z2345⟩,⟨Z3503,Z7287,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,Z7490,(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R Z5110 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,Z5829,Z1723,Z1723⟩,⟨Z2418,Z6548,Z2418,Z2418⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,Z7705,(R u7 (R u1 Z206 1) 7)⟩,⟨Z981,Z5248,Z981,Z981⟩,⟨(R u104 Z1855 104),Z6018,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2672,Z6751,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z368 71),(R Z4408 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5413 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2075 104),Z6178,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z2949 121),Z6910,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z605,Z4949,Z605,Z605⟩,⟨(R u91 Z1390 91),Z5696,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2241,Z6364,Z2241,Z2241⟩,⟨Z3320,Z7157,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7550 u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R (R Z5147 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z5850 u112 112),Z1754,Z1754⟩,⟨Z2507,(R Z6596 u116 116),Z2507,Z2507⟩⟩,⟨⟨Z289,Z3864,Z7758,Z289⟩,⟨Z1044,(R Z5292 u112 112),Z1044,Z1044⟩,⟨Z1899,Z6058,Z1899,Z1899⟩,⟨Z2690,Z6807,Z2690,Z2690⟩⟩,⟨⟨Z436,(R Z4633 u117 117),Z436,Z436⟩,⟨(R u96 Z1222 96),Z5540,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2119 121),Z6224,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R Z5011 u127 127),Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5731 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),Z6410,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3378,Z7207,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,Z7591,(R u65 Z65 65)⟩,⟨Z895,(R (R (R Z5174 u84 84) u112 112) u117 117),Z895,Z895⟩,⟨Z1790,(R (R Z5870 u117 117) u127 127),Z1790,Z1790⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6648 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z4104,Z7820,(R u7 Z315 7)⟩,⟨Z1082,Z5337,Z1082,Z1082⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,⟨Z2826,Z6847,Z2826,Z2826⟩⟩,⟨⟨(R Z488 u76 76),(R Z4707 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1288,(R Z5569 u112 112),Z1288,Z1288⟩,⟨Z2173,Z6280,Z2173,Z2173⟩,⟨Z3071,Z7038,Z3071,Z3071⟩⟩,⟨⟨Z682,(R Z5040 u112 112),Z682,Z682⟩,⟨(R Z1579 u27 27),(R Z5771 u112 112),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2310,Z6452,Z2310,Z2310⟩,⟨Z3446,Z7251,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3756,Z7648,(R u12 Z152 12)⟩,⟨(R Z941 u27 27),(R Z5190 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1820,Z5980,Z1820,Z1820⟩,⟨Z2655,Z6708,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z332 71),(R Z4179 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),(R Z5381 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6134,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6889,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4919 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u91 Z1369 91),Z5666,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2219,Z6320,Z2219,Z2219⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7093 u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5064 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5795 u127 127),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6500,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,Z7339,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7502,(R u65 Z20 65)⟩,⟨Z773,(R Z5127 u84 84),Z773,Z773⟩,⟨Z1734,(R Z5836 u127 127),Z1734,Z1734⟩,⟨Z2438,(R Z6564 u116 116),Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,Z7717,(R u71 (R u65 Z232 65) 71)⟩,⟨Z985,Z5266,Z985,Z985⟩,⟨(R Z1868 u116 116),Z6028,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2676,Z6779,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z389 1),(R Z4420 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5417 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u104 Z2080 104) u112 112),Z6188,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z618,Z4968,Z618,Z618⟩,⟨Z1394,Z5700,Z1394,Z1394⟩,⟨Z2245,Z6372,Z2245,Z2245⟩,⟨Z3326,(R Z7168 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R Z7562 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z5152 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5854,Z1758,Z1758⟩,⟨(R u57 Z2518 57),Z6608,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,Z3881,Z7776,Z293⟩,⟨Z1050,(R (R Z5297 u112 112) u127 127),Z1050,Z1050⟩,⟨(R Z1921 u117 117),Z6068,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6816 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4646 u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1231 u84 84),Z5549,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2126 121),Z6232,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z6988,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z650,Z5019,Z650,Z650⟩,⟨Z1490,Z5741,Z1490,Z1490⟩,⟨(R u12 Z2262 12),Z6420,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3386,(R Z7213 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7596,(R u65 Z69 65)⟩,⟨Z908,(R Z5178 u84 84),Z908,Z908⟩,⟨Z1796,Z5956,Z1796,Z1796⟩,⟨(R Z2608 u116 116),Z6660,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4122 u84 84),Z7829,(R u71 Z319 71)⟩,⟨Z1103,(R Z5356 u112 112),Z1103,Z1103⟩,⟨(R u104 Z1963 104),Z6108,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2839,Z6865,Z2839,Z2839⟩⟩,⟨⟨(R Z492 u76 76),(R Z4730 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1312 u58 58),Z5575,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2183,Z6292,Z2183,Z2183⟩,⟨(R (R Z3118 u116 116) u128 128),Z7043,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z691,Z5045,Z691,Z691⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5776,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6464,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z7268,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3776,Z7663,(R u12 Z161 12)⟩,⟨(R u91 Z961 91),Z5197,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1827,Z5988,Z1827,Z1827⟩,⟨Z2659,Z6731,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),Z4245,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5397 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6144,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u104 Z2907 104),Z6893,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u12 Z556 12),Z4925,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u91 Z1374 91),(R Z5673 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2224,Z6336,Z2224,Z2224⟩,⟨Z3231,Z7110,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),(R Z5068 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5805,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),Z6508,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z7403,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7447,(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R (R Z5081 u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5817 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2404,Z6522,Z2404,Z2404⟩⟩,⟨⟨(R Z190 u84 84),Z3784,Z7672,(R Z190 u84 84)⟩,⟨Z974,Z5206,Z974,Z974⟩,⟨Z1838,Z5998,Z1838,Z1838⟩,⟨(R Z2664 u116 116),Z6737,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4384,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z5403,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6162 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z6899 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4932,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u91 Z1379 91),(R Z5683 u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2233,Z6350,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7133,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,Z7518,(R u65 Z25 65)⟩,⟨Z811,(R (R Z5134 u84 84) u117 117),Z811,Z811⟩,⟨Z1743,(R Z5841 u112 112),Z1743,Z1743⟩,⟨(R (R Z2451 u112 112) u127 127),Z6576,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z267,Z3837,Z7742,Z267⟩,⟨Z990,(R Z5276 u127 127),Z990,Z990⟩,⟨Z1879,Z6040,Z1879,Z1879⟩,⟨Z2681,Z6793,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z421 65),Z4582,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R Z5528 u117 117),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2089 57),Z6200,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2958 121),Z6952,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z628,(R Z4978 u127 127),Z628,Z628⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5706 u127 127),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u12 Z2251 12),Z6390,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3353,Z7192,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7577,(R u1 Z41 1)⟩,⟨Z875,(R Z5163 u84 84),Z875,Z875⟩,⟨Z1763,(R Z5861 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R Z6624 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z298,(R Z3971 u127 127),(R Z7801 u116 116),Z298⟩,⟨(R Z1072 u117 117),Z5305,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6080,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z6829,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z473,(R Z4666 u112 112),Z473,Z473⟩,⟨(R u121 Z1270 121),(R Z5558 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6250,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z7016,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z657,(R Z5029 u112 112),Z657,Z657⟩,⟨Z1499,(R Z5754 u112 112),Z1499,Z1499⟩,⟨(R Z2289 u112 112),Z6434,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3425,Z7228,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,Z7622,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z5183 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1808,Z5966,Z1808,Z1808⟩,⟨Z2619,Z6690,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z325 71),(R Z4136 u84 84),(R Z7840 u116 116),(R u71 Z325 71)⟩,⟨Z1115,Z5371,Z1115,Z1115⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨Z2857,(R Z6879 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z538 91),(R Z4909 u84 84),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1328,(R Z5582 u117 117),Z1328,Z1328⟩,⟨Z2189,Z6306,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7078,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5053 u117 117) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u96 Z1640 96),Z5786,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2339,Z6480,Z2339,Z2339⟩,⟨Z3498,Z7280,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z7473,(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z5086 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5826,Z1706,Z1706⟩,⟨Z2413,Z6532,Z2413,Z2413⟩⟩,⟨⟨Z194,Z3803,Z7690,Z194⟩,⟨Z978,(R Z5231 u117 117),Z978,Z978⟩,⟨(R u104 Z1849 104),Z6008,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2669,(R Z6746 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z365 71),(R Z4395 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5407 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2068 104),Z6172,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z565 12),Z4946,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u91 Z1387 91),(R (R Z5692 u112 112) u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨Z3317,Z7148,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7529 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z5138 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R (R Z5847 u112 112) u117 117),Z1750,Z1750⟩,⟨Z2461,Z6590,Z2461,Z2461⟩⟩,⟨⟨Z271,Z3860,Z7753,Z271⟩,⟨Z1034,(R Z5284 u127 127),Z1034,Z1034⟩,⟨Z1894,Z6052,Z1894,Z1894⟩,⟨Z2685,Z6803,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z428 65),(R Z4619 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),Z5534,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2112 121),Z6218,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z6964,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R Z5001 u127 127),Z635,Z635⟩,⟨Z1447,Z5715,Z1447,Z1447⟩,⟨(R u12 Z2255 12),Z6404,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3373,Z7203,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z7588,(R u65 Z62 65)⟩,⟨Z885,(R (R Z5171 u84 84) u127 127),Z885,Z885⟩,⟨Z1787,(R Z5867 u127 127),Z1787,Z1787⟩,⟨(R (R Z2581 u54 54) u58 58),Z6638,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z4084,Z7814,(R u7 Z308 7)⟩,⟨Z1076,(R (R Z5309 u117 117) u127 127),Z1076,Z1076⟩,⟨(R u104 Z1952 104),(R Z6094 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2816 126),Z6842,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z485,(R (R Z4671 u112 112) u127 127),Z485,Z485⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5564,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6264,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7023,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5036 u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1575 u27 27) u32 32),Z5766,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6444 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3441,Z7241,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,Z7636,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R (R Z5187 u84 84) u117 117),Z917,Z917⟩,⟨Z1816,Z5974,Z1816,Z1816⟩,⟨Z2634,Z6700,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4164 u84 84) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),(R Z5378 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z6128,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2874 u117 117),Z6886,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4915 u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R Z1339 u94 94),(R Z5586 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,Z6314,Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z7085,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5057 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5790,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2346,Z6492,Z2346,Z2346⟩,⟨Z3505,(R Z7288 u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z7491,(R u1 Z17 1)⟩,⟨Z754,(R (R Z5111 u84 84) u117 117),Z754,Z754⟩,⟨Z1724,(R Z5831 u127 127),Z1724,Z1724⟩,⟨Z2423,Z6554,Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,Z7712,(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z5256,Z982,Z982⟩,⟨(R u104 Z1857 104),Z6020,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2673,Z6754,Z2673,Z2673⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4412,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1169 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u104 Z2077 104) u112 112),Z6180,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u121 Z2950 121),Z6911,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z606,Z4950,Z606,Z606⟩,⟨(R u91 Z1391 91),(R Z5697 u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,Z6366,Z2242,Z2242⟩,⟨Z3321,Z7159,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7551,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5148 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R (R Z5851 u112 112) u127 127),Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z6600,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z290,Z3866,(R Z7764 u116 116),Z290⟩,⟨Z1046,(R Z5293 u112 112),Z1046,Z1046⟩,⟨Z1902,Z6060,Z1902,Z1902⟩,⟨Z2691,Z6808,Z2691,Z2691⟩⟩,⟨⟨Z440,(R Z4636 u117 117),Z440,Z440⟩,⟨(R u96 Z1223 96),Z5542,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2121 121),(R Z6226 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6978,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z646,(R Z5014 u112 112),Z646,Z646⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5734 u112 112) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,Z6412,Z2259,Z2259⟩,⟨Z3382,Z7208,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,Z7593,(R u65 Z66 65)⟩,⟨Z897,(R (R Z5175 u84 84) u112 112),Z897,Z897⟩,⟨Z1791,(R (R Z5871 u117 117) u127 127),Z1791,Z1791⟩,⟨Z2596,Z6650,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z316 7),(R Z4108 u117 117),(R Z7821 u116 116),(R u7 Z316 7)⟩,⟨Z1088,Z5338,Z1088,Z1088⟩,⟨Z1959,Z6102,Z1959,Z1959⟩,⟨Z2827,Z6856,Z2827,Z2827⟩⟩,⟨⟨(R Z489 u76 76),(R Z4716 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1302,(R Z5570 u112 112),Z1302,Z1302⟩,⟨Z2175,Z6284,Z2175,Z2175⟩,⟨(R u64 Z3089 64),Z7039,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z683,(R (R Z5041 u112 112) u127 127),Z683,Z683⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5772 u112 112),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6456,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,Z7253,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z157,Z3759,(R Z7650 u116 116),Z157⟩,⟨(R Z942 u27 27),(R (R Z5191 u84 84) u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1821,Z5982,Z1821,Z1821⟩,⟨Z2656,(R Z6710 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z333 71),Z4197,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z5383 u112 112),Z1129,Z1129⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6136,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2878,Z6890,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4920 u84 84) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1370 91),Z5670,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2220,Z6324,Z2220,Z2220⟩,⟨(R u64 Z3219 64),Z7096,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5065 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5796 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z6502,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,Z7358,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7505,(R u65 Z21 65)⟩,⟨(R Z782 u32 32),(R Z5128 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1735,(R Z5837 u127 127),Z1735,Z1735⟩,⟨Z2440,Z6568,Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,Z7719,(R u71 (R u65 Z233 65) 71)⟩,⟨Z986,(R Z5267 u127 127),Z986,Z986⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨Z2677,Z6783,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z392 1),Z4494,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5522,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6190,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u121 Z2954 121),Z6928,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z620,Z4971,Z620,Z620⟩,⟨(R u12 Z1408 12),(R Z5701 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u12 Z2246 12),Z6376,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3327,Z7188,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R Z7564 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z5154 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,Z5855,Z1759,Z1759⟩,⟨(R u121 Z2535 121),Z6614,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z3885,Z7784,Z294⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨(R Z1922 u117 117),Z6070,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6817,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4648 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1235,(R Z5550 u127 127),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6236,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6994,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z651,(R Z5020 u127 127),Z651,Z651⟩,⟨(R Z1495 u94 94),(R Z5742 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2270,Z6422,Z2270,Z2270⟩,⟨Z3388,Z7216,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,Z7612,(R u65 Z70 65)⟩,⟨Z909,(R (R Z5179 u84 84) u117 117),Z909,Z909⟩,⟨Z1797,Z5958,Z1797,Z1797⟩,⟨(R Z2610 u116 116),Z6664,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4123 u84 84),Z7831,(R u71 Z320 71)⟩,⟨Z1105,Z5361,Z1105,Z1105⟩,⟨(R u104 Z1965 104),Z6110,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2840,(R Z6867 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z493,(R Z4731 u127 127),Z493,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5576 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2185,Z6294,Z2185,Z2185⟩,⟨(R (R Z3119 u116 116) u128 128),Z7049,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z693,(R Z5046 u127 127),Z693,Z693⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5777,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2323,Z6466,Z2323,Z2323⟩,⟨Z3458,Z7272,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z164,Z3778,(R Z7665 u116 116),Z164⟩,⟨(R Z966 u84 84),Z5198,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1828,Z5990,Z1828,Z1828⟩,⟨(R Z2660 u116 116),Z6733,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R Z5399 u112 112) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6148,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2908,Z6894,Z2908,Z2908⟩⟩,⟨⟨(R u12 Z557 12),Z4926,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1375 91),Z5678,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2225,Z6340,Z2225,Z2225⟩,⟨(R Z3237 u61 61),Z7111,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5069 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5806 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2396 u112 112),Z6510,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3531,(R Z7409 u116 116),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,Z7449,(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R Z5082 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5820 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2407,Z6524,Z2407,Z2407⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3799,Z7674,(R (R Z191 u76 76) u84 84)⟩,⟨Z975,(R Z5207 u127 127),Z975,Z975⟩,⟨(R u104 Z1845 104),Z6000,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2665,Z6738,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z362 71),Z4388,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z5404 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2057 104),(R Z6164 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z562 12),Z4935,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u91 Z1381 91),(R Z5686 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2235,Z6352,Z2235,Z2235⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7134,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,Z7519,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z5135 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5842 u112 112) u127 127),Z1744,Z1744⟩,⟨(R (R Z2452 u112 112) u127 127),Z6580,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨Z268,Z3854,(R Z7746 u116 116),Z268⟩,⟨Z996,Z5280,Z996,Z996⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨Z2682,Z6795,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z422 65),Z4584,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,(R Z5531 u127 127),Z1205,Z1205⟩,⟨(R u57 Z2095 57),Z6204,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2959 121),Z6955,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z629,(R Z4998 u117 117),Z629,Z629⟩,⟨(R u91 Z1424 91),(R Z5707 u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u12 Z2252 12),Z6392,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3357,Z7194,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,Z7578,(R u1 Z43 1)⟩,⟨Z877,(R Z5167 u84 84),Z877,Z877⟩,⟨Z1764,(R Z5862 u127 127),Z1764,Z1764⟩,⟨(R Z2556 u117 117),Z6628,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z304 7),Z4056,Z7802,(R u7 Z304 7)⟩,⟨(R Z1073 u117 117),(R Z5306 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6086,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6832,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,(R Z4667 u112 112),Z476,Z476⟩,⟨(R u121 Z1271 121),(R Z5559 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6252,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7018,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z663,Z5031,Z663,Z663⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,⟨(R (R Z2290 u76 76) u112 112),Z6436,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3427,Z7231,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R Z7628 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z914 u84 84),(R Z5184 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1813,Z5968,Z1813,Z1813⟩,⟨Z2620,Z6692,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z326 71),(R Z4150 u84 84),(R Z7842 u116 116),(R u71 Z326 71)⟩,⟨Z1118,(R Z5372 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6120,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,(R Z6883 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R Z541 u76 76),(R Z4911 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1336 u94 94),(R (R Z5583 u117 117) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2194,Z6308,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7080 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z703 u94 94),Z5054,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u96 Z1649 96),(R Z5787 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,Z6484,Z2342,Z2342⟩,⟨Z3500,(R Z7281 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z7475,(R u1 Z14 1)⟩,⟨(R u71 Z748 71),(R (R Z5087 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5827 u127 127),Z1712,Z1712⟩,⟨Z2415,Z6538,Z2415,Z2415⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,Z7693,(R u7 (R u1 Z195 1) 7)⟩,⟨Z979,Z5233,Z979,Z979⟩,⟨(R u104 Z1851 104),Z6014,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2670,Z6749,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z366 71),Z4397,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z5410,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2069 104),Z6174,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z2947 57),Z6906,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z566 12),Z4947,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u91 Z1388 91),Z5693,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2239,Z6360,Z2239,Z2239⟩,⟨Z3318,Z7149,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7546,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z5142 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,(R (R Z5848 u112 112) u117 117),Z1752,Z1752⟩,⟨(R u64 Z2464 64),Z6592,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z287,Z3861,Z7755,Z287⟩,⟨Z1038,Z5287,Z1038,Z1038⟩,⟨Z1895,Z6054,Z1895,Z1895⟩,⟨Z2686,(R Z6804 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z430 65),Z4630,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R Z5538 u117 117),Z1212,Z1212⟩,⟨(R u121 Z2115 121),Z6220,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),Z6972,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,(R Z5005 u112 112),Z637,Z637⟩,⟨Z1461,(R Z5716 u127 127),Z1461,Z1461⟩,⟨Z2256,Z6406,Z2256,Z2256⟩,⟨Z3375,Z7204,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,Z7589,(R u65 Z63 65)⟩,⟨Z887,(R (R Z5172 u84 84) u112 112),Z887,Z887⟩,⟨Z1788,(R Z5868 u127 127),Z1788,Z1788⟩,⟨(R (R Z2582 u54 54) u58 58),Z6644,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z311 7),Z4088,(R Z7817 u116 116),(R u7 Z311 7)⟩,⟨Z1077,(R Z5311 u127 127),Z1077,Z1077⟩,⟨(R u104 Z1953 104),(R Z6096 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2818 126),Z6844,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z486,(R (R Z4672 u112 112) u127 127),Z486,Z486⟩,⟨(R u121 Z1279 121),(R Z5565 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,Z6268,Z2166,Z2166⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7024,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z679,(R (R Z5038 u112 112) u117 117),Z679,Z679⟩,⟨(R Z1577 u32 32),(R Z5768 u112 112),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6448,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3443,Z7242,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3741,Z7639,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u27 27),(R (R Z5188 u84 84) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1817,Z5976,Z1817,Z1817⟩,⟨Z2651,(R Z6702 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z330 71),(R Z4170 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),Z5379,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z6130,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6887,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4917 u84 84) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1340 u94 94),Z5661,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2210,Z6316,Z2210,Z2210⟩,⟨(R u126 Z3205 126),Z7087,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5059 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5792 u117 117),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2347,Z6496,Z2347,Z2347⟩,⟨Z3506,Z7303,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7499 u116 116),(R u1 Z18 1)⟩,⟨Z758,(R Z5113 u84 84),Z758,Z758⟩,⟨Z1726,(R Z5832 u117 117),Z1726,Z1726⟩,⟨Z2425,Z6560,Z2425,Z2425⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,Z7714,(R u71 (R u65 Z221 65) 71)⟩,⟨Z983,(R Z5257 u127 127),Z983,Z983⟩,⟨Z1859,(R Z6022 u116 116),Z1859,Z1859⟩,⟨Z2674,Z6760,Z2674,Z2674⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4416,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1171 71),Z5415,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u104 Z2078 104) u112 112),Z6184,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u121 Z2951 121),Z6913,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z609,(R Z4951 u127 127),Z609,Z609⟩,⟨(R u91 Z1392 91),(R Z5698 u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2243,Z6368,Z2243,Z2243⟩,⟨Z3322,Z7160,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7553,(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R Z5150 u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R (R Z5852 u112 112) u127 127),Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z291,Z3868,Z7765,Z291⟩,⟨Z1047,(R (R Z5294 u112 112) u117 117),Z1047,Z1047⟩,⟨Z1919,Z6064,Z1919,Z1919⟩,⟨Z2692,Z6811,Z2692,Z2692⟩⟩,⟨⟨(R u12 Z452 12),Z4644,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1224,Z5543,Z1224,Z1224⟩,⟨(R u121 Z2123 121),(R Z6228 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6982,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,(R Z5017 u117 117),Z647,Z647⟩,⟨Z1485,(R Z5736 u112 112),Z1485,Z1485⟩,⟨(R u12 Z2260 12),Z6416,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3384,Z7209,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7594,(R u65 Z67 65)⟩,⟨Z899,(R (R Z5176 u84 84) u112 112),Z899,Z899⟩,⟨Z1793,(R Z5872 u127 127),Z1793,Z1793⟩,⟨Z2605,Z6652,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z317 7),Z4116,Z7822,(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5339 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1961 104),Z6104,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2830,Z6859,Z2830,Z2830⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4719 u117 117) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5571 u112 112) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,(R Z6286 u116 116),Z2177,Z2177⟩,⟨Z3091,Z7041,Z3091,Z3091⟩⟩,⟨⟨Z687,(R Z5043 u117 117),Z687,Z687⟩,⟨(R u96 Z1581 96),(R (R Z5773 u112 112) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6460,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,(R Z7255 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3763,Z7651,(R u12 Z158 12)⟩,⟨(R Z943 u27 27),(R (R Z5192 u84 84) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1822,Z5984,Z1822,Z1822⟩,⟨Z2657,(R Z6712 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5388,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6138,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2885,Z6891,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z554 12),Z4921,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u91 Z1372 91),(R Z5671 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2222,Z6328,Z2222,Z2222⟩,⟨(R u64 Z3220 64),Z7097,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5066 u84 84) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5800 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6504,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7377,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,Z7508,(R u65 Z22 65)⟩,⟨(R u96 Z787 96),(R (R Z5131 u84 84) u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1736,(R Z5838 u112 112),Z1736,Z1736⟩,⟨(R (R Z2448 u112 112) u127 127),Z6570,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨Z247,Z3825,(R Z7728 u116 116),Z247⟩,⟨Z987,(R Z5270 u112 112),Z987,Z987⟩,⟨Z1873,Z6032,Z1873,Z1873⟩,⟨Z2678,Z6787,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z398 1),Z4548,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,Z5523,Z1177,Z1177⟩,⟨(R (R u104 Z2082 104) u112 112),Z6192,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u121 Z2955 121),Z6939,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z621,(R Z4975 u117 117),Z621,Z621⟩,⟨Z1409,(R Z5702 u117 117),Z1409,Z1409⟩,⟨Z2248,Z6378,Z2248,Z2248⟩,⟨Z3328,Z7189,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z7566 u116 116),(R u1 Z38 1)⟩,⟨Z859,(R Z5155 u84 84),Z859,Z859⟩,⟨Z1760,(R Z5858 u117 117),Z1760,Z1760⟩,⟨(R u121 Z2541 121),Z6618,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,Z3886,Z7793,Z295⟩,⟨Z1054,(R Z5302 u127 127),Z1054,Z1054⟩,⟨(R Z1923 u117 117),Z6072,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6818,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R Z4651 u112 112),Z459,Z459⟩,⟨(R u57 Z1242 57),Z5551,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z6240,Z2131,Z2131⟩,⟨(R u57 Z3021 57),Z6997,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z652,Z5021,Z652,Z652⟩,⟨(R Z1496 u94 94),(R Z5748 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2271,Z6424,Z2271,Z2271⟩,⟨Z3390,Z7217,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R Z7616 u116 116),(R u65 Z71 65)⟩,⟨Z910,(R Z5180 u84 84),Z910,Z910⟩,⟨Z1799,Z5960,Z1799,Z1799⟩,⟨Z2611,(R Z6668 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z321 71),(R Z4124 u84 84),(R Z7832 u116 116),(R u71 Z321 71)⟩,⟨Z1108,(R Z5362 u127 127),Z1108,Z1108⟩,⟨(R u104 Z1966 104),Z6112,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2848,Z6870,Z2848,Z2848⟩⟩,⟨⟨(R Z519 u27 27),(R Z4732 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5577 u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2186,Z6296,Z2186,Z2186⟩,⟨(R Z3120 u128 128),(R Z7051 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z696,(R Z5047 u117 117),Z696,Z696⟩,⟨(R u91 Z1591 91),(R Z5778 u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2325,Z6468,Z2325,Z2325⟩,⟨Z3473,Z7275,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z180,Z3780,Z7667,Z180⟩,⟨Z971,Z5200,Z971,Z971⟩,⟨Z1832,Z5992,Z1832,Z1832⟩,⟨(R Z2661 u116 116),Z6734,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4260,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5400 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6154,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u104 Z2914 104),Z6895,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u12 Z558 12),Z4927,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u91 Z1376 91),(R Z5679 u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2226,(R Z6342 u116 116),Z2226,Z2226⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7114,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5070 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5810 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,⟨Z3534,Z7413,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R Z7451 u116 116),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R (R Z5084 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5821 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2409,(R Z6526 u116 116),Z2409,Z2409⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3800,(R Z7683 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z976,Z5223,Z976,Z976⟩,⟨Z1846,Z6002,Z1846,Z1846⟩,⟨Z2667,Z6742,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z363 71),Z4390,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5405,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2059 104),Z6166,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2941 57),Z6902,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4936 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u91 Z1384 91),(R Z5690 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2236,Z6354,Z2236,Z2236⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7135 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,(R Z7520 u116 116),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z5136 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5845 u112 112),Z1746,Z1746⟩,⟨(R Z2453 u127 127),Z6586,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z269,Z3858,Z7748,Z269⟩,⟨Z1023,Z5282,Z1023,Z1023⟩,⟨Z1888,Z6046,Z1888,Z1888⟩,⟨Z2683,Z6796,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z424 65),Z4590,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1206 u32 32),Z5532,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2100 57),Z6208,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2960 121),Z6956,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z631,Z4999,Z631,Z631⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5709,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2253,(R Z6394 u116 116),Z2253,Z2253⟩,⟨Z3359,Z7198,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,Z7581,(R u1 Z44 1)⟩,⟨Z879,(R (R Z5168 u84 84) u117 117),Z879,Z879⟩,⟨Z1765,(R Z5864 u117 117),Z1765,Z1765⟩,⟨Z2560,Z6630,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z4060,(R Z7806 u116 116),(R u7 Z305 7)⟩,⟨(R Z1074 u117 117),(R Z5307 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6090,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R Z6837 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z483,(R Z4668 u112 112),Z483,Z483⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5561,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2160 u58 58),Z6256,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3047 121),(R Z7020 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5032 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1569,Z5759,Z1569,Z1569⟩,⟨(R (R Z2291 u76 76) u112 112),Z6440,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R Z7632 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,(R Z5185 u84 84),Z915,Z915⟩,⟨Z1814,Z5970,Z1814,Z1814⟩,⟨Z2623,(R Z6694 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z327 71),(R Z4152 u84 84),(R Z7849 u116 116),(R u71 Z327 71)⟩,⟨Z1121,Z5373,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z6124,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6884,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4912 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1337 u94 94),Z5584,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2196,Z6310,Z2196,Z2196⟩,⟨(R u126 Z3197 126),Z7082,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z704 u94 94),(R Z5055 u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5788 u127 127),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2344,(R Z6486 u116 116),Z2344,Z2344⟩,⟨Z3501,Z7282,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R Z7484 u116 116),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R Z5107 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1720,(R Z5828 u117 117),Z1720,Z1720⟩,⟨Z2417,Z6544,Z2417,Z2417⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R Z7695 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z980,(R Z5234 u127 127),Z980,Z980⟩,⟨Z1853,Z6016,Z1853,Z1853⟩,⟨Z2671,Z6750,Z2671,Z2671⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4406 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1165 71),(R Z5411 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2072 104),Z6176,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6907,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z599,(R Z4948 u117 117),Z599,Z599⟩,⟨(R u91 Z1389 91),Z5695,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2240,Z6362,Z2240,Z2240⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7548,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5146 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1753,Z1753⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z6594 u116 116),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩⟩,⟨⟨Z288,Z3862,(R Z7757 u116 116),Z288⟩,⟨Z1041,Z5290,Z1041,Z1041⟩,⟨Z1897,Z6056,Z1897,Z1897⟩,⟨Z2689,Z6805,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z431 65),Z4632,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1217 96),Z5539,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2117 121),Z6222,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2964 121),Z6975,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z641,Z5010,Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5724 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2257 12),Z6408,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3376,Z7205,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7590,(R u65 Z64 65)⟩,⟨Z889,(R (R Z5173 u84 84) u112 112),Z889,Z889⟩,⟨Z1789,(R Z5869 u117 117),Z1789,Z1789⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6646 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z4092,Z7819,(R u7 Z314 7)⟩,⟨Z1079,(R Z5312 u127 127),Z1079,Z1079⟩,⟨(R u104 Z1954 104),Z6098,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2825,(R Z6846 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R Z487 u76 76),(R Z4706 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5567 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z6272,Z2171,Z2171⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z7032 u116 116),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z680,(R Z5039 u112 112),Z680,Z680⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5770 u112 112) u117 117),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2295,Z6450,Z2295,Z2295⟩,⟨Z3445,Z7244,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3754,Z7645,Z141⟩,⟨Z940,(R (R (R Z5189 u84 84) u117 117) u127 127),Z940,Z940⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨Z2652,(R Z6704 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z331 71),(R Z4171 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),Z5380,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z6132,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2876 u127 127),Z6888,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4918 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1368 91),(R Z5665 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2217,Z6318,Z2217,Z2217⟩,⟨(R u126 Z3207 126),Z7091,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5063 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5794,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u126 Z2380 126),Z6498,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3512,Z7322,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z7500,(R u65 Z19 65)⟩,⟨(R u12 Z771 12),(R (R Z5114 u84 84) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1729,(R (R Z5834 u117 117) u127 127),Z1729,Z1729⟩,⟨Z2427,(R Z6562 u116 116),Z2427,Z2427⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3821,(R Z7716 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z984,(R Z5261 u112 112),Z984,Z984⟩,⟨(R u104 Z1862 104),(R Z6024 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2675,(R Z6762 u116 116),Z2675,Z2675⟩⟩,⟨⟨Z387,(R Z4418 u127 127),Z387,Z387⟩,⟨(R u71 Z1172 71),(R Z5416 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2079 104),Z6186,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2952 121),Z6918,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z615,Z4967,Z615,Z615⟩,⟨(R u91 Z1393 91),Z5699,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2244,Z6370,Z2244,Z2244⟩,⟨Z3325,(R Z7161 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7555 u116 116),Z35⟩,⟨(R u65 Z853 65),(R Z5151 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R Z5853 u117 117),Z1757,Z1757⟩,⟨(R u57 Z2515 57),Z6604,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z292,Z3875,(R Z7768 u116 116),Z292⟩,⟨Z1049,(R Z5296 u112 112),Z1049,Z1049⟩,⟨(R Z1920 u117 117),Z6066,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2735,Z6814,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z453 12),(R Z4645 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 Z1228 96),Z5548,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2125 121),Z6230,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6983,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z649,Z5018,Z649,Z649⟩,⟨Z1487,(R (R Z5737 u112 112) u127 127),Z1487,Z1487⟩,⟨(R u12 Z2261 12),Z6418,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3385,Z7211,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7595 u116 116),(R u65 Z68 65)⟩,⟨Z907,(R (R (R Z5177 u84 84) u112 112) u127 127),Z907,Z907⟩,⟨Z1794,Z5954,Z1794,Z1794⟩,⟨(R Z2607 u116 116),Z6658,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4121 u84 84),(R Z7828 u116 116),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5353,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1962 104),Z6106,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2836,(R Z6861 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z491,Z4724,Z491,Z491⟩,⟨(R (R Z1311 u30 30) u58 58),Z5572,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2180,(R Z6288 u116 116),Z2180,Z2180⟩,⟨(R Z3095 u58 58),Z7042,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z689,Z5044,Z689,Z689⟩,⟨(R u96 Z1582 96),Z5774,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6462,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,Z7266,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3775,Z7660,(R u12 Z159 12)⟩,⟨(R u91 Z958 91),Z5194,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1826,Z5986,Z1826,Z1826⟩,⟨Z2658,Z6713,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5395,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6142,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u64 Z2887 64),Z6892,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4923,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u91 Z1373 91),Z5672,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2223,Z6334,Z2223,Z2223⟩,⟨(R u64 Z3221 64),Z7108,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5067 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5801 u112 112) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),Z6506,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z7382,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,Z7509,(R u65 Z23 65)⟩,⟨(R u96 Z798 96),(R Z5132 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1740,(R (R Z5839 u112 112) u117 117),Z1740,Z1740⟩,⟨(R Z2449 u112 112),Z6572,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z262,Z3830,Z7729,Z262⟩,⟨Z988,Z5274,Z988,Z988⟩,⟨Z1874,Z6034,Z1874,Z1874⟩,⟨Z2679,Z6789,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z415 65),Z4566,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,Z5524,Z1182,Z1182⟩,⟨Z2083,Z6194,Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6942,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z623,Z4976,Z623,Z623⟩,⟨(R u12 Z1410 12),(R (R Z5704 u117 117) u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2249 12),Z6380,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3351,Z7190,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z7568,(R u1 Z39 1)⟩,⟨Z864,(R (R Z5158 u84 84) u112 112),Z864,Z864⟩,⟨Z1761,(R (R Z5859 u117 117) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2542 121),Z6620,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,Z3887,Z7797,Z296⟩,⟨Z1060,(R Z5303 u117 117),Z1060,Z1060⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R (R Z2744 u54 54) u61 61),Z6819,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z465,(R Z4655 u112 112),Z465,Z465⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5556,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨(R u57 Z3029 57),(R Z6999 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z653,(R Z5022 u112 112),Z653,Z653⟩,⟨(R Z1497 u94 94),(R (R Z5749 u117 117) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2276,Z6426,Z2276,Z2276⟩,⟨Z3415,Z7223,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,Z7617,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z911 u84 84),(R Z5181 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1802,Z5962,Z1802,Z1802⟩,⟨(R Z2612 u116 116),Z6670,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4133 u84 84),Z7837,(R u71 Z322 71)⟩,⟨Z1109,(R Z5366 u112 112),Z1109,Z1109⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨Z2849,(R Z6872 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u91 Z531 91),(R Z4904 u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1316,Z5579,Z1316,Z1316⟩,⟨Z2187,Z6300,Z2187,Z2187⟩,⟨(R Z3121 u116 116),Z7064,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z699 u94 94),(R Z5050 u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 Z1637 96),Z5781,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2330,Z6472,Z2330,Z2330⟩,⟨Z3488,Z7277,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3782,Z7669,(R (R Z188 u76 76) u84 84)⟩,⟨Z972,(R Z5201 u112 112),Z972,Z972⟩,⟨Z1833,Z5994,Z1833,Z1833⟩,⟨(R Z2662 u116 116),Z6735,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4276,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5401 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6158,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2920 104),Z6897,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u12 Z559 12),Z4929,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 Z1377 91),(R Z5680 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2228,(R Z6344 u116 116),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7120,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z5071 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R (R Z5813 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,Z6518,Z2402,Z2402⟩,⟨Z3545,Z7427,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43166 ok43166)
