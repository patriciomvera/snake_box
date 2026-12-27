import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s9559 : Store4 := (node (node (node (node (node (lf 155653) (lf 2023635) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 3359103) (lf 125906229502117) (lf 125906229502117)) (node (lf 135252682399922) (lf 98966515908636) (lf 135252682399922) (lf 135252682399922)) (node (lf 14564376788) (lf 81366679207956) (lf 14564376788) (lf 14564376788))) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288670217) (lf 94569274638376) (lf 3288670217) (lf 3288670217)) (node (lf 4094124085) (lf 7822239236948668891180) (lf 4094124085) (lf 4094124085)) (node (lf 23623090208) (lf 1044953871544025120) (lf 23623090208) (lf 23623090208))) (node (node (lf 119307280490633) (lf 3522875) (lf 119307280490633) (lf 119307280490633)) (node (lf 26941055131661) (lf 1474612) (lf 26941055131661) (lf 26941055131661)) (node (lf 6778691653) (lf 8043744285419708792884) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 127557845188682) (lf 1892455) (lf 1892455))) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (node (lf 12550840499) (lf 1884262) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 118756382785544) (lf 6107619411) (lf 6107619411)) (lf 61030076604459))) (node (node (node (lf 9740061028098951421956) (lf 1728691) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 10847144907794660253730) (lf 85772107743256) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 450601) (lf 102265050841116) (lf 450601) (lf 450601)) (node (lf 1558297154224275482) (lf 87963749056534) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 116558702772373) (lf 3244321) (lf 116558702772373) (lf 116558702772373)) (node (lf 92919941079177) (lf 98967589650476) (lf 92919941079177) (lf 92919941079177)) (node (lf 4094074909) (lf 7822257251347178405932) (lf 4094074909) (lf 4094074909)) (node (lf 15504023779) (lf 1044953871946678310) (lf 15504023779) (lf 15504023779))) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 1441965) (lf 125356540198966) (lf 1441965) (lf 1441965)) (node (lf 15302557893) (lf 125356405981236) (lf 15302557893) (lf 15302557893)) (lf 135805189808295)) (node (node (lf 2214830105) (lf 3252619) (lf 2214830105) (lf 2214830105)) (node (lf 33538661720085) (lf 92369177608216) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 6494001586253917896712) (lf 1744981) (lf 1744981)) (lf 7315742821))) (node (node (node (lf 1140957193) (lf 16577650871) (lf 1140957193) (lf 1140957193)) (node (lf 15436529831) (lf 116558433779736) (lf 15436529831) (lf 15436529831)) (node (lf 335897) (lf 8412526037910170271784) (lf 335897) (lf 335897)) (node (lf 1826911) (lf 13153894422) (lf 1826911) (lf 1826911))) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (node (lf 128104447385737) (lf 117659287601196) (lf 128104447385737) (lf 128104447385737)) (node (lf 12819325111) (lf 8412697176895033917484) (lf 12819325111) (lf 12819325111)) (node (lf 59930430972003) (lf 1044953872617766960) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 10478020867438799962132) (lf 3359067) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 3288719399) (lf 1523770) (lf 3288719399) (lf 3288719399)) (node (lf 4765294601) (lf 125356540198966) (lf 4765294601) (lf 4765294601)) (lf 860263)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (node (lf 12148048020) (lf 119856968712216) (lf 12148048020) (lf 12148048020)) (node (lf 186922681532436) (lf 107761266884616) (lf 186922681532436) (lf 186922681532436)) (lf 7315693613))) (node (node (node (lf 3288604689) (lf 25636356158) (lf 3288604689) (lf 3288604689)) (node (lf 2751782921) (lf 94568469331996) (lf 2751782921) (lf 2751782921)) (node (lf 11584825526706189451290) (lf 6715425585324827770924) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14967062742) (lf 118758261948442) (lf 14967062742) (lf 14967062742))) (node (node (lf 18143619751945) (lf 3227961) (lf 18143619751945) (lf 18143619751945)) (node (lf 58827831877675) (lf 100067638165556) (lf 58827831877675) (lf 58827831877675)) (node (lf 12752126112) (lf 6863008549512073887796) (lf 12752126112) (lf 12752126112)) (node (lf 128108474179749) (lf 127556503011396) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10738704532) (lf 3440993) (lf 10738704532) (lf 10738704532)) (node (lf 11879686313) (lf 125358956118106) (lf 11879686313) (lf 11879686313)) (node (lf 182526178574404) (lf 128658162139236) (lf 182526178574404) (lf 182526178574404)) (lf 15638249700)) (node (node (lf 88253503491431971867082756) (lf 3391869) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 3691307031) (lf 92369446043676) (lf 3691307031) (lf 3691307031)) (node (lf 1761367) (lf 1044953869933412360) (lf 1761367) (lf 1761367)) (lf 1958122)))) (node (node (node (node (lf 872488965) (lf 2023603) (lf 872488965) (lf 872488965)) (node (lf 125355869667493) (lf 3383707) (lf 125355869667493) (lf 125355869667493)) (node (lf 135252212596902) (lf 100066027552796) (lf 135252212596902) (lf 135252212596902)) (node (lf 119311374647448) (lf 118757188091924) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 7046832169) (lf 100066832859176) (lf 7046832169) (lf 7046832169)) (node (lf 4094124077) (lf 8043600165833586163756) (lf 4094124077) (lf 4094124077)) (node (lf 1859683) (lf 1044953871812460580) (lf 1859683) (lf 1859683))) (node (node (lf 118757524668552) (lf 3547567) (lf 118757524668552) (lf 118757524668552)) (node (lf 24741897609229) (lf 116560447045686) (lf 24741897609229) (lf 24741897609229)) (node (lf 6778691653) (lf 117659824472116) (lf 6778691653) (lf 6778691653)) (node (lf 128108608643239) (lf 15571026024) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6375596059) (lf 3482023) (lf 6375596059) (lf 6375596059)) (node (lf 12550856883) (lf 1917034) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 9127018504) (lf 14430150867) (lf 14430150867)) (lf 1949931))) (node (node (node (lf 1245321) (lf 135255098540210) (lf 1245321) (lf 1245321)) (node (lf 127005875314855) (lf 94568200896536) (lf 127005875314855) (lf 127005875314855)) (node (lf 450585) (lf 116558702215196) (lf 450585) (lf 450585)) (node (lf 14899962066) (lf 118757993480214) (lf 14899962066) (lf 14899962066))) (node (node (lf 116560313417877) (lf 3195173) (lf 116560313417877) (lf 116560313417877)) (node (lf 128104447402149) (lf 100067101294636) (lf 128104447402149) (lf 128104447402149)) (node (lf 4094009373) (lf 8633913990591875072044) (lf 4094009373) (lf 4094009373)) (node (lf 15772459235) (lf 127557845188650) (lf 15772459235) (lf 15772459235))) (node (node (lf 18143888236565) (lf 3424597) (lf 18143888236565) (lf 18143888236565)) (node (lf 1417380) (lf 128655075131446) (lf 1417380) (lf 1417380)) (node (lf 1753287) (lf 128654940913716) (lf 1753287) (lf 1753287)) (lf 9076870068535266394278)) (node (node (lf 10625473221738958618640) (lf 3375481) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99517816152213) (lf 98966247473176) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922681647172) (lf 8560036922513145774088) (lf 186922681647172) (lf 186922681647172)) (lf 893035))) (node (node (node (lf 3288473613) (lf 3080296) (lf 3288473613) (lf 3288473613)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (node (lf 1405152774043533336) (lf 98967321215016) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6376087639) (lf 13288128534) (lf 6376087639) (lf 6376087639))) (node (node (lf 1677910037) (lf 3522861) (lf 1677910037) (lf 1677910037)) (node (lf 1044931881915957412) (lf 119858310889516) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12819243169) (lf 119858310889516) (lf 12819243169) (lf 12819243169)) (node (lf 13134568226422340206660) (lf 1044953873557291070) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 10738704532) (lf 3539291) (lf 10738704532) (lf 10738704532)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (node (lf 7047012361) (lf 119861129461846) (lf 7047012361) (lf 7047012361)) (lf 860261)) (node (node (lf 2885984291) (lf 3506553) (lf 2885984291) (lf 2885984291)) (node (lf 1499191) (lf 125354526933016) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 108860778528776) (lf 119311307415701) (lf 119311307415701)) (lf 892973))) (node (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 7046766631) (lf 100066027552796) (lf 7046766631) (lf 7046766631)) (node (lf 12752216242) (lf 8633886968994110799916) (lf 12752216242) (lf 12752216242)) (node (lf 1827034) (lf 14495858714) (lf 1827034) (lf 1827034))) (node (node (lf 1677893641) (lf 3277113) (lf 1677893641) (lf 1677893641)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1613893) (lf 100067638165556) (lf 1613893) (lf 1613893)) (node (lf 127558718603428) (lf 14497136710) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 2214846491) (lf 3490145) (lf 2214846491) (lf 2214846491)) (node (lf 11879678120) (lf 128657491050586) (lf 11879678120) (lf 11879678120)) (node (lf 1728595) (lf 9126903816) (lf 1728595) (lf 1728595)) (lf 15638249640)) (node (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638307581975) (lf 7822194192156302082076) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 2818752524) (lf 119311441748167) (lf 119311441748167)) (lf 1958118)))) (node (node (node (node (lf 1409359877) (lf 1859795) (lf 1409359877) (lf 1409359877)) (node (lf 125356406571173) (lf 3441023) (lf 125356406571173) (lf 125356406571173)) (node (lf 135252682399910) (lf 7822257242551085383708) (lf 135252682399910) (lf 135252682399910)) (node (lf 14564376728) (lf 81366679240724) (lf 14564376728) (lf 14564376728))) (node (node (lf 117110136316053) (lf 3293463) (lf 117110136316053) (lf 117110136316053)) (node (lf 7046766601) (lf 128654135607336) (lf 7046766601) (lf 7046766601)) (node (lf 4094124061) (lf 8633895976193365557292) (lf 4094124061) (lf 4094124061)) (node (lf 6913040483) (lf 1044926379994726438) (lf 6913040483) (lf 6913040483))) (node (node (lf 118757994471560) (lf 3457357) (lf 118757994471560) (lf 118757994471560)) (node (lf 90673421238059478307651620) (lf 117659958689846) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1736901) (lf 8634058110177997701172) (lf 1736901) (lf 1736901)) (node (lf 128108608413863) (lf 1071984269159415912) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6375596055) (lf 3359091) (lf 6375596055) (lf 6375596055)) (node (lf 1482805) (lf 7822176175558769311768) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 87970057289736) (lf 14698586323) (lf 14698586323)) (lf 1925346))) (node (node (node (lf 1376393) (lf 16577781975) (lf 1376393) (lf 1376393)) (node (lf 12215189671) (lf 98966247473176) (lf 12215189671) (lf 12215189671)) (node (lf 434217) (lf 125354795368476) (lf 434217) (lf 434217)) (node (lf 1818843) (lf 999887084514967574) (lf 1818843) (lf 1818843))) (node (node (lf 10256632915856673923090) (lf 3211559) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 97318121824393) (lf 102266124582956) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564735) (lf 102266124582956) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 107763951239216) (lf 15772475619) (lf 15772475619))) (node (node (lf 18143888236557) (lf 3473749) (lf 18143888236557) (lf 18143888236557)) (node (lf 11812577444) (lf 1490998) (lf 11812577444) (lf 11812577444)) (node (lf 1884359) (lf 8043735279319965663286) (lf 1884359) (lf 1884359)) (lf 1908841)) (node (node (lf 10805813401) (lf 3408249) (lf 10805813401) (lf 10805813401)) (node (lf 12148162724) (lf 100065759117336) (lf 12148162724) (lf 12148162724)) (node (lf 186922681647124) (lf 96766150443016) (lf 186922681647124) (lf 186922681647124)) (lf 7315742765))) (node (node (node (lf 2214731785) (lf 25502253116) (lf 2214731785) (lf 2214731785)) (node (lf 2751782949) (lf 125354526933016) (lf 2751782949) (lf 2751782949)) (node (lf 11584834534455804051498) (lf 100066832859176) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 778331) (lf 127557845188630) (lf 778331) (lf 778331))) (node (node (lf 2214797335) (lf 3211569) (lf 2214797335) (lf 2214797335)) (node (lf 1044928033423917192) (lf 125355869110316) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1564833) (lf 8634103141776224976940) (lf 1564833) (lf 1564833)) (node (lf 13134568226422340206628) (lf 108864805060676) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1310877) (lf 3318163) (lf 1310877) (lf 1310877)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 7046995977) (lf 128657222615126) (lf 7046995977) (lf 7046995977)) (lf 860201)) (node (node (lf 2886000675) (lf 3219847) (lf 2886000675) (lf 2886000675)) (node (lf 4228309031) (lf 128653061865496) (lf 4228309031) (lf 4228309031)) (node (lf 118761551708308) (lf 14496628744) (lf 118761551708308) (lf 118761551708308)) (lf 1957999))) (node (node (node (lf 1220629) (lf 3260681) (lf 1220629) (lf 1220629)) (node (lf 26940786647049) (lf 128653330300956) (lf 26940786647049) (lf 26940786647049)) (node (lf 1556667) (lf 98967589650476) (lf 1556667) (lf 1556667)) (node (lf 1827030) (lf 118759067353114) (lf 1827030) (lf 1827030))) (node (node (lf 2214797321) (lf 3309881) (lf 2214797321) (lf 2214797321)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (node (lf 696389) (lf 102266661453876) (lf 696389) (lf 696389)) (node (lf 1044961022799544484) (lf 127556637229126) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 3959873587) (lf 128658162139236) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 972858892499451912) (lf 5839167571) (lf 5839167571)) (lf 15638233256)) (node (node (lf 125905692598437) (lf 3506557) (lf 125905692598437) (lf 125905692598437)) (node (lf 104465887019174) (lf 8633850931400998748188) (lf 104465887019174) (lf 104465887019174)) (node (lf 1108007568621101266) (lf 14495727628) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 811091)))) (node (node (node (node (lf 2483101701) (lf 1859763) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012546469922) (lf 3506559) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 450613) (lf 8633913981795782049820) (lf 450613) (lf 450613)) (node (lf 14564360344) (lf 87963077918742) (lf 14564360344) (lf 14564360344))) (node (node (lf 117110136348821) (lf 3522845) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318121824421) (lf 1376296) (lf 97318121824421) (lf 97318121824421)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 7181475939) (lf 8560081975002093977638) (lf 7181475939) (lf 7181475939))) (node (node (lf 50031738724379) (lf 3375445) (lf 50031738724379) (lf 50031738724379)) (node (lf 11812577444) (lf 119858981978166) (lf 11812577444) (lf 11812577444)) (node (lf 15302557893) (lf 119858847760436) (lf 15302557893) (lf 15302557893)) (lf 127008828350631)) (node (node (lf 1318945) (lf 3506547) (lf 1318945) (lf 1318945)) (node (lf 4094074901) (lf 7895963151853741735960) (lf 4094074901) (lf 4094074901)) (node (lf 14698602707) (lf 972865489569316872) (lf 14698602707) (lf 14698602707)) (lf 15973834978))) (node (node (node (lf 385055) (lf 16577781943) (lf 385055) (lf 385055)) (node (lf 15436415143) (lf 100065759117336) (lf 15436415143) (lf 15436415143)) (node (lf 434201) (lf 94569274638376) (lf 434201) (lf 434201)) (node (lf 1794258) (lf 14495858710) (lf 1794258) (lf 1794258))) (node (node (lf 10256777044239291973655) (lf 3260711) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 97318121808009) (lf 116559775957036) (lf 97318121808009) (lf 97318121808009)) (node (lf 4228341815) (lf 8634031084182186917932) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 108863462883376) (lf 1876069) (lf 1876069))) (node (node (lf 15944730714125) (lf 3490133) (lf 15944730714125) (lf 15944730714125)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (node (lf 7047012421) (lf 119858981978166) (lf 7047012421) (lf 7047012421)) (lf 7047274597)) (node (node (lf 10805805208) (lf 3424633) (lf 10805805208) (lf 10805805208)) (node (lf 12148162708) (lf 116558433779736) (lf 12148162708) (lf 12148162708)) (node (lf 1531270608053633044) (lf 8560081958509419560968) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 893029))) (node (node (node (lf 3288473609) (lf 25636487230) (lf 3288473609) (lf 3288473609)) (node (lf 3288670247) (lf 128653061865496) (lf 3288670247) (lf 3288670247)) (node (lf 11584834534455804051482) (lf 125355600674856) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 778327) (lf 999887084514967578) (lf 778327) (lf 778327))) (node (node (lf 1677910025) (lf 3244337) (lf 1677910025) (lf 1677910025)) (node (lf 1044931881915957384) (lf 1409068) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1450145) (lf 125355869110316) (lf 1450145) (lf 1450145)) (node (lf 13134568226422339960868) (lf 14497120324) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 1286292) (lf 3408225) (lf 1286292) (lf 1286292)) (node (lf 11215841098488869093392) (lf 128657088397396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7181393995) (lf 126459138850916) (lf 7181393995) (lf 7181393995)) (lf 128108608659625)) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (node (lf 4228309015) (lf 8412471988117571960860) (lf 4228309015) (lf 4228309015)) (node (lf 117112082825364) (lf 127552476479496) (lf 117112082825364) (lf 117112082825364)) (lf 16040935654))) (node (node (node (lf 46732801187861) (lf 3293449) (lf 46732801187861) (lf 46732801187861)) (node (lf 2751766537) (lf 1277980) (lf 2751766537) (lf 2751766537)) (node (lf 1532082) (lf 6863008545114027376684) (lf 1532082) (lf 1532082)) (node (lf 2883678) (lf 127557845188634) (lf 2883678) (lf 2883678))) (node (node (lf 119307817394325) (lf 3359035) (lf 119307817394325) (lf 119307817394325)) (node (lf 26941055131685) (lf 128654940913716) (lf 26941055131685) (lf 26941055131685)) (node (lf 827461) (lf 116560312827956) (lf 827461) (lf 827461)) (node (lf 125909249589412) (lf 14898937930) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2080595991) (lf 3391845) (lf 2080595991) (lf 2080595991)) (node (lf 12282405043) (lf 1867876) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 9126985736) (lf 6107603027) (lf 6107603027)) (lf 61030211084331)) (node (node (lf 125906229469349) (lf 3539325) (lf 125906229469349) (lf 125906229469349)) (node (lf 1107989974220161190) (lf 94568469331996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764505) (lf 127557845188620) (lf 119311441764505) (lf 119311441764505)) (lf 203416228479026)))))
set_option maxRecDepth 524288 in
private def p9559 : Prog := (q (q (ReplayFast.packedGroup 6 0xc9208ac107069e04f408a40898112041c1a6408982fe0224093814082ff07cc0f5832e82e307ac0f9831a82b7002419f40e18352098a004c0e10012056c0bf83d302e105fe0cc818f02fd03be0ca834481c3038401380ee82ff0d1c0bf834a831f065c0ca834082e3046c175810b0675056e004827102e2056c093833282b708b412a818f02b60d4a0c7c3d3021e0bc20b8c089024e046c0b8417f82ae0efa0bac20f011606a40eb81ca82e3041c1934089832a0474044416d83a60d620b4c3cb04250476096811c82cb0834105411582be04520b0c1070645056e0cb819e829f083c0814141820e0c82097c1ef03e60cd2063c07d018d0466083810d0629045e06c80cc81ff083c07f40e78496039c0b640d5878e08c202ac301024a0cf200dc0d5003500e60a98054800b00e400240ed8412040a06ec0a701190326179814305dd01be1ba806f07750316108810281870d7401b8382817707bc0d940b982be05aa04ac3b502aa0ef2037c153078501a6115823480cf09b411f817080ab053c1b84051835206ea027c1bf01d90136108820a80970b34023c109054d00b606c80c880470204065401f85a2008c00f802d008e012c133801f053d012e025810b0511012e02b80270093042c083828c808f00b414f826700aa09e40338175049e09540d081910216015c0c6801d02da057c149402d8246098414d802d058608b41278255008e019c02a40478342064402b818d003a0594163402d80aa015c036802700570a3c08782b8803f008c091801f005609841618215043600241138251058e011c0b082c5005a0124147806f00d201440198386805b05fc1be839b0182030c1ce8399026e02bc022402b8046007c0168123009607c410f826d04360f1c10981cf005500b6091804b03e2085412080dd009200b4004804d04ea045a026c0dd025e02ea016c12303e2086c16b80b9034e09dc016804702b6063c169404b81ba041c085804d009e025402582d6812b042c084810700960afc14b82a5004a095a027c12305aa0b7400481ed01720b640238276809b018416a8295057a0f4410381e4803f008c00f82cd009e0b7a025c12303da012c026404f824607c410a821b043e09041e3826d009a084c0e782e300570b840d681e703ea04bc10b401f82ea093c0b4804900c2013c072801f005605b40ad8107031e09ea027c04f02320424049808d00c2048c13082cb042a02e411981d5074a025c04a80c48233048c0e6810904c2021a07bc26d0425013e0308123009e0734109826d04e2087a027c175049e048c0d182150482013c15182b904ae01fc00e80ed02e2081c09d81bc809f0504026c0dd0092048c05c80bb023203dc1bd838f009a013c1c48381007e01ba0a0c061035e0afc152814100fe06c610380ec834701841384175824609cc116826103da07c406e81090426041c0e68141040a068c0c781ff02be0b6c03082d88283079416e82a504a60afa011c2ab01ba008c157817505320494083810905520a8413e8141003a05b4123824f005a09cc11681a3042607340d882b504a701fc0dd4141824a09f412b82b5028209cc11681ff0362084a0a0c24f028205aa0bac10b020e0a2c154805380da008402940238556008c085828a804705d414c802300ad05d600482b3008e09fc129800905660584158810702c605fc154802502e909fe00482b3008e0494120811684fb056c0af818f056506d60d381b484f70a6c16182c705960ae4023801f01720e1213ac275053909e6148810b058505960af816c801305940c740038006002213bc04b023102ee09180ba84eb011c16d427185c607b415b426f85be07a4171426980f6032a130c1ed03e20984165426780da0152130c06105910456130816a817707b405c821b01760452132c26506de02641d342658146025c050836a84c7083c105411b8262038c08d41a5834a06d20aec15d046205b41258284837f081c0df4261849e08b208fc0e1023d097611f825f036607f40b5425b81be090a12bc07f01e1090e10881008447095c0cf417d842205fc0be41ab80f608ba0c5c165031503ee0d581ba810f09bc109401b81f6006c1118086845f037c0764193835a0792035c04d00d5005600a8192809702ec10d4015845e08ec089400580b6012c0028014820b043c14540fd84aa067a069c0fd0406041203ac0d300e9087e13d821e847309a411c424184860902119c2430465089e121822684ab097412d424f84ba093a122c263048900b6141802c847b095411e423b84c208ea115c2750455085613f8214845b09f410a421f84f2085210dc277042907fe13381fe805b09940ff4015802a00b400440618356079200dc06101f6006a0cec19b033a059c0c7419381a60f620c4c21b046d000610f8225000100b6116806a8037006c016416182c2064c0c4426f842a09b413d8278849309c4137423f84f60922118c1970431045e06e812f022d08b6114821b84d2086a05dc283047d022610c8215079a0a0203ac075011202ec11682750461022603a808880030024000802c844309a411042238446098411743d980ea021a1ebc02107ab037c07743d382c605fc011817487a30094077424b84e2092a128c28304a10f3e07080ec815f02bc00643cd850609da1e5c26d04bf09ec12f43c98116040a1e3c2830501) (ReplayFast.packedGroup 6 0x512001c3b706ea05541e14001800200940058002800f0e440a8835e8007001c001801e800f003c003800d00fe04f40ec83c2801f0494006c0070006003404181b90039003600380408007000c06540078002001601281848007000c0008025030a0072001c08104d20772000c001009e000c0008181016201fc002813d0785001603280ed00e5000e00180010246051c00080030306048c00280290065001606483b6800700040278001000a001c0c0807300fe01a40014007800a0004053818102d204cc02180eb00e601fc07f8003827a000a002c00100fe02ac0ec8181008603ac0a7807280030034000800501850006002822f00020394078801701f602a400340058002018400b8005030202a41bc803705d2028404c83b1075202fc06e40058002018400280170152003a002c00100c206040b48035002e02a41bc83a1002a04e41d8812d01420e7c17382e5000a057200ac0e5017e037400a80990751005e000806103b9000600d800b007e005c0518017079e000400d800d04d204ac0b68089010d005e00d8017007f006c01f80b1009d00fe006801b808a00fc028822f00350146000803f00fe01ec085811f02da04ac04340038062024c07280f3022608ec10e8002808b00fc022804f845e01ca022c03f00fe05aa01fc001007e0604014803305e900fe01f8045003f08bc1e7801e808b01140c0801c808b06040ee81b90083052c067403f83020004072803f045e03c402081dd02da001a020c159019900fe0c08001010205b40ee800f008900760a5806e802707841e24001800201340c183c3000205ac0918001017e018a000c0010026005c117800d024a007404880b2803b005c078800d01260104018804d01ca02b400a40178062013407280af00ca06041d483b1012e0052009c001002608bc039800c802705ac000804d00ca02c404081db01c209c4043816102120592000c001045e004c00b801b824a024405a401781ca0134000822f01e2004c003c169006200fc1cf839506f20e8c04f80170762001c1d54017826602341d9801b0751004e0b5800101e200741e7804d00a2033402782710276021c109806701dd0006018804d01ca005c03f818101a201141bc800100260ecc09b83b10142000c046821d075208ec07a811280270dfc099808d07620eac04d80130312000a000c04d01020dfc018800100ba07dc1e2811b0756077c0938086800304cc1d883ab01820002068c0170102034406bc11f003d03460b4801700fe076c09a805c802f00c402680e502d605a40c0800f01260494001821d0476044c079839501f202441d4400f83020de409b80830762005c050803101ca02f4000808d0752034406b82370472044c07c83948003005c05080e501e6044c11c823d072a08dc000800f01ad05ae0ec812503b900561ca83a901f20052001c37900060dfa0b4c181008903b606f814e81c3037c07680e080a306040ac4039807201420a8c1510725030e01480f0817702ec0614095835202520a9c1d302a504960ad8072824700a412b40ef824604940774123860a048c17d412b82d204ac091830682d30cac09282fc82cf01340434015875600541d44119821204620afc00902be0272093c1270612048c17f4127824a04ac196411982320cea085c2690111018e093810b00c5049e18a811105d9018e08482e88093012409181210631012618f8127067100ae024802a8073018c01c837282cb0be4095830e82c30c9c095830282af055c0b0812b06010586072812702ad057e093812102ae0024196415b841e037c1e4403786f200dc1ca40bb83fa02ea0acc1370089033604080cc804f009c0bb405f83de017a0abc2ff02520c72028c37700a20ef2012c02507aa0476039804a820304fc08e40a983a6075418b40658152003202ec20f01be040202dc05d00b601941cb40ef82560ca2008c203040e072a001c0110005015602a812102520c22009c01301dd03b610080ec819f033c1dd405f8286017a0a9c19f04b2092410940c781b2031a09ec1d303a20d5a08ec11d03a605a205dc143017504be06f80c480e304341754035806a01c208ec1d3036d04560d781dc81ef071c0e4820a819f0edc0a88374817f00a41ea407186ce00dc1c5401b80e2006a04ac16302c9015e0138056809b013404a407980f2027615d812305510136026809d003e01840ea81d1054e0b8405bc1f902e9027608f811b013a0b02026c1cd03aa0744153804d05c1027608382cc812b074c16f40798242049c1564073823e09a400f4069811602da031c1cd02a6025202fc25d01ed016e02f805b00c60e3200cc01700320d92003c017019e01cc00380bf013a035c034807881fb058c0be403d811602ca01ac035007a0d82077c0c1019e035a047c0df011d03a601383d481cf01fc11740c384be08fc10f81b701d205ba028c1510771013603e80508077059c0264033818600ec0198360811f023c06240a586da0eb40a883ae814706c40dd409b84ca0294051809b06d102e60f48213079606d2044c1eb025d002608f8009031a064404480fd050d022608e821880130024073834702e2057c09e80890172055c11f80ef0445039e0ad800982360022044c13d02d60564122824c801300240448115024e05840af819501ce09640cf4115822a041c0a0c1f303d6)) (q (ReplayFast.packedGroup 5 0x74003808b01a604b401e8077009a009c0c98213017209ac06a8354800f099c026800300ee084c136825f000e07bc0d24007835e001c080401d803a0452006c00d0222043c189401d803a045a013c19d01f9008e00080218056099c001801d80ee07bc08040038012000c011801d045e0084012831102520bda012c10d0691008e00e822f00460434012813101c6090c1a1819702a5009600e8021045e0152011c01d0042000c011812905f1008e11783128043000c004801d045e059c005c023021a002a00ec04b0007013400e80010012000c01383488007045c004801d0006021c10981f304e609540cf8191032a062c198401d8042074c0124003809a000a00bc0010691000e00b8009003a000c013c1290619000e0048087022e000a00ec017000200241a4401783a600740128129042609b400b830a804b07bc043401d83a6000400e402180020082011c1ef0691008608b8156803f057c0ab401783de097c00b401d80be0cfa00bc1430175002606580170196002200dc04d00f2021a00cc27102cd005e0308001009a09c4109826d02be087a004c0610012000402682710236005602a8086801b01c4174400981960034030800900020054024814102cd00560308001001a00240838171009a0274043400f8232003a006c001001a011c00a810d0675005600680470629003e18a81070625003608b806104e200040268157010d002e0f78316800f07bc1ab4005842609b412f813f036d000e0f781f3066d00060018001023a08bc06f821100ca040a001c00d045e000400380e907ae00140d58081028e07740014005800e003400080e907ae08bc00280e700c207e4030821101be061c00581b903b6033c0e28102800b0034000800701d20f5c06f822f0106061c00282110156040a006c0d70046001c000807300ae07740a380530005002e026800f05c5001e000811d000e00340478001023a001c00a80df025e03dc0bd81c50015005606f8163029a03dc0a7400d82b60532003c11d002a001c0478000800f0054000811d07aa003401281450072047406f8001045e0f5400a800d025e096c0128145006203cc0bc80e503ba070c040803b01b6066c09a800700b600bc1128221047a08a408980a5014200641b2835b00d60d8a006c02901be02540ee800c802b0474073815b03b2005401281450071005608e80e702b6076408e83d5001b003401c4013832607e2006c00d00dd000e00981870005004e0b18026801f0f0400983aa801b05cc014400b828a000a002c14900050006006800500020164036800a801b0014000802100150016006800503010036000804100ae) (q (ReplayFast.packedGroup 3 0x184002c00b0002041c002400b8046005a003c0010006003a002c02106a1000e000800704ce000c08d8061009a004400a4003800a002c006800305bd002e005811b00060af41678121009a021c0fd81e304dd003603080b6800f0004003800c802307ac1714007800e002e08d80c700f2018400c40078002000c15e8003021e0a52002c003004a0c5a001c0050006000400381050551001e0f8811b0035000e0028001035e02141338002800b0004002802d00190016065800700ee01340d7800b0009001e00e804d01260364003808b007a01dc0138029018a004c0084029838202f40c083a9075602e403a402781b2) (ReplayFast.packedGroup 0 0xc0058005000e002403e8271009a000400f80868017))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9559 : (runProg 5 (evenMask 217) (s9559,get4 s9559 0) p9559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h56 h63 h64 h66 h69 h75 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u3 := (R (R u69 (R Z3962 u56 56) 69) u120 120)
  have u36 := (R (R (R u69 (R Z4504 u56 56) 69) u100 100) u120 120)
  have u48 := (R (R (R u69 (R Z4664 u56 56) 69) u112 112) u120 120)
  have u60 := (R (R (R u69 (R Z4724 u56 56) 69) u120 120) u124 124)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have u44 := (R u60 (R u48 (R u36 Z2259 36) 48) 60)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u59 := (R u63 (R u60 (R u57 Z3019 57) 60) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u102 := (R (R (R (R (R Z1974 u70 70) u101 101) u104 104) u110 110) u118 118)
  have u38 := (R (R (R u69 (R Z4544 u56 56) 69) u102 102) u120 120)
  have u40 := (R u48 (R u38 (R u36 Z2041 36) 38) 48)
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have good : Claims4 f s9559 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2956 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z3880,Z908,Z908⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z4949 u56 56) u120 120),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z7041 u75 75) u85 85),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩⟩,⟨⟨Z478,Z3425,Z478,Z478⟩,⟨(R u28 Z987 28),(R u69 Z4124 69),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u62 Z1507 62),Z5212,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z7484 u44 44),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩⟩,⟨⟨Z587,Z3596,Z587,Z587⟩,⟨Z1079,(R (R u69 (R Z4304 u56 56) 69) u120 120),Z1079,Z1079⟩,⟨(R u36 Z1726 36),Z5382,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2613,(R (R Z7838 u44 44) u101 101),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z719 7),Z3823,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z1268 121),(R (R u69 (R Z4700 u56 56) 69) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R (R Z6760 u44 44) u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2735⟩⟩,⟨⟨⟨(R Z162 u3 3),(R u121 Z2963 121),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z940 u3 3),(R u69 Z3976 69),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u60 (R u28 Z1403 28) 60),(R (R Z4976 u56 56) u120 120),(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7190 u75 75) u85 85),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3471,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z999,(R u69 Z4192 69),Z999,Z999⟩,⟨(R u62 Z1519 62),Z5225,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2535 121),(R Z7628 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z652,Z3708,Z652,Z652⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R u69 Z4348 69),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R (R (R Z1764 u66 66) u100 100) u102 102),(R (R Z5405 u56 56) u120 120),(R (R (R Z1764 u66 66) u100 100) u102 102),(R (R (R Z1764 u66 66) u100 100) u102 102)⟩,Z2659⟩,⟨⟨(R u48 Z771 48),Z3854,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1305,(R (R Z4765 u56 56) u120 120),Z1305,Z1305⟩,⟨Z2136,Z6807,Z2136,Z2136⟩,(R u62 Z2777 62)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u121 Z3060 121),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R u69 Z4012 69),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u60 (R u28 Z1414 28) 60),Z5082,(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩,⟨Z2401,(R (R (R Z7267 u40 40) u75 75) u104 104),Z2401,Z2401⟩⟩,⟨⟨Z546,Z3519,Z546,Z546⟩,⟨Z1012,(R u69 Z4220 69),Z1012,Z1012⟩,⟨(R u96 Z1580 96),Z5286,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2561,(R Z7728 u44 44),Z2561,Z2561⟩⟩,⟨⟨(R Z675 u46 46),Z3733,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u7 Z1135 7),(R (R u69 (R Z4412 u56 56) 69) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z1822 36),(R (R Z5496 u56 56) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u60 (R u36 Z2674 36) 60)⟩,⟨⟨(R u1 Z814 1),Z3861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z4880 u56 56) u120 120),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6858 u40 40) u104 104),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u62 Z2790 62)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z978 28),(R u69 Z4056 69),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1472 u61 61),Z5193,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z7316 u44 44) u77 77),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩⟩,⟨⟨Z557,Z3583,Z557,Z557⟩,⟨Z1032,(R u69 Z4256 69),Z1032,Z1032⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5313,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2602,(R (R Z7810 u40 40) u104 104),Z2602,Z2602⟩⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),Z3760,(R (R (R Z704 u70 70) u94 94) u110 110),(R (R (R Z704 u70 70) u94 94) u110 110)⟩,⟨(R u96 Z1219 96),(R u69 Z4628 69),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R Z5857 u56 56) u120 120),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨⟨Z885,Z3874,Z885,Z885⟩,⟨(R u28 Z1349 28),(R (R Z4918 u56 56) u120 120),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2189,(R Z6879 u44 44),Z2189,Z2189⟩,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u121 Z2957 121),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z913 u66 66) u81 81),Z3881,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z4963 u56 56) u120 120),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7049 u44 44) u75 75),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨Z479,Z3427,Z479,Z479⟩,⟨(R u28 Z988 28),(R u69 Z4132 69),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u62 Z1509 62),Z5214,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2507,(R Z7562 u44 44),Z2507,Z2507⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z3620,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1082,(R u69 Z4332 69),Z1082,Z1082⟩,⟨(R u38 Z1729 38),(R (R Z5387 u56 56) u120 120),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2643,(R (R (R Z7844 u40 40) u44 44) u104 104),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z720 7),Z3830,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z1274 121),(R (R u69 (R Z4712 u56 56) 69) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),(R (R (R Z6774 u40 40) u77 77) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z952,(R u69 Z3984 69),Z952,Z952⟩,⟨(R u60 (R u28 Z1404 28) 60),(R (R Z5018 u56 56) u120 120),(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R Z7198 u44 44) u75 75),(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3489,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1000,(R u69 Z4196 69),Z1000,Z1000⟩,⟨(R u62 Z1520 62),Z5231,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2538 121),(R (R Z7683 u44 44) u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z653,Z3710,Z653,Z653⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R u69 Z4356 69),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R Z5412 u56 56) u120 120),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,Z2661⟩,⟨⟨(R Z779 u32 32),Z3858,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1322,(R (R Z4796 u56 56) u120 120),Z1322,Z1322⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6816,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R u60 (R (R (R Z3092 u44 44) u58 58) u59 59) 60) u64 64),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z970,(R u69 Z4020 69),Z970,Z970⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5085 u56 56) u120 120),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7273 u40 40) u75 75) u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u28 Z549 28),Z3534,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1018 u92 92),(R u69 Z4224 69),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u96 Z1640 96),(R (R Z5289 u56 56) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2581 u58 58),(R Z7792 u44 44),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z3741,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u7 Z1141 7),(R u69 Z4560 69),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z1828 36),(R (R Z5793 u56 56) u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u60 (R u36 Z2680 36) 60)⟩,⟨⟨(R u1 Z817 1),Z3863,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1341,(R (R Z4891 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2177,(R (R Z6864 u40 40) u104 104),Z2177,Z2177⟩,(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3353,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z979 28),(R u69 Z4064 69),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z5204,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R Z7339 u44 44) u77 77) u85 85),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩⟩,⟨⟨(R u28 Z560 28),Z3585,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1046 u5 5),(R u69 Z4260 69),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1712,(R (R Z5324 u56 56) u120 120),Z1712,Z1712⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R (R Z7823 u40 40) u44 44) u104 104),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z3762,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1231 u72 72) u87 87) u120 120),(R u69 Z4636 69),(R (R (R Z1231 u72 72) u87 87) u120 120),(R (R (R Z1231 u72 72) u87 87) u120 120)⟩,⟨Z2083,(R (R (R Z6726 u40 40) u70 70) u104 104),Z2083,Z2083⟩,(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨⟨Z901,Z3875,Z901,Z901⟩,⟨Z1358,Z4927,Z1358,Z1358⟩,⟨Z2217,(R (R (R Z6905 u70 70) u75 75) u85 85),Z2217,Z2217⟩,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u121 Z2961 121),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z915 u66 66) u81 81),Z3883,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R (R Z1392 u75 75) u92 92),Z4969,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z7056 u77 77) u85 85),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩⟩,⟨⟨Z482,Z3428,Z482,Z482⟩,⟨(R u28 Z990 28),(R u69 Z4176 69),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u62 Z1510 62),Z5218,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2509 57),(R Z7576 u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z3675,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1098,(R u69 Z4336 69),Z1098,Z1098⟩,⟨(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),Z5393,(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102),(R (R (R (R Z1760 u66 66) u97 97) u100 100) u102 102)⟩,⟨Z2649,(R Z7851 u44 44),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z723 7),Z3833,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1288,Z4758,Z1288,Z1288⟩,⟨(R u121 Z2115 121),(R (R Z6788 u40 40) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u121 Z3058 121),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R u69 Z3988 69),(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R u60 (R u28 Z1409 28) 60),(R (R Z5044 u56 56) u120 120),(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R Z7199 u75 75),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R Z514 u3 3),Z3500,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1002,(R u69 Z4200 69),Z1002,Z1002⟩,⟨Z1553,(R (R Z5232 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u121 Z2544 121),(R (R Z7707 u40 40) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z654,Z3712,Z654,Z654⟩,⟨(R (R (R Z1128 u70 70) u94 94) u118 118),(R (R u69 (R Z4360 u56 56) 69) u120 120),(R (R (R Z1128 u70 70) u94 94) u118 118),(R (R (R Z1128 u70 70) u94 94) u118 118)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z5465,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,Z2666⟩,⟨⟨(R u96 Z796 96),Z3859,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z4810 u56 56) u120 120),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6834 u40 40) u104 104),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u62 Z2781 62)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R u62 (R (R (R Z3194 u46 46) u58 58) u61 61) 62) u64 64),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z972 28),(R u69 Z4028 69),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1469 u61 61),(R (R Z5099 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R Z7288 u44 44) u75 75),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩⟩,⟨⟨(R u28 Z552 28),Z3546,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1020 u92 92),(R u69 Z4232 69),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5299,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2582 u58 58),(R (R Z7798 u40 40) u104 104),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z3756,(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u7 Z1146 7),(R u69 Z4568 69),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z1834 36),(R (R Z5811 u56 56) u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u60 (R u36 Z2686 36) 60)⟩,⟨⟨(R u1 Z823 1),Z3868,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1346 28),(R (R Z4898 u56 56) u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z6874 u40 40) u44 44) u104 104),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z2825⟩⟩,⟨⟨⟨Z440,Z3355,Z440,Z440⟩,⟨Z982,(R u69 Z4108 69),Z982,Z982⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R Z5205 u56 56) u120 120),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R Z7349 u44 44) u77 77),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩⟩,⟨⟨(R u28 Z563 28),Z3586,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1076,(R u69 Z4292 69),Z1076,Z1076⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R Z5337 u56 56) u120 120),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R Z2610 u122 122),(R (R Z7825 u40 40) u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),Z3763,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z1248 57),(R u69 Z4680 69),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z6744 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨⟨Z903,Z3878,Z903,Z903⟩,⟨(R (R Z1388 u75 75) u92 92),Z4933,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R Z2238 u75 75),(R (R (R Z6928 u44 44) u70 70) u77 77),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u121 Z2962 121),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u3 3),Z3885,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u60 (R u28 Z1398 28) 60),Z4975,(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R Z7173 u75 75) u77 77),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩⟩,⟨⟨Z485,Z3458,Z485,Z485⟩,⟨Z997,(R (R u69 (R Z4180 u56 56) 69) u120 120),Z997,Z997⟩,⟨(R u62 Z1518 62),(R (R Z5219 u56 56) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2512 57),Z7586,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z609,Z3707,Z609,Z609⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R u69 Z4340 69),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R Z5394 u56 56) u120 120),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,Z2655⟩,⟨⟨Z758,Z3840,Z758,Z758⟩,⟨(R u28 Z1300 28),Z4759,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 Z2121 121),(R Z6789 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z2771 u85 85) u101 101) u125 125)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u121 Z3059 121),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u69 Z3992 69),(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R u60 (R u28 Z1410 28) 60),(R (R Z5070 u56 56) u120 120),(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R Z7234 u44 44) u75 75) u85 85),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩⟩,⟨⟨(R Z518 u3 3),Z3503,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1008,(R u69 Z4216 69),Z1008,Z1008⟩,⟨(R u63 Z1566 63),Z5273,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2560,(R (R Z7713 u40 40) u104 104),Z2560,Z2560⟩⟩,⟨⟨Z657,Z3713,Z657,Z657⟩,⟨(R u7 Z1132 7),(R u69 Z4400 69),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z1821 36),(R (R Z5485 u56 56) u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u60 Z2668 60)⟩,⟨⟨(R (R (R Z806 u72 72) u79 79) u112 112),Z3860,(R (R (R Z806 u72 72) u79 79) u112 112),(R (R (R Z806 u72 72) u79 79) u112 112)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z4865 u56 56) u120 120),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6837,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z975 28),(R u69 Z4036 69),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1470 u61 61),(R (R Z5180 u56 56) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7304 u77 77),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩⟩,⟨⟨(R u28 Z554 28),Z3547,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1021 u92 92),(R (R u69 (R Z4244 u56 56) 69) u120 120),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5300 u56 56) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2586 u58 58),(R (R (R Z7808 u40 40) u44 44) u104 104),(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z3759,(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R Z1203 u32 32),(R u69 Z4576 69),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u38 Z1879 38),(R (R Z5854 u56 56) u120 120),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2696⟩,⟨⟨Z864,Z3873,Z864,Z864⟩,⟨(R u28 Z1347 28),Z4915,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6876 u40 40) u104 104),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨⟨Z459,Z3357,Z459,Z459⟩,⟨(R u28 Z984 28),(R (R u69 (R Z4112 u56 56) 69) u120 120),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),Z5208,(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64),(R (R Z7393 u44 44) u77 77),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64)⟩⟩,⟨⟨Z585,Z3589,Z585,Z585⟩,⟨Z1077,(R u69 Z4300 69),Z1077,Z1077⟩,⟨(R u38 (R u36 Z1724 36) 38),(R (R Z5379 u56 56) u120 120),(R u38 (R u36 Z1724 36) 38),(R u38 (R u36 Z1724 36) 38)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R (R Z7834 u40 40) u101 101) u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z716 7),Z3776,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z1265 121),(R (R u69 (R Z4684 u56 56) 69) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R (R (R Z6759 u40 40) u75 75) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2723⟩,⟨⟨Z905,Z3879,Z905,Z905⟩,⟨(R Z1389 u92 92),(R (R Z4934 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2272,(R (R Z7032 u44 44) u70 70),Z2272,Z2272⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9559 ok9559)
