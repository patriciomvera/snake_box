import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s29754 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 864779649745617040) (lf 1117021358502264860) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200551833759) (lf 1044931879700398088) (lf 140200551833759) (lf 140200551833759)) (node (lf 129207851638955) (lf 6125057710773940551712) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 352267) (lf 94564040146955) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 98962489688116) (lf 12416508041) (lf 12416508041)) (node (lf 1053955576127045770) (lf 7674521151578461880332) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1728691) (lf 909828290939273254) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1117021359509012586) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 9150620994035402981440) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 7674566191972782178324) (lf 14967005383) (lf 14967005383)) (node (lf 3244301) (lf 972891881070067792) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 1053936877918584860) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 6493929528659879837704) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442787) (lf 8781370837496880168982) (lf 15772442787) (lf 15772442787)) (lf 3293511))) (node (node (node (lf 1204359) (lf 126452897726475) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 7084369473998944649260) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 1044939576281907208) (lf 4765294659) (lf 4765294659)) (node (lf 110621361578709332567638062) (lf 7674638256163890004000) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 385035) (lf 1035926877187244043) (lf 385035) (lf 385035)) (node (lf 1044936279761125512) (lf 9371972909123995729972) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449747535) (lf 7453205258689818394636) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 1044953871946547238) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 6715389545532692463640) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 1144042956669141076) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332377) (lf 8781415872393642328084) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227927) (lf 7674737355146901635140) (lf 3227927) (lf 3227927))) (node (node (lf 7969822190145161576584) (lf 100061195714588) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 7231817306008113594376) (lf 12416639129) (lf 12416639129)) (node (lf 56631493189671) (lf 891813891356016662) (lf 56631493189671) (lf 56631493189671)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 1116976279532273688) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 1144008871808499756) (lf 12148056227) (lf 12148056227)) (node (lf 6778691653) (lf 1044946173351772168) (lf 6778691653) (lf 6778691653)) (node (lf 140203773452463) (lf 7969885240535582031904) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695879) (lf 1116998268757737479) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 1026920777310175286) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 7674638245168773726220) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 7305766433879904206896) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 30238650343447) (lf 9150395792063801491480) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 5460866824533992112136) (lf 3691405331) (lf 3691405331)) (node (lf 12765570287405265141786) (lf 7305793440084505690132) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195173) (lf 1044953874362466378) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1144019866924613660) (lf 1302559) (lf 1302559)) (node (lf 12752142506) (lf 8191075019440519381000) (lf 12752142506) (lf 12752142506)) (node (lf 131407143526567) (lf 7674755344256643710998) (lf 131407143526567) (lf 131407143526567)) (lf 3424613))) (node (node (node (lf 1105927) (lf 6442680331) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 864790090541957172) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436399625) (lf 6493920523659648335884) (lf 5436399625) (lf 5436399625)) (node (lf 132507124957392) (lf 936849888569327652) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 9731940489) (lf 125353386082400) (lf 9731940489) (lf 9731940489)) (node (lf 96768634421388) (lf 1035933474257272896) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728659) (lf 7231799298206673846292) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 891820490707484740) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 1080947480969510936) (lf 48929945346069) (lf 48929945346069)) (node (lf 101167217918116) (lf 6051198663690790535176) (lf 101167217918116) (lf 101167217918116)) (node (lf 1585320401457315872) (lf 1044949472692011028) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244337)) (node (node (lf 12819095707) (lf 125351037239324) (lf 12819095707) (lf 12819095707)) (node (lf 11732696719620923834398) (lf 7674593206973476683784) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 16175145191) (lf 7969759136447480545306) (lf 16175145191) (lf 16175145191)) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 1144050653250650140) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362477601) (lf 891813890416492552) (lf 4362477601) (lf 4362477601)) (node (lf 129207784521898) (lf 7231862355198526914592) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1400971) (lf 819754097288069172) (lf 1400971) (lf 1400971)) (node (lf 11879620745) (lf 1116991671688183860) (lf 11879620745) (lf 11879620745)) (node (lf 1663173) (lf 828747003226963980) (lf 1663173) (lf 1663173)) (node (lf 8121147495) (lf 127555698212902) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 819738698689249304) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 9372062987713613070400) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 8781370836397368541204) (lf 14966907031) (lf 14966907031)) (node (lf 3162383) (lf 999917876880851032) (lf 3162383) (lf 3162383))) (node (node (lf 101715631349909) (lf 819754091852234780) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925158) (lf 7453160220494521352200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848542244) (lf 828753600967917590) (lf 195719848542244) (lf 195719848542244)) (lf 3162443))) (node (node (node (lf 1335435) (lf 83572212072472) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 864785692092792876) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 7969876220142187741192) (lf 13624713411) (lf 13624713411)) (node (lf 132507192090831) (lf 936849888300892192) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647215) (lf 1116991671687872523) (lf 647215) (lf 647215)) (node (lf 10994466657705893576714) (lf 9371981916323250487348) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 7969732107153134878732) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161176) (lf 882806693443436586) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83418980840614172431630340) (lf 8855211858086892765208) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879686289) (lf 1144050653250650202) (lf 11879686289) (lf 11879686289)) (node (lf 8120967257) (lf 7674638249566820237332) (lf 8120967257) (lf 8120967257)) (node (lf 3424537) (lf 7969930296323065118788) (lf 3424537) (lf 3424537))) (node (node (lf 85232590831888008332066826) (lf 1053942375476805660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184565) (lf 1044919785072312328) (lf 136902151184565) (lf 136902151184565)) (node (lf 13208400242012121219142) (lf 1071957876451164182) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162463))) (node (node (node (lf 4630814725) (lf 98965106622492) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 9150638997438796218412) (lf 11611185285) (lf 11611185285)) (node (lf 125357547602052) (lf 1044949471886704648) (lf 125357547602052) (lf 125357547602052)) (node (lf 9372026984762365821102) (lf 7969930276531855818784) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7600842271574581133446) (lf 6443139083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288703013) (lf 1144014369366638646) (lf 3288703013) (lf 3288703013)) (node (lf 7583965263) (lf 936849886958714892) (lf 7583965263) (lf 7583965263)) (node (lf 140204310388959) (lf 7969876242132420296752) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256632915856673923078) (lf 864774696976515096) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12148170899) (lf 6124949611188743929864) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701855) (lf 1044942875622146068) (lf 69825498701855) (lf 69825498701855)) (lf 3227943)) (node (node (lf 6375612447) (lf 126450682986524) (lf 6375612447) (lf 6375612447)) (node (lf 104465551409306) (lf 828752500516749320) (lf 104465551409306) (lf 104465551409306)) (node (lf 131407143297191) (lf 8781623039076013375510) (lf 131407143297191) (lf 131407143297191)) (lf 3408231))) (node (node (node (lf 581639) (lf 126452897726492) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 8633941016587685855284) (lf 11745419427) (lf 11745419427)) (node (lf 5973254153) (lf 7305577262904345001996) (lf 5973254153) (lf 5973254153)) (node (lf 132506722107568) (lf 7305766427282834440228) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10805715081) (lf 136348502524000) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 105559559454784) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 8191029990041315360788) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3350935) (lf 999906881764573252) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 1035911484024815640) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217803412) (lf 7010429355525432049672) (lf 101167217803412) (lf 101167217803412)) (node (lf 7181475939) (lf 1044957169273520148) (lf 7181475939) (lf 7181475939)) (lf 3359031)) (node (node (lf 14966841503) (lf 136347495694364) (lf 14966841503) (lf 14966841503)) (node (lf 12953575599) (lf 828755799051681800) (lf 12953575599) (lf 12953575599)) (node (lf 16712016101) (lf 882806692369694746) (lf 16712016101) (lf 16712016101)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 810742496966901804) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 999900281473581064) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929871) (lf 6494001599448057430048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887652990688889487364) (lf 98961684070411) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637717129) (lf 1053941275965521972) (lf 15637717129) (lf 15637717129)) (node (lf 14027366541) (lf 1044919785340747788) (lf 14027366541) (lf 14027366541)) (node (lf 7986798647) (lf 7674728331454972461094) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 83569326391320) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 131948912312404) (lf 62125695672337) (lf 62125695672337)) (node (lf 999917878626533526) (lf 828753600833699860) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3293455) (lf 130857454469230) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007061) (lf 98962489376796) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 1044917586049024008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425509) (lf 7969741119849947774998) (lf 128108474425509) (lf 128108474425509)) (lf 3342667))) (node (node (node (lf 1597603) (lf 864774700399067160) (lf 1597603) (lf 1597603)) (node (lf 55528357404707) (lf 8486367059599694495788) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 7453376393276635529224) (lf 14161600707) (lf 14161600707)) (node (lf 132507192058031) (lf 7305766425083811184672) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302673) (lf 100064618610742) (lf 1302673) (lf 1302673)) (node (lf 11745468587) (lf 9150666023434607001652) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 1044926382410612748) (lf 14027448519) (lf 14027448519)) (node (lf 136905775325369) (lf 7969885246033140170794) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810731505810817156) (lf 7084360455804573614104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030833297) (lf 9371981942711529554020) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711884953) (lf 891813891221798932) (lf 16711884953) (lf 16711884953)) (node (lf 3244315) (lf 1044957172494745668) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 105558753935388) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 6493974564656153624584) (lf 16711688377) (lf 16711688377)) (node (lf 128108608643271) (lf 7674728322658879438870) (lf 128108608643271) (lf 128108608643271)) (lf 3342687))) (node (node (node (lf 13221568645) (lf 105557411463175) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 819754093865517108) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106338197510) (lf 1044957168468213768) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856716849) (lf 1044957170078826528) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 131950455947348) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 8855464076158700388406) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078771728) (lf 7969849200743446724620) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140204243271902) (lf 1044943977012838448) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10671562903) (lf 8486367048604578218008) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 7305541231908302716936) (lf 1466531) (lf 1466531)) (node (lf 17114587343) (lf 7969885233938512265236) (lf 17114587343) (lf 17114587343)) (lf 3162411)) (node (node (lf 4228112407) (lf 139646433132572) (lf 4228112407) (lf 4228112407)) (node (lf 434221) (lf 1044925282630533128) (lf 434221) (lf 434221)) (node (lf 8781695141208057757862) (lf 7305631313796454940698) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851))) (node (node (node (lf 1630343) (lf 131948911755271) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 98962086985780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477229061658427400) (lf 8191020978444014092300) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 811059) (lf 7969930278730879074340) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 1080989263955099748) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1116998268757950528) (lf 7449468971) (lf 7449468971)) (node (lf 14564352199) (lf 7231817312605183361044) (lf 14564352199) (lf 14564352199)) (node (lf 3178761) (lf 936857586492899398) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421454868) (lf 810742494416699420) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 65424633159703) (lf 7674512142180183867400) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504023779) (lf 7674539171474529533974) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 53328528777241) (lf 1080989262411497500) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200686117039) (lf 7674611221371986198536) (lf 140200686117039) (lf 140200686117039)) (node (lf 61030076604459) (lf 1044942876024799258) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 9328361479) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 8633886968994110799916) (lf 6644097059) (lf 6644097059)) (node (lf 106115624272032) (lf 7305766411889671651336) (lf 106115624272032) (lf 106115624272032)) (node (lf 69826438324327) (lf 1044926383752790048) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 98965106982964) (lf 253969) (lf 253969)) (node (lf 15637880969) (lf 8486529193584326639668) (lf 15637880969) (lf 15637880969)) (node (lf 1695823) (lf 6493974566855176880140) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 7674737338654227218470) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122323) (lf 1080947480969052184) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333678096) (lf 1053968763756265556) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1108007568218308758) (lf 8781397857995132813332) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227925) (lf 7969885257028256448574) (lf 3227925) (lf 3227925))) (node (node (lf 6789122479188201341064) (lf 1080962874132037660) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614297269) (lf 6125012661583527231496) (lf 136901614297269) (lf 136901614297269)) (node (lf 127558718603428) (lf 7305703369191469744150) (lf 127558718603428) (lf 127558718603428)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 83569326358539) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 9371810775139363586092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 1044943974328483848) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411994831) (lf 7969876233336327274528) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433739) (lf 105562176651328) (lf 1433739) (lf 1433739)) (node (lf 15772016811) (lf 8486367065097252634678) (lf 15772016811) (lf 15772016811)) (node (lf 14966972619) (lf 8781415867995595816972) (lf 14966972619) (lf 14966972619)) (node (lf 136905708208312) (lf 936849889374634032) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 98966046916740) (lf 8412526029114077249560) (lf 98966046916740) (lf 98966046916740)) (node (lf 132504104607889) (lf 9372063008604333998182) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 127555698065428) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 1044953874094030918) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 1035933474257109020) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259563) (lf 7305631303900850290696) (lf 12819259563) (lf 12819259563)) (node (lf 131407277777063) (lf 7674737329858134196246) (lf 131407277777063) (lf 131407277777063)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 5637373963) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8855256909476329340980) (lf 1368103) (lf 1368103)) (node (lf 5436399685) (lf 5903624713299868942348) (lf 5436399685) (lf 5436399685)) (node (lf 132507192074449) (lf 7969759141945038684196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957257) (lf 125351037190155) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 9372062982216054931510) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 7969885229540465754124) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 891817192172601406) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 83569326850072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387137825643986964) (lf 8781280757807751200776) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690018337) (lf 1044946174157078548) (lf 53332690018337) (lf 53332690018337)) (lf 3326251)) (node (node (lf 10805829783) (lf 128649974726684) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956087) (lf 7010510420318724866056) (lf 69823350956087) (lf 69823350956087)) (node (lf 132506789404901) (lf 828753601236353050) (lf 132506789404901) (lf 132506789404901)) (lf 3539307))) (node (node (node (lf 684626317392527492) (lf 139646432673799) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637733541) (lf 1053941275965423668) (lf 15637733541) (lf 15637733541)) (node (lf 12175328513094792527882) (lf 828744804203675660) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023635) (lf 7305703377987562766374) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1080990361923141643) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1080969471202164800) (lf 11879702699) (lf 11879702699)) (node (lf 14967054487) (lf 1044919785877618708) (lf 14967054487) (lf 14967054487)) (node (lf 3293449) (lf 1071965575314260038) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507029) (lf 94564040146972) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091763) (lf 8781316786604770230280) (lf 105015777091763) (lf 105015777091763)) (node (lf 15772475619) (lf 7305631311597431685142) (lf 15772475619) (lf 15772475619)) (lf 3293509)) (node (node (lf 87046200935750735069642768) (lf 1080990361923141660) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17114325175) (lf 7305703361494888349704) (lf 17114325175) (lf 17114325175)) (node (lf 1630361895557480490) (lf 1044943975536443418) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 88521290481808) (lf 1144042956669141020) (lf 88521290481808) (lf 88521290481808)) (node (lf 9371810785588483047582) (lf 8781442887394336833544) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 130857656139978) (lf 6272631663363885400096) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 614411) (lf 1035922481355735084) (lf 614411) (lf 614411)) (node (lf 15637880999) (lf 1026919677798596660) (lf 15637880999) (lf 15637880999)) (node (lf 14027415749) (lf 7969669056758351577100) (lf 14027415749) (lf 14027415749)) (node (lf 135255098540210) (lf 936849888703545382) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 1117024658043895920) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 8855491103254022799424) (lf 12819226795) (lf 12819226795)) (node (lf 14967005335) (lf 7969714097152671875092) (lf 14967005335) (lf 14967005335)) (node (lf 3260685) (lf 999913478834339920) (lf 3260685) (lf 3260685))) (node (node (lf 119307280507017) (lf 1080958476085461020) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841239) (lf 828744803935240200) (lf 105015642841239) (lf 105015642841239)) (node (lf 8634112179769926238370) (lf 7305649325995941199894) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342663))) (node (node (node (lf 1335431) (lf 136348502523915) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 819749695819005996) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 7305793433487435923464) (lf 5033730115) (lf 5033730115)) (node (lf 110621361578709332299202606) (lf 1044931881311010848) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385031) (lf 1053941277911760948) (lf 385031) (lf 385031)) (node (lf 1044936280432230536) (lf 8634112153373526245428) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302214727) (lf 7674566187574735667212) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 1071984265803972646) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122309) (lf 7084324427007554584600) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686383) (lf 1144046255204073556) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 828759098391920660) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 7969885260326791331908) (lf 3277079) (lf 3277079))) (node (node (lf 7969822190145161560200) (lf 100062001020956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 7305604282303086018568) (lf 16711622839) (lf 16711622839)) (node (lf 65428391780423) (lf 936849887629803542) (lf 65428391780423) (lf 65428391780423)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 1143997877296545816) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 1116987273641721900) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565910645915652) (lf 8781559980984648679432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9372026984762366017742) (lf 8191246169420499304480) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433759) (lf 1116998268757737483) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 1035927976699134006) (lf 3288703019) (lf 3288703019)) (node (lf 8781650092566125297862) (lf 7969786150348663422988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884563640414) (lf 7969849220534656024624) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84022336846697872777953286) (lf 9371756720948718764056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 5534653800828964536328) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 7453367392674450538516) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 1044953874765119568) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 6040485916) (lf 2214846491) (lf 2214846491)) (node (lf 12752142490) (lf 1044923083607244808) (lf 12752142490) (lf 12752142490)) (node (lf 127008828350631) (lf 7969930271034297679894) (lf 127008828350631) (lf 127008828350631)) (lf 3457381))) (node (node (node (lf 73735) (lf 9328918556) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 864790090944610356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973270537) (lf 828743704692031500) (lf 5973270537) (lf 5973270537)) (node (lf 132507124957360) (lf 972878685588357156) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10805715085) (lf 126452897726560) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1053947873035190336) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 7305586274501646270484) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 909834889216999492) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 1116976278525345816) (lf 18143619768329) (lf 18143619768329)) (node (lf 101167217918100) (lf 6124985639985762959368) (lf 101167217918100) (lf 101167217918100)) (node (lf 1585320401054597152) (lf 8781587009179482718228) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309873)) (node (node (lf 14966579355) (lf 126450683084828) (lf 14966579355) (lf 14966579355)) (node (lf 96114251527134608588390430) (lf 7969741112153366380552) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16712016103) (lf 7305703371390492999706) (lf 16712016103) (lf 16712016103)) (lf 3342703)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 105563922038928) (lf 6715425585324827770924) (lf 105563922038928) (lf 105563922038928)) (node (lf 1441187619047604256) (lf 909828288926007304) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1957999) (lf 7305649331493499338784) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 819754091852234763) (lf 1663115) (lf 1663115)) (node (lf 15637815461) (lf 1144013269855060020) (lf 15637815461) (lf 15637815461)) (node (lf 13624713357) (lf 7305604284502109274124) (lf 13624713357) (lf 13624713357)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 864774695634042904) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 136347495645268) (lf 16040583343) (lf 16040583343)) (node (lf 16577716375) (lf 828752501322055700) (lf 16577716375) (lf 16577716375)) (node (lf 3211535) (lf 127557845844056) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394325) (lf 864790088797028380) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925142) (lf 7674521149379438624776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603336999258325028) (lf 7231871356900223533078) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195211))) (node (node (node (lf 1597579) (lf 810731504870522904) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 864785692495446060) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 8191237149027105013768) (lf 14161584323) (lf 14161584323)) (node (lf 132507192090799) (lf 972878685319921696) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 8855491096656953032756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 828753600296828940) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 891813892698193962) (lf 25233924214) (lf 25233924214))) (node (node (lf 83418980840616371454885892) (lf 9150359763266782461976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16174686381) (lf 1117018059967332448) (lf 16174686381) (lf 16174686381)) (node (lf 6510288921) (lf 7969786154746709934100) (lf 6510288921) (lf 6510288921)) (node (lf 3490073) (lf 1044949475913236548) (lf 3490073) (lf 3490073))) (node (node (lf 10404368998033136959498) (lf 1080963973643681820) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416622745) (lf 8781343808202534502408) (lf 12416622745) (lf 12416622745)) (node (lf 13208400242012121219110) (lf 7305766419586253045782) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211615))) (node (node (node (lf 9463472261) (lf 98959536390155) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 9150666019036560490540) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 8781587002582412951560) (lf 1630279) (lf 1630279)) (node (lf 9372026984762097385646) (lf 1044949473497317408) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187857) (lf 9328918612) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 1116992771199811638) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 972878683977744396) (lf 7584096337) (lf 7584096337)) (node (lf 140204310388927) (lf 1044942877501194288) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256632915856606773254) (lf 864774697379168280) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499315) (lf 6493884492663606050824) (lf 1499315) (lf 1499315)) (node (lf 12913153249393756454942) (lf 8781532965983954173972) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260711)) (node (node (lf 2080595991) (lf 128649974677532) (lf 2080595991) (lf 2080595991)) (node (lf 532533) (lf 7010501413119470108680) (lf 532533) (lf 532533)) (node (lf 135805189808295) (lf 1044957169407737878) (lf 135805189808295) (lf 135805189808295)) (lf 3424615))) (node (node (node (lf 1122439) (lf 126450682527755) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 8855301945472603127860) (lf 12282290339) (lf 12282290339)) (node (lf 5973352457) (lf 7453151215494289850380) (lf 5973352457) (lf 5973352457)) (node (lf 974947) (lf 7969849213937586257956) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 136347495694347) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 1026926274868363328) (lf 7449485359) (lf 7449485359)) (node (lf 12544182333624451366932) (lf 1044917586854330388) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3482023) (lf 127556503666756) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233365) (lf 1053925882802733080) (lf 48930482233365) (lf 48930482233365)) (node (lf 1499191) (lf 7231790284410349322248) (lf 1499191) (lf 1499191)) (node (lf 6778806307) (lf 1071984264596013076) (lf 6778806307) (lf 6778806307)) (lf 3408183)) (node (node (lf 1318945) (lf 139646433230876) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 7231889363602151653384) (lf 12953575583) (lf 12953575583)) (node (lf 16712081641) (lf 891813891624452122) (lf 16712081641) (lf 16712081641)) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3473791) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 810742497369554988) (lf 3422855203) (lf 3422855203)) (node (lf 106115288670369) (lf 127555697967112) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574823) (lf 828753601639006240) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11611021453) (lf 98965375320116) (lf 11611021453) (lf 11611021453)) (node (lf 12416589961) (lf 1080962874132398132) (lf 12416589961) (lf 12416589961)) (node (lf 1712269) (lf 8781343810401557757964) (lf 1712269) (lf 1712269)) (node (lf 17114800375) (lf 7969876236634862157862) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 1026904284635299864) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 136347495694420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568621060246) (lf 7231871355800711905300) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3326223) (lf 7305793463174249873470) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349897) (lf 1026919677798285340) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719541) (lf 8781325793804024987656) (lf 106115288719541) (lf 106115288719541)) (node (lf 125909316706469) (lf 7674611229068567592982) (lf 125909316706469) (lf 125909316706469)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 83571944095768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 8633941012189639344172) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 7674737322161552801800) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735759) (lf 1044939577892519968) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433745) (lf 1035927976698888203) (lf 1433745) (lf 1433745)) (node (lf 11611234467) (lf 9372026952319524274228) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 7674611223571009454092) (lf 14966989007) (lf 14966989007)) (node (lf 136904835801273) (lf 855785096081817648) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 83572884127876) (lf 810731501447970840) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953460881) (lf 9372063007504822370404) (lf 12953460881) (lf 12953460881)) (node (lf 16644776088) (lf 936849887495585812) (lf 16644776088) (lf 16644776088)) (node (lf 3277083) (lf 1071984267817238596) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 105559156588572) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184537) (lf 828750301493461000) (lf 136902151184537) (lf 136902151184537)) (node (lf 128108608643239) (lf 7969876227838769135638) (lf 128108608643239) (lf 128108608643239)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 105562176487452) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 819754094670823476) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777987) (lf 1071984263790706696) (lf 15503777987) (lf 15503777987)) (node (lf 202317723713616) (lf 1071984265401319456) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5435957261) (lf 136348502523988) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 9371981917422762115126) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948559) (lf 7305793435686459179020) (lf 16174948559) (lf 16174948559)) (node (lf 140204243271870) (lf 7969930285327948841008) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12282175639) (lf 8633941001194523066392) (lf 12282175639) (lf 12282175639)) (node (lf 1466515) (lf 7453115184498247565320) (lf 1466515) (lf 1466515)) (node (lf 17114587295) (lf 1044943975133790228) (lf 17114587295) (lf 17114587295)) (lf 3195179)) (node (node (lf 6375596055) (lf 6443188252) (lf 6375596055) (lf 6375596055)) (node (lf 434205) (lf 6272640657369000624136) (lf 434205) (lf 434205)) (node (lf 9076843046387410583718) (lf 1044923084815204378) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441003))) (node (node (node (lf 1122313) (lf 136348502523932) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 98962489638964) (lf 11879637157) (lf 11879637157)) (node (lf 1477229061658411016) (lf 1044916486805815308) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 679987) (lf 828755801064947750) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1080989262411497483) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1026926274868412480) (lf 4228243495) (lf 4228243495)) (node (lf 14564352151) (lf 7305604288900155785236) (lf 14564352151) (lf 14564352151)) (node (lf 3211529) (lf 972886383511928902) (lf 3211529) (lf 3211529))) (node (node (lf 10330573015638421438472) (lf 819749693805658140) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503578662) (lf 7969660047360073564168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15772459235) (lf 8781343815899115896854) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 53330676293661) (lf 1117018059967332380) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117023) (lf 828759097586614280) (lf 140200686117023) (lf 140200686117023)) (node (lf 1630363545429098570) (lf 7453376403172240179226) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 100064618266635) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 8855247897879028072492) (lf 11208532131) (lf 11208532131)) (node (lf 106115624206496) (lf 7453340364479616499720) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076833871) (lf 7305676353091263610912) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385041) (lf 98965375418420) (lf 385041) (lf 385041)) (node (lf 828759099600830600) (lf 8634103146174271488052) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 828750301761896460) (lf 5436465227) (lf 5436465227)) (node (lf 17114783975) (lf 7969885243834116915238) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 1116976278524887064) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 1080990361923141716) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 7231889370199221420052) (lf 1777753) (lf 1777753)) (node (lf 3293461) (lf 1044943977952362558) (lf 3293461) (lf 3293461))) (node (node (lf 7969714099905612644488) (lf 1116991671687872540) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526455) (lf 6272586614173472079880) (lf 12953526455) (lf 12953526455)) (node (lf 125909249589412) (lf 7674638250666331865110) (lf 125909249589412) (lf 125909249589412)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 1026904286984699928) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 94564443127852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 8781541966586139164680) (lf 1613893) (lf 1613893)) (node (lf 131407411994799) (lf 1044942876427452448) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695883) (lf 105562176749632) (lf 1695883) (lf 1695883)) (node (lf 15771984035) (lf 8633941017687197483062) (lf 15771984035) (lf 15771984035)) (node (lf 16040714443) (lf 828759097855049740) (lf 16040714443) (lf 16040714443)) (node (lf 1121531562716496056) (lf 972878686393663536) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 98966248267908) (lf 8486313005409049673752) (lf 98966248267908) (lf 98966248267908)) (node (lf 8855301943827497320592) (lf 9150666053121420951658) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224275482) (lf 1071957876316946452) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 8781623065464292442182) (lf 3211553) (lf 3211553))) (node (node (lf 2214830101) (lf 1053947873035026460) (lf 2214830101) (lf 2214830101)) (node (lf 12819259547) (lf 7453205256490795139080) (lf 12819259547) (lf 12819259547)) (node (lf 135805324288199) (lf 7969885235038023893014) (lf 135805324288199) (lf 135805324288199)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 9328820252) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199971) (lf 9150404814656219037748) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973270597) (lf 6051198665889813790732) (lf 5973270597) (lf 5973270597)) (node (lf 132507192074417) (lf 7305703376888051138596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 126450683035659) (lf 3288604689) (lf 3288604689)) (node (lf 96768634470564) (lf 105559156752448) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 1044943974596919308) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 936853188446388286) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 1026904284635758616) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 5534689829625983565832) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332689952801) (lf 8781559987581718446100) (lf 53332689952801) (lf 53332689952801)) (lf 3391789)) (node (node (lf 12819112095) (lf 131948912263196) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672815) (lf 7231871349203642138632) (lf 69823216672815) (lf 69823216672815)) (node (lf 136904835916005) (lf 7305658335394219212826) (lf 136904835916005) (lf 136904835916005)) (lf 3162479))) (node (node (node (lf 1138699) (lf 139646432673803) (lf 1138699) (lf 1138699)) (node (lf 12416589991) (lf 1080962874132299828) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385788735498) (lf 7231799293808627335180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 855785095410728998) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1116998268757999680) (lf 11879702695) (lf 11879702695)) (node (lf 16577667271) (lf 828750302298767380) (lf 16577667271) (lf 16577667271)) (node (lf 3326217) (lf 936859785516154954) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929289) (lf 94564442800156) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 5682272789415183171592) (lf 101717107957911) (lf 101717107957911)) (node (lf 15504007363) (lf 7674566193072293806102) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 87046201075363972919787536) (lf 1117019159478976540) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 17114325167) (lf 7453277314084833198088) (lf 17114325167) (lf 17114325167)) (node (lf 131407411962059) (lf 1044949473094664218) (lf 131407411962059) (lf 131407411962059)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 105563922088088) (lf 1117024657037197340) (lf 105563922088088) (lf 105563922088088)) (node (lf 1581121) (lf 855785093397463048) (lf 1581121) (lf 1581121)) (node (lf 130857656139946) (lf 6493992592248802672672) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1155211) (lf 1035922479140667403) (lf 1155211) (lf 1155211)) (node (lf 15637733513) (lf 1053941275965472820) (lf 15637733513) (lf 15637733513)) (node (lf 1712331) (lf 8781325796003048243212) (lf 1712331) (lf 1712331)) (node (lf 2023543) (lf 972878685722574886) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 774702701744455704) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 9150639008433912496192) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 8191075026037589147668) (lf 14161600663) (lf 14161600663)) (node (lf 3293453) (lf 127557308973136) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007063) (lf 1116987273641295900) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505322647) (lf 7231799291609604079624) (lf 135802505322647) (lf 135802505322647)) (node (lf 1876069) (lf 7674584207470803320854) (lf 1876069) (lf 1876069)) (lf 3457353))) (node (node (node (lf 1597575) (lf 83571943637016) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 9150404810258172526636) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 7453367386077380771848) (lf 5033746499) (lf 5033746499)) (node (lf 132507192090855) (lf 882806692772347936) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385055) (lf 1053941278180196404) (lf 385055) (lf 385055)) (node (lf 1044936280432214152) (lf 8855473082258443518004) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6375989323) (lf 1044923083875680268) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 7305703380186586021930) (lf 2023607) (lf 2023607))) (node (node (lf 83417800140907063963435012) (lf 774702704428941336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 1144050653250650196) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973385241) (lf 7231916391796985692180) (lf 5973385241) (lf 5973385241)) (node (lf 3293463) (lf 1044943978355015748) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 1026920777309929500) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 7453178234893030866952) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 972878684648833046) (lf 61029808136231) (lf 61029808136231)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 94560953008139) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 9150611975841031946284) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 7969930263337716285448) (lf 15369543875) (lf 15369543875)) (node (lf 9372026984762366017710) (lf 1044943975939096608) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695903) (lf 6443139079) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 1080963973643927606) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 882806691430170636) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640382) (lf 7305793455477668479024) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256524826167014998022) (lf 7084369463003828371480) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482931) (lf 5682227753418909384712) (lf 1482931) (lf 1482931)) (node (lf 69825498701915) (lf 7674728321559367811092) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 8781623070961850581072) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 6443139100) (lf 2214846487) (lf 2214846487)) (node (lf 12752076954) (lf 8781370829800298774536) (lf 12752076954) (lf 12752076954)) (node (lf 135805726941383) (lf 1044949472826228758) (lf 135805726941383) (lf 135805726941383)) (lf 3506533))) (node (node (node (lf 188423) (lf 125353386082332) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 8412580087702768582708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973352517) (lf 7010429357724455305228) (lf 5973352517) (lf 5973352517)) (node (lf 132507124760752) (lf 127555698196516) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456909) (lf 126450683084811) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1080969471202066496) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 7674521155976508391444) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 936856486981271620) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233367) (lf 1143997876692221976) (lf 48930482233367) (lf 48930482233367)) (node (lf 828761849185206420) (lf 6493920521460625080328) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1859683) (lf 1044953870738587668) (lf 1859683) (lf 1859683)) (lf 3375413)) (node (node (lf 12819095703) (lf 128649974775836) (lf 12819095703) (lf 12819095703)) (node (lf 11732696719070564040734) (lf 1044926382142177288) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 136905372803301) (lf 7674638252865355120666) (lf 136905372803301) (lf 136905372803301)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 7084360466799689891884) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 936849886690279432) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929895) (lf 7674584212968361459744) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 80999653353768227677749252) (lf 864790093561856052) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 1026919677798645812) (lf 12416491657) (lf 12416491657)) (node (lf 1663117) (lf 7453178237092054122508) (lf 1663117) (lf 1663117)) (node (lf 8523800679) (lf 7969849215037097885734) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 83568521084952) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 125351037239380) (lf 1450033) (lf 1450033)) (node (lf 16577519767) (lf 7305649324896429572116) (lf 16577519767) (lf 16577519767)) (node (lf 3244303) (lf 1071975470918910040) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 98961684070428) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 7969669054559328321544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848296484) (lf 7305658333195195957270) (lf 195719848296484) (lf 195719848296484)) (lf 3244363))) (node (node (node (lf 1335443) (lf 810731505138958360) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 864785692898099244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 1044942874816839688) (lf 15235326147) (lf 15235326147)) (node (lf 140203907735783) (lf 127555698163744) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187979) (lf 100064618512438) (lf 1187979) (lf 1187979)) (node (lf 10994736874783114616842) (lf 9150639001836842729524) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449862223) (lf 7231871351402665394188) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 127555698245674) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 99516071190675) (lf 9371720692151699734552) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 1144040757645852768) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 1044931880505704468) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162395) (lf 1044953873959813188) (lf 3162395) (lf 3162395))) (node (node (lf 10671579283) (lf 1116992771199516700) (lf 10671579283) (lf 10671579283)) (node (lf 16711622837) (lf 6051252706886319079432) (lf 16711622837) (lf 16711622837)) (node (lf 13208400238163494748198) (lf 7305793441184017317910) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277151))) (node (node (node (lf 10000343173) (lf 98965375057948) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 9372062976718496792620) (lf 12148056197) (lf 12148056197)) (node (lf 6912794691) (lf 1044953869933281288) (lf 6912794691) (lf 6912794691)) (node (lf 9372022478413690945710) (lf 8191327234213792120864) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1140957193) (lf 125351037141003) (lf 1140957193) (lf 1140957193)) (node (lf 3288702989) (lf 1116992771199860790) (lf 3288702989) (lf 3288702989)) (node (lf 6510223377) (lf 127555697999884) (lf 6510223377) (lf 6510223377)) (node (lf 140204310257855) (lf 7674737344151785357360) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 100615582834835) (lf 864774697781821464) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 828739306377019400) (lf 12282388643) (lf 12282388643)) (node (lf 12913288357932668928030) (lf 7453376399873705295892) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309863)) (node (node (lf 4228112411) (lf 131948912214044) (lf 4228112411) (lf 4228112411)) (node (lf 532525) (lf 7674584199774221926408) (lf 532525) (lf 532525)) (node (lf 9076870068535266394310) (lf 6051252716781923729434) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383))) (node (node (node (lf 1237127) (lf 128649974218759) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 9150449850652492824628) (lf 15503581351) (lf 15503581351)) (node (lf 1477229061658427460) (lf 7674512144379207122956) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 974931) (lf 7674737337554715590692) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 139647037456480) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 1053947873035239488) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 6272586620770541846548) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3514795) (lf 1071964475802632260) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 1080947480969609240) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307680279) (lf 7305577260705321746440) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181492323) (lf 7231817313704694988822) (lf 7181492323) (lf 7181492323)) (lf 3244351)) (node (node (lf 53330676293663) (lf 1035953265466703900) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 7305676339897124077576) (lf 17114341567) (lf 17114341567)) (node (lf 1117024664621465828) (lf 936849887898239002) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8412526040109193527340) (lf 2886000675) (lf 2886000675)) (node (lf 869299194036617376) (lf 1071957875511640072) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69826572574799) (lf 7305658338692754096160) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11610988677) (lf 98962086723595) (lf 11610988677) (lf 11610988677)) (node (lf 15637881009) (lf 1116991671688233012) (lf 15637881009) (lf 15637881009)) (node (lf 1613965) (lf 6051252709085342334988) (lf 1613965) (lf 1613965)) (node (lf 16712130791) (lf 1044942876830105638) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1035911484024258584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678124) (lf 139646433230932) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108004269683425430) (lf 7305658332095684329492) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3178773) (lf 7969876249829001691198) (lf 3178773) (lf 3178773))) (node (node (lf 119307817394313) (lf 1035926877187244060) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416639157) (lf 5903651732698609958920) (lf 12416639157) (lf 12416639157)) (node (lf 128108474179749) (lf 7969759134248457289750) (lf 128108474179749) (lf 128108474179749)) (lf 3375445))) (node (node (node (lf 1089541) (lf 83572212531224) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 8855301941074556616748) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 7969885227341442498568) (lf 14161633475) (lf 14161633475)) (node (lf 140203907735727) (lf 7305793446681575456800) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695889) (lf 1053942375476805643) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 9372062981116543303732) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 7969759128750899150860) (lf 16040730831) (lf 16040730831)) (node (lf 136905708339416) (lf 882806693846089776) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 98966248267922) (lf 810731501850624024) (lf 98966248267922) (lf 98966248267922)) (node (lf 16174817457) (lf 9150639029324633423974) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 972878684514615316) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7969930297422576746566) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 105559559241756) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 7010483398720960593928) (lf 16711622809) (lf 16711622809)) (node (lf 135805726957799) (lf 1044942875756363798) (lf 135805726957799) (lf 135805726957799)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 105557411463179) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 8412535051706494795828) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 5534689831825006821388) (lf 15503843527) (lf 15503843527)) (node (lf 202317723713584) (lf 828753601907441700) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731785) (lf 9060483162) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 9150666024534118629430) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948497) (lf 1044942875085275148) (lf 16174948497) (lf 16174948497)) (node (lf 140204243140798) (lf 8191327243009885143088) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12282159251) (lf 8855301930079440338968) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 7674476113383164837896) (lf 1482805) (lf 1482805)) (node (lf 139652943691934) (lf 8781541973183208931348) (lf 139652943691934) (lf 139652943691934)) (lf 3244331)) (node (node (lf 6375858207) (lf 125351037190172) (lf 6375858207) (lf 6375858207)) (node (lf 368669) (lf 6494001586253917896712) (lf 368669) (lf 368669)) (node (lf 9076870068535266164902) (lf 8781370839695903424538) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457387))) (node (node (node (lf 1677795333) (lf 136347495137291) (lf 1677795333) (lf 1677795333)) (node (lf 12416508069) (lf 1026919677798547508) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 828759099599880230) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7674638256168252833928) (lf 1117018060974129252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1035933474257371200) (lf 7449468967) (lf 7449468967)) (node (lf 14967054535) (lf 7674539170375017906196) (lf 14967054535) (lf 14967054535)) (node (lf 3227913) (lf 999907981276201030) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929301) (lf 864785690750451740) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578646) (lf 8191020976244990836744) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 828750302432985110) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 53330676293657) (lf 1144039658134208540) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292335) (lf 7010555456314998652936) (lf 12819292335) (lf 12819292335)) (node (lf 1630363545429098538) (lf 7674737332057157451802) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 105562176487435) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 9150395803058917769260) (lf 11476967587) (lf 11476967587)) (node (lf 106115221553312) (lf 7674701293364533772296) (lf 106115221553312) (lf 106115221553312)) (node (lf 61030076833839) (lf 1044928582776078368) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647185) (lf 1026919677798285323) (lf 647185) (lf 647185)) (node (lf 1044936280432230564) (lf 8855464075059188760628) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465223) (lf 7231844329804901122060) (lf 5436465223) (lf 5436465223)) (node (lf 2089207) (lf 1044943976341749798) (lf 2089207) (lf 2089207))) (node (node (lf 46731190542357) (lf 1143997876691763224) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 1144040757645852756) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288981) (lf 7305676346494193844244) (lf 6510288981) (lf 6510288981)) (node (lf 3162391) (lf 7969930293024530235454) (lf 3162391) (lf 3162391))) (node (node (lf 7969822190145161576596) (lf 1144013269854748700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719513) (lf 6493947543058389352456) (lf 106115288719513) (lf 106115288719513)) (node (lf 127558718357668) (lf 7969786155846221561878) (lf 127558718357668) (lf 127558718357668)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 1035911486239457304) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 1080958476085788716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5704818755) (lf 7674755336560062316552) (lf 5704818755) (lf 5704818755)) (node (lf 140203773485263) (lf 7453376406470775062560) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302663) (lf 1035933476472012864) (lf 1302663) (lf 1302663)) (node (lf 8633859947400709554314) (lf 8855301946572114755638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 7231916387398939181068) (lf 14966972615) (lf 14966972615)) (node (lf 136904768684216) (lf 127555698294832) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1237015) (lf 8633886957998994522136) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 9372063010803357253738) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 7305766418486741418004) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 1044957172628963398) (lf 3244321) (lf 3244321))) (node (node (lf 1946329101) (lf 1080969471201902620) (lf 1946329101) (lf 1946329101)) (node (lf 12819194011) (lf 7674566185375712411656) (lf 12819194011) (lf 12819194011)) (node (lf 128108608413863) (lf 8191246163922941165590) (lf 128108608413863) (lf 128108608413863)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 6040027147) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 9371765743541136310324) (lf 56628540137507) (lf 56628540137507)) (node (lf 4765294601) (lf 6124985642184786214924) (lf 4765294601) (lf 4765294601)) (node (lf 132507191877809) (lf 7969786163542802956324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 131950455947354) (lf 5436088337) (lf 5436088337)) (node (lf 96768634470540) (lf 105559559405632) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933395) (lf 1044953870201716748) (lf 5704933395) (lf 5704933395)) (node (lf 3227907) (lf 972881985465417790) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 1035911484024717336) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517816152213) (lf 5682263782215928414216) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287299617) (lf 7969930269934786052116) (lf 53332287299617) (lf 53332287299617)) (lf 3178801)) (node (node (lf 14966595743) (lf 136347495645212) (lf 14966595743) (lf 14966595743)) (node (lf 69823216672799) (lf 7305658325498614562824) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257893) (lf 7674593216869081333786) (lf 15638257893) (lf 15638257893)) (lf 3260783))) (node (node (node (lf 106507) (lf 810742494416699399) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 1116991671688134708) (lf 11879637129) (lf 11879637129)) (node (lf 15772278987) (lf 7305586270103599759372) (lf 15772278987) (lf 15772278987)) (node (lf 1859795) (lf 882806693175001126) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1117019159478976523) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1144019866924875840) (lf 12819243183) (lf 12819243183)) (node (lf 14564253847) (lf 7010483405318030360596) (lf 14564253847) (lf 14564253847)) (node (lf 3178765) (lf 972888582535184458) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349911) (lf 1026915279751708700) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 5903633718300100444168) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007331) (lf 7969714098252183502870) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 87046201075363972785569808) (lf 1144040757645852700) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 17114325151) (lf 7674638242969750470664) (lf 17114325151) (lf 17114325151)) (node (lf 131407411962027) (lf 8781587012478017601562) (lf 131407411962027) (lf 131407411962027)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 105563922088080) (lf 1144046255204073500) (lf 105563922088080) (lf 105563922088080)) (node (lf 35738356162593) (lf 882806691161735176) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857655943338) (lf 7010501426313609642016) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1269899) (lf 1116987274648551468) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 1080962874132348980) (lf 12416589989) (lf 12416589989)) (node (lf 14027415693) (lf 6272586616372495335436) (lf 14027415693) (lf 14027415693)) (node (lf 8523817079) (lf 999900283486847014) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 810731499300290584) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 9150666030031676768320) (lf 12819226791) (lf 12819226791)) (node (lf 16577716423) (lf 1044923084412551188) (lf 16577716423) (lf 16577716423)) (node (lf 3326221) (lf 1071971072872398928) (lf 3326221) (lf 3326221))) (node (node (lf 88520954912905) (lf 1144008871808172060) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010591510958326464662) (lf 7305586267904576503816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 195719848542276) (lf 7969732112650693017622) (lf 195719848542276) (lf 195719848542276)) (lf 3490121))) (node (node (node (lf 1204363) (lf 83564762955787) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 9371765739143089799212) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 7674728314962298044424) (lf 13356277955) (lf 13356277955)) (node (lf 140203907735787) (lf 891813892027105312) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 647199) (lf 1116991672695062580) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 9150620987438333214772) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 828752500785184780) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7969786166841337839658) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 774702705234247704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460909) (lf 1117018059967332442) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865689) (lf 7305703368091958116372) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326231) (lf 1044946177378304068) (lf 3326231) (lf 3326231))) (node (node (lf 10404098780955983101962) (lf 1035927976698888220) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288703129) (lf 7674539163777948139528) (lf 106115288703129) (lf 106115288703129)) (node (lf 65427854647335) (lf 127555698081814) (lf 65427854647335) (lf 65427854647335)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 98959536390151) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 9150620983040286703660) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 8191291192222633558024) (lf 15369543813) (lf 15369543813)) (node (lf 8855513644349823500462) (lf 7674755349754201849888) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695919) (lf 9060483156) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 1116992771199762486) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 891813890684928012) (lf 6510223439) (lf 6510223439)) (node (lf 1720444884563509310) (lf 7674728336952530599984) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256632912558071889926) (lf 819738700702728216) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12148170915) (lf 5903588682303826657288) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701903) (lf 7969876226739257507860) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 1044957173300052048) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 125351037141020) (lf 4228128799) (lf 4228128799)) (node (lf 11946770586) (lf 6493992579054663139336) (lf 11946770586) (lf 11946770586)) (node (lf 135805726941351) (lf 1044953870872805398) (lf 135805726941351) (lf 135805726941351)) (lf 3359079))) (node (node (node (lf 319495) (lf 125351036682251) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8486367063997741006900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436383241) (lf 7231790286609372577804) (lf 5436383241) (lf 5436383241)) (node (lf 1085498367650955440) (lf 1071957877390688292) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14026940557) (lf 131950455947360) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 1116998268757901376) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 7969669061156398088212) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326211) (lf 972885284000301124) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346057) (lf 1026904284635856920) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517749035156) (lf 828743704423596040) (lf 99517749035156) (lf 99517749035156)) (node (lf 6913040483) (lf 8781623037976501747732) (lf 6913040483) (lf 6913040483)) (lf 3391797)) (node (node (lf 14966579351) (lf 131948912312348) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 6494019600652427411464) (lf 12953575607) (lf 12953575607)) (node (lf 16175145189) (lf 7969786158045244817434) (lf 16175145189) (lf 16175145189)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 810742496564248620) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 972878683709308936) (lf 106115691389089) (lf 106115691389089)) (node (lf 69826572574827) (lf 1044925284241145888) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887580933094851559428) (lf 864790088797028363) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637880997) (lf 1035926877187604532) (lf 15637880997) (lf 15637880997)) (node (lf 1712325) (lf 7674539165976971395084) (lf 1712325) (lf 1712325)) (node (lf 8523800631) (lf 7305793449980110340134) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 83568923738136) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 128649974775892) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621060294) (lf 7674584206371291693076) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3260687) (lf 127558248497246) (lf 3260687) (lf 3260687))) (node (node (lf 119307280490633) (lf 98962086723612) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 8191029983444245594120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474425541) (lf 7674593214670058078230) (lf 128108474425541) (lf 128108474425541)) (lf 3293515))) (node (node (node (lf 1597587) (lf 819738704125280280) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8781532959386884407304) (lf 13624729795) (lf 13624729795)) (node (lf 132507192058063) (lf 1071957877122252832) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187975) (lf 100061598367755) (lf 1187975) (lf 1187975)) (node (lf 10994736874783047434250) (lf 9371999930721760002100) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448523) (lf 7453232280287582666764) (lf 14027448523) (lf 14027448523)) (node (lf 25233924184) (lf 7674737340853250474026) (lf 25233924184) (lf 25233924184))) (node (node (lf 99516071190661) (lf 6715425574329711493144) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607917) (lf 1117024657037197408) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901657) (lf 882806691967041556) (lf 8120901657) (lf 8120901657)) (node (lf 3195163) (lf 8781623064364780814404) (lf 3195163) (lf 3195163))) (node (node (lf 86871821664394) (lf 1144014369366392860) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953526425) (lf 6125039683181291503624) (lf 12953526425) (lf 12953526425)) (node (lf 131407277777123) (lf 7453367393773962166294) (lf 131407277777123) (lf 131407277777123)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 100064618266652) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 7084369478396991160372) (lf 15369412773) (lf 15369412773)) (node (lf 6912860231) (lf 8781623031379431981064) (lf 6912860231) (lf 6912860231)) (node (lf 1974385) (lf 1044953871543894048) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 126450682986507) (lf 2214731789) (lf 2214731789)) (node (lf 11068262641749675245580) (lf 8486529194683838267446) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7583965201) (lf 1071957875780075532) (lf 7583965201) (lf 7583965201)) (node (lf 140203773386943) (lf 7969885249331675054128) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893331) (lf 8412580072309605793816) (lf 10268893331) (lf 10268893331)) (node (lf 12282388627) (lf 7231754255613330292744) (lf 12282388627) (lf 12282388627)) (node (lf 12913288357382577569822) (lf 7674737328758622568468) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326247)) (node (node (lf 6375596059) (lf 136347495596060) (lf 6375596059) (lf 6375596059)) (node (lf 532509) (lf 7969732104954111623176) (lf 532509) (lf 532509)) (node (lf 9076870068535266394278) (lf 828750302701420570) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083))) (node (node (node (lf 1368199) (lf 128649974218763) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 9371810779537410097204) (lf 15503646887) (lf 15503646887)) (node (lf 1477229060987322376) (lf 7969660049559096819724) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 811091) (lf 7969885242734605287460) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 1035953265466703883) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 1080969471202115648) (lf 4228243499) (lf 4228243499)) (node (lf 14967054547) (lf 828747003763834900) (lf 14967054547) (lf 14967054547)) (node (lf 3383707) (lf 909835988728627270) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233353) (lf 1116976278525444120) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 7453151213295266594824) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181459491) (lf 7305604289999667413014) (lf 7181459491) (lf 7181459491)) (lf 3309887)) (node (node (lf 35736342732825) (lf 1053967664244621340) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200686117047) (lf 7453250292487068925960) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925227) (lf 7305793443383040573466) (lf 1925227) (lf 1925227)) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 83571943604235) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 8486313016404165951532) (lf 3422871587) (lf 3422871587)) (node (lf 106115624272048) (lf 7231979435594699227144) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826572574767) (lf 7674593220167616217120) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 774698310208405636) (lf 98965375369268) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15637815433) (lf 1144013269855109172) (lf 15637815433) (lf 15637815433)) (node (lf 114362766885004) (lf 6125039685380314759180) (lf 114362766885004) (lf 114362766885004)) (node (lf 2040055) (lf 8781532975879558823974) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 1053925882802176024) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 1117018059967332436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568620961942) (lf 7674593213570546450452) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3195157) (lf 7674737351848366751806) (lf 3195157) (lf 3195157))) (node (node (lf 119309428072601) (lf 1053941275965161500) (lf 119309428072601) (lf 119309428072601)) (node (lf 101717107974297) (lf 6051225685288554807304) (lf 101717107974297) (lf 101717107974297)) (node (lf 127558718603460) (lf 7231916392896497319958) (lf 127558718603460) (lf 127558718603460)) (lf 3391829))) (node (node (node (lf 872488965) (lf 83571944194072) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 9150449846254446313516) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 8191246156226359771144) (lf 15235375299) (lf 15235375299)) (node (lf 140203773485287) (lf 7674728328156437577760) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302667) (lf 1144014369366392843) (lf 1302667) (lf 1302667)) (node (lf 15772000427) (lf 8412580088802280210486) (lf 15772000427) (lf 15772000427)) (node (lf 13893198023) (lf 1044928581433901068) (lf 13893198023) (lf 13893198023)) (node (lf 136905708339384) (lf 891813893100847152) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 810731505810817156) (lf 810731502253277208) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686353) (lf 9150666050922397696102) (lf 16174686353) (lf 16174686353)) (node (lf 50033349713947) (lf 999900282278887444) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 1044949476047454278) (lf 3522845) (lf 3522845))) (node (node (lf 1946378261) (lf 1026926274868150300) (lf 1946378261) (lf 1946378261)) (node (lf 9150449853405433594008) (lf 7231844327605877866504) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 131407277777095) (lf 8781532967083465801750) (lf 131407277777095) (lf 131407277777095)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 9060384796) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8486322028001467220020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177349128326) (lf 5682263784414951669772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 202317723467824) (lf 7305676355290286866468) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 3288473609) (lf 6443188235) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 9372026953419035902006) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422773392) (lf 7674737324360576057356) (lf 131955422773392) (lf 131955422773392)) (node (lf 140203706269886) (lf 8781623053369664536624) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12282224791) (lf 83568924196888) (lf 12282224791) (lf 12282224791)) (node (lf 3557072917) (lf 7969624018563054534664) (lf 3557072917) (lf 3557072917)) (node (lf 53332690018385) (lf 7674755343157132083220) (lf 53332690018385) (lf 53332690018385)) (lf 3309867)) (node (node (lf 10805829787) (lf 126450683035676) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 828753600028393480) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 7305649328194964455450) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506539))) (node (node (node (lf 9739988966106397196292) (lf 136348770959388) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 1035926877187506228) (lf 11208532105) (lf 11208532105)) (node (lf 12175256455500754599946) (lf 6272568601973985820684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023651) (lf 7231916401692590342182) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1053968763756265483) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1053947873035288640) (lf 7449600047) (lf 7449600047)) (node (lf 16577716441) (lf 7969687075554907602964) (lf 16577716441) (lf 16577716441)) (node (lf 3260681) (lf 127556637884486) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 94563637493788) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 1044916486537379848) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789603) (lf 7231844335302459260950) (lf 15369789603) (lf 15369789603)) (lf 3178821)) (node (node (lf 87045020344130017658339344) (lf 1053968763756265500) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819292319) (lf 7231916385199915925512) (lf 12819292319) (lf 12819292319)) (node (lf 1630363545428901930) (lf 7969885237237047148570) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 9060483083) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 9371756731943835041836) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 7969849198544423469064) (lf 1597507) (lf 1597507)) (node (lf 110620845065368920025317422) (lf 7305703374689027883040) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253963) (lf 1035926879402246196) (lf 253963) (lf 253963)) (node (lf 1044931881714614408) (lf 9150611980239078457396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6376005711) (lf 7305631306099873546252) (lf 6376005711) (lf 6376005711)) (node (lf 17114783927) (lf 7969930279830390702118) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801155093) (lf 6641602569237720039448) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 1080992560946430036) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 7674611227969055965204) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 8191327250706466537534) (lf 3211543) (lf 3211543))) (node (node (lf 7969822186296669536392) (lf 864791188308672540) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184567) (lf 828747002958528520) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 882806692101259286) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 1080947482513244184) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 1116987273641623596) (lf 11611185315) (lf 11611185315)) (node (lf 55531042021443) (lf 7969903241739952013320) (lf 55531042021443) (lf 55531042021443)) (node (lf 140203773485231) (lf 7674737335355692335136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433735) (lf 1035933474257109003) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 7305703363693911605260) (lf 16040714439) (lf 16040714439)) (node (lf 2089087) (lf 1071957878195994672) (lf 2089087) (lf 2089087))) (node (node (lf 30238247673875) (lf 8855247886883911794712) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 9372063014101892137072) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 7674701299961603538964) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 1044949476315889738) (lf 3277089) (lf 3277089))) (node (node (lf 10477894764999764770828) (lf 1116998268757737500) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12013887643) (lf 7969714090555602108424) (lf 12013887643) (lf 12013887643)) (node (lf 131407143526599) (lf 1044943975268007958) (lf 131407143526599) (lf 131407143526599)) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 6442680327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 864790090139303988) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352519) (lf 6272559594774731063308) (lf 5973352519) (lf 5973352519)) (node (lf 132506789224625) (lf 891813892295540772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 139646433181707) (lf 5436219409) (lf 5436219409)) (node (lf 95119165653132) (lf 1026926274868314176) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728707) (lf 828744804740546580) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 127556101013566) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 1053925882802634776) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 5903624711100845686792) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401457315920) (lf 8191291198819703324692) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569)) (node (node (lf 10671579287) (lf 139646433181724) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893667069982) (lf 7453232278088559411208) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136905372803303) (lf 7674611231267590848538) (lf 136905372803303) (lf 136905372803303)) (lf 3285391))) (node (node (node (lf 221195) (lf 94563637493771) (lf 221195) (lf 221195)) (node (lf 15637815463) (lf 1144013269855010868) (lf 15637815463) (lf 15637815463)) (node (lf 15772246211) (lf 7453160222693544607756) (lf 15772246211) (lf 15772246211)) (node (lf 1859763) (lf 891813892429758502) (lf 1859763) (lf 1859763))) (node (node (lf 3422740499) (lf 1144040757645852683) (lf 3422740499) (lf 3422740499)) (node (lf 16040468655) (lf 8634103152771341254720) (lf 16040468655) (lf 16040468655)) (node (lf 16577667223) (lf 7305631310497920057364) (lf 16577667223) (lf 16577667223)) (node (lf 3195149) (lf 127556906319946) (lf 3195149) (lf 3195149))) (node (node (lf 119307817394327) (lf 1035922479140667420) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091735) (lf 6272568599774962565128) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442819) (lf 1044923084546768918) (lf 15772442819) (lf 15772442819)) (lf 3260743)) (node (node (lf 106113677861009) (lf 1080992560946429980) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200551833775) (lf 7969786148149640167432) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407411765419) (lf 8781623041275036631066) (lf 131407411765419) (lf 131407411765419)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p29754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc33a40158dce0052371c6e300291b8637080148dbb1b7400a46db8db6005236cc6d900293fae06a80631fd542460e682ef07bd3f760338fdc9ff703f40328ffaa10f070c8434fa581123e927d1c0891f45423e0768f5ea11b03c47b3427180de09c215ec0890579115e038845682b301b40ac4097810a025a7a7c0871e9d06be04381aea11701447b74f4980de3d22844c30b205d410603681d902fa05627f5d04100ed05d60ec806d02ea3faa843c07f01f606c40d350858afe00ca390c0d70e41402e17480db080e0c4a3a9d00b0ea53f4e0ad804b809601ac7e95083804200bc22b50818cb2135a83fc1dd040541f607884d6a0f740143b6476f8f5e1dba3a4c7490fee1db23c8c7710f2141e637e872d900a1cb281bc07d01a20b2c020808c8e9b005481b874ca0ef021c0f1906ca0eb00bc00d8448a0e70764064507180a23d6a387c3050c99098e033826280f301ac03c40ab8e1e02aa837c0f309620322836c0f320d712cc0645069a03a0242833c3230191419604086dea0c71fc43e45001a00202aa7eec2ed1fb94186079905e8f17201c3c5505f81120be406443318662032282ec0ef040512060458480a0b701bc17d80c8a0af073403f9056847308e41e58312a0b30dbc7f4505781fa0dbc36f5055806e0242829c6f50ea91c4e38980aa87cb1b041f2505180c6058c0a247098e1202aa7efcfdf04c51fc640487f10ce940e681c874ca09b018c826504f8dea1d82826c03b00ed412e0b180d505ce3fa2824c0631fc9403e20383189fd3018c80787af0e9a098400780051fd1403e03186f90e4a403a800d00104c9411e03181630291411680287309feb00540558ff50db51d5e3d78756a087031c26b47838ee21e0a80ed01d01551c2e38580aa9fef02ac7fb81a6a083409c0fb503f8dea1c02154c081055140f6802873ca0771e4c3b88706a0731ebc38250238a8a089a16bc08501ca0b5c81147738ffa1dca374c6e90f25257e4af893d14f204744cb495f92be046c08f89ca92bf257c0908916a06f1ebc3714fcb89b6149c7e546ed8dda1e7281acf9d0ac140ce34386aaa063203c3d0c8090f411ff63ff87fc8e231c44055479790121e5a7ffc27307113f060718ffe901720344058fc0a05f12d4064501981c240627eac0b1016e3f52816c06d03ca0dfc0ac4751900a1d42815c7f70e91409e39e86f58fee1bd2390c067204d1b7e03286de8e1b03c410446df81561c3436f8721029540a63a9900b062d409e01c80768dff201c37f4fd99fb20c5a812cf510f793f8e2c486751fc61ef2811c055012d40864038752a00340043a4501380ce404a80fc1c3036602ac047901d8e12201437e501b81a20b2c18b5019810a012c04b49fd8c1e27f2374c0ab0dd21c4a80bc70d01551df63fb877ca02b1d343d78780a02708541315011884a11420c3c04d030d403e03b80030285403604683130dfe402e403875ea013022c803c4af0191400e80180aa8ec71d8c05550058fee1c82801c72120031fdc38647638e1e3e140a146e58dca1d8a7ffc0851fa91c76402871c9fdf01947f74ffd80ca00ec06a81631fcb01dc7ebc0ab1fae1bc2399c7df0e651d167f287449ff7072c0a14ff9900a1d12397c8070e5d3fde3978ff5900e1c2a7f9c73903f13fc60fb80ab1fae1ce27f7c0fd1fdb02ac38686df0e4205127f5c10302b11c8e39187df0e953fa60a180771fcf1c747f2c8050de11c5e40387169fc720343f74fe18dca1d323e8c8090fa13f7e3a680ab0dca1c427eec21504c13f6e1898fd981561d747ebc8050e113f5602980968fd7204c32a86eb8dd61faa7e9c0e100f13f4634386ef0d893f3e1278f909eab1a1c7aa4fcd8c5a1b4a113c52909963e82112c225044e1a0a7e5c4e91f931e7435686ed8dda200a377c6ef10153f1e0f885609f8b054c1c64fc38d121aa27e0c6870d8d1d9e40487668ddf1bbc3fc86ac9f7f1a641cf86b89f7b17ac35b4fbb9f5e15827dcc6870d593ede10f80329f6b1e642744fb38d1e1b1a3b4c80d0ed13ec62af8faf8f2e20243da4fad87621ae23f9c7f30ce91e663ff87989f571a4c369472b8dda1caa3cfc80d0f3d3ea61e183c506a20af27d3c5830d050c9619c83250191160e016802f0b053e96115830505793e8e18082bc9f431aa47cfc55f1f3b1ff43ff87b69f370f0c1e38089043a0c0c15e4f9987da0f0a7cbc5090a0204527cac2050406076c20b4f93811612dc21784809f230e941b04f8f8e8a20143ae4f8d816a03141014f8b88be30e27becf7d0a293e2603886a108ad061e03580e9030e01e27c3c77f1f0b1f7c3914f8388ae16c42dd86829f030d141b04f7f81120f1a7bec1dd0d3a1552110c0bb018200ca10fc21f04421a0a7bdc6b3032e14ca7bcc6610cd20bfc7bbc4c101913dd633b867d0a251aee34a86ba9ee7126c2684f7181d207640bd82029edf03a4035819500f13db60c585328f5320143d44f6b820604ca105c0af017a081a102c20b016208127b4c6930d713d9e25984d68a2f0bfc32545118a2e19e42884f65849e16727b1c4b11ec301c421384569ebf12c426b4f5d80d612c422b4f5b80d603b403c4f598d5616247abc7fb0f7f20243df4f558d561b147a9c7f91ea320344054f4f822606ba7a6c68b0d5928d61e783d514693d2e4de83cd13053d26111830104e1) (ReplayFast.packedGroup 6 0x128437887890c4217bc2f88f9319192e065c08c03201a2e6c5d582e5058a1944814900305522e5c10a8275173134ae0328fec980700fc07c8bf11a562e9a5c0cb81180534ae0da81cb058a069c83c808c980740346fe8ddf18060bac16282150e42330682982a8980737741418dfa970300fc07c80770de21be438e86e5028a02940e5846b17012f9e1628b9d842a0aa25c0cdff1bc219441628316969734ac5a5806319823b5c6ce8ea719863b4c6f384a105e203e404081b503963fda5a5cb9d16962ff45c08c0317ce01fc0da80fb0396019425082f11fed33062358cc11b363794806c0f9036a072c8068731034d441602e8032a007084416382a89a572d94695846b1a513f8e2bd86a30d0533a605a80b30d9e192247fc32d01260b723a9c2e506261d4c15442ab85ca084416082aa91fb194418c48f9896e44d247bcce719d213d467148ef838a400c0a443998d320e6435c48cf8bea0f5c45fc2a7078122ce1f3834b078122867a886c2910b159c2c4486b8ace3f8a3ecc5610f4f1ee440a4737864e107209dc24706c104d609d801b026906fe03e807f0f4e23fc46788fd10d623bc3ec87d50e6e204c1e783d507a622fc44288a107520d141b18117037e07ac20c841d07ae0f9c19788b3220a23e434788f7227f183c36248ef90d6233c47e83cf07aa0f4c88288bf110a228447b83a9068a43f41b0825311dd441643588cf11fa0f3c1ea83d3117e221445083a9220a0d1415b836307d60f1c89ec105035d44ee1eb8418a2730e641c551378606100a89ac42f08ad44ce34b86b8a2631794885512f8cfe166a896c5450ac144ae1a283c6a2531e5c3df85870cde139a893c25306cd23961a28366919f020c47287fb0f4201fc46748e58f4e23fc34388e50a521ab2892c6a50a31448e352838aa2431a940a9838aa23f0adc1e345f78c1e17da88ec5730c05446e3da855ea23315dc019453d8a8a14f27dac07f010643d426d8fb50f45445e19a841ca22b07d42b151138aee15d40195111898a157a887c083010217da198c31f0661443631a80c8a20f1a7436a48db849e0d823ebc2b70c091e9e03f8083220e1f5c3d388cf91b643d44675107a20e23dc34e8083010217dc30586d307da22fc1e7886aa21715cc2cc5109856e0f02883c86b220e0f3c45f510787da21ac882c3d507a6221445082b722070d141e05101865e199287fc21d057943f6041808121ed43ee3fe87d2a1f30c9c20b50f78ad217e287ac4db0a7d43ce03387810efa3f8480b800b04c543c604184a70e1143be04280e30191418e83185aa8e7707dc39d808ca1db03c4103506b83ba03c48354f8780ca1fd47c3814aa1d706e404650e985d2101c1ef50e78af2180a872c7110ede0f7a871d0e11d9e11a476250e188ba118c76450df811a1cec0fc50af83a20dbc0a141a382b213e40d1506985820844834412b8e321d0c36e90af025543760ed8208a1b700dc0d9808ea10b197426b45818b02421286cc5bf0b8a1a0a218c43308621a0a86bc4b108ad435631986d08e8b083c826874504c1434e1a18360a1a3127c38450cf80da079406450cd83ce0562865c17d04013fce38e8ff2a19315cc2cb50c78c4e181a839c06d20e54316066803700ed430e201834b078d43061f580c8a17f0bf40f4906ca17b07a47bb50bb81d601e285cc1330276041c1b050b78c9619242bc86088c5318a4064508983ca01b484450b58b3e115a39dc6ff0e7542ce2158448a15713048554383870a0e0c3414f7786163dda858c5730c1142be21f823ca15b1c643805027a04e07e2855c6cf214542a638e906ea14f05147c286e0a03f407c378503da07a0512852c7091fe5428e185864aa1431394093509ba1361c5284fc2150ea20aba84ec4bf1ec1426e38e8144a133013c03c50978d3a1b4284ac1e52127040c0ac506f839603f40a2506985ca40a415550578d9e0c2c20150558b2a1122828c0fd03861bf439681a6a0971bd403b501f8e3a1fb2808c595201f109c224500da00a0512216cfe700ed10ae216842b0d0540060e787089ffb1ee42af4fdf85ce3e0e068804105963e0a7c5c74b1f0a052a1c7c6a507110e1e1c3867b071d3e0e03e900c9eff01f48344f4b80ce3f7a51ac06720012036067901e901301c47c14807809a01e2402c1c51ff91ffe174900e8fef0bcc82b47f5894a40423f9c0871efd1fbe038906e8fdb071482847e3838a412a3f0c07d20a91f7e2358f8a80ef018c03b41a780fe069a130c06704c1024603e80908557020415541a980fe06a20d5c07f0355023603e808c88f3020c23c445180d21142133c06704cd09960338264829701940a5414580ca05120a3c065028d05260328148828701940a14477810611da047c07d011d0abe04082ae88f7020c23d42ad81020ab23edca351e951f2e3ff87f28f831ffc3e547298ffe1ca23ddc7ff0f811d6e404875a8dbb1fdc36e47438fee1d0a38cc7f70e311c2640287088db3201436c4789900a1f6a3bac8050f111cde3ba87368f731eec3dc47a78f761e9a3cec7bb0f391e1e3dd87868fab1fb43ea47cd8fda1f323c2c7ed0f091f0e3f687c28dcf203437347cf901a1f3a3e3c80d0f8d1dc63b887e28f631dc43d847938ee21e4a3d7c7af0fc11eb63ef87ac8e7f1f7c39f46db900e1b6a3a0c8070e8119d63fa86748dcf)) (q (ReplayFast.packedGroup 6 0xa3c2f185eb09ae46fc6228dc31d3e3cd47388e491da6058c1738817107a113c40251bfa37e20dc28e8832a37f149429588c6a36f0ec444cc7b3226520be607816517051ece41788990f653ff66e58ffd16ce01b403591b182ba2e0a7fec06d1b9601ac5d94dcb9b96058c0b48cde9b9733ec0af8d74971f3e2c1334899818202f42aa47b38f66056c34b88990d6e2e3c7818d05815e030426b865f1f292e3e3d9869711321adc06080af2362470244cc7b302b6008400b86b3236e22640998b8e9133056c01080171b9622646824dcb80da372a682c15f02c634125c7c06d00d62e3c7fe8bc0a36f056c05e80af076208227fec15d16e922661d681368f673ff444c882f0a3614c441b88430d1a157c3d98f510d86184c2f5883e9ffb226428d8531107a176c8df48998a622262450c8a10f65394672886c691332264729c6970d6d39467fe881491731a6435b48998d620eb48ba8e50905f1a4c29891b70d660eb48ba8e511ca620bc8db86930d6645d41d68531239607d445c8898a3971a4c8db86b322ea394c41783ad0a62223445cc06b0042005c09b88b9023e2dda729c82f017a14c40578693236e1acc8ba8209113f01ac5e1482f804214c400b91b7075a04dc05e80af0d261acc8ba82090746146c03691cb113e20bc6758e51906220ae1e5882a99d7058c0b48cea905f008400b813700e201bc0368d7f1c8a394470c8d070b4a057c729882f0d9e0dbc71951cb818202bc03691bd2396135c8df8e4b239b058c0b48ce4913f22f41e5889ea39701c4037862d0ba947261f6841aa38f0d2c1c848b99066231c0fa88b8a38b01c4036806b1b4230240b18e26a387094c897d12f06c146de34986b7004a005c2f585e90892030405784d7236d46ce8d98c0ca38301b40358da3181a058c71451bf906e20ec88d8832a37b01c403791bb8ae2174a8dcc5e9089146de0358c0d00e246d677891b388ba3b928d8c5eb09ad446e8bc911aa35f03040579080a1d3071c87451ad9fce05228d5c2e721e546a61738f4aa34f0d2c1e151a5841e468e17a8262a343088422b519f897e115a8cec6cf0c99466e07791998822081a8cbc69f0da5465617580d1202d1e3e23c861f0f5e1e3a8c9c53503554646040807f17e2463e1de8ba687cb075417b83e4a31b137c21b8682a3170bb4133518983a2052a53ac39b0831256e53a895b1226047c4e3495b823604844ad4a759272264c08e8a74a30f1fec3df8586a30b18b48c1c69b0da14606220917f8ad2161a8bec69f07de1b528bdc1db16fd45e628e9177888244a28bac3b10d6d45ce3f38656a2e3151429c516f882e45b61868654a2d73bb460a916988ba3be28b3cbd71cfa117473f51659ce63a042f88e8aa2c71eec3f45161848e0da27e6c69b1f99457e34b8fbca2bb19f428c515b8d2a1ada8accf510d8919d633a91578f3a139a8aac3350cd133be67d8cef0366318a8a9c08501120cbc16e51518c461ebc388514f8ad21622449c521106b136c27448299052224c41681211069224e08e811b112520a6414884d023e216a8a6c3b52265452e0458089218d452612382dea28f151429d46b98c4e1992115c6970a621ae2114c22904561a0a8a2c68304560f1a8a1c08105ca1c428a0c4c10d9e192a36cc067041e1b6289ac4a7084a169422850a181061294384507981a2036c5a35069825e0da22abc5570a99414e2f782bca0531a34362500d81de400e0ed80c89fef03bc0ee80c89fdb3b9c2338f009bff2c041e68a469bfb2c1c525c3cd1495202e40587f89bcf136c29d4de59eae1aaa526ca4d079a2c22283c4df0a0e10cc3414d5b80da356a2c5c5690b1537865bf80c9010e0f1a6efd0fb0be9377632a8d9b8dd620026cacc6f02ce31526c9c15f02da36726adc0710a21348625f86d09a3303c40718c6c99ef0b9c1758d188b7f13d421986d10b7e115a676c2c1055132e62f89068996700dc0474c938a6a11da647c46b08ce36ca646c6ff011d321e2e48270990b03bc1044c7f8be211e20c9c193175531de0e580fd034d300e07482089757103c1024b93a0961c02046d03f01192e262f882ae9703011c8504b7f81120c0c0644b5981f203f462b41938326103c0ed8206969718147c942ad8db61bca0c9c681032e19ec0be85130a8614540c4819302b6103c0ed836b015a02cc06580f101c603bc20186bf0d9e0ee41dd835306a22d2c5ac82ad18aa31dc5a18c81190a0b945cd865109421bc43c486210bde17c47c98c7e855b112c0388b81007e0ab46c98b8b1b8635c417282c5036a023423486fd1b621d442139003006601746c242ad855a36542358b7e855b00fc17282c517120ab43aa87570dea1c1403b808d036a2dea5c4c2c50bde3e4c5d58b930be22e225d5c03f172f01dc37986ff0fc12e0647b8ce508d62d6a5accb59172e01f45c08d1f19ea358c17282c5039603f40a28d2b0e3e129c8108bab1aad2e0603e8c0319da34840e580fd05d62e02601c07d05ca0b146018cf708d62d72601c1cb01fa0514695871f0942126c8108d5b17570ab42f78f92972f317c63a8c5718da020417281cb01fa2e062508d2a96b303e45c08b59197232cc64382eb094201fc0e58d2a96b303e404082e5172e072c0a28d2b1f0a1bdc5cd8b5509422d625cdc03900ed2e5e1728b45191e324c01c80770ca2) (ReplayFast.packedGroup 6 0x1bc036806108ba00f473f8da11c4e3adc17a80d5038a01dc37886f30df243c437f86e51dde0c6424381f3011e331a41fc4c700de01b40128017099a117441f8f031d06368c7148ee51e0a13dc27780d5038a11246d5858f1cc21a0c82686f10e3a1fb40a480fd06de37b41dd8eda907f117441f88829b57009400b90549107030405784d708ba01bc0358025002e36ac22488430bce0a8474482a30496197419a8f110b4a220a6d5c0c1015e135c037806d00c239f47758d9f1c4a46bc32f80d5038a3bb475a807709560bd42d286f5202e34768d5800d08a120fe01b803b107e329e2498cc4907f009400b8449092233342ca8ca6899b01c40368ef11b42389c06a91bf1bd603f43f68f850dee01dc01b803d198e124477044c78f6601c4037806d00d6009400b84cd11a2131c6048e7f1b423bd423591d31de63bdc41f8d310a663db4224815b09ee13bc713858f0b2a07143418e5f209a1bc438e87ed029203f41b78deb07763b6241fc4c700e223440358c0900da36840378e7f099a132c05e811702be03e468e86f10de61be438e86ff0dca42bc76c8dab198e36f441f919b033120fe468806b00e2131c604806d1b42057c41f4dbd80e201bc73f80af002e3adc1738317057e025a6d5c06b00e2302401c80bd011e1f840dc81b51c4e37ac1de919b1d560b1475b4d1d80d601c4604803900da36840af807699170a3c6864c3b806e2e4e5c9808e91ef06e47fe48dd91ba37440da8c9e91bb06e40d88c8a898f237423587b3098e056c47b8c37185e472a61bc0bd015e080a47bc4c702b6237423588d1017a02bc03688f70406306247bc16902c623da60cc07100da35e40af8cfe898f2374233846b11a2131c26684cb00e201b40128017186e20fc60c84491875306660c846708d601c40368c3b9e462dac6d68197007203e46798e34983311ac038806d183236fc79c8d53032e00e407c8cf31c893066038806f00da165460c81971876363470a8d15007203e4679c42d0fd930ee0cb85950b1e01c40368b9b11ee35e46de8d8309ee13bc82686830de21be439686e5187636ac1dd90871add30ee038806d0ffe0a546cc4b9b987601c467986f1209a2e6c6864cf380e2018438e81450292002407c80fd06de1c246798d3d05da0ef468e4c3b832e01c40e881cb038a38c46e88e4309ee13bc1dd8682983301c4037806d00d636ec74d8d51033639bc07c904d0de21c748578f19081e082a41fc46708d6234426384cd09961ecc03888410d5e1fec3fc88030f7e3d443dc8561107e20ec61d853318323c8a61dc5331e71210e2ec86a1237920fe41f91d5107a30ec305862d108637de34386c2987701c403786a10bae15942c34c3791ba119c23588d1098e13343d98c3710821abc3fd8797022e13b441948ef86de0bcc4774c3780e2009400b819103123ce47918e410892306603680711b7607140378e9b0b2a39bc82686f10e3a1fb40a4800901fa0dbc4028df71e320bb41de8eb091bb1ecc46e89038a52147446948dd91a201ac0388c371206131c2668c3511ba056c0c8819716da2ee4035807100da2e1c0e280f900de2f7406080bd1a560bd41798c3b183230ae3678554920701ac038807f237e2e8a46ec06b11a201c43d985331869234626587b308be116461589030d5e1fec3cb88d109ce136c46e4f3d881e0822615c461098e133426280c1017a01bc0358c2b1e7a47645f285550cc246fc3678ba90fee3082617c1910a6522f60cb8208910722f41e688829857116423084c7099a1ecc03591b9180e30bc61551e187da1b4a617c06b08b2118422f8c290a663dec0ad8c2f176d47762128476985f01ac0368b85038a01bc5ed80c1017a00842aa8c2f035e2e82617c07f0fee3fbc60b82f50d9e30ba8ebc1cb1fdd46fe05e8021035d46e60128017215b179c22448f5852a1992453c887114e08d447a4b4786de1d8a5a2cb45168e06d45ca4b45837206c45a24ffd811e42b4093482b80d601f40418b4d0916302a32dc2f505ce305432d8bf28f671ecc8df882b0d6601c40358025002e3ff460491b923a53ff60358025002e118422c8ffc91e3474c604482b91e21ecc41580bd015e056c1048021002e475c44f91d902ba477409b83ad23bf01ac60951dd80d62dda8edc3a311714766036806b1721475e038806d08c236fc0b18e449057394c1da882b1ca520c634986b6905723c441883ad105547562b38586a39f0cbc20e4ffda372301a5b5c07116d611842338d4096d701c40358b6d08b22daa7fac06d00d63ff2478d1bf239e1acc0358025002e17a47fa844911e2231c8ea88e091e346fc01280170f6617a422486b3099617ac03588d111e247562208c069feb1ecc8e785e9237e1acc01280170892475209fc141027e3fd28eac07123a711842338ee0a3a31a641cf86b69e7b01c40358f3d08c231428e7c69722e9470608f84eca37f45348df87b322660ec405e80af041201c40358025002e1a5c35a85eb0bd247048e58c3508b2112461451cb80e201b42308dbb02c639028e0c837099620fa12fd04d0de2097c38451bfa29a46fa44cc07100de01ac22f846b17b91ece44c83b50f6546de038806b189e169461a4f45817a01c40368dc31e6a0dbc2d28f1d20ae3d123d9c6970f661ad48db8899018202f4057807100de01b40358209052a))) (q (q (ReplayFast.packedGroup 6 0x23a446385230292117446385d58baa1aba266c45d08c20304057806f1e5a3ca474988a716ea135a0a4c1010f6623a423680c1015e01c40358149118e148c2668c351e46119c2208f351e7223842f384d6899b1ecc038806b1eda14cc0ad81911812474c2664b5d8d4a471a0a4c10108da2d7426287b311d2207c038806d00d6009400b88c70892148c0a48899186a3bcc6dd88bd051e2e6c2f3829511ce3b3c26482e7100a39040c4c1890f0d052601280170892207c038806f00da01ac0308c2f1eda30248e28e7f1b42389c06c81c51dee36ac72f904d0de2179c2ee871d11ce238c0a484c904bd2d7608087b311d211b4038806b004a005c46384490a462d746178f6d181247142664b5d818202bc3d98b5d09ae01c42f38f3896bb23a40388ef1185e2d7479a489980e201bc74d88991d312e6e737846b1cd922f679b846b1e7111b645e807100d62db42368d4f1aa634c42358d510d6614cc08088bd00e211b46a78d3102b601c40358b6d1aa611ac6a880d916d601b4671806f1a2a009400b8dab0892163c5cd84c90bce239a2eac7fb0f2e13b2236c101117a175426280c1015e1ecc47484d70bce178447088e308da2d7629188c688db1ecc47486890d5220043c2846d0882231a45ecb5d08c211746458b5d08ba1184080878f117a357a5bac5a50bc2238a45ec46308c202f4057806f00da33946998d171aba22f441b81631a020824207839b1a7e0dbc45848bd9a260ebc14a88bd1a512da62ee844896bb1ecc0358b77020201ac5ba8bcf103e056c0378b6300da2d6c5b38061004a005c5b28cf716e22dac24e845f16e63dec22484ef09ee2d7c2c78683038a03744778fef16d20eec5ae4cf782b601ac0378b6300e201b48d7801116f22d7c2d2819711c61a842eb867d0a292f3e5e788370a5e23a25e7c06b0a662dca5b2c06b00de2d8c1738219852a2d9210bc219042e1b9a481c6a90dce1fe20d0c43b0aca163c2c388e0820301ac26381a10f66240c0808b6716e614cc0cb8b5f02b601ac5b88b77002301b40358b5b038a030405784d700de2d8c0388b6d00c2197c8d78b6516f233dc06d84ab0b4a2f3c228800d002234aa5e7c77f0efa3e1480b80090289040648187b3034201c40358101181230bc61a49038f66240a080c7b3120604043c345a7851e2f32080c7b3098e068406080af00de01ac0808c0d17ae135c60991af0b4e3052080c191020206840358bcf051e3132443c6af108104060808886989f15c42cc490180de01ac5f18c2f17ad221e117806f00d60a8401080171a861e1a30dc67d0cee1452080c0c1015e068408084d70f66197c30d8c2f045e01bc035829a907f0b2c7bf47878042005c099461b818202bc0d0810109ae46bc26387b3120601bc0358c4f17c6169e2d285e1110d16863c388028203131c3d9806b0202240c622410180d6131c6928c0c81ff0b9c030870b0e2246a436d8fe10b4e168407f810104c21b9c09f87f90d5221020d0c7b3034220fc617861a904701fc406461b898e186c2318cf1104523ee17990589047186c2318d1f0342131c3d980c1015e01bc4118d5b09ae3a7c1478e710076083c14a8ed301ae0b9c47d884100ee1d141d783a10de23d147fc826291f701b46e180bd015e056c0b182031c91208e30d846308ba347c26387b3004a005c2f088fb104642b4453cf29235e3cba411c46308ba01bc2d28e9f091e3a4a30dc7b31206068441f8d1f1ac6131c3d980c1017a02bc0388f3509ae46bc32f8f3b1d9e33c447d828f0bce39bc30d8e410312080a30dc03b00e201bc74d882301ae0bd40368dbb02c6201442080770c360eac3788901213e229c15b8eb09ac7131c3d980c1015e01c44818f351a97178426b4d258f6630ba68fc83f0342347c6924d43875604e2692c7b3120601c43d98c2f1e71347e41f81a10f6611742318d1f185e3cb268fc4630f66068441f8c2f098e123c7a1488799e223ea41fc4c7107e221c22e8c8b9ac2123c6a44887907e17560388d528ba3175433b85d0907f068426387b3018202bc038883f1a9e135c48180711a9e197c6938c8b045e33c42498c6905c20b2c4434d1b890e31a2645c071191520fe0d084c7107d344e1478d0e917b01bc68b82e701ae083c0368ce5017a22f468091cd038a1f8c826905906d61bc469f8ff920ae098c2d28d62917b02f405788bc99eb0a546944cf19f3e1aba41fc46308ba1e3c6ae8d4500de345c0368ce50f66009400b85331ef611246d5815b1a02161468780d5038a00ec826820f0de21bcc38e8741052a05243f6823b1a520dbc07e82c11a7e33d41de8d1e8f1f030405784d70cbe46bc2478d4b1a4a035c3c784851a851e3e0378d130b4a0bd4255806d19c2030405784d70c9e02fc05e80610042008c04184250f1e17bc2f88d1b057a0afc7ec81cb035e33c20d0c4c700e206846998d3108ba123c69741a1834241540c5883ea0ab131c03890551de63c0422e848f1dcd415603884c708c611a4778848f1dc13ff67858e4388c63bda41fc7b30a6506863d9806d0342056c2958533107d37460b18e24907f36940b18e2a8343131c3d980c1015e01c4037806d00d620fc0d088410a523bcc6d28e851e0238ac22e81c509ae03547738f0b0cb2197c2418f0d1d763bf425585a5084a46ac2284dbd9dd6117477b488380e2) (ReplayFast.packedGroup 6 0x2e8c0e5909b0311133e463852911a5062601f81b5024d040638c873080eb00fc06788f6802338dc0c484eb00ea0044035878716ed004603586b311de133c5af801102b614ca03ac0c1015e13ac26b818900ea0404038806f00da01ac0308c0917ae2e0c60384a91826074c21091af0cbe45ac5f985a508a21e0c46a8493169913ae0c4807500e201ac2758c09180e116460644eb80ea06245b184eb099e38da5b2c07100d62edc5de845917712d8e038806b187230b422c8c4896c311645f04b5596aa11645a74b5b97ee11645fe48d580fa0b9c0688712910701b40358b8508b22e2a275c06b16d62dc210ccd9b0ca5062671b807100de08640c48e7f1a2a133c74e418991aa086471b807109d6220c5ad8d53031239125adc07111de33fc267c191099d23be05780bd11c3065c1014883843201d471b80711b7a34c4713818b1a0913ae06088d5015e135c32784eb007a086403a8e37020201c403081eb01aa07244708dbd238a46bc32f80771df2220c37884ad05ea207c38448e183920354038806d00c21e1c6718d5302c6349c8d78d55095a01dc37890a10e12353403e8d1a91ab13ac23382191c6e01c477887871a9d20f61b787e2901b058c3c7d02700ed1d0e16580908ddb103c86e44eb80e201d410c8ee11c6e1e1c6a0425d90021aba11ec2e71019086610c815b08c2117403a8e3700da08f412e84eb02c6133c6da44eb899e062471d423d82b601c403691b51b7a367c6828dd08433118422e8101095201d471b80c1015e01c4037806b00c208f40e98219236a36f473e84d7235e197c8b58eb50b4a035c68e8d62843338dc03a845d08c208640c8825c8433040471b807508ba118411e81d30952086440b806f00c213ac7488f2b1ac60a5476344eb902e01c40378061099e3a546b18ecb0cba17444778f32899f1acc299425d9a8a1e3c6a4421980ea117423080c1015e135c6a2807508ba118406080af020238dc26b8f2b0a863ac410c8eb10a3601c403786a10ba61acc12e86ed108108f606080af00da367c6d88ce11b6a08f426b425d8322146c0108017026e20cc1ad8eb10d4213ac26c8682847b0644036806f1b1619646db85a51a0220f210cc6b30bda0a3c2cd407591aa38dc3c3807481ff01bc0358be101ba2eba03ac219020208f425488d5087638dc28d806f00da133c3a186b30f1e339468b81d311c231b42458d57084a0a54694808305ce035c0308d63202e056c03a877d01fe1144007825d0dbd238621d878f19ea033401b806f1a2e01844708d128e87123c6b044cf80d6123c5b84219820208f425488d51c6e01ac2308b770e8608642ad8f7b16bd08660358b6d0b2a2d845b2806d16b6074c03084cf0dd2037c10c46e98dd21342267c4cf16c52db603e80831682122c5b74b6380d601bc5b1820f16ca01b45ad81d300c21c4c3d8854d1e961afc32780c1017e01ac2cf86130c962de23a1c025002e112211ec8d51c6e0404038848f1e76353c6a9823d0ab63dec67f423d80e201ac5b68d531a4e1acc0368ce303a6127c06c806f1a2a01847cf90170e261bd43a1902b0f2608f4268864f0bda167c1478263041e343211ec5850b2a343401d820f209a08f4402826102b60d5467f836b06de0edc2078d3ca0ab1ec42a54fef841e0982693c06f00e2345417382951a4d3e7e038807d010631a42458d4c9e7723543c38e369e73184c2d446ed8dda1aba758c07100da19f433b85189ce3184c1ec90288f0f06443c348d59c6e0404038848f091246fc7588e711a623bc47778deb0f0e14d40c588d50ab6389a758c06b237e12242478c0d16ce302c5cf87870a6a062c46a855b176539c600b848f0202150c038806d004211846998f05027236ac1b086810cf61462737ce6f181211a47704e6f88c6116c6034e5f8dda139a71bc1011ab7150c6ad4d6381ae0b9c6a5c7091a561bc400180769a8711846ae490180e22404692cd2508c611847804d259de611ac7784bcf80d6322c5e7845f1891347e79284691e7133de22e84631e59322e23184611e8530be10a8f4a97a70bb48094b9785962e5a5bac1d120b1202e4059032920301c40358c09181e117c60648ef8b4a20f2473cc3908b630b2470c2e7041e0b2c7bf8091089e1c0481582628bab1a4c35a446d80de01ac17382e517a5052671a84611c6d040608087b311d205242ea851b11c2238c34486a90ff61e5c236845d0a36239a236c7b30baa11b40358b750f6617542368c2f02021ecc47488e111c6175428d86890d521fec3cb814900de01ac5eb85a5182a46bc606845911cf13b446348e18baa146c0a481010f6623a440f846d018202bc038806f00da01ac0308025002e23846458cf7185e24046088b831eda14cc22486a11766056c2ec858f09ae239c2eb8c0d099e182c24e88ef180a3f4436788ec99ef11b40a485d51916238406080af00d633dc60384591a963032680c0c1015e352a67bc5d50f6630bc2364c8b91c21ecc0358b75985e304a470c0c1015e01c4012801708c223846928dbd1e0a135c421844891c3009400b8b6908c2030405780710bc2135c69291b48bab052408087b311d20304057806f00d6231c2918b7517c6175461484590882311462688e11916135a2eac1010f6623a4463852308761752645d1af0bb246dc4714bcf80d631325bac1010f66)) (q (ReplayFast.packedGroup 6 0x32ea209c0c1015e104c32f84d6882701c40cf8461236a07f40668495199107f6008803900ee067c2308011007202fc038806f00da018401186f10de61dd437f81fd1b7a3a246d38f0501f2120c2488eff199a128c21284790122231c2f782bf057a3ab20fec1fd08261224008819f08c201b46d180f900de3a0c37880391df6020c21286d91b563982209c48f03f9102e0e2830f81f2051211dc1d3028907f60cf845d00de39f42308ee50df21b9437887891ff2030405f80af00e201ac01184d7235e193c32f916b1d6a12ac2d282eb062e404c30f82bf20a63aa20cfc011018202bc038806f00da13ac0fe823b1cfe36840af819f23a636f477884d7235e193c32f8ef91d6e0bac06b87210df21b9418c84050415067e038823b1dee13ac11d8071002200e40fe806d1b42057c1878ef101b203e40378e7f00c2067c77a81d3093e102c2098eb705ce1c843788709010201fc75583bd1bd5104e11d84eb002201b40388da102be03e401c81fd061e3bc406c819f1dea074c24f840b017a02bc8cc440b80da01c46d0806f1cfe01841c38ed905e60dbc40d8762833f08ec03884eb002200e40fe806d1b42057c0cf830f1de2146c0378e7f0a861ecc26388e90826102c1eb836f070e22c2205c0711d6e07ac76c84111176102c3b986ae882708ec037806b061a36ac14d430f80e2030405e80af0926135c8d78cc70c9e197c77c80cd00ee3adc17586f90dca0c6420290ec833f13ac008806d00e208ec0fe806b022e34947fe819f1a0908ee0fe84eb002201c4036841311ba08ec6c98ecf08d63b347688071092632fc0668039061e1bcc03b430f819a01c40368d9900de39e401c86ff011e024414781b51cb6378c1638b511d4a1d141de836f1d8108ee46e880d03fa0044275803900e2009400b8b6d02be23dc187849311321c843798741051e2e6c10784490b0a0b2411d430f80e20c3a47bcb6d01f2057c05e807100de23dc45e8e9d0e421bc438e90af1e36103c87648f796da057c06b803900e2123c44c87210de21bcc38e86ff051e23dc66b846b19b123de038808f012206d43a182c511ee375c1de8e5696db035c01c807100da36ec235816d1b7201dc6df86f30dfe124c63e809105960a3c6c148f780e201b46c18e6901f242ba46ec8ef03f920360fe84eb00e220344778d1e901b07f440684ea903f0edc1478366901b104c105840f00e202f4057806f00da080c7bd815b21c6035c40f84691b5a3a3c4068f12903f035c038806f00da36ec74d8f19101b0b9c5ba478f9e4a119c79b46fb850e1662209c41304150c3e45e84911a3d07f603881fd1c4e0c3c70f8071052a3912187c01100e201b40fe8d7901f201bc70a8e27022e13ac60c872105ce1bc43a8871d215e38c418786fb193e23741de8be71c351bee00884eb03fa01c4713830f022e30640378e150e421be437282e701ae02bc00b8097057e0f3c189430f80e201b46bc80f9022e30640378e150e421bc437987170dfe035c01c8127061e38fc37d8e35087a39140478c9f051e382c36c8083090e38f237dc0710922023c64f430f80e2035c26284670292023c24a8c9e83fb0044275803900e201bc03680d502d2207c47b880d0f1e029c0e28d8d1b72366423388d50e4236b46df86f30dee1bec3a0873f0f2607f4036807100de363401280171b5611246c18585041e1344187823a8f1f13ac008816900e201bc036878f1d3236e47668b5f81f22d7a3c7c4eb002205a406a803911aa1e3a406c8f709d60354008803900e201b45b688d516de20346d04b6f96da235427588f70022035401c880d00e201b414a8dbe96db207c275801100da01c46dc80f902d22dae06a803919e523de40f84eb002205a406a80af00e201bc0368017037206c447b8e991b72335c6fa81c5012e0afc5b582d705a639b4757904d041e0bb46604b6b80da01c46dc806f1d323b345a8872120b21bc478b8751077a2e7475748f7802213ac23391bf11ed2d7e80f872096a301c417382f305da3b041de8ea491ef06c40b480d500e201bc036806111ba376c6f58d6f1bde37e40e2848b1be60a54041849b1bc61c841738fd6901b0714406481f89d6004401c80c1017a02bc038802109ae124c24781af11ba215c40f844110ca23dc38087870bce336a47bc16901aa00e4825481f80e201b46698dad1bde41443c344eb80d601c40368b87002230242758bb9038a03e40ae8145200a1cf439286e50e3e23dc61980dd11aa07e40dc881f16a123562ad84c6903f0374035807100da2e1c0e280f902ba051439286e51f0a01bc5ee80af00c2005c04b82bf16be2fb446a82d3099613245fc881f05ce02aa5afc06b00e201b45c381c501f205740a2871f204201bc5ee82ed173923de03580711772030405784d70c9e23dc01f804716a2124461148f78dfe01ac038806d170e03e40378bdd00c21e1c5a884911846121c46a8c3117da108c46348d5815e005c04b82bf00de01c40358bdd05a62fe417380db062d1e1e0dc878691a702bc00b82d5012d231e04082150db51e1e067808e89d701c403584eb11de30d2275c0bd015e13ac28e85230f0e081c10183b311d11e1e035807100da2e1c0b0851b022e066c41b44eb80d601c40368b8702c213ac5a8807100d6124c24a8c3308ca308a275c06b00e201b45c380f9237e) (ReplayFast.packedGroup 6 0xe9c5ad80250046065c5b280db038a056c00880f900c2005c3278379184e108402384ef0b4e40f426781f7118e1b6c0dc8bf1041e2d544698bcc8b4f01ac040807f103a2fc45d383bd083513be0358407183a46440358c27008e10840e2844d16c603e403084cf0db6083c2d344cf8e3e05121bcc19f0292113403583a716b60b9c0128023032e2d9406d81c502b6004407c806108b2127446a8379080e305c32d81f903622e841de8beb01021ba21bcc0db038a133a00bc19f029201ac1d38b5b004a008c0cb8b6501b607140ad801101f2005c1bc88d5099f40f40fd4379889a0b9c0cb8b6501b6056c07c8379215e0dbc392876f21d10de60358c27008e10845b1819716ca11340ad8c1d075e071407c806b00c2207481e81f70b5e0de45f888c70e15005e0358149074e067c5ad8b63004a008c0cb8b65080a101c00b849d06f2307200bc06b02920e9c0cf8b5b004a008c0cb8b65080e133c5aa844d05ce036c0e2815b002202bc030801709de116446a8c170cb607e40d8809717420afc1de8beb042a0aa43ab91428cb7071407c903c89df065c5b28407089a0b9c06d81c502b601ac60e84ef09d516be03581b1231d13be035919089d703e469544cf833e0524226806b074e2d6c0128023032e2d9406d81c516c6056c00880f900c206e481e81f903ee23542028407184e3074210825b06f301ac05f80bd095612a46258c472282415c2da85af06f213bc34143a78292008c0cf8011074e0a545b144cd8372033c39d444d80de01ac5b08bda874f01ac14a83a70cba314c03780710ba201ac07c806f00c20a1c5f28c2d17a216942108047041e20843a691a4874f030405784d68293052424983a7002200e40128023032e056c037844d1c32325c14780cd1c020a545cb8e10889b0e9c0cf80110072009401180f9099a065c0ad8295194a11341438e0e899b0e9c0a480250046065c0cf8011099a133c06680d71931133e241819702b6030405784eb099e193c26b44eb807203e464c8e23089a0a3c70244cf807203e439082e70de21be43728317099e3294650828f0106109436c8c94899f03e439086f10e3a42bc37986ff0072113404782c5036a133c1478dd31c660ef470e44cf9c0e380c1de8dcc899b0e9c0cf845d002200e40128023032e056c07c8e3b193a11341478e08874f05240cf845d002200e40ad80c1015e03540e284d7091e124c1d38b5f099e133465e44cf81aa197c66a84cd837230ea263c07d010632ba1d3c0c1015e135c03780611d2a32b48d7865f00fa1e1c74b8e770dfa12ac156c2eb0e1105260cf8011004a008c0cb815b074e1174230803901f201c403781491c2e392c1568ca3051e113470642ad855a0a3c70642ad80de385c01c8061041e122c14a8e471c42020c21282ad0e411136107807d019a4134378871d1ff21b640a2844d014a098a209c011074f03e45b541a18d5e136c72f40259ab600940d0801102be008c08b80bd015e01b403587b31082066c1d78206804b067c0d08463004a0e9c24784cc874f00940cf81a108c600440af846100de018435788030f720e9c67b8ea1090612447a08cdd0946109412d8562874f0304057802509ae193c00881a102be067c230845d08c603e4037865f074e438474988a70e420b9c25585a50de21c743c4823b215e202c31143a7891e009600881a102be067c230845d08c6008c038806d179e3ca4288854319e220dc0378e9f004a005c22483af074217744588f4511c506860d0837180e201b428885430f66133c28e852311d107f60358b451049068600880f9033e01ac0d081fd177e07141b8849d094631140a28c3f0e3e120c37f8c29008e1e1c2438b5686e306840358011022e01b40fe819b102e2efc0118c4d038a01bc0358be301f20a545ff82e70417036c69541fd80d601bc5f180230022082c2078c1f186e0dbc1ce83a7115a213c0908888834301ac008815d03422efa011c0230022045c7fa81a182b630da011c19f002201b403581fd170603e40118c0d08b212748ef8c070342074c1b88bf3082613ac03581fd002201b45c180f9004630340cf8459180e131c38f91df00de2f5c0308dab1792083c36d84250912302a275c1fd00d6067c0118c0d08b220ac603437180d601b45c1806f17ae0b9c06f882b1a5506860fe806b033e008c6068459180e477c480851b00de2f5c038806d182223443d988e9034222c41c383d7101623b436786cd182a0e342d2867f0bae238a0d0c7b311d201ac608806d170601bc5eb807106de0dc4602880b0d5223b43fd86cf0d9a1efc60a85a511c606842eb44c783fa01ac0cf8023181a116460391df1202146c008806d170603e40378bd700e242bc602823b182223443d988e9101623b436786cd182a169447185d70cfe06841c687c3116220041b886a8882701141458bc8804701ac0fe8493169a12140cf806b03fa302c25180830022123c60380470842304c0368b8301f201bc5eb80c1015e018401184d70cb6197c8df8bf3173e03440e5870a804701f4037806b17ae02fc03080230f161bfc36d88c708f2083c5f485ef17920af415f82d1012203445f9425b807e01f407c81c50f0e033c38086fd200a1b74384825b028507f60cf807108c207f406684131b7a3c142488ccc882707f406b80cd033e11842098eb90926)))) (q (q (q (ReplayFast.packedGroup 6 0x13b2480c51f09d923f619682e091ef030c10448ef8ac623b67ce86ae91d3183458e48e3864e0b82470c5dd0b3123764cc83cf14d523564ce83cf14dd095622382550b35234e3fe903291a3184c81448c783ae032245ec3d3079626d245dc991079e298a458c5e70b3122b61e989c4914f047c0908910913f092c2ce489984960b82446c1f1129d222653283cf1325220e441888787a60f2c4d84883931a0f3c52f4853932e0f3c534484590a62112439c3050cc521be34986d490d307cc583486586520b82429c3d30796214a42bc3cb07a626ea427c3050c912126343868b14b9211642483cf111916fe27d85be9087033c86f41a383ce068a420c68d1e7120ee03e9194906f037c47e4557893e155a419c1d31f0d20ae076880686f313141bc423d810a08f20c4c0fb03111d0e0208742904b33dc68f4821839e464a40ec0d3011d206e17e900c902f00fc87547ff81b61ffa3fac0690fe904ae0f1812a901b078c0d74787807e1e1a3f0c0d720f11f7e1848c868f1f0f647d9478983d2415a1d9c0cd0fc108ae1d9822a8ee7078c7a7474d8bfa3e9239dc5e108ad1cb6260830501911c8633d83c08df70c3420d46ef87a61bba37cc3d310dd1bbe1e888448db30fb488346cd8cf63e6235ec34b07111ac61da86bc8cb7158c32b81eb061a1072322c5e31061190e34d91e08b5f0fbc8cb45a78d3a1b4a2bec345078513be160900a89d712ec18285ff0c8d139e26081e91855133e10a918a88db016409c444d87a60f5450e4413921a148c48d437988c21e3a168c3c705a23e6a1b8c37118921f7c6264371991622f2046c037011908f603580e11eed088e0c1804a8437083c179826083fb15f401941f98d0e07e20d3c5b7233d067e1118fa2811b03340468076825712e42aa40ff8afe11fc30140c18d42173205fc21b04e102f632180c70c8901be15b82da80c341140d54025808e04aa011c05100f1005e3448567230e1aaa00ac5a523450046037806d0022067c0118015002e0094231803908ba11846c88db31b86371c24882951906367406691af1b9216941478d870e8640e48d2402580da01ac1b88b8c802f01b403580150046067c05e80af002e00944708b7c804b117423080bd015e01b401288e11af5009603688ef091e35da00bc0150046067c00880c10072117423080bf00da01bc03091bf002e123c2428d8b1b6a31ec6b68daf052a01f4251823d1b2d005e037806d004a363c6e28c811ae212246d5807d0f0e03ec6e080171b090306008801500da01ac0608b43037200fc3c386fd0e5a46fc5bd80fb0386069a060c015033e02fe2498495004b01b4441845d08c236c200ac0250046067c05f845d08c203fc0608f2b0d6600440af80150a36221c40187b9082607f2060c025004623bc00a8011017e057c40b819f08ba03fc01280f900460304057806f09ae14cc35987b31c763a540e984a901aa2d7c6958ecb05ea197479940bf802a0094008802306f2057405f437981fe005401280230a661ecc1bc85431d610de603586b31066165c41d8441185903fe011802501fe1acc00a853284b7136c27341fd8a36158c41b40ff804a008c00881fd01fe057c03588ef178503fe011802504b61ac40fe80ff0876005428d807100da20cc41b87b30a86146426c84e70f2e1ed42b1425b802a14cc01241fd802205740f58015237e125420981fc83f31bbc36140ff802203fc0ae801511aa20da0a4c74704c103fe0cf8015004a008c23080bf817a02bc29982030d66227a00bc6fd084a1b6200ac19f0022008c0128149002e0de412d849d098a065c037806b002a03fc5d78bdf17ca235404180bf052a2f5205fc06b00de065c5d781c502b603e40a28d2b200a0ba4236873d17b207e40d883bd173100560cf8011004600940a4801706f2096c0cb815b01f200540e280dd11aa0514802873d0899005624e80f9018202fc03580611776227c04184251b560a545d68bb1008a083c06f82e7002a34ac3c1879103a6074489a845108f22f045da8bc50b3e17bc8ce444d83f60f3c0fc425b891e065c0358bbd04b62ff414a8c4884b701ac61e84a3010601bc5f0815b01f2096a1d3c2950df50de6244801684b70b9c1054017802e12140cf80250292005c1bc83a70046065c0ad801101f201bc035806104b611342518425099e2f6c5db8bf7182e0b9c0e280db168d133e07c806f00d6018402384cf175e2f0c5da90af0e3e1b6c107828f1759133e02380f900de01ac03084cf17ea2f5460090af0e3e1b6c107828f178d133e02380f900de01ac2678bd905d2082a267c0db038a03e4035806105ce405c3b186dd06de083c610828f17951136037806b00c22eec5ef8bfb1836071406d82e706de31043b184ab235e310a12dc19f004a0524011819702b6004407c806f00d6018412d8bbb17be30940e28421008e133c39788c717de0ef45d281b118ed082e0e2820a84b7067c21284a3004600940a4801706f20e9c0cb815b00220304057806b0926135c12d8047237e2d1442b84e3088221942268531038a05240ad80250a36004407c806f00d6018443988430d5e051443487f90e3e1a2437f86db0f0e085c5a4444d80d601bc5d78bb1172a41e417381cb09d5096e037806b00c22f6c5db825b169d0de6249808300fa01ac2428b52802f067c0a4844d00d6) (ReplayFast.packedGroup 6 0x14ac5894e579e0e1b0476d4d6d8d4a3f1257dcd6d15ce147457d4d6d8a4635b2723cedd1d76101c7154af195e2151457d4e3f820e04243414e3d816a031410448d391a637da71bc6cb0d0538d61f490c0925728fc292892a9c6314bc4994e218a4614bc4924e1f8d42173a70ec515219a143a70dc6870d162b5a70cc6510dd1385e05980b10805385621c8d268be715a42f94e118546426414e4a7587ce29d2706c3a5222d382e6f383609c131a2c703c44116ad38162f586b49c0740ec268458b8b16096a700c3b1083937e61fd86350da5346e1fd8d1b078137d6350868303fb15ec0fe4d1391a6344a6f9c60b0da1097612e85889bdf0e6c61f4de7848209340194de59bca3d6265dccbb14fd37961178f908f970cfc34787ca9bc7137c7f14ddf872a3e026edc5451aee40c47d94c3198623d326ebc7750df909763e1825c97772eec6dd4dd187a229ca481c68b1205162e5d1858a992f45643f247c594e624dc26d84410a4a1f12516ca2d192d37362538dc98f1a11da6dbc51d1b6d371e2f591748f771eec3db47d98fb21b1a6e2c3b119e93706298914c9b7f07d429085609b7b19b429d48a1914215826ddc5690be936e68a28ce09b6f132c88d4b79899645e45bc4db59f5613044374d9d9b3a379a1dac3b5106136ce2898515097a15526d8c053026d1e960fa8bb68cd71e8c3d287fd0faa1aac33585f49b5f137c5cc4dad8f72444246dc345075a236a6d5c4df0d0533fe3078cfe9b3b1e8c3cc825a9b330ed435b4d97878e44dc1e14d938bd245d26c8c687044d363e307868f0d8534761f68d1c9b1b0a9c2fa4d419a82379a6c5c11f1125361e10886dd0eaa0aa26c2c39d2241360e19f83749a83150c36c45398a72350429f4d7b8d163f2412d4d798c1e194a281c5030d0535de26d91469ae314944b74d6f9bbe1aaa3a4c56d0c3217d21efc74907bd35b62948adc9ab7355c54a851d14f9355e294852314e525be4b7851d12c5355669383c095a71a1c345868915a524b61e8892c897312e425d8c1c9a8306946a04d4d8ada18342fa4d4987860f140448d269a83150c3664d3d810e02241e24d2786a20d4c0194d1d878a0f0c044867b1a391b363668d149a4b0fb420c4d1f85f20af268ec3ed1f520f1468dc3050da51d361e0874d0d0534561f686d49a27183c6fb421984323ee2467c56d0c32233c8144d0d8516166a682c5710bba173a680c5770ae2468267fcddd206522fe1a588be99ef132c10c9032945b0f441e58a2c99eb178c8ad46bb8bc61aea679c2a719e30d2c1fc83c099cb328c50c4b298c16198a50cca19132d2b2e5658af107b22ca263dc05301ca025a50bcc7b142d338e1ea899c99c30f1c1e183030579337633f83c099b740d43564cd9889a266a66bcf570d5133562bb82430b31334e2b885d90b2d33063508682997f0d2c1fa83c0997b17ac1d88335053932ee1e88a40995f0d2c34c868294470f445114cad88060f0260dc34b079130661a983c096af37948bf47c5a302455c3e24a0d9832283221ac43516ad30661e583d318352fc61e98bf0941b283460c4ca387a20f4c4c04b5796ae14c42874ca1879626da64fc3d112f1327615383c6992f325c5314c998c321a343614903867e240a35ec26f0d79325e1e68a12992b0f2c1e88a38991700b415e4c87857a0f02641c11d12852f460d78bd10789320650783d5131931f608f879d8f3a1f1263dc3d5132931de34c839f0711314e1ea89929897159c3448f58988f0cfc34886e6988716742cc8447223130fe19a8416987b179c3344c3b8d460e3261bc3cb132530c63fd87bf230130ae5d18588984b0c141e04337866e419a610c6990bd60e8c35b4c1d8d261b4260dc3d112e930664b883cd1315305e34486aa980b1314305866498030f444c24a0d879e28325fdc3d112ed2fd61e583d114512fc61e8897c8d7b1a8c35e4a1987aa28625f7c4d909d128361ea8a0c97db0f2c4c84beb87a6298a3cec79d09d92fa621b842917cf179c2cb4be5879626e25efc3f917bb1a7c36a4bd9865619a25eac24b05b52f460d790c28e431c8436a4bcf86960fdc1e04bcd812a0b725e5c84b079e223a5e4c3cb10a92e6634e868292cf07cc0f78966972f2e645cb488d911a26da5e3c5290a5e259a5e2c0c508052f060f98916870f0e6c1c34bbb8fa61eec8bf4bb78996158a0a8c1510a212ed6017801f026d2ec619f8358975f137c0194adb87962b6a5d6c3cb15d91f3e3e787e4974f1a3c1ec86c4974b1a2c3554ba38f3a1f122ebc69b0bad2e864ca83cf14cd234e4698810973b1ff47dc4b9b83be042c0d746738ce613a25ccc3d3079626fa5cbc99b079e29b25afcb5f11b92e561e989cc97170f9c8d34b8787a628025c2c7fb0d5d2e0e8c6848096fb2d6c46a4b7b87a627c242bc5e9113d214e42b885296f31f9c3294b758d662eca5b7c4cb0ca52db6193889896d71a3430986c296cb0f4c4e84b6387a627d25b0c22b04052c7e1e98a0296332c6458f4b5f87a60f2c4de4b198c262c625adc3d30796270258dc60f0c322c6a48ec121023e24725abc435005e1a5c28c918d069605625aac4db22e12d4e0198b5186a62d3e2708682969313840aa9124968f110489487fa968b048408f890a968701742244b1d8a8a202a534c3d3133d29767f68c0e943b04747e549119f92)) (q (ReplayFast.packedGroup 6 0x17d2644c2b7078a0f04088880c8e83415c6e78c8884731d1c81587410ec208e2799c089060a3cca82bc1b91911414605e864709821b526dec5e722151e7e2a28f510f3e36f4361504f87e61b52644cc9b036232226e7c1b51b9d40f66838c73036633e26e9c1b9036a374a6cdcd9b0cad19261858648905f20bc0b781631b493e7682783129dbf084416087529d6705746314e6593c624540fa89b89caf03a40ec8208826f013409b4de5803601e2006c00d11c3004c7a54861895a12842af485f8ae223821bbc06500ce0dda420c04b0535185630a85470d851eae6b88033025a0d8a3adc11d09d919c62bd84530ba5152e340867b0a2506a62a581a90e5e1eaa2bec65322c6161a1bac5790b9d0c460ea849f21c9038e3758587108211643294017936a038c40087f90dd63d4400b8dc50762278c16389e70c260c4446842c78762457a00bc9e9002e27844da80e30ff23d4434383750d8a0f5c3fd87d10afa0b1c2cd843b0ff61e5c4e2852304b6274a2bec5650cfe15cc1e08d8d13c90dd6305857d13ce0b1c1ba457d866a179c33143758c1e184c4f289e3059f15cc4704017936a27a434380e30ff23d4440086eb002e279c42f897b07a226441d282cf0d8a0c4632a83d71f390b3e4f48687002e279c4bd83d1132219c41d280e30ff21da47a888010dd61fec3d0875b0f7e2184008860b0c1e185430b861313ca278c2bc90e70c0a0a9c7c082b9045e1624337856b1bca1b1c2be83e713460dcc1ba81d31e960c4432b80d3059d15f61d28f810c163b7c2be828b082a3acc80386511cad379623a83d70d8215f40d2854113a519c6338833d1bc9217e4da801713ce27a407187f91ea2200437587fb0f7e0c9c42f903d1cc9412e81c8654a07b183c7d4485f857e1a1c4da886110be08bc2c4914f0aca279415b87d71166182c4d186531bee1b1432a81d507b640e2732c06f13c9218e1d28f24802f218c4f485e113c6005c22089c490c70cd44f4868701c61fe47a887fb0fa219a4331860b0d8a0f5c431897b07a226441d2841690c70cd481a841701e20ebc10181d7078a0a9c15b8dbb13c90b1e125824f046b415c4bd40e381c625ec82882c720960ec435b867b0cee3e442cc899113c208d473242c7858e279c35f903313d237141d885e913c627842b3861310c60c3414b86550fce1fa43df87c10b0e210421d844b08ba11648b58c0d096a145a431d03313d217a44f083b101c64144431897b046a3e044c842c7858e17ac82542c7a0a20cd4071897b206627a41d8903d054a4064163505181c641444f1906713ce41e460b89e8a0f30cd4117897b10c641e2833d05113c608bc071897b0c2640cc4f483b120ce278444290250f7e0f5c3f3916ea0f32784833c24f20af0f444c85053878a106c0eb8f32a0a3371482540e3864e41444f080e3045e412c431c863002237141d889e3082e10741eb81db204a279c2f586690cc60c2c799502591a22d86812888481c70c9c170903313d20ec420b841d01c6076c5b0503d8762371481e5051864e092c16d9045209740cc4f450459b8a0ec42f4903da3a23d2414e503b8726434a81cc0df093e3f6a7d4c5690f861f547d48588a06b0cbc20d442980ba10a2803c1d7010e03c480350318b7a3d82813c1d3061d405607d81c30351404e0e9814aa01b15cc302500b8c4e198a7fec6270c093b76742836f1db93fde2bc87d69feb11d43014fe388ba3caa7ebc529206a3f0a66dc51f19b5366e6cd86aa9f8b057c0ae8bc298132f5c2d28c089f671efc3e888851f5336ec1178fa5854e0b6a7d1c62722393e7e19786629f3b0c3420b4f878fae0adc66e483785d620da205c15d081508f60f4823c8e8703443a14817819e205a12fc06704bd04fe032813e8ec701943b14f778b4a44d480a82649eaf1d2c37b8077000a098a7a2c07f23ad013e0278fb69e830cb418e80c89e771a4c368830b10dd190634d86410da53ce68c2862d1f9a176485f86629e6703c48174f25848e3e0278fc6d3060a346c78dc3c5022206ba78cc63322192aee4d483cf15753c5e20b8f1385fe3fda1f9c3f307e20322783c1f30ac13bfe05980b50c913b664128c4c9dab055428a8e9d0a253b460aa838c9d9f0e2c13a83909cdb0d347364ecd829a0e32135c577048609ac1164ecb8e5e1bca760c191031e0a8a75bcd5b07962bea758c577048a166247bc0b311ed3ab602d81369d4f13ec218443989be10e272ec34b1ad936ae3528daa9cb329cc12d8a80858f399466682c71d59372e6e58bb323622d9a661c4570aaa14625a7c6a1169d10a60458428996b07a41e14ca999523a9c66182c71cb932a665482c1059632d2654cca9058a3962757c2f905fe181240ec05d0b2d010e021881c9d570d141b14d7d83be042c0ac4429885200ca673cd7d1a062dcc0b18ce69d530cbc1704d7d9d522e340b48d7c9d5305740af8bbe9d4b134c332406d80da043c5d74e158d0219fc70a4ea18616193274ec4bd08ad3a6e28d85109c9b393478f84071da93a665fe8ec708ba3b3274bcedd1e121b047864e958d460d343414e8f884e35c273cc38d021e1a0a73bce571e0539b63528b4e9ae30d1c1a48032869b0d346b8437b86f61a0a521ca430a3a28fa734c0c508ad397e27f84f30d05396e0a781989ae30d3c0194d6380ce358a4b7cd7112de) (ReplayFast.packedGroup 6 0x101c1f1876d0dea09d48ff502f85fe40ba5acc17f0e191fde7f084ce8e8b480c3a28c6d21022d64634904118ba0314235846718de319c6398f6109ea167c2db84fd18e231d462a87dd0fee0bd41338f4518ca078462b508181b2480a7fdcc7305323aca5acc74518da2d2e230920291f70dbc10d47458e8a31ca3eec4a911f631a23a2c7450fba2d023a2c74518ca076c0f281e118b231545ac8b4b1ac73e143f64b4b98e61d1463281e918e2482c0f081db18b203545a58c6911f6315c03f904118ba019c0e086f7209a316c6b180aa91f712b42528c7511f631aa6b1d04118ba0b9c9064b4b8e8a31940f08c5700fe076c62c80d503d231c40f28c5516b2482c639904118ba0704254823b1ac63e1463086f7209a48423a2cc730e8a2d2a47dc42f034d1d163a28c5503b2316406a81df18ae01fc0f38c7118e6031405884d72082317417980670382193c32c87ff18ea463c3ae474598e6031405887450fee420463a4745a08231741b782f318e623ec7fd8c5901aa20f43a2920ea4230a2c62d48fb8e4a3f848208c5d06de31cc0e088fb0436035c907cc5b241b0a2c630520b83b6079462c816318a9482647c8c6aa40b035c901d1e3168147366338f6318d13fee0ec81d718aa3fec62b510da39a31923fbc7f718de36540b781d918b11fde9048c73221a31640ec81d703b6315462b8c652082318c62e829524061fda886cc7318c644341418c5ca21b48240b18c5509fa31a406a81c100c6079463282f703be315c03f901720561df4902910d08a148162d29204a41312b49038c7103ce3652903c4ab095a31a427a8c70a40b13f4634520381ae3182900d1fd18c141068208c72a3ff413462d51fd84f6318a8fdc03b235547e617482f718c231d407984b520b541ce0779072a3ef126c2118478a3af0c2425f8646a37b0a046314b4b98c21ebe14a8c628c470c2c0d384bf0056032230fcc750ca2128406f859f05c6031c3118c5500ca07441338c5d0602170c62f91430f5e187c2f88b4b18d5099e0e8806506de2e3c80b86df2056003c1334b8f8012002c5c74f8f8ca2037c17183070606317462f91bd18b62f4c7c791d68c47114c31151f598ea12ac2538c6918d6437c7c951f388d62d028f8c46118d947be0ad816323db056462a4ced85ca33b28f5c651062d46ae631827518b544d689a91ab0f03471c63541458efe1e047c28fe1028a47a60078262a3cf01ac07580c8a20b071c1748708a0c30b9c1768c6120c2317a215c42b2209479627c8c6ea3c71f7463951e1830631ba160c2c118bd477e68c91d988c2117c22c8b4118de422c63351d785820c5a1c0c38118c547361be8c62985f020461751cb89f231528dec4612379471e2418c66a38b020403f8c5f077a315a8dfc2e700ce3d2c3888fd9041a08543d782bf18be187c1de85ef077233828decb41051a318a8dccc55236f1424638505998aa365482c51b582fa318a8d8c27518c541061418c62975707940c0815909f2006c637845f08c631b47ad8b408303318c0c08185168207362318c6e82fb46c462c904102fa042c62b81cd175631928d8c1c30392315c6388d7d030206142848b4118de118c63451af802a31a23eec29918c5188e17b84a108ae142427e859f18e231bc36081d50c46155c3d687dca357169421084ab08a1469e39d84d6a347037c250865109a131160648f1921aa12cc3324c29988a30a42308f28988b116422e8c4492df25bc8cec5230a5e14a44ac4cef865645123a0c74119dd1e7e3cf8794a33713ec2788682a33302fc1524bb39c562ecc0b38d74a32b0f3c4bd492b9c4224aa4b2c91d12c9464e2868682a3230d348914925924a46444bb811f12e1464608d811d141d249649289050242247a8c7c4ad0e1146360298138a317016c09c5163a2c60b7a1bac62506e9461e1e381e10781245648a89c9023e2652641c2b705b9247648e8c831339461633f85fd078d45be117806e912704747e38faf1125415e230845918591ece8a5862720ae30742a187b2a2d7136c08e84e8a29302140449148a2c70064014832b04ad45661958662a16f42dc3034c1b8112021c1fc8c1aa2af0d2c3f945d38116022430443898d4609bc2e9867f071144ae0448087225542be34d8579215d335e66b917ea29b0b4c17e83c703c203228a3c089011642c28a2c24705b540fe25d90a2876740fc1d94947a28a01da484c92f128e0484484514581f23f9c0a3514181f2051a89bc3d11249446e1ab8c4aa2330adc4594017802e27aa888c2e704c544360098262a1db1bfc3c350eb81260b82874c1d1061d43961e58adc8337066c14c819ca1c7154486a4b17962e14745954b0d8a4614a458650e1939e047c4cd45278a3e149c4b643df88aa1442132c2f306de0f7c13250df8af2181282bc6270cc2415c3314d6f8ada18346b750dd83ae41727d5c3a5187d3c5e1d48db48d9b07740eb86cc9b6b0fb46da886f1e2e3eaa869c3b121f13c5e78b8d24a1870c347d450c187da105a114c229057942be31b85cca15b092c2cc509f81d2080a79cc4671d9139b673680328bb318b42ec8f390cc13c4e2608f12a13718dc60e50798d3a154c36a4cb583c632d22e7c69b0c6e173a7c1c40705d23e0a7cecf9d2099419e35281530a29415e60e90bf1f5537de2a28df69af7147c6bd4dcf8c1e))) (q (q (ReplayFast.packedGroup 6 0x4c62a81d305a203dc69581631d661bb61498b40881f103c90146018b4a0032207d205002631540e981cd18d20b44017800d0b4a31d4639840f0bfb02040418c5f18d612ec2ff8480881f004c62a82d103a6318c2d98c57022203dc69586df02b6058c6ca836b06de31643598c65081e207a006d0f3001a11422d9c0270042004c0d2802f0036349c2d945cb839a31a40098c5501ee00840138745019642040648c6d096612bc638883318d516ce2708114839b31cc0e685bb0b622d421f1cc6516fe317a192c01318aa008401387450649073601781cd08ad0c9685f80f318ca416c1b78c5c839b07341b5801318aa0b4407b801b005a031c05a8499097a12dc258827118e231ac6368c5d03a6020c840836f18ca318c695815b00f21bb45a0816318b107360098c5505a203dc0e68499097a12dc2588c7118d631b40e9808321021b7a0e6d203039a31841f1802f09c2115c0098c5501ee1d1419284f518e2074c0a58f850b66056c0b18c591a32080a2d9d2050b3e004c62a82d11eae31742d985c9022231d462b84ad1e890c960e68c61240a00bc22b859f09c23e2400982d10a2636541928f851eae31742a7c5bd18e507361f18c6d005e115c01080270e8a0734079902f20be47d21f1c3e30a1731c427a8c6f23c647ca267cc7109ea11ee2358c6e87c7420401784570b3e13840098c5505a203dc0e9849f0dbe01fc5c78c5718ba04442d943c9a06231ca192c01318aa03dc27a8d95028d07360098c5501ee00bc0e682fb05fa0be462e8c6518be115c2cf91890e46133a0e6c01318aa0b4407b802f0042009c3a280c923ce032c0778b4118b2058c0e2876300fe315c088811307c5053625e84b718e214d4635410f86de0982009c14d002631d4182830b021604341e44013829a004c63082f905f6317c62e810f0e8e07342cf8bd2839b043c3a3814d0026318417d8c5d05f2317c10a91af029a031c841410f829a004c63082f918be0bec62e8215018e0b440179021055e17bc2f8854e8027004c62e814d060e31941808c5f01661d140878405080e31648658c62821f481476f91aa802748140e68c71095a0c94033810b18ae01fc16890170efa1c447f0810f18d216940098014821f0534063810f021a00bc1f1c80918e50c960858c57039e31c40e6d1e316821424634817d88c647920a6c10b18ae0c94634814d039e46da0a6c02700421d140a680c902fa316468c81cd18ea41cc63086510942032c2fe8c6508f631740858c5700fe0f8c8df417d839a31d42e5817c87c70c94634814d005e42d20bec10b18ae070c0a6832518d200bc85a847b18ba0b4401380210e8a053406480cb064a31a40be8c6b021e04340178c2f18be12043009192864b073463a802700421d140a680c9019611ec62e810b18ae01fc16885a50956477c62c81c321e6206a009c01308a105f60e68c75094e009c0108745029a0324065847b18ba019c0858c5700fe043416880f7064a31a47cb817d18e10c960e68c7508f631742d283e2839b042c087810d0f5a07348c28682839b07340a68bab0c96193c3a2810b021a17f463287ad16b231ac01380210192032c62b82d101ee0e142018405064a318418c875f0e5e20842858c709757042c086810f0f5a2d64635859f21b20f8c6344b598bfe0f1a3d6c1cd029a17f4632810f021a00bc750859f21b231a41f1854f890231aa1f1c02700421d140a680c9019617f4632847b18ba042c62b82d101ee128c1f18c710a9e070c399d1df18b1153e03f8a3506d62eaa1f1c06700fe05f20e6c02700421d140a680c9019617f4632847b18ba019c0858c5700fe043c08682d1005e1afc36586cf0d0631c40e783e318d6129429a80ab0f5a153a0bec1cf01561ccc410414d829a17f46328745210231b42588c6923c62d0406b80d518c231642088b59039905362fe8c65029a318c1bf817c829b006c0a684b7095e31a463680b508c2117c5a091e100f105360858c5700fe0b4424c847b18ba019c0558733016a17f463280f7003631ac4108c71097a12cc6348c6d08c22d045d5814d00f1238601080270e8a032c84080c9096a31b240dc8e108a117f608583d7021a0f0a2e5c10d021612b42558c711f2e31a223dc38108f516ce2e185cb0d0511ee087810d005a09c435086830b6631ca168c2e308f631d401682d10bfa09c42dc8c728bfb0b448fe8c6105d2443223dc2d105d64802168c09b05c603dc017801b0042009c016874518ba0bd417982e705da31d46328c6118be4184636847b103603248f38c591682349c1de8c570bfa0af4168833118b633a43238c7120aa043c62a848102c631ac8268ecb1041415686c873588c231a22fecc5d05da317c1798c65077a00bc01380210036349c17a8c75005a17f439a8c7109c22d4c28581148e6b31741768c5f05ea31d42ff8c6b05e631941de8c5705ce3184013847b0042206c62c906118da02a405280f70ab614d441090550e6911ee62e82f518ea12ec63584bf18d210942608c7100420bb462f82e718c20bcc63280a90146028407b802f0036009c69383bd18ae14d441087310e6a1e4423d85ef05a2316c10786dd0076480a830c2f518ea1d1425a9060a31f1b4433b86028edb12ec1f1c5fb09010df635f8c59038a0dac06580ad18c21d14039816301ea318c1be8c6523f2) (ReplayFast.packedGroup 6 0x315c007814d035508a60a5904118ba0b9c90291e31682018c015837b18d212dc63580830e261dc43d8800518da12fc63a86511fb20afc25e8c71018e0abc62f85570c4231bc2f784f109f608a20cbc14b20823174173920523c62d04031802b06f631a425b8c6b01061c4c3d884bd18e242843ae800518da12fc63a86510632101436087ff0aae318c62c8c6f032e38f2157c00518da00ac1bd8c690296410462e82e723c62d049028063042a30bc8a1859f0eae119c633842711f2467c6358b8918e90016160837b18d212c403891e31682052c8208c5d240a1d14002840f16fe317c157859f1ec6319c01e83250f1a1bd4815807702823f72192c37b18d212c4157859f08ae107c1928c6b18ea1d140388005081e2dfc62f85f1005611e2157c32518d631d41bd8c6909621d140388005081e2dfc62f85f12082317410a814b05ce2f4c3a39021055d00161928c6b01060dec63484b1005601c40a5904118ba0b9c9028745086630bc00283e28867052c8208c5d05ce48141928c6b0106478c5a0806300561c4c3c88c7521e21d741bd8c6909621d142cf8f6308ae0c04633841f18de00f427e8fe518aa056c0b185b918b10016015814b2082317417391e31682481403180130e8a3d2c51a800506d60dbc7f2843318a9103e63281d103aa46e2192cc7306f631a421784b1234d00ae1bd8c6900560c9463a84a724110c963a2837b18d201c401584990296410462e82e7240a478c5a085cb081e0c946328b7f23e900ae2fe8c710296410462e82e7240a478c5a085cb081e0c94632837b18d201c401590bc8bfb052c8208c5d05ce48148f18b410b96103c1928c6506f631a40388745093e12b42528c6d18ea31ac1859008881f12641bd8c6900e21d149038c75081e31c424f84a518da31ac80488f90c62135a207c37b081d172e1bd8c690a1231c424f84ad0d9231b21bdd1e31682004c3a2846318de17f4376836b0b9631540ac84f902fe0dec63845cb8bfa1bb42e58c6523c62d042318c6f0e8a071462c8c63032e3cf20a0c36b00261d140ad814123d91bb65a58c6d23c62d040a5904118ba0b9c1608c7508ba319c7bb848318d51b7e2d286c88c03128c3008c6a8d930b0463a4601969631b48f18b4108ba471a2fec14b2082317417392050bfa31d425586008bfb2d2c1608c6c8b97074462a836b236916e6175870d080a0c6430684788297052c63045b3a3de3162219c15b02b1103e27a8c6886f7072462c432598aa074482c430188c611a48e642fd8ae6166a160cc73096a052c6308c63060203b45a0828318ba0a3c17e82c118dd0bf60768b4118b602cc17e8c590cb212d4359832506fa0dec634437d8b6e3d840d385ed0866166a1bdc6b305ce4814009874506fa167c32385ed0ae60dec62a8163100a4134004901e86f706140ac84f309fe0dea1bec20f05ce4814009874504c63fe4378904d02c647bc62a837f18ca071c00643258fba31c401091ca86030be463942fd81e20be632c82d1896a135a160c46908c6319c63485b71ec1099e0088f32839b109c0d3414b8f5e31ca0a2c1c921410276079902e80430044015874500420bfc836402b802600a400c802b011631ac63984a318d216dc8d0402198b22d04630802109321d14064814518ba139c04e837d09321d142aa409d98ca101c5a08163013a02a48d88c7318b616e47ce8f490581051641e84e718c902662cf8f5680430c241858c5d107a3192009c02f039a31a42d98c570222044c0098499095612a42518c7518e231ac24085fb0d061b2409540138b66315c0098c5505a203dc01080270e8a05146388099029631d42fe84c10192099c6368d1920ee03b462c8c611682058c105426781320514638814b18ea17f420781cd18d2004c62a82d101ee099c62c81c508c234ac7fd8b4084cf07348ec8c6882970734634830118ba16940a28c710132103c0098c5505a20084013800d038a31648f1906b23e22d0204cc30118ba0734634801318aa0b4404c85cb18ea16941338c6505fa0c0c6308c5f1f1e2f4c636874f0f0644d204cc0c7060231740a28c71039a31a40098c5501ee0264840920518da318419282ff05f2052c63a8c5f0e4a16943fb45cb860231740098c5505a203dc185830518ca317c0e8836f20c90c062e5830118be020416882fb18c248140098c5500ca0c1c63281d1202e401407b86df18b234ac3f68eb305022d0236fc5cb05f63184902801318aa0c1c63281d10602317c04080b3028a31c416880f71a56056c83f45cb8b9646f45a081cd0e69172e0a28c71081e004c62a8021004e1d14636906b0966316406481c501da2d040b181cd18d2004c62a82d101ee34ac041845d0f01103e01080270e8a032c84080c9096631b20a2c14507cb410462e4145828a31642078c61039a31a436f8c750b4a004c62a82d118c60f9406a86ec87cb074c00641458dbe31d42078c610026315407b814505fa31941b783e520f6404a0a2c40f18c203bc0e68c690dbe31d42d2801318aa074c2d98c5705a200843a287232102172c636836f200e31946318c6b081a1fd4100815b02891c8e0e68c690dbe31d42d2801318aa074c168800c8dbf103c630801318aa074c16880f70e8a0bfc47085fd1a561b7c391815b06de31646328411190917f601785fc8e47103c63082ff11c2)) (q (ReplayFast.packedGroup 6 0x6dc29d47819522265c5428d77036e20d23beca910a5214ac3be8aac8d2b1a54627827523751df6115893c8ee33774355476388b21cd23abc03d15450e1e13783868ea3184c3a5cdc515451d16309868d0cf100d625a80348e7f2e8c2c347358ace16a20a5c14b1e691cce1938bd4860f0c1c7a483c08e5f1cbc59b861916751cbe307861316691c8e59c8b3f0c1a2cf2389c4b5210908e610782cb01a2010411c46ed871e056236fc56d0c3216aa364c5e7215919e664b86528cbb184c08746318a2a040c70e422d857608b2314c5e923a118867098d8902c62f5a30fc29b060f0c1c138460183c2100a2fec22f1895172e1f3834b224116e61f685b38a9e3452199c1ff066610722bec16b1701155e08d811f1361153e20c84171e261b4a038c0711d1d002e253800a8a9b016c5da84488a1b007401681328a1700b40188c430891133e02d90b288f7245423d811d024224ea23dc95d023629da219c60f1b7510a634d86d4881f129464943e582122eba1f1c70f1d420f021e4c3ad02750e5e57e83cb152d0e066b8868286ff189c2d3437b8a8a22821b2c60909160b7a192c2b705bd0c662f2913100ba4322182c6270da50c061f38b8b02160e6c1c542ff8c4a3fda160c32f0cd10abe315862884c30d0c1cb812f06c9097e26f84530a2908a633684e8844b091c6ef421b868640ec1c98fff082d06ae0d5811d023e26620d5c9cd023629ea0cbc1931386046c5384193823a047c4c741819b4634cc0af8c0c82fb19e4340838a829b0cbc20b414b9852119c61a4145a3a231dc13f8416828301f417282c51fb1043e2b3857c81eb20bc5d940af8c1a194a053c2b70c1102661b08369020e014c099403d8496217a01ac30b200500860ad81351b95004e0dc8f82801f0bfc32e833a801b0374868400b884631fa004c0bd0c9612ec304400592de34d2001c47d21cd00061f28c6300020b9c630829518e5000600280010006004c68c40038002478c01a800501ea00246358c590c0231a40068c551682002c62e80030de21c747fc88f90b3e47a43f64009801a31548f184a7094a003a001cc59001631740068c5523c62d040b18035000a03d401080010c0231a406580770012000c6338f630b3e358c7ab400ba356003462a91e31682058c01a8c61000a032c82686f10ea200f40058c5e807b0084000860118d2153c7a4403580020014079801318d90086000836b0042317401a849f18e2180463480a7001a315400280cb23c62d047f484f51b2900d60068c55000a478c5a08c6d1a3203cc62c87e318c100861b580a7001a315400280cb23c62d048d88c5b0026346462c8163235a4132009c60118d2478c5a0849f099d003e63a802118e1000600083e4801708446764001a3c62d040098c5b041e00140658001001e1bc47fc8261006a1d440058c6119da317c131800d18aa47141de825f0396315a01ac01318b6083c00786f11ff2098400080050196478c5a0806302824714384400f8026316c10791e3168200ec000800d18aa001406580b500ee36540b18c6318b23464077846708c231846338c6918e6003c2138f6109e2167c40491a903262e3a009cc63051e31ca007c005001a31540e28c591a32074c285400b800247140068c55000a03bc62c81c50196478c5a080631a95000600280cb23c62d04031800d18aa31940e88001202e40ac802800b18ba0dbc087800f2311002e8f18b4123f600d40068c5518ca07448f18b4100c6001406580010e121bc40048c6700261d147f291ef01323162004d1e3168200f40a24001806a31940068c55000a02bc0098081010600040058c5f18d6002462d821d0852319c0a286f11ff2043c8d88c5c828b001406591e31682004c3a2846700ee34642d940098012003462a8c65208231741b7821b0e963e148c44035806a0f9204cc005016a02620a1c1431fce413204cd1df079231a201ac00d04b22d72015c55b0a990036002800d01e631b48f18b4108d631bc27e8734801b478c5a0800d18d213f4282850d18de00ac378803508d631b201ac005019602bc05691e31682004c0788c5902de413403b830118b600d42298fb68057003463484fd18de31840158c5d05ce478c5a08005019611ac6368d19028a3164180873f02de02620a2c7a9001a31a42848c7109fa31bc630802b18ba0b9c8f18b41000a032c03180f118b205bc0e48559028a07ec6358c63080a101c632837f1c2e1afc2a684ad18ea23e431b8f92801b478c5a08c6100563174006817d18e100361738005095200340e48732801b001406591e31682003436f91f08057004c3a2802b07020562015c0050166054c0c08c690a0a1434112854f04e10016015800518da0dec63491e31682052c62a81d3099d052e0028c6d06f631a48f18b4109fa11ea015c00518da478c5a0802b08ce319a015c2af18be02240028c6d00560dec63480710296410462e82e723c62d0490280630e8a109c0a69017010631ac25b8b7f01923194182861f06f631a40418c6b096e3d820a6c2af18be02240028c6d06f631a4038814b0e8a053422b8b7f01923194182861e829b40ac8f18b4100c6052c902802b20823174173837b18d212dc63580830e161cbc25e8c7121421d740028c6d097e31d43288319080a031c1578c5f0e8a065c63282290d7e100c1b583bd04c2) (ReplayFast.packedGroup 6 0x2c9c2a28b2a8bf736ac73644b988da462c2cd44358bd2476a114c7970451100e3448d6e867b283420184350af20cf446e86270eda12e221ac403141a0adc3eb8ffd0c6e1ef2201ca0d056e213442285fb014e100c8c38353086a0cac037847f047d10d650682b70bf61f5c3f2886b0011100e50685fb0fae1f9421a82b708063c6c1e047e58c7618ac3dec33d11b917ee21a8a0d056e19fc2bc83c1230e0cf420188dd06160c7c3038c83090e199221aca0d056e2134422834b179e0f041fa85fb00de0c9407280c90f1215e419e88dd055e10d43034789814e12ec3eb45fb941a0adc1a583c107ea2f3c42285fb014e1f5c25d8de10f7a1e2400447bd941a213442283310f7917ee1178a0d056e0d2c1e083d716fa15cc2bc8993132a1a342fd86070c162d8436247c78f7e22122fdc579067a23742fd8c21097326545cb833d11ba283415b884d108a181c80687d7132619fc8c385fd086b01bc23e8330867b265450682b7109a2114327833d0cfe15cc1e09187132610d45cb84b90c16184c3038b7d07f6312c117806f064a039423e80c889732e5c50686890ee2312c186916e886b193c19e8a0d056e19fc8c383c1132a211421a860b0c26181c5be84b907f6378419487bd8126320a21ac64f141a0adc33f83c107ae447c2b98993230e15fc33b85650cfa26544268845086a19541868c8300de08bc11f9025110a042c5be87bd19e21f1c4c486910b521f943f4c48d0c0d1f9622590ab0a3110d61eb8a0d056e21143f387e50f7e3d444429029045e2df403783fb0652032425c863d0c0d0cf64c58a0d014e1f5c25d860b132a0adc46e884d108a10d44c9833d0caa1f9c3f487bf0ffa2214117806f064a3abc28b80e519e203244c483fd230e305c1e2880d172d0cf6506830d00de08bc625833c90d7262c5068ff70c6e2df43058789069626245d388110ffa1a3c2bc898b0d560cf619e8b968f1328347fb863716fa182c2bc82b707822aac1eb8f55172d10d6506824b064a122c17e433d941a2aac33d83cf07962a8c4c487d70c16029c25d82b7109a211440683c50f120c2c556909b07fa26540648691086a0f3c1e5898f067a283442688451a4e024c12a83251106264c11784db10d52ab61e783cb131e262423a8b7d174e203c3d0899116aa220a406c3cf0796263c1a98475034a0eec406886f16fa2e9c40787a10a7a2642555caa30fae0adc88f83c1230e0c2c20186931e9e1a0a551c2b7195e0d2c5e78f4f223d2a6e3b08ecb12c9070e54d8d81038635ca54dc1cb038a3752548cf751c3d1cb6044872c950b01fc8004a7981ae018c17584ab1fc9286605880c509ad265e7a68f53174d25b67e190fb1a99186e30d8f74923306ac48c8121127d25ae6938d9692cb00e406a816900ed1cbe04082e5202d1c8e07984d6802b3c347318f011de60054742454f8e5e1c8a1c9d17d07de0e4c2a74963856e40324aec0d11a55255e4ab852b0a4a29ca4abc9370a3a24ca49ec4570a31247634e8427105e115a0a9c1530742448a48ac51f106923c631b90e691df374c65281b1192123b64f5851f13a12386125832b0b3a30f424882e0914b24744b289d1023629fa451c02f003e04e2450c1550229186e74e861a84930174808423f847e09240194197832e255c0908934913f227c870811d023629f244fc963123604844a048699a0e3f146bf48159b5a20523c7ca8d132607cc53247518ea21e3a179c5730bd242b2177c2f305de39ca3c1c78315ee27940f7896a907b25b44aa81f3123120de5978869140920ce2f3889e905f1544690482187960b1a40fc0bb1a4d00d607880348dbf1a3436f4301869e0c023b6c5eb22b110de21b876c903707148234805a2563c5a3fbc4a323b91c4e07987128d6317ac35847f58b92475a3f6c18f100d003e079800e8b9f15e42e747e3865e0b6a3eec17b1cad19c635086708f6305848134761836240523a7c69d21c501ae1fd8f1e809f01ac0274747869e39e221ac42f08690bd62ba8d0083db4664151418d831a20aa00ac01503da332a00ac20f002a0bd42308c0f1e1608e414b8eba83db116477381ed09163bf20f6c20f002a1d3c2d287e320561d843c9874705ea12ac034842508c21ec46078ebb0096037c41b91a30fba3d2c0f68e2a8fc701f40418ccb1dfa121c780845909163b9a3eec18702f634d46d2804501f21b6a3d8c461181e0a5c78547af83c644f2360c1d50d8245420a5c14b1852118c22f845b184d052e0a587af08d2119461947af9e4211ac611414b82963c8a3d6c8f11de11e0e3c181f103ea26ea3c1cbc112a51e0629688ed1f8d1df620488ee858f0b1c42947518f4e3c1a1dac5eb07691d2e1cd85b2858f1df44cb82c7155e1a7454888a3114a28641f68d1520f2150c2a88f41150a3c7c20d80c903d607fc2b0893d0f6a1e5c8b58a78858f0b1c54243bf877e2f3469342c7952215141638aab15221d2c6c88aac8e970b1c5558751058e1d2c1158aad0d0e1aa440086eb15222dbc555474b927a1e043c18aad0f5a1a343a547ad952207c41bd8a848f072e743db4781952224f40f882c7176e2aaa316c6931b8d14ee31685ae858f29e429d82c7155914ee3be853b15361d5e8bb8b848a771df450c853b0ff63f0c3ab453b8f421e5c3be8a790f022abc34e8997150a345426d88350a86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fec40187970e561ee44e3817315e626dc4a78adf09d213643c0868282e71a9c12386af0ff6200c39587b9138e1efc472811722ee05ca3c0c6a70f0207c4715417395ba2b8c4d8894922fe07c40b949c78f2e091c4728117068a00f435083cf146627844e3891309d213646df868294670f3c3cb87bf048e239408b83450d4228cc41a84e909b21a0c4e9890f1b7f36fc0fa8e2b8a8605c409e8e2a94670f3c4e589c5121a45fc0fa817382e6119c2b1492392160f544914a21933e0f5451045d18bba1742514ca2907aa26c24c0c98114660f544dd4981879a0f3c4c04b0393fe0f3c581486581262192715c5331ee932b68c38cac9c3b3ca476486511e5d36be8198c73100115ee2bd8dae9c2b0d0c351839504de0e340aa8de31755382e26b84969beb093402d836883fb44ac0fe4df3868a42cc267824d11c937c61fe83fb16dd31de63b8f80995f0ff465a84288f570eac5d787aa87e7169c2a883f292030fb463345279bde32bc2938fc9120137be4e683cf15c9379e41a912d210e35da5f7cbef0d0532be65789e68f571eac0168994932f18644cb4aa387562a8c7554de187da10a23fec7fd07aa263428f899094a7294c28f8a50992307c42b14be59526147c53d4ba197420f4c5f24c3789c2146254dc53515352e766488c36835b00bc00d8c27173a0ac40d680c89bbb45742cb4dd5a0f22f4c2d34a3987fa41e2518c3d31551278e54783d313c5270651c89c0937328c44bf83cd137128c61e78a30934f2ae41e789a69ba71a041a48e1c9b9f07a40f2851094730f3c6e749c193820f5451c4dcf879a261a360c4ad0d8118061a28f811b9e18047cd4dcf868a3e0487f83c09b77030c15e8dba98af0d1c62b4dbb87d6440a66ec663082e33743344bfb87a62fea6dac3d5141536b61e88904990b0f444b94c4f99de091c1958f4905c20a7c14e83ab0095053e0a78d629437286c50b472d83c61cb2513c3d1144d18be34386c48ba3093c62741fd87560d147c08eab0482093409681fd1909115631784550ba136ae22285969b4b38fc0994d9589c225a21ffc3ff0c6a465a51ec3d11479286e1e883d312fd18463088a1b07aa2662293c527162214b44b0461187a218426c8cb891b03094412180328ce71ab43fd87970ece19cc1ac4d7f8fa2373a6b9ceff05a135c60f485549adf093c6ef4a2b94560f544d94b2983d63eea4b4c6a51da9103673281ef03e625a20a6c3d7081a2ca47e840359f3e0b0401a814c9ac715d430d4d5589aa134c0644d4ba1ae125a6a4c0b5018a081a69ac5831c7d28be4be8a2e9a4f12cc330497d879e0f344be4d2183d61f6268cc57f0bf5340e1e789c69a030f2c5544a3187aa28c2676c3310cd133a61f38dee99bb00d420e43f587ea0fdc0644ca18d0e15147d04a2f936e0f54517478f92b6340c3c783d3194133061e989bc995f0f3c57c4c97992226da444c3cb1111324e1a78ecc8b670fbc2d946bd87ce0e6c35e4c37986e26da648c3cf07a62992130c24d04c1314e4f083d31519218e1d28eab068a3e44120824d10c60f946428c530af204b463f4c8587ca330226fc4df18a531fe1a28f91074a31de1268f9b1d5631d608281328623194c17480df062131ce3078b2697bf18e431d80c8966b0d2c0f183c287232e6c1c8439997be0e6427c8b3498e310c44044c6f8c4e1982636c3531c3931ae34983b10b7131a61d790f88b671a7c1ce85b298cf41443694c658d3616e2631c30d00dd318618d83290191317e03c829e98bb15440644c5b896a125a62cce692125315e28683668e9b1a741d785b88e5b1dcc0d783530e990046008872c8fcb00443f245b9802216e22fdc0110bf508fe008823e92d700444b5481f8022207a62ac0111b6900d600880348b6700442d943bf80220efa19bc011066d142e008850a87cb00441f241fd802207f2629c0111be90e060088380855f004415746238022188a622c011201110ae008842a813b004404e4c438022464261cc011188930d6008914c9867004474a4c2f8022444a5a9c01116a530a6008904e8bb300442ec480580222012613c0111aa9308e0088f4087e700441f94bd58022401a3d5c0110f552f4e0088f18979b00448294bc1802238525d9c0111c692ebe0088d70869b00441a64bab8022379a5d1c0111a4d2e760088d48971300446214b85802245ea5bfc01116fd2dbe0088de0866300441984b61802243ba5aec01120d52d6600890bc96a3004485f4b4b80223de2064c011019100ce008803296830a2c3324b39845e2aaa59ac3450d260fe489c4b2f868a0ff465a886e96570d141d5813a8e971a7c3a54afd8c4e2bf424286608e9700441f7874a964f1bac861865495fb004431386612016452c8c78603217e19dc182439380221a7c1c94af7830e1072280c501118d2abe7988f270a6a37c2556c2b719ba029a555c3ab1f0116060088580954704b44ca4a158c6e3fda4cac0111c151ece2f587b2918f18dc8c1414381ae050a442c01119060adc05386070cfe461c04e47cb8f962042129c25305c121ae2a18df28ee31a243068770908b3b746d2480d97e2314c50a461193060f4c50d45b987da34f42dc4333875e0cca1bcc37918923f8c79b437986f2415c61c44c98c2213243294153869e054a200c40120f11ff6509851f141d1f9604388c68f7b) (ReplayFast.packedGroup 6 0x474c22c8c0690d70d841b180591ed52146607845d1de51df67c6907c8b072de44358db689931e748ea42f597862dd45df42d985b21e944fa82f505b3132416c8980899327d442982d985b221444f785830992220c34583cb11ba245c28f877c8b07214416c858313de28322c1c2d910a2160c264484d909a244e044808505bd213634e874f147237e419890eb0191160e59589130d161aac3fd83cf0fa2245c1e5851f109a263c6bd843b19a62e842b689970b062df2489cb2b1105214626482d910a228344be868b1225214616c8b2b0992220c34583cf0796381c4c944c990a20b644f784c890a32144517868b05b21324489c6ab0ff61efc59c914e90a30b6459584c88b071a743a78a391bf228a2264ca2105b2056c34588830d561fec3cb8913198229a448a851f0d56200c3dc88010dd6132c2648d9b0ca6158c06d82eb037621544288582944328344708a2094d329844d9c3d3136528a61988c391aaa1994049860b1b1a0b72510c68b192e381c4414a1d811202148b182dc80db01b428849f596560b624f7c24f155526c633f8349068e166c4d3c445088e00ca2f9d0fd0be643dc1788d868efb132c3be8d9a934b0cdc332497787a626c24b9c3c7230e44f24b0cd8110bd254e2b888418bba165a3c0c3cd0796247a209c3cd23290b6616c86a710821e041e784128f031e0416c4919879e0f2c4834917879e2fb2489cbeb136922c6499851f126d22261e58a72908314bc16c45a983de259a2c1c5631f4207247f84557968a155c4a442d985b22aec16c87a505b216a42c18173048e22244d383cf108226aa444cab9157a21067e1860d12da200415386eb22da0b6a410cb2710011e964b98a208b53160c0b982d9189e16a435787fb0f7e0f3c4d09181134916a6123832b05c205cc6278ab9156e3f0c3fd88010f7e4604560458385b20bd659a8a69149d0b662c182d905ea2c0c34586a910061ee41e789170f4a27922c1c2d90d1626ec4a98ae3143a2bb2293c58317310bd616c898105b20bd42938173189e16a23b1cd35026516a634586a90ff60f3c4e5917713dd149e17a82d910410bd634582d90d521fec3cb895313760f4c1638173189e2bfc571811d088213b216cc68b0ec60b640b9824f11621aa440087cd0dd60bd429387db13720d142b680af0c1a16a4420452785ea1a2c45886a910021bac3e682d902e61a2c3ed89b9015e1dc430680df11110bd6458876305b20bd40b983cf0d161aa440086eb122642b47b2867f0876449c08b852712222462489d1490d52200437587fb0f2e093c353853312c22f3448982950b36094c33f80a1224e040c0298c2e92c337bc48cc9c913ea271217ac76305b21a2c458817322921aa440086eb0ff61e5c35382f5215a3d9433f843b224e045c02d89110a4e30bc5708105193a25b217ac24f15be14cc48991c30b360a5433e867f0cee028412991270c62014c08182f49227452421d84ed022e458489382950cf6374c129805700e122c634582d90ec6093c5c4843b116219fc0b98c4f12262106420897692270b643b1824f171210ec458867f02e6313c3458a2910830d9c08b891085b32834489868b0d5220043e682d90ec506ae48c81ab12c10b66353824b007a21041db83cf07962e8416c8998922728343b186a7049600f4420868b0d5220043e683b71226330256fcadd15ca2b844fac4cb015d22262b6896d0b561d4e10a87528ec71d8c56f8a2e8ec71d8c444817315be1a9c2f68533040a22347274763911205cc56f876315d60f3c4f6899713e92bae4448247229233bc3a788651baa28e45bf488995be22243b145a988b216a23b1c7630d162b7c35487fb0f2e26dc4a7916b15d52b7e618876290830edc42047638ec6216e4bb8a288ec7220c0b9868b15be3d343fd88010ff21f443e686eb1ea2340c66b8247079e216c4e4834510ca1d8c4678def13a21a746ea874f1bf228e45b74adf910605cc3458adf15c21aa43fd88010f7e1f34375917f186a1d8c5724c35848e0cac7d48c3505c131762a98c5c9ac71174609484186562102660ccc114d5313e2f38c4e95832b047d48c358c16309e2498664979b0da48e18117087624425c7c69b14ad0bee17d827092ef0f3c1e689768ea70b0c3a94b898bce16724b9c3cf079a25ca59ac3cb137b0f3c4c44905879e0f34482484185b60b847a4884092cf26f40fa89e692272e8416cc56d080618343b882a70b560c3416c8259108122364898967111a2bca3b1c60d0ec602ba2dfc82f0b7d2a8e1a28aa2835b009c0d648e18bce2382050c5711ac500a61fb8b34803b00a400e409f8142027a015c49f0055290e1cf8b88905f1a74417439f8aea36aa0c5c18b026908e61738238828b0e7c0a246959a7a2f320a0c0d102810df625f837c839f021461a406b818601aa0d4c1cf0351142e2ed8694803b0074285409f813e2e3a519c0db220900360e4800c80570724015426583a20992395c72b1485278669e8c26922726dc48981f513c1218e7758ef708b23c12395c5230a5228ea0fed12b10c505ce0fe919d02e626043958a3314421a2c5148e070ba228ba519c6a70a6608141e683cf12ee24144bd897303ea1a2c7278e070bba28ba4e3ce21079a1e06291852f12911cae89584d99c2a377a0b9c6a712de091c4728117068a00f435086a70d5e)) (q (ReplayFast.packedGroup 6 0x180a2d0c31b1959141e630829e897f031c1a48c8688a70f3c4d64361879e2802131c985079e28da04fc00f075601641b08059001e0eac10283ad013e17b44b785331c9e31341a2826311ca3594123816906d1027e02c800f0756027c1b0c28d068a239402680790162365c08280b1035d09964348b7516ed027e00783ad075601648958345013e0d7c1208247049a2f6c102853312de3e6c6be813399ce0da204fc00f075a01641d5896f013e14cc1a2813311c9098e4b7853302670dc45bc8a19227a365a04fc59f001e0eb402c83ab052a0a3c141896f0a6644ac1a288e518ae0dc4131809f05c2099402983491ae204ca131c59f11ca0dc462b83450a6625bc1318579013e099470b834909ae08141b8896f0a66052c2db85bb06c2170c229888d106e110470e44539c7239242338bbe86c31abc3fd87971556216a132c3c3020a06bc50c8452813f08141b883210a6625bc1eb83c318ea04143d781af00a6070450c8adf1576292417387e106de099404f8a35080e393424f8e4884c7045c4b7853305b2338463a810500a612fc13183bd195227f2131c3c119a23a347618e6b057a08e4107836104c512fe1eb83c10c120af221cc24f1b790dc655b8ae086c73abc19d42cf849e0b3a1b0c0c70c9230921a4c0c7178903d607a8360868f0d1c58d8b1883db093c17e41518a660dc207fc0b3016a192a007c34522560d8c551802f1656016400780ff0ea1003e0a8912b06c62a8c1a2850700b20d8c59587ab22562a8c0a88427068a3aac01784310b8a16c424b800f098a12fc30584390d0a112c08b89ef0692030c32586b10cb207b403985d30b4118065868b168b433c242d085c30fde11043de8b328b633f541a44439868a3a9a1a3cb2311d22c820a8c05906c644ac551802f068a0d1c1a48cb502a10d1e3d5912b06c62a8c02c85b1068e19dc21c843b0d2e1a1401783450a360d2402c912b06c62a8c75581171656030c30080ff0c161fbc488885a8fdf170c27687951ea2270436286c315962bc42a28ba71599170e58985c31616151459247aba2560d8c551802f16560d142d88059166a1d46300860981860d221a3d12b1d5600c41f28345068e32d43d78d968b4311c42d086a88ba71cac1e68afa8b872c4c4e78ae7164a1d4456345bd879e28222d8c24d20d10bee15282fb0541134e5a0866086c744ac7928363068a31da229cbe3183d0e968af853286c73e0402c8453049a090434b83a509a62ebc019836317b6138408284d59b2e031465a893c89a7093458144539f020934299824100b22c0c5d7803306c62f6c08283c3075325ac7348dce874b0d144354369920a248a1b0ce47108a25121a4c1af1b2d0c866be909507850c1e20689508517174c2fd427188fe182210dcc131c5a058c6d341fd95a61aaa02cc3a51d5601647c0828915ed026623f90b080b30e9402c822b03fa091c04c88e283fb0e9402c81fd100a44ac34b86b704560d147558f8118fe21ac286824d05160f946d283a9082e15fc7c683eb198507f66e2805880e3021404580ad0176382a02cc0590d4a0f9c10d4059874a3aac02c83a503fa01c45608247060e23e420b841d22562e447e0849709aa134c5d94071866a01660388059074a2fba02cd12b060e0e94229805906d20d8c1a48baa80b30c1c03883a504e201641ae824109be16c42e182a284e30a942de829a80e30c1c1d28a21225609c41b4836305ae0d240388497085e2eaa138c307225607f447c8321064e31ec138824f049a403c24b8a190fdd09c647c83a506c209c40388d4a860f44ac0fe8307074a383419a8fab158209041268eab1eda2bb40ba83e509ce3a947be4307a25607f41d2834506c23f3c12085ed060e0e941a2836106c601647e785ed14521eac120813b168a2bfc2f68980945314cc4b78f0a84e30e945f68a29064217b4138434797d61462138c36105420d1c1384bef9d560e945f6835d049e09042f68307860e0a8a5f6c3a515812fae0bc850e95db05d47b6851080e337d40384abb95da2aea56fcadf17d611a42358ec697d72ff42328bf695bf2b7c5ff4be39e3a119c78a46a18b62466a099c6a102660f946d281030b6214625f0c535188121a66758868904b209476c4bdb8af2137e5a784df00652f3623384611d8918c65bc863108d211946244631985a11ac79540a18cfa19fc33b857501420d9c62c86309723123c33481cd0cc92e360ce804a9493370c6478b8c93fb27f45244b799e5a3d0c2338c4c96eb3f145c84b45868a33846dd913c84c7469413182e71dad27d64fa8f0a806b00d48e74aeb95d62f5a59cc15f1b412cd6045847f0f55059e74281671b112c0e0178b0290a339bc4284b0382663aaa57fc71301fd2bb65768be108d23a42576c46b08ca2f6a575ce7f08c23a0a004c0090c090ea61d4841c95c7016c6d24ae180b6112256fcf391da500d68a9803495830d841a3861e95772aec5f14abd819a035464d4abb9d26119c74f4ab985223c2a55bc02f003e04ca555c11706b62fba522c0b30186080a514c445225d2886258872293fb28fc3ce8a4491cf2fdc22c8bf88c3f187c20b4825904a239a4face43182523767828c1308ce3baa3d6c7ad11ba46ca4cbc20f047244424c0cc131e0a118477b485190a23b9a3cec4410f3a46022edc5db22b525f630689fc91bb) (ReplayFast.packedGroup 6 0xf7c6578b6e81830d14007857b00621a6c89582530af218dc71f8683132a14042eb8283018100c6007834522560eac5958aa31f023aac01881330185028602c88e5048e07e2007c0a10d2e0eb489583451f023aac120824d07ca06340078aa30a620982007c0a1031a0e6434b83ad001e3e020c6c0a10d2e0d1489583ad1f020904755824d07ca1a0c2b2822f0792236c02c809f10623da459782911be6146c29885bf212614642a181ed044a063426287ac844b2ba44a689b515ba2bcc615916a83db1eb42628413031b157c2e987b4801f003c13c91da82573a645e688e6814304ac0508225031902861a2912b013e028434e8a390e9e37e419b8d5504da2e0c0648c3d045a37cc0d78497078e024c87f8f810756093a050c09f0d3a02841a2912b03da091c595886511ca09cc3b1809500b60b8416f831b18ba319c36883fd16de13ac62d4273856e25ca127c34504a62392050c09f2256093c4f782730a661a740508ae30b3509ce12789b106cd09b6313914b1aaa2692131cf3b0c8d003e007834310d60e32129c50d018508b627085268277433409d41f98256098a0f6c12b031b0164131413ba05a1b52095c12b00b2089416c809f142a04ac1238f81027604ac02c822505b2027c12386270656199424982e0827706340958225013e0eac123813b0d3a07b414988e506b61a9c4b78533099e2de4510882483db04ac123822510ca0b848a280951e92317a0c6c13b0d4e17b209dc12b00b2089416c9149048e07b48858445088e2ebc09d8295092a094a095c12b1ade04ac1278059013e0b648a381ed221615cc2228447175e3e044728283045a00cc0848b9882e709cc13c8662825704ac1a1818d00b207e4351826f02e615e43a38de3225626520fcc1f902560d0c0c68f811d56090406142618862419a0fcc1f90a3604ac1a1818d22563e047558241049a0a2c1f2857f12d216020fcc12b0686063413081f904de21ac61d41f980b206347c0822f03f21a244dc42698ace16aa130c18d025609847558f81048244ac55183431a32030a0fcc6090d5104ae02c812a831b01641ca812b85b204ac0c6809f06fe0ff489583fb0c4e3e046aa84d2831b027c095837f07fa0fec895862715fa355447a41338afe1a6c31b84310bae09e42e6412b80b21e940958f81049a0904117868b00b20d148958a2f1eb219242b284de825701643d2868b0fb60eac355836910061ee409583cd079e25ec0fa852d176d04ae02c809f0f4a1a2c09588e5022e0eac1b4885b1f9628aa095c22f0c920a3c13a85ce815f21842a381f8813f04ac12388e5013e0cac1708053015e0d14895800f07560eb402c8ab718ea0f0c29983a8825702bc04f800f07560164095818d087204ca0c6c34507c6031c25f85c318ad04ce02c8345001e0eac2e283ad031a23941468132831b09a400783ab00b204ac1a2809f0c5632b42ff80af1e920d7c1b8818d053e1c4c63d8496831b40640c6849684d3003c1d683ab0a6604ac04f828f053219644728ab706e2069c0a5412b801e0eb402c812b04d904ce102896f0a6604ca095c09f04d2003c09582870cc504ae472800f075a01640578345075604aa134c00f075a01641d580af051e09a413640c399c2030c89e426991ca0d14095c5c5156e14cc30d860311f2144465a812b1b2d02be04f85e1001e0eac13480af048e0cac17088e50096014c14f85c70b823692057c059015e003c1d6826d85b2098a134c09f0bc2456413440c381860af48c3426980b2003c1d583ad013e0d14057826d0b8a14cc2f0834508aa2a4465a855484c7098c1e685ba815f003c04f85e10c4a15e470f827b0cc5027e167800f075a016413482d9013e2c1c59f8ad51676153c59b8ba70ada203c3e88a4b1b1a1a1204fc0af00b209a416c800f075a16f4057809f049e23941a2805904d2003c1d583ad059e114c02d82d918ea0f0c1e383d7054e1354468880f0fa235341b044d585b20f3c4fd445384d2016416c800f075a02bc2d084d507b2114a2d0cf65013d135604f824f11ca003c1d58ab718ae09a402c83ad059e0d142e28295053216842cd82530cfa19dc0298c7509a9168655b82d90a9e12fc22b85a10d1a19e426285330295168616c8dfe859f174404f40af80b209a416c800f075a26fc1ea805904d20b6400783ad160a0b3c580856d1612183c46188c1157e0d1451b80af0d0a203c1538d7e859f016413482d9001e0eb404f803d146e0b643a8426980b2003c1d685a104d237f402c800f0756027c0f6824f11ca09a41678ad30d561fec3cb86b10b420f341e789828d6325542978117087613b45724269813e07b412788e500b215cc1a282690b420b3c00783ad0d6229343d583cd00b2003c1d6809f059e07b42d0824f11ca15cc1a2826907561ac43d581170876291c5128e71101e1e5c49584ed147d1eae02c800f075a027c16781ed049e16844728573068a09a435885ba8ea30f544df46b19382016c1a291470d623d541eb83c3020a111401946b18c2626e2342c247068a0164656831b05b502be46788d116d61f441ee83db0fce412c05745a1868a016412382b70b4201ba134c22d057609a465646498d5618263fd85d3945e1f1c4dc45c59afa365c0f283c28b8743fc656426d84da067c656436381e60d8a2ddc9bf07aa28da2d8c8f9213a))) (q (q (ReplayFast.packedGroup 6 0x1d1221cc55f0f4e2daa02ec34b0b2e166402e85fa881b38fc25c405f80be30ba1fdc44d18010eae63e91d487071f9c32d434189e60e0a19ec3d3123505f61a78ed082af055c0ee817d224905161a583e702890cb60ab8c42864b0d2c884432186960fe488441ad87ea06b218ecbdf0c090c1627088a085ff355467642c98c4e1ae418286d103d23552139c051089109b623f803284bb304c1128ccc81ff03fc168423f87ae4092012c00f004902a615b81cf097e09c411f4025804a0b640548a0d142a02842fe8ba0847f0d4c11f40a1856e0c9404a809304e202145d189e1230e37c4050823188fa181a054c02505b202a412e8230839f0adc037832504e2021404a8ba313c20d240e7425d96fa1a2c35588010dd628345af82b704e208dc7aa865507ae0c3488483bf078908de506860b0c263fdc5d0423184620f4c01283cb133d08c601289bd149d02a601282d9015208c411ac2b70792431c1fe83fb08fa09b2118c02501520b6417f8ad30d561fec40187b9046a2df40128ad30d561fe47a883cb05b226cc11885451bee0eac40542358f421e5c01288d505b20cf45318a5f14c2134c4c5423187a626d2057c2b7195902a65068025801e0092024c4cb192100960128049015e08c40548569046e1a2c7ac822f07da08d211bc3d3134102a615f856904ba1a2c19f86ab1eb22d5c3fd87f9046e08cc21f87d10fe21da487e84db09ba0ddc36e85f30eaa1e3423b80a9094e0aa42fa425d87da15a41e989a30a3e09741178235864e31a4471841b148a09ca118c0af00920094118868b07da08d430585a6846b1aac3fd87d110020fb469e85690bea3ea4153832d063a3174390423187da15a452986af10020974117843914b22c9c305860d171e1b4a057c025015e094c2b482cf07a60f444bd851f1206136c4bc40af84a600940578e091b6902be0128e09131101260128049048e02bc5b282bf0ad2012411a868b07a621e443d88ed1eb21aac5ab8903046e08cc3fd8801087e136c26e83270fa21b742f98dcd1f51009601282310592012458f832107a627944e589a913fe147c34586af10021fe4375834113ee159c62384db13b10d061f68de10d36150c3698cdb0c1607ac37d86548643012458f83ed1f9a0f4c4fb8c4b045e2132164c133009208d434586ab0ff60f4c4e8917913d508d61e989ae8463009416380af02670fb41e440af8092212453f8a970d56147c5a34025809200941238ce507a20f4c129897b0a3e1abc3fd87970f420c8426d89150a72446c23a88f112fd0096024802512e2287c5078a130a3e1abc3fd87970f42284448a81b71a8100963fe8049015e0b1c12386af0ff620043cb87a10dd60f54130861104a6212c4c4884722521a2c4c784db122a14e423a88f1142e159c62587f104620b241a08657004a1e348fb40af809202bc651804904f61032057c2c704f629fc54b851f0ead01260078133046a40cc4008c7300921fec3df914f045e10e405783d314f502be09986871c0d012634390330ff204cc2b48235100231cc3fd87bf229e08bc21c89ab13320cfc373823310e22d5c02487d121fa0afc40187b90f421e5c4f389cd0a3e10fc26780af09ba1b746e485f288730cbc7548fa90c16124c8804133801e04cc16383d30871133e343851f09b635dc48a8b551bce096c37380fb0246108c398856b0db910e609990330ff6279428189ca846b003c11a4133801e10e481987fb0f2e1a9c09983d3099e356c288917706be29ca099c7970d0e143428781330a8a089c4e64439846a0cbc81987f91ea21fec3cb86870a260f4c286850f1bee151430584390d8d144e81987f91ea21fec3cb86a71ab614441d68e59088229ca288d17714e1143e09989c48a1b274c4e185038a5245da1b8cdf706e245c2190cc9f0641140615b91090f12136647f8bb289ab26645438a7b1526134e28f89151aee06c489644cf950e04cc53d44bf856e3fdc31d8cac82671104099433d880a0f3c19e44558bc200d2229c579186510e61eb8f8681871f8c0618ea88827148c718440d87a20f4c4c343f1805e3652138c57f04e10f9617b86c087c71014206414f8ae2053a1dfc087077d073e07281ce87bf0c841e883d312f1091e12383d119c5091e1238986849b093400b43c9856e322439040c387da0ac481a86cd16c218cc061910087671a2c56443ad9bee301465043ab87ae182c7c34235a0661fec11a917704a50ea61758e18873319dc6498c2e872b1a940aa84e11b650e460078a0c86ff1a9c75b43718c163fd20cbc00f1105064e276825b0326065c4874369859624921b3c39b07ce43e21b2c6a50a06448a1b0c2a708050d7e2658ca086b70f5c81a432194220f544c742cf87a63212145c627201909ee1f6837e84e70fb420d8f8d0d9a2d82130c24d1321094e5fd8c80849f093c1e98dac849f247c1ea8906846b14a411a824d87aa0f4c509424787a6287a120c3ed0ae634941d3841a845b0adc1b24225876643120fcc1e3019107b61e98982831b0e441e141338a46096a097d147014104b67a78b9b0a2501b6036850e818712d425986d6818304b40978032814318fc31e80c8813f0fc43204031863e0c0c61382dc801f003c89584d9001e027c01883ad0c8900c60078345013e00c489580a1064203041238973056214cc4328c5d0852) (ReplayFast.packedGroup 6 0x4b61de8e72817b03b45eb812d1cfe02f40f9c4631d0907be03e8bd700c61c243ae870b0dfe00dc73a8e5503de412205ec0f11c2602f40e1c1c903230714743814f89f2362205ec12d1cfe12ac0798e7505d603b45eb806301ce32ac01b807d01e2384c06580b1015a20ec38587090dea1bfc3ae904912ca056c31080bd03de344427984ff02aa395410f842b06ba3ab2096c0f31cea0bac0768bd701ce32ac01b807d01e2384c065812d09ea13f47438621095a0724824412d816a109c7c480f31cea0bac0768bd701ce32ac01b807d01e2384c742816f025a14246c4814f094e120c740414f838a032c824412d81da2f5c0788e131d0a05bc0798e7505d6018c0738cab00fa032c0588e870ab212b40e490a5036604b46ec414397ae3a0c57584671ec239f205ece1317ae18840b490931a2101b64ac81f31219017e1cf8d90802b092c00a859d00be111c856867722163ac4470803d10ca244c24a8a4305be01b403c80bd086a050a05ec00f026a081417d83b7029e02f40d58d0702a715ac41e414f826a081423d8d07022b0f8c18340bd817a10ec35a851b054e35343e987990326220a05ec135040a257c3c18d0680db092c00a859d092a01b4489805f088e42b433b82bf022a366405e411582b6442c16c83a1073209f412e405f864e01b200ac24b11c200f400785e9002a19dc2b9857700be04545b683270e66244c04a8c2f06020ac44808153075e151c0a781950c3d054e4b78533026a227c226411580be17a405ec00f172d017e1258913002a163c2bb85730cee19fc33e85e911c200f4007805f16da0c9c399809509260a9c61781150602187c1d7813512de14cc12a85c280bf09ac125891310ca00542c785750aee15cc33b867f0aca19f42f488e1007a003c16c805f05b60b8404a8493185e045405e8153028714cc1f840bd85b2055407b836b017a0fd41fb8d49077a0e54182851b0a66045c0c88021071a1abc12c87fb10021e5c3e68143068e1eb4274844b0cda16b45d041439b52070c60a8e6702863afa02fc24b1226003c14b829504fe05f46b68033026a025402f426b802a15cc33b867f11c200f468d8c6707da0fe416c41158532012c1428c9305b243e42a38733077a061c7b88114802b092c2cd801500d909560d5889f08f6100c4af42218afe2dca036c49505c10056125859b088a09542f4800f064e0a5c14a83290b9e01b413580bb018a081c00a8533091e2e8c72f919b0332130c27b840c802b092c2cd8495064e23842f485cf04d602ec00a806d223a09fc14a8297061a111412a803d05be123c1538221123a14b415982d908fe153c73b8e9708d63052159c34d071d088605d911d052a092c14b83270bd200f415f84c306ca0882135c24b04d600f4125859b088a115c00a85cf00da4474194827f052a0a5c19382550bd2238415f84d7092a0acc16c822109760ad429942b3816e0cb2110c27f052a0b6425d85cd0b4a056c4b740158b9e01b488e832904fe0a54125859b052e0c9c22285e911c200f41108457056607940f483f705b2005425d42b582b6169200ac2bf09ae3a6c00a853302b612542d242b38442092c135c91318c1088603685cf04fe0a54125859b088a095401e881f044209ac352838c84d70c9c135422180da173c13f82950496166c193803d044209ae1a4891d091e1544261422184aa092c2cd8445103e0e143a38221056609aa097c64b025e191a036c8e1007a01b428b8789017901b6125859b088a069c1948295052e0c9c12a85e9001e174436586cf00da0ad4062881f0d06081c29984e11cbe12e40cc42b58496166c22281a70b9e0ca418d825511c200f432391472162433c15a8c37006501b6194831b11c200f403686471b9e04ba036c6cf0d96092c2cd82550176125416f82b300d91746194831b11c200f483c812f0d3a41422e7c24b0912166a2d2c5a5182a089466745a59812089466385a51955173614a827f002911fe25d8b3f167a153c23f44bb801e173455343bfa2120adc7c38aad191209c433d83c511fe12ec6148517077d17361e989fa8b8f256c012889e8b8b1a443468ad88b87351c6ae846716e517061e989f28b7b1c0c1e88816881f108c2078dd7011d16ee33e867f0229140649c89430cba24fa002c533000906a607d8535035112fe1cd83e7082e0d2c5c583e714ea361486e43fb87f6336204cc57304aa0adc3eb80a7013227845d1903f223e14048c384bf1e9e114a116c573045a0bf22d5c20519f516a616c8cf30805168619080ae8b030ec42f580348aff350c6a8457b856e2f42189c0690106128c80b41ef81b60b2c81b81ef06250f8e0ad8e6507c607c457a456b92ce07c42d48af88aab302c6088535173d095e8cf90d70cc1087610e800f04ad151e1d78736815f15cc4b182b704aa09c44f08ba30616447c8c380af1e9e38da02fc9a700bd0dc63fd87f90f423d441b8453981a21cba296c4bd1d3a3e24682452783b6077443745139c7a41f2288ccc7169a1174662423985ce08e2287c4b50c950d3e1a78fa68a1b0a4469c423984723fba281ce7f09523a1a26ec1ab114a184c23d44d38a8a3482131c2631839017e02f859a899f15147d8883488ff19543e78d4c82fb1a940be447d854e35321b2c34d06c90c161a7830488ef0a442cd444d8a9e02f46b3443f87ae)) (q (ReplayFast.packedGroup 6 0x3a1401384651cf9009e02d8027001e04e2013c0611cfe00ac0168027005e042408181051b1237640e5906f200a1cf40728e850a2a1a5c4b780c11ab6118c5eb81871c26117c7418491195606cc06783cb03ed04c62488caa81cb040c6c481051bb200ac837871f0dfe41d40308e7f01ca14cc7b6818f1c262f5c06a84611d06124486d8caa81cb00342988697100e38fc2c785930541018602d900f01ca376409880f7020e040c6c480610ae22d3a030c1cb084e00ac47c8e9d1d023a1c837853500c104c6007918a81df12442358e8281cb016c8078087020a30bc02d900f001e12e2048c00d08ce1fb45eb402b801a056c0728e1300562f5c0488e8502ce05b40ec8d1102ea08247df896e81230394709800d02b6080c102802b17ae07646c4815f1a2201640c5402b80563a0c0728e1302b60034048909901d7080c1028a19197a14ca062ce8508b639fa048c02b1d06056c048882b1a21024674280e51c260584029cf711b1100ae0158e7f01223f4c062402b818a056c02580c501ca384c0ad800d005634440298f9505ae42e2015cbd702be05b40158d88818b056c0758e7d01de362409880b7018a05bc5eb816702be344402d8191084e2b847c4845709e215c41c08e3f1d5906460b784c515d505be0758e7d02b60034011413181ca384c006815b040503be0728e1303b2056c00680ef02b2424c00d8d11026213f4742816d00f22f5a098c0e51c2607640ad80ef02b2006c262800d00f22baa077c0eb1cfa03bc68884c502b600340118bd702da3a1427e8aea81df05f40728e1303b203bc0758e7d02b6003402d8201026210441a186ec8283040c75640ef81d639f4262815b001a38440118aeb04920a6a075ccab01a6056c006845908ce39fc5eb8e89052201e414b8e55003e39d41658743034e1c1474586e505d647aa072c15b001a03945eb80eb1b12057407740eb81ca2f5c0ad800d01d63a0c0a0800d004639f40a1c4fd08b239fa075ce8901d6021c0728bd702b60034148882b00960a5c72a8d11195639d40b5807d019e06e47c190371d0a39ec37e84fd09f2422473f8e870a063a2c03481c905590506742816b01df201c68840eb81ca2f5c0ad800d01d634440b58e851bca13e47438d11001a008c73e80471bb206c484c804b1caa32ac067840f1d023a2414b8e751f0640dc73d86fd03ca056427e83411cfe140c21b8069150a0bac74540eb81ca2f5c0ad800d100d03960f5807302dd03867408083146502f622c8e82812311845eb406389f613c4638402b89fa3a12006c0631d0602d40068e8508d6119422f8bd71cfa39fc74480eb01c203a421381cd1cea32ac7098e8b0ca2157417580bd1d0e02440e48809005614140328d88817b018c741800d1d0a11ac5eb80eb1cea117c73f8e8908ca39f40e68e8b05d612840748e130aba0384655807d0ca2032c2848d8900ca0714374409180c63a0c0068e8508ca39f42358bd700a2117c73f842704b100360068e888057018c741849f00fa032c374400d8122018c74180b501ca07342db8e7d09fa13d40a188f91b123a1c07580e101d23a0426380651cea32ac70980bd0dfa1dd43d4800d23ee00ac17285ef0d7e1c3c73940e58122018c74180cb016a3a2c0c88e87043a39f47b084270b3e1a8427e8d8900ca074c12a81411cea03940778cab1c2618842ad826b1a22016c12c426b83723fcc2054259815a2e8a0a0c0ad028232ac02b8ba28283018c7418e8b0ca23a1c0e980650942032c03e83e51cf60ee40a08e7284ab018c74184a1019603ac0708e7519560bac03e901d017908760c88e8700c63a0c25080cb08ce2f5c07580e101d239d46558e130ca202f42ad8e02832313d4048c0631d06032c5758e7f01d603840748069093a116473a8cab1c2639f4744807d017a1bf437f80911d160bac385800d032102460758e7500d2018c741849d01d2384c0708cab00fa02f437e8a331cf602442738e868387193c7b9409181d639d40708cab00c63a0c0748e13017a1c1c3c9849d0196156c0e484d10c9e024205ec74305223952048c0631d06127403481c31d0201440708cab00fa03a470980eb1cea032c1488e5500820b2c05e86fd012102f60658a330e1239ec1728e7309d60ee42da80bc838701440708cab00fa03a470980eb1cea018c741849d00d2032c05a80b3084a0a4472a80410e860b2c37e8f7f0eea28cc17284791cf639cc2f7884f0c8e0ee436580bd8bba42ca031c0e701da32ac5eb8255218a02f474580ed17ae03c470980e7195603cc73a80cb016a02cc37886f30dea1dd437f81c304b2344413f8e8700c63a2432c85b7034e23e4323841f1d0217bc252847880c72f5c031803700fa459c281805b146614e47448e7b1ce6087472a826b206d08762ca821d057e024213fcbd7006e09fc8b3805b1d121d0c0488e55057e0b142ca821d1ce509fe13e84f51d0909f623484631cfa3a240e68e7e838707240e281c31d0e362474284630a1239fa135c1b3077a376212cc6f30dfe0b3440b425581da2f5c0788e1302df05bc742862102b605a468884fd0206459c0078eac817b03b405e916704aa3a1412c825d89ea3a1a12cc2551d0a02f40798e7505d603b45eb80e7195600dc03e80f11c26032c25681c922ce412407680f109fa188212ac0bd1cfa03b410fc46917ad) (ReplayFast.packedGroup 6 0x128c2538e7f00163a2a00fc0271a223a1427281eb005636240ce80f9009601d4655400b9d0a009c006827d17ae3a240d38509003e067403c400780863a1474381eb000e3a2c13e8bd700163a0c009808f1955002e0038e8b00863a1413e8bd70046002c73d81c71d0e07ac0168e810106009c00680631cfa41c40ce81e70a12004473f8e7305de01a43888e890dca0a4414b8e5509de39d2031c0071d16010c742827d17ae3a1c22d8e7f00c632ac284816c80473a1c02181eb004e037406780db1d0632ac73a8085013a079c5c64007814a32ac0138d110372001c0118e7c814b001c73e80431d0a3a1c0f580ef17ae023c2488e82800f010c74280271a2200ac272846917ae029400380691cfe01d4655806380c63a22052c02d1d02020c0218e85001639ec0e382f708d22f5c0138d1108b639fc74480631956033c876870a80c7010c74381eb004e012c284819a8017010c74280a51cfa087c0138d1100863a140528e7d09ca3a1c015800d00163a2c11e8b591956021c03a80fb1bb1002e0138d11014a39f40238e8703d2003403184b316fe39cc0f582f100162d4404380851bb21d0465588191045002e0168e811ce617c473e8e751d120a4472a82ab0eb21e4400540a5804e34440318491195606e4011406380863a1474180631d0e3a0c0218013195607ac047ce85004e117c02581871cfd010e743802d1d02020c0138d11005613d473f80690946023c741801315d6116465580431cfa3a2402582970522060c73a8e551b1203e40528e7b047a3a2c175820a814b03740168e810106024426587ff14661d72047ce87005a3a0427a8e7f094601a404180271a22003425984d700863a2432f86591cea3a2c06d82eb0e161bfc3c3807d892632aa009c0271a2206e40094043838a053a016c02d008601f412e4043891a32ac0218e13004e34440dc8013095e1224016815f22cd01f60218e13091a32ac0138d110372004c01680c10e3e1bfc0844043808632ac2438e83091239f4016846717ae0654021804b1955010e2448e7d005a01f40218e7f017a065425783a520f9010e01684f51d0e023c06980431d05023e03e800d005a065484c84fd1b1213d474384b7004e344404781b501d63764741849f02dd01f603e802d004e3444015800d17ae033405281b51bb2031425b842f09ea13f43f28e871b120b8c07c81d31a5612b474581a71d1103162449166814b2f5c066848922ce023e0138d11091239f4023818b005b00b42468caa805b3a140138d11005600b470981b90026023c6ec84831cfa13945cd8d8901f201d2047c02d1c26009c68881b90026041438c80e4805b00b45eb8e8508d2122473e402d9d0a009c688802b001a029421780c51cfa13940168f5d011e36240688dd901c20622068cf930af2022c0eb8bd505720c72016c0a5004e344400981b51bb2075c0d788f9011600b400d811117b63e4a062c42f0116009c688848300a2004c47c81b5201e37644b08571005a044426f40a5818a39f424180271a2206f4009408f82f63a1447c86bb12dd010e060871f0dfe10bc25b8f8911f2120408484871c2632ac06680d120fa2f5c73a829706e9008e2478013824e004c1488e8880273a240938e55004e344404780fb1bb2021c07c8d8900863a0c069803f0056003414b80231cea060c0bd82cb206e3a1470987050aba210c00986e5014a072473d83171d0e2d64092412797ae009c6888e8301a600fc0158b92811f010c24481771d0a010c74180d3004e344401f802b1d02023c38087070e321e4c093846b17ae117c28e8e7f1d123dcc14b81cd1cea04963288e8a80873a0c0138d11007e00ac73e846700862f5c380871908ca3a147448143052204941ab8e548287009c68880f9028636220c3c509033905de74180d3004e344401f800d02ee064473f84591cfa422c0118e13030636240c3840a8323034c0138d11007e062e27a8e870182061e646871e82ef3a0c5eb80d315d613d47438cb30e024014060c0271a2200ac27e80c082eb1774744416f80fa009c688802b001a03e40e98d2b061e0b8c38f87e50dfe1e1c709416d9b12059e0138d1101f206e401f802b08161c7c7c287170b7a04920afc0271a220034243810919561c0437f807d019e401426b81671bb2057c27e816082cf00ac8378d8903060e920afc0271a22057c27c8161881636220afce7f00d2009c688802b001a3a1c28181c90e160c3c1718d8903be311209cc02712ca3442072c0271a2206c407d802b1d0a2e040724109804e34442438787195504160138d110e62421a072c4831cf9038685487148183409c6c44091804e34440158013080e32ac0fd848b01c21ce2031c46b17ad01862358e8480b73a2c1758e74805f193c32f86591cea3a2c175901a804f003401787ed00c2009c73e809122ce016c7448e830bbe435c2988ab680c301840178f6d1c2614cc0bc8d89038a063c0138e7d0122459c7448e83096213d432c865f00c63a1c7458e75020e12b4175834517ae0354236918d03de32aa030c02f0a66063c02dc02f004e39f4006809122ce3d7c741402f804e39f4742821f005e3a0c006802722663a144b78177030e384c02d8f670966003c73e845b1cfe3a24451873a80b73a144b78e7d1d0e3a6c7ba854b0ab2423c6b68be70c0200942208b12805f)))) (q (q (q (ReplayFast.packedGroup 6 0x1fec3e880eb128616bc30580e481d7250460b87fb0fa20b1c2b480250c3203962fa82a7116503864a080d38f0201f44984043928224c4021880b126a151449b40d1a0e242642ce40cf8b3a165c2ba8d808047476c01140cd903a1662062c34b0319030605c80bb0c9902fe0bc8140817b0af468f887281571e9c36240a587a6005a051c00f14b1027608e811b14a10246125822c811f2a4c5438a7b17ca1abc3fd8797122a200c3dc87a116be266426a81b71a822aca042c2b107d20f1203ec4bf004901e626d837080eb0f3c4cc406380a224fa030c60f043101460288c211282011c02889370a7624ec8be854307de241c7eb83d503d640d448f405180a2250401280539272005412740518d26013e6e3804792620f3c483404387ae0f64192892e80671e04498402f8c5e17d41eb88be8057003c0174027804e00ac56e40279626009c51d911919d22c3c202836b118a23245888033162a40cc67f860f1002234c7aa86eb062100ce4658393005f22b4539402d83b6427a015c00f1111009e0078dd0804702fc1848172803f056c00789570a3625bc34b8fad0a561494872401d831e003c009c54d0bd214ca006c3f3212d002e34485c4800f001c5eb800b005a3a0404180271a2200ac00680131cfa007c74384a508d2119c7448e851d0613f42588d8909ae03e40e9801d0cbe34ac06b8e74803f004c73e800717ae002c27a80628027001c5eb848f1d0601840038bd71d0603640138d110072002c01584f51d0e10b406040079d12002c00f80071c260034028807902f636240138d1101f200b474080131d06126c041802b039a0a4414b8e8b1caa39d417580df0ca234ac65c81d303a239cc7438e7b097a2e1200fce7d00263a0c00f84651d09007e00980071c2600b40ca908b0096125a009c00b000e384c0098195074a423a009c00b00263d8c0288175201d004e0038e1300a63a1473e8e890522395403e80271a2203e4032802d1d02108c02380071c26020c00f86e30db61b9438f8012803f00b47408423004e344427280470046110c07c80071c2600ac11981290e2a007c38d4023804e34440038e130ef21ddc00fc6e50e3a004e3d88e87005e4232008c3d11255002e0038e130016076473f800d1ee2080c5eb817f03e5002e0058d89005a3a0473f80130e3e1e2c3fb80111d0e14d46ec80071c26075c0e980271a2203e40168e810946020c01581af00363dbc742845b08be39f47418e89052e12440198e7512ba32aa008ce7f005a3a0421284a31b12007c22880130e3e1e2c23c856d0bde1fdc392876f0b3e001c709800d03ba008c0088e730086011473d804f1bb2016e60c81ae809f1014305802d1d0214dc848869106da418a022c4c10d9e3a82011ce7f005a3a0421284a31b12007c22880130e3e1e2c23c856d0bde1fdc392876f0016009c68880f900d2020c74591650c3a168c30686191d120a4472a80450db6083410980231bb2072c29b80430fe21dac0038e13001a013c1eb8b8506060f9c1b984b3057a0fb48808ad6809f10141f08e7a8087001c70981dd001a081a011c0071c26077400683bd1cf60744103840507c1004e0168e811cfe362421284a30016009c68880f900d2020c015823b20de43a47438dd91cf63a241488e55008a004c23c878d0dba08440964013801a021c5ac802d0025007e0138d1101f200b47408425094600ac006877b0efe1e2c7c28479047641bc8748e871bb239ec0438b5900270ef48b2400ba2ce123c57540078016004c6558007092a39f2003c00b002632ac0038e830ab603740168e81094a0724041846717ae012c23284591d0a3a2473f8183052e0a446c48e7500ca0ea474580c10a621c9c3c981c306f9002e00f8007004e34440058cab0f0e1c0437f900500ea030473f400b803e008c0058007039200b474080271a22013c73f80430626401402d9166809f007c011802d1d02002c73e8423004e34440238007094a0724041802b001a12c427e80c11b121c7c7c2806501f21e2c05586e10416035473a8bd7009e0c8c26b4075804600b47408007094a0724041806900861c2a02dc22302c1010e06a80db00b62f5a00fc02d1d02002c73e8007004e3444742846917ae010c6ec8b9b003d010e07d81b10a6a15f408087608047002c0118d89008601d427e916680eb2f5c73e806388d23a12021c0231b12010c02dce75052e3a22021c00d05d20b941758e7b1ce63a2c04490888047028c171802d1d02002c73e8423004e34440238007094a0724041802b01f2102c853871f0f16008c5eb81671956013c73a82e5008639cc00e829d05aa4062027c20d005a3a041448e55042239cc16982bd0bde11e2021c00d05d60b4474540239f0a1bdc09c401d8cbe196402d400b804600b47408007094a072404180271a2200ac0058bd70072035400e8dd903be4124019c087001a0b8c06484b51d160bdc178812d1cf500765eb80271a2200b47408a9b000d002e005802d1d02001c25280271a2241c40c18e850ab200740d48dd8803b0144043810b008639fc25884271ec63e240198505009e2da400e4043800e41c40c18e850ab2002c0168e81094a0724041802b001a01a47448291052e395473a80db0122429473d82eb21123a2a011c16d0261002e0138d11037204c2003c1eb005a3a047438043000e) (ReplayFast.packedGroup 6 0x29820bbc17b02aa1a4c0b78e050a36047c3ce817682f7003c01783cb129505de3d9817682df05ec1e5817b001e05ba0bdc17b030a2bba0bdc17b13660616635815482f70554349800f14e2160c07041798d9a47220bbc00f175a0b1a0bac00f079605be1e7898e82db18d418f866282cf0f2c5344161823e19ca0abc3ed142a0efa0aac00f15160f4c4ef408d884e3e245a9403f82d206e401f81c9011a0f347f5414f830a35f2084c1f50055028625981f881032814500860f141101fe007833d005d01ee0cf8cb080c7018c03d807f0ff6009e35785290a461a9c013407b814201ec0078080814301fc3fd8ba500c5020e05081ce81030f2c445407f81021e8403f808321ea003c0aa8108810301ec1e58160808b011416c407b80c601ec35580630d1206fc343868b0cda053c03f80830102055c45788b71bc20fb42a185a70a82182c31b866b1169055e0318689037e1af40a7407b829e01ec0b3816d0ff61e84031807f010633a4012815711b105b6031807d11e5059e00787fb002a1e84377810980fe020c0b6407b829e059c031802500f6219c00783d3113901ee0b787fb02ea193c03d800f02ee0424163417782de1fec0ba86f90c9e01ec08441758fa2020c04085f70bf23534887866f037e182c32187a100fe020c29f88de82df05bc3fd87a100fe020c44090f510fd05be1e8800f07aa212a0b6c89121ea22520b3c4bf029d018e0b38063001e2f2a0b3c3d300c62f220b0c00f1121053e42a83d3029d057e08f802a82af43d4466414f801e223a090c11d005d018e0318121029e018c09083d310e90486007822b02ae048444883d310b10486099851b1f6a0484017811d10950486041807f21ea1e8c3cc81330a363ed46c58121104d055e44a815587a62172031c8eb11ae04cc28d80590456018c0158839023e3ed20a7c00f1151001619a815b029e19a42f5815b029e03d46748004829f30fc1f5911701e303c41014005826a171c002408b8112022c05c80bb216d042e34e86d907da154c2a88d3d00d6308c62e81ff2391033e34e85b8817b2e5c02ec02517390146045826c808b1a7c3a78401183617642f3833700a2198c334900b00ba2f9c5c480cf0cfe05540228ece80bb306c08585e70e9e100419b866901ce402c66a805d017a33c202ec2e1048a16542c9805c808b19640228ddc828b1a04636414387de0e6c1c4402d805a105a0a0c417005a107209cc1dd213d02ce0599042809314ac0244133876244ca098c44900ae0b82096c909013b02744d0811f131102c605880b521060562086c10d169d04a6007880c824f149c386406d80da2522092c5eb17b1046e00783b682171d3c20083ff0191034e06988d08213026409985a0820b016401741018d16360a07dc1db02ad03d62f3915481df023c55840038c72000a075c41501e900c6185803081c70e742e540e180c62a5445d800d152609844708a8d19d20092031c8bb001a2a4c2c08260801b22ec0068a8f1b8a0382006c063151a003454a80eb0049003645d8261001a204c44d83b121a60f5c4688c55152d018e13080e3058e018c1798a9480c700344008c16801b003454a80eb004a018c54640e1952a03ac01280e1151903ae07182c711764464130400d8dd600340758a8f01c60b1c2bc82611fee029c305848d0caa0c3464140eb8c9e2a5c07182c71176098444d859f0c260efc04c83d7151a40941178c630ca9003607182c704c203ac07182c700561f0c22082611176226c2c691d5045e2a3c31b88f1001a123447e40eb85e62a32071c8bb01c603ac0a28a9481d703ac54680e304c222ec44d8daf152e16cc2d7802f0a5e182c41086ae81d7098401e8a8f01c622ec13087330c520a9c2018a9481c722ec13080e3151a03ac54a803d0e660d8454740eb84c2038c54688bb01cb0c9c399824b2089038e0128a95117608ac3e28a8081c300f413040d38ace184c407881110261efc3e080e280c7005413040538bd60cd41d88cdc80a3115c48e857517cd013e69986b31ab9011e2ab898a8087391471d845d178500ce00783d3005f014c01989571266011c49c8937005e24fc4a180431b6d011e017882d008e02641274047928600bc49f82c70c1e011c4998907126e132c1e78931028a24bc3478935099e06ec1bd4047928200bc49f89430d0e24dc11380438a8a24d2017c9430086013c49c882d0bca00bc34b839f0ae60c6466a8b52805f0b1c0288943008e0b1c49a893712ae1a5c2a2802f1272179466986b7073e167449d8257051a326440a8378808f1a5c01789390bca1adc49980511286011c49b843b126a151412d87950f2e3d443da8c990abe24ec2628571074e19a2021c02f127224cc0288943008e250434386ad120e1fec3cb83d5123e20cc21d8192805f00bc4a080510086250a027c02f00862502023c51b1162250434b8e048087161449989370d7e1104021893b008e24fc2658500808f1a5c02740439b8a011a019c02f128200cc023402f808600bc01240438086250c012832101a5010e03e86a700860382019c0330d2624dc2c18932806718b449f402f805e0514023402f805e24ec35e8046805f0b1c2b48941004a039460b87fb0ff21f447a88033128618640174033858e15a43448f59045e00cc031877108060c347d240e592820b1c2b48025182e)) (q (ReplayFast.packedGroup 6 0x44dc35787fb0ece04a440187b910021e14022802b0996158c0b4847100d20f440aa8a4082532ec4511411b808a046c343868b144d046e202804502c224b408d83d11241046e35787f90ed20cfc1e8837702aa249a075c045045e386c1258a3d02c20f444944049801a003c030824b04a6003400786af01d615cc024810d81c201e40294049801a003c02e80610006092c35380ef0d5e200c3dc802f080a01144ce8049025103ae00686a700ba003c07786af0ff61e5c022802f058e03ac307860d155215c4420843b0eb62672075c6a701de1abc40086eb0ca6033626580e080070184006824b000502c608f808d845219ca001c00d05b215cc8a386a702360114030805d0286271c29980b1019a43244fa85b10006090c04640b18ae6165452e885114320d8c28984b109ae385c13c80eb02b20434058414380c20a44353811b028614cc785414d8496018209cc04520660ecc35540998a460682030c00d001e0174030804505fa10ec8a3809904a6091c29190330ff61e5c0354061801a217c09c805d00c206d440086eb068e003c0a681b10ca505363538b9501dd0186006805d001e04e442f8ad30a461aa43fd87d105b21a9c03080ef0c220f4c39989ff13f2281c153874880c304e442f8ad30a461aa440086eb05b2101403082bf0e660a9c0a682c707a6280c436815513c90536291896d029a183c518897c829b194c26589e280c3101403040f5848e33944678a1a80bb0034022814300ba1abc40187b905b2101400780150bce03d419a84c50252158c0f582470836053420e4129808a093202ec00d0ae61b2400685e7001a442c02e800d219215cc0a1800f0b6204a40b7860b008a2b4c864843b0d5a014c3fd87f90f2e3d440b9416f8ae6442c33383a702dd05ce022825b005637dc65d4129891e4322030c24719ca0934265806080d7096c029405d8ae618940b98e1e801b0034007805c801b0164012880d00d60094006805902ea2f1c5b18c5300a63ee440187b90ff23d443438545225a0d7c36381eb06b604a20c9c7d9030f1514029417580b200340a1817500d600945b18687064e0ebc20b841d00a60f5c2694175804a314a006c02500b229543458175153a01ac550800d2046014a0bac05900d6009455090330ff23d4407083351aae01ac55083ad00a505be144898082cf40cc3fc8f5110021bac343913f19fe35e46c783dd07b6064a0aac68720661fe47a8861510061ee429484cb19ee089c6cd85630c2e152406d818681cb182c309817481a73ba4608845d1de9014e00780d307a60f7c02980151505014e06983d301ca2a241e78a6100a62a1c099851b14e245dc3da80e100920412029c0d307a6039454483d3112e0f3c0298a6081cb16140ce40d387be263c0b3819f13ba03944ea80d31b8a275a069c16f02aa160486989db07ae034a0cfc3df033e009400a89d4833f263c25f8166833b06744c789d500fa059a0cec3d3079e2a0c03e8a60832f003c550419181da3d9a0b6c02b114e03820a8c0ed05f105161a29103078e0f5c0d28dda812300f4399847d09750116048804502da01ac0cb404580d6003c5ce806b008a003c5af809102a201ac00788530b522e82048c6a700d602440a24179851a0a642cc409180d6003c0488a0c82a30544035800f007a28320a8c06b001e2e74035800f110605440b6c139004e1fec0a1917682a301ac3538145801e02f41908a0c8287148c0ce413985b201ae035801500b612fc035819f228e1a7435383ed0b723454369872d1f320d4c120805f051e0ebc7bd837d0289034607c8190818711dc864409f9a1a4322035c09f01a2030c1f683c90d3a01ac4804131968604c2061c0d101860b041978f9f02da0fb434a91c902f2099a068c00f01a200944064129804a2dec0dd40d198361d2a04fc3ed01a2009404f80c30d4e10a40948143037234f4193841b02722d740a841b981a20094634812882870344012812918d203440128129018634f434d86d30c6e3f343fa84290a12027c193841b02722d7427a825f0c622d0c14f40d1818645f41f783870a12050a061c0d101861a6c0dc81bd052a0fb40bc841b0da6080c31b886500b506f663280c28377023c4c9802f009203820dcc28f18c9034606183af18c9030e35385ed01a20e6c1478025001e030c40640d18d4e17b419a90c08047008c19a81b880471794334802301da03446cc8677091e2f9a011cc210bca3354007866311c2008c3ef82a307622832011c5e5036e008c1d881b9801e238450641b78a16176a011c2a300460a920d3c5e70d9219fc33b87f3034e06dc36a83fd1be20cc433480e7113106de3f985e702da32d417f40a18142078c5a541b5804e07f20d9c7f91ea21fec3e88ba116fa233c42940c1a28e03020d8c4cb005501160cf80448353003c4bb8a5e834f18cc69390d4833f15cc5f38fa317d20a2c2b991470d3a111c15d8b52833b14a4015419b9d4609d4788405b8d3a1b6468e83ed00d6154c0d78c8b00b505260c4814880c7018c53c419380c640e20c8c063041504fe031813e831b018c8d4418b80c634aa0c4c0630db5061e0318fda82ef3bac6b18ef682eb437c25d4105845604120b7c1770d7e05bc1da8174830b07840f1886e82f7161450e41778d7e0554316816e82eb003c0ba8adb14e105d6007817702ea) (ReplayFast.packedGroup 6 0x3bb204fcb6708ba34c204bc00f114a11ec3469117083a106426e81ab061a0f5c3f586c4812331445f08ba8811f392c7228461178502266b08d2d0ca235aa042cda302ba38a2035cf030a6a37b202ace170692135a022c00f1a01009e00482628017356c029805500161a740708027012634540858543112601fa005c00b00a6011402d80e080bb32447d7875a80b7016c02a85451b6e000a02dc08500d6016c006808906ce0172044c5451b1e203c3e88090810b0f3c013405b80b6002e00580ee80b70adc327808f0126055c02280b1097e0174347805300de15e4053847500b6203c361854501c101be193806f045e0adc39980030c9e027c11f83be80b7193c047805b008a055c049405b8f42023c02982b70126038429e81a5223e0f14042867f07d61e2447f80c8801300240078a0d04f6002402d4087826a08143c74035801e024a004c235006a179c00780090bd6001405e40499c4e1acc7204035809200d45ec404980921a4c02cc00f013501260078a0d006a19a46fc8c6f07da347468a83391a7a028201aca39006a1a746fc40359aaa003c0438089015e283400781a71439002e049800580b2002c03f800512de14cc1978015012e04d401a8d47092a04c4213848f1d520a34110403580b2000c220805500630f4c008400b802a000c8a9832f075e31a42a38333006a11540f581db013e33a401886650c16188c1578bd3001a002c7d987b50f921cd413480491776110422c802b08b6158a024c32f080a193c15f82a7042a0bb43f182dd05520a4424a902102561d7c18a403198d2151c0ed91530062355201ec03d013d000e00180488163000c072409180060242040c003010101fe001807e813f000c25d409b80060fea04bc003113d024e0018b96811f000c455407d800621da03dc00313d101e60018a0480d7000c536405d8006296a02ac00314f901160018ab48053000c50440278006266a012c0031359004600189ce801b000c0078b87058d002634f83f917ba00a47e6834b0786069c3b9834f035d000e00180150012003c00640038d4e01543958003008a009c1b5802500222fd2001c02706d6000a02ac3d100490116291802706d6009419f868b008a003c1e883cb0d5a1fe43b4837700aa091c672816700ba184202ac0270d161ab4012836b00f6011400180550022325202ac0030ae6003c0298079145a00461d78010804f023c02a80270ff23d443fd87d1008a003c506834b0d7a03d202ac07b011e01f4035805505f901ae047807d004e1fec3cb8523012610ec0354093804a023c03e80930d0e01ec11785230ce6048c08c80270ff602c42b987f90d4e4324061809f051e09e400380971dce3974299409780ce138c21e821703120524379809b05ce01dc5f94093808a003c123408f859e009203ec07d097e06a203ec3cb004901ee012800917e100960078009004a01ec406400d80fa003203dc02500f60d9c006407b801e00245ce4025802a003c01282c70ae6094c04780e10a3e04347dc4025804a023c022805d0bde40cc3fc8f5110021bac3fd87d1004a003c50684050d0e18443078cff1a2644fc6bc80df03aa127c0498a1710be177412880c505860b342fa856f031a066c77f809700f632da062c00f141621f40b34093a06620043758d7919fe037c3e686df0ea6100a012c00f0049023e022800f048e01140048197029a003c047407d897e2e72012c4bf141900260048355004a009c3fd807d06fe45dc443408f86ce2df2004c025004e003c004807d00a601141a58b7d03661a8c13780c507ae2c7445d4009804a0024068832b001e01f404780d3056e32fc5e78c8317a2024c0d682af0461034e1ff869f0591023e0bd80d0801300948ab800f00fa0094047802710021bac3fd87bf01a20adc1a58cbf179e0f1c19082710af63d3c00d8453001215942c4822f05b60c3432a823716f9034603e8390815f0fb41e24049801e012204ccee91dc614d46f4408d8b7630ba034c02f0796155a030c521023e133a024c5c1153d00460018061002201240ca8ab88093004435788010f0a018413b8007051201cc001815b001a012421d859508e611bc7858e2d1d7a1274760818305ce34e40688da68093004403080030092060c55c404980ba018400180110d5e20043c28069098a09dc003828902b601247858da71c5a218c75e8ec1038a03741738d3909ea03e40c5849f1e1d0126024801080d301cc2388ab90306063c286828902b601a41488f0480d309dc003819105223c3c6d38e2d1d7a12a40e480f901b60b9c0c5404985220182008c011001a0184785859510a2303c7f684b10006056c02e84d701ce332c1e882248023000c030822f00ba004409c87fb0ff2200c3b387690f7200ac1e583d30352268419f8049027a05fc89d810080930d6408b819903d6158c26589cc802300341e9801105b2451c1e583d1015e25d2008c061045e003435787fb011a004402480558876026402940498b2e23740bb85750ae2435a008c00d00c216442ca86af10061ee402e840507a6000c09180110092158c26583d1049607b2024c11702b607ac72d8199034613f472f87ad01a6072403883d1099a144402a8487178100460228405002d000e030800f001a1a9c001841304960042001c003080a0184117805d001a0124075824b0236))) (q (q (ReplayFast.packedGroup 6 0x11604083cb008a020407c800f1542026c07a802e8137159c04d80f90a36003c0ad83a514fe2acc22084cb0b0e1eec88a4045810201ac0228009079603e428d800f01c22a9454c811314ee110489487b5025705142b14045810201ac022408180d6003c0778131022e03e407a812b001e037c07c80f5029202d408f8135025202020a4c0df01f2146c00784410292038406284cb012a0174023414981be03e428d811f012904ae06f80f90a36003c01780d10256025201ac0f9001e03d401a40e987a60f2c0744121914a04b41ec812b008e048406f41458a3a1104894840922e5044e07084cb1549044608981110d05017e0268158807b132c0b640038ab600f42358461000501560498cd48063024c02f402b805600c2024c02b00a9011e0158046801b00ac00640038092000a01ec03d0005021e0158086815300ac0544143836e000a08ac02b0229008e01180028283061400141278056049c0014125824a000a013c027000504fe0158b9c827b22e40014139805608da041c02b010504ce015834882633ef4001412b8056155a094c02b1119048e015815282371db400141198056283208bc02b1741043601588bc821700ac441410980562d6a083c857000504160158852820700ac5af41019062000a07ec5d5000503e6899800281eb14c400140f38d32000a077c697000503ae349800281d300ac4cf40e5805626d2071c02b15e9037e01581a881bb00ac4c540db805626da06bc02b15e5034e015820481a300ac4a740cf8056242a065c02b12a90326015894c818f00ac53340c5805629aa05ac02b14c902c60158a6e80f300ac4dd406780562542027c6b3000500ee6b08003005602c4694801d0746013c141828f0bc617a414c8d171a1e2dc403382e70076035c231846900f2353c6a28499105e12f41a4900f1abe34fc02b81d5107e0002058c01d052a3582042c5bf09e22e6203cc003009e11a42318d451ec2353a034c02b110d0196220865c805b00b44c6404d9b82000a00ec0031b8200ac0208d33001e00740344041801e04d200ec02b001e0074606815b040a04d471481691a6500760018e53001e056c0588079010a34cc02680c521763ae40258cc9100e032c05a8137020e138407b8bb51b4601941428291003a20240038e611dca3bc4107899705ce0104210844f027e052203cc003001e02c4714815b017a34cc34b806d009607c40fa8cc90d6e0a14148829700f2001a062c00f016238a40ad8f0102ca05ac6d18d33017b040c09b40b18162001c1428f04816300ac3ee8da302b6300c0ed8edb1c7a03a447b87e51bda03f40e080b121323982058c36f1f1623ea052c0030a36010c359804905ea1174712409b801e00ac1cb409980562df2040c02b0b5501fe1d18002806b00ac0d5803480fb3084001402d80560f3c0d4402b80060ec400184bf00fe033c01681330a3602041d28e530bd200ac04c89cd13e227e44d58a0708821a342b3833f0cea136c029402b819e00b4202802b00fa000c72985e900fe029404d809913d90296067802d080a132c052409b8006026c30980811ca617a4007895b02660e9409a8d331a761df4389841c8137000c01580811ca617a409980cf005a146c00788a5013602545b1402b819e00b45b280030056132c03f802d001e0f4c12989c9087e434a03ec07d0149026e03f80cf165a01f4598409987a600b204bc8ef2079025622084c8812717a400140919ca6000a040c22b000501fe6e2800280fb000c26581330a36110489487b5070500b6001800f01c200b4265822b0d2e364c6e38dc5153a29ec55284410ace1cfc00181330a36003c0d584ec80f72d9c2308d30805b000c007822b02661a5c28d802d22ea371c1d880cf026a01ec50c81d900fa013a03dc0030456003c0998105005a0ec409a80e1019e13e403d905d00fa34dc67d81f1030e267203ec00307623714115809680f7000c34b8dc70762033c09984f9027a146c03d81eb0ac61edc3948171000608ac007807d1e06061c452407d800608ac3be407b9c02000a03cce611fbe3ae2016c003020a0ec4001822b001e04d434b86b7005a372c14b8140805b000c115800f026a04cc0168181074a1df2016c00304561a5c35b8297005901be265843880db057c070406b99ea000a02cc091155e119c05e40118022026201ac00f040a054c09a8cfa806306a4084806c8023155422e80108053178c00140058bd6000e02c80b1006a01641e980310052001400182b700fa0c9c03782dd1fee18e426c8050806300d43a68030800b003c01a806b000a026a035c00f01de0f4c03c4031806201fc34e800f0126026c1e98d1500a60c9c03d85431b1647242908b2880b7118459c8d30807b0bd45de845f17710096035855508c2004677a8deb0a6a3bba006c72301e6031c19d82bf0449002e04f8d2e800700d40028029010201ec0018b8b034a038c008807f001e002c029879f1b15000e03d8035000a0204006803d054e02540068035000a020401e82a70022009401480030ad2014c2a284db028a363c3e5805a807b00a4012868f007a1f5440980c3830e1b0a01ec4331a9a00f400140958e6600d2028c2b707820d441a98aad012a014205ecdfb1e8e14d479f40b1801e002a035c06b1df502be12582e1052a1672053cd591ad214d467c40a1a2d2) (ReplayFast.packedGroup 6 0x360058001001a320c045801100a204cc05490a2801b320c15b87e88017003c08c4007800e00440744007800e000408440078796037c00387650f2a14941e580df176208bc1e991c1087611042ce80da800f0f2c08683d31ea20d540038f51020601e40c38d8e800f1a3c1aa81030272030a001c11f00d100060268003000210ec07e851b001e06940a08f4f000e150c0298d9d0215001e008803901d6013c04285188007003c00080fd0006001c41784f5123a109c8079107212e17241398b4300320ff42838118800f000c07e805301a6003c000843b0a36003400380270096008401880590ce2096c170879b0f86002c09a8d07194a388c1b48e0e801704a48ea8114800f001c000801101d6000c83a803701a6003c09a8265005e0f4c005400d8006034c0078135000209cc2248057012e123c005c01101d6000483a803701a6003c09a801b04ca24640234007891e0002001c001091e014c02a8001088e0e7c001801501d6001c33e867f0ae636e2003c143001e0154069813501d600d401e8b53011e02b405b80b9017620a4091812f0111000e007813501fa03ac27a85bf00262d4c41480a68003003400184d701da01c4093800f026a0004003802b02161104005895b0252341a005d0c912a6002a015c00f026a03f427a84f9008600ac22081290b3a09440468596800f03f40068001001e000c26b80ed024e03ac00381110b7e010c015844100b604a2000c00f0216003c00680fd0006135c038851b01ce04642428001110a219409f8105045e162c029405b820e046202cc00f0215003600680270096008400782e10231004e07e882f0025003607e800d105e13d42df919b009e0164009c42f11f2004c240405980b2014a027c3bb220d011601780418796033a01fc44101bd00060578000807b05e40004039829e000201bc13b000100d61d3800080630a04000402785260002012c287000100861468000803b013c000401b80762ddc2308d52802742bc27a88c6802301fc000400d8002052c02783788017425c25a8026800f05040d74001800200441fc8001002203cc07c910709f20d2c1c540038aa212d484b400180d60044000805f0036000c07c80f5001e002c0038b66801703e407a80408003004409e80f901ea003c09a8000800f00d40b684dd0996305407f801c8003000c0008b67012603e407a800a8003004409e80f901ea003c008804502fa04dc003804b052e024c000800b80160092000c01106d6348c00082391a15002e00d803501f203d4007895b114a05b426e84cb0042043c220802a8007004407980030016435c1a5843080170074233800b002201f400e80f901ea003c09a8035007a34ba005c0f9003a000c27e80f5002203cc0078f611f1a00fc017813107960192001c07301f203d400780030072002c00e89810f5a004c03d400b806e123c048400380e603e407a800f0006118400e800d006205a42478135001500fe03980f901ea003c6e58013043500c6037807301f2123c052400d81f2000c230801d00de117403980f5002203cc00781310166143c01f80770de21bcc38e86ff0062016c00680a51c5e02fc26e8cfa801b004407c800308ba118400e806f01e604c401f80770de61bfc378871d0062016c27c80b30a1e01b40508ee90392019c031800d1d6901b60018461091e007202dc0f901ea003c6ba8da71b3e004c2488cdf0f0e31e201fc07301f22af406a8491014900c603980f901ea00441b5800f2282206c0a380a519f603dc756400380220dac07c800309f23684018806f1c4e035440d8163085900c60088da100e603e407a836b001e00744c087ad01b2004c698805b128d000e0088b49000600fc77c80c1006100fe001802300222d2407c80f5001e00fc75684dd1a6100fe01180710061000e0088b491dea01cc07c80f5001e000c0378e2701023b8401f806d1b620254005403f81f201cc07a800f007e04d404f4095807e0246249806c810301bc71380f901ea003c2a684911a6200fc663406f81f203d400880fb01e1000e77a807301f203d4007801d13021eb42a68d3101a6000c0b6406d998a1174663406788ba329a02fc29102790116008828502790096069800f08f60202010c4cb0c2600743be80b30a1e38ba008c011003703bc098401181f2011401080f51afa13e427e801b004a056483a87ad00a61214008402581f2008407a8d7d09f213f400d8a190f5a014c24480248037008407c81831afa003c05e804b1ee200d400d801d09961d04033401b94323d6c00d805e80cf003c07083cb01c9019606484cb01950086010804581260242010c0f901ea003c022802f00d201140778131004201ac03680670192034406584cb00c901b60078919008b003c022891700da011401080ef026201ac07c851b001e07d40c385610f6a1e5c04d806f15862b3c04a8a56813703e428d800f158a2964568809588824702036c045004203e428d868f07b201b40fa819280db01140078916808b01ac07c851b001e037c02280e301ae01b404a404581be0084077813100d6011408f818701f2146c007803501a604d40378081822a33ea022c0f90a36003c06380c5030e01ba010c045001202040898021006a003c26589168043003c0808009003a026c3be80211231044e07a80f8813700240c88151212d)) (q (ReplayFast.packedGroup 3 0x2c05a8007007e017406e400b8046024c0004007898a049406680c4800744a43da84cb025500060268001001e00bc02080330003003c0008003000d0006000800b0022056c09080068017056c06980e100160dac003815b000200340fa8e330092392c26581aa801b007c07080c50162132c34781871ca1002e00380110139001e00780070002004400980990016028c1ec80c480170004003800f00160b1c070800d02b6034c09a80990c1e34242658d730075004e0ad80110002004c003800f01c2012409a803b099601d40624013800e003c070815b026a034c67e800d83ea07c406e400b8016004400680250105) (q (ReplayFast.packedGroup 2 0xeaa003c04d00060f4c0224005801604fa001c0e1001a001402689570016003400e8087005a01344ab80070882000c081400d800e013401780e103ea034c09a8d07005a001c026802f01c2255c000800900222294096811d02420f343478971024a046c262860b01564452003c11901be013401780e10a42) (ReplayFast.packedGroup 1 0x3c00183cb000a045c06f80030052000400483d302320424092804d002e13140298061019d00160018069000a000c22080070a4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29754 : (runProg 6 (evenMask 217) (s29754,get4 s29754 0) p29754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h84 h93 h100 h102 h107 h110 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s29754 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z805 u78 78),(R Z5052 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1598,(R Z6837 u52 52),Z1598,Z1598⟩,⟨Z2764,Z7398,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4223 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5390 u109 109) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1923 u109 109),Z6912,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z2963 121),(R Z7591 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4714,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),Z5645,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),Z7077,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3375,(R Z7759 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z580,(R Z4933 u78 78),Z580,Z580⟩,⟨Z1375,Z6753,Z1375,Z1375⟩,⟨(R u121 Z2551 121),Z7201,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z5209,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),(R Z6854 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2849,Z7439,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z309 7),Z4295,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1020 84),Z5407,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1987 7),Z6940,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7628 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z459,Z4769,Z459,Z459⟩,⟨(R u84 Z1213 84),(R Z5785 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2255,Z7117,Z2255,Z2255⟩,⟨Z3425,Z7798,Z3425,Z3425⟩⟩,⟨⟨Z597,(R (R Z4956 u78 78) u106 106),Z597,Z597⟩,⟨(R u84 Z1428 84),Z6771,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2629,(R Z7250 u28 28),Z2629,Z2629⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R Z5276 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1726 36),(R Z6872 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2869,Z7470,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z329 71),Z4461,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R Z5467 u106 106),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6987,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z7698,Z3231,Z3231⟩⟩,⟨⟨Z499,Z4797,Z499,Z499⟩,⟨(R u57 Z1251 57),Z6713,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2321 u61 61),Z7145,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3489,(R Z7838 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4990 u78 78),Z705,Z705⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6790,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2652,Z7278,Z2652,Z2652⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R (R Z4095 u78 78) u112 112),Z88,Z88⟩,⟨(R Z938 u20 20),(R Z5344 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1825 36),Z6890,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z7526 u28 28),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4650 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5612 u106 106),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7045,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,(R Z7741 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z550,(R Z4865 u106 106),Z550,Z550⟩,⟨(R (R Z1336 u94 94) u122 122),Z6734,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7165 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3547⟩,⟨⟨(R u71 Z745 71),(R (R Z5036 u78 78) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1577 u29 29),Z6813,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u84 Z2699 84),Z7339,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u112 112),(R Z5056 u78 78),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u30 Z1620 30),(R Z6841 u28 28),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7403,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4254,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5395 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6922 u28 28),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u57 Z3020 57),(R (R Z7595 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4736 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5652,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),Z7081,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3382,(R Z7763 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z584,(R Z4937 u78 78),Z584,Z584⟩,⟨Z1389,Z6758,Z1389,Z1389⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7217 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5237 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6859,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2854,(R Z7448 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z316 7),Z4307,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1044 u29 29),Z5411,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),Z6955,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7644 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z464,Z4781,Z464,Z464⟩,⟨(R u84 Z1220 84),(R Z5837 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u36 Z2259 36),Z7123,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3434,Z7808,Z3434,Z3434⟩⟩,⟨⟨Z621,(R Z4962 u78 78),Z621,Z621⟩,⟨Z1433,(R Z6777 u52 52),Z1433,Z1433⟩,⟨(R Z2634 u52 52),(R Z7256 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4058 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z5308,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6876 u52 52),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2875,Z7479,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4563 u106 106) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1087 30),(R Z5472 u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z2036 36),(R Z6996 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3254,Z7708,Z3254,Z3254⟩⟩,⟨⟨(R Z518 u43 43),(R Z4828 u106 106),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1271 121),Z6718,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2411,(R Z7150 u52 52),Z2411,Z2411⟩,Z3501⟩,⟨⟨(R u7 Z714 7),(R (R Z5016 u78 78) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6796 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2658,Z7289,Z2658,Z2658⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4102 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),Z5348,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1833 36),Z6894,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7532,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4666 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R (R Z5625 u109 109) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7050,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3328,(R Z7745 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z557,(R Z4884 u112 112),Z557,Z557⟩,⟨(R (R Z1340 u94 94) u122 122),Z6739,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u57 Z2512 57),(R Z7170 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3572⟩,⟨⟨(R u71 Z751 71),(R (R Z5040 u78 78) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1581 93),(R Z6819 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u84 Z2707 84),(R Z7354 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z5200 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,(R Z6845 u28 28),Z1640,Z1640⟩,⟨Z2828,Z7412,Z2828,Z2828⟩⟩,⟨⟨(R Z270 u38 38),(R Z4275 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1012 84),(R Z5399 u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1963 102),(R Z6930 u52 52),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3033 57),Z7607,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4744 u78 78) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,(R (R Z5771 u106 106) u112 112),Z1198,Z1198⟩,⟨(R u107 Z2237 107),(R Z7097 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3388,(R (R Z7768 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨Z588,(R (R Z4945 u78 78) u112 112),Z588,Z588⟩,⟨Z1393,(R Z6762 u52 52),Z1393,Z1393⟩,⟨Z2590,Z7223,Z2590,Z2590⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3998,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z871,Z5242,Z871,Z871⟩,⟨(R u65 Z1700 65),Z6863,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2858,Z7454,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z320 71),(R Z4342 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1051 93),Z5415,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),(R Z6969 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3107,Z7669,Z3107,Z3107⟩⟩,⟨⟨(R Z487 u78 78),Z4786,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1224,Z5856,Z1224,Z1224⟩,⟨(R u107 Z2278 107),(R Z7130 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3445,(R Z7815 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z653,(R (R Z4981 u78 78) u106 106),Z653,Z653⟩,⟨(R u84 Z1438 84),Z6782,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2642,Z7267,Z2642,Z2642⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4069 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R Z5317 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1791 u43 43),(R Z6881 u52 52),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2888,(R Z7486 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z337 7),(R Z4578 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,Z5496,Z1103,Z1103⟩,⟨(R Z2054 u38 38),Z7005,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7716 u52 52),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z526 107),Z4833,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6724,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2444 107),Z7154,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3517⟩,⟨⟨(R u7 Z722 7),(R (R Z5020 u78 78) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6804 u52 52),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2662,Z7300,Z2662,Z2662⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4109 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R (R Z5374 u106 106) u109 109),Z969,Z969⟩,⟨(R (R u36 Z1843 36) u52 52),Z6898,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u57 Z2946 57),Z7557,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4682,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5630 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2217 107),Z7060,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3351,(R Z7749 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z569 u28 28),(R Z4921 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1361,Z6743,Z1361,Z1361⟩,⟨(R u121 Z2535 121),Z7183,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨Z771,(R Z5044 u78 78),Z771,Z771⟩,⟨Z1588,Z6824,Z1588,Z1588⟩,⟨Z2735,(R Z7375 u52 52),Z2735,Z2735⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3898 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z5204,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6849,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2836,(R Z7421 u52 52),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R Z4286 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1016 84),Z5403,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1977,Z6935,Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z7613,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z450,(R Z4748 u78 78),Z450,Z450⟩,⟨(R Z1207 u20 20),(R Z5779 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2241 107),Z7106,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3415,Z7778,Z3415,Z3415⟩⟩,⟨⟨Z593,(R Z4949 u78 78),Z593,Z593⟩,⟨Z1424,Z6766,Z1424,Z1424⟩,⟨(R (R Z2608 u118 118) u122 122),Z7241,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4023 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5246,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,(R Z6867 u52 52),Z1706,Z1706⟩,⟨Z2863,Z7464,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z325 71),(R Z4430 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1064 93),Z5438,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2018 71),Z6981,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7692 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4793,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1228,Z5868,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7135 u28 28) u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,(R Z7828 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z4986 u78 78),Z663,Z663⟩,⟨(R u93 Z1484 93),Z6786,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2646,Z7273,Z2646,Z2646⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4083 u78 78) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5324,Z917,Z917⟩,⟨(R u36 Z1819 36),Z6886,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2910,Z7508,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z341 7),(R Z4627 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),Z5508,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z7018,Z2083,Z2083⟩,⟨Z3317,(R Z7734 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z540,(R (R Z4861 u106 106) u112 112),Z540,Z540⟩,⟨(R (R Z1312 u28 28) u58 58),Z6730,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2461,(R Z7161 u52 52),Z2461,Z2461⟩,Z3525⟩,⟨⟨(R u71 Z736 71),(R (R Z5032 u78 78) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1560,Z6809,Z1560,Z1560⟩,⟨Z2693,(R Z7322 u28 28),Z2693,Z2693⟩,Z3809⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4117 u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1000 84),(R Z5378 u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1894 u38 38),(R Z6907 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2956 121),Z7581,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4699,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5635 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2222 107),(R Z7066 u52 52),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3357,(R Z7753 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z576,(R (R Z4929 u78 78) u109 109),Z576,Z576⟩,⟨Z1368,Z6747,Z1368,Z1368⟩,⟨(R u121 Z2544 121),Z7195,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3639⟩,⟨⟨Z780,(R Z5048 u78 78),Z780,Z780⟩,⟨(R u93 Z1592 93),Z6832,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7381 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z5053 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1604,Z6838,Z1604,Z1604⟩,⟨(R (R Z2766 u118 118) u125 125),Z7399,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4234,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1005 84),(R Z5391 u109 109),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 Z1951 102),Z6913,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7592 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5647,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2228 107),Z7078,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3376,(R Z7760 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z581,(R Z4934 u78 78),Z581,Z581⟩,⟨Z1379,(R Z6754 u28 28),Z1379,Z1379⟩,⟨Z2556,Z7208,Z2556,Z2556⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5212 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z6856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2850,(R Z7442 u52 52),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z312 7),Z4298,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1021 84),Z5408,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1990 7),Z6941,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z7632 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z460,Z4771,Z460,Z460⟩,⟨(R u84 Z1215 84),(R Z5787 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u36 Z2256 36),(R Z7118 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3427,Z7799,Z3427,Z3427⟩⟩,⟨⟨Z598,(R (R Z4959 u78 78) u112 112),Z598,Z598⟩,⟨(R u84 Z1429 84),Z6772,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2630,(R Z7252 u28 28),Z2630,Z2630⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4046,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z5296 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1737 u38 38),Z6873,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2872,Z7471,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z330 71),Z4463,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1078 30),(R Z5468 u106 106),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2024,Z6988,Z2024,Z2024⟩,⟨(R (R Z3232 u61 61) u64 64),Z7701,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4798,Z514,Z514⟩,⟨(R u121 Z1265 121),Z6714,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,Z7146,Z2401,Z2401⟩,⟨Z3491,(R Z7844 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5013 u78 78) u106 106) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6791 u52 52),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2655,Z7283,Z2655,Z2655⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4096 u78 78) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z5345 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1827 36),(R Z6891 u28 28),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7527 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4654 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5613 u106 106),Z1129,Z1129⟩,⟨Z2145,Z7046,Z2145,Z2145⟩,⟨Z3325,(R Z7742 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z551,(R Z4866 u106 106),Z551,Z551⟩,⟨(R (R Z1337 u94 94) u122 122),Z6735,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7166,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u71 Z746 71),(R (R Z5037 u78 78) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1578,Z6814,Z1578,Z1578⟩,⟨(R u84 Z2701 84),Z7346,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z810 u78 78) u112 112),Z5193,(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6842 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2825,Z7404,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4255,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5396 u109 109),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1957 102),Z6925,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4738 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R (R Z5766 u106 106) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2234 107),(R Z7085 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3384,(R (R Z7764 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨Z585,(R Z4939 u78 78),Z585,Z585⟩,⟨Z1390,Z6759,Z1390,Z1390⟩,⟨(R (R Z2585 u54 54) u58 58),Z7219,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3986,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5239 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z6860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2855,(R Z7449 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z317 7),Z4308,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,Z5412,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z6961 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7645 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z465,Z4782,Z465,Z465⟩,⟨(R u84 Z1221 84),(R Z5841 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2260 36),Z7124,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3437,(R Z7810 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R Z625 u29 29),(R Z4963 u78 78),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1434 84),Z6778,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2635 u52 52),Z7258,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4059 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5310,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,Z6877,Z1765,Z1765⟩,⟨Z2876,(R Z7481 u52 52),Z2876,Z2876⟩⟩,⟨⟨Z334,(R (R Z4564 u106 106) u112 112),Z334,Z334⟩,⟨Z1088,(R Z5486 u109 109),Z1088,Z1088⟩,⟨(R u36 Z2047 36),(R Z6997 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3255,(R Z7710 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R Z519 u43 43),(R Z4830 u109 109),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6720,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2423 u43 43),Z7151,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R (R Z5017 u78 78) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6797,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2659,(R Z7290 u52 52),Z2659,Z2659⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4103 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),Z5349,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1836 36),Z6895,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u57 Z2939 57),Z7535,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4667 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5626 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u58 58),(R Z7051 u52 52),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3335,(R (R Z7746 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨Z559,(R Z4885 u112 112),Z559,Z559⟩,⟨Z1341,Z6740,Z1341,Z1341⟩,⟨(R u57 Z2516 57),(R Z7172 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3574⟩,⟨⟨Z758,(R (R Z5041 u78 78) u112 112),Z758,Z758⟩,⟨(R u93 Z1582 93),Z6821,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u84 Z2710 84),(R Z7355 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z819 1),(R Z5201 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1649,(R (R Z6846 u28 28) u52 52),Z1649,Z1649⟩,⟨Z2830,(R Z7413 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u102 Z289 102),(R Z4276 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1013 84),(R Z5400 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6931,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u121 Z3045 121),Z7608,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4745 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),(R (R Z5772 u106 106) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2238 107),Z7099,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3390,Z7769,Z3390,Z3390⟩⟩,⟨⟨Z589,(R Z4946 u78 78),Z589,Z589⟩,⟨Z1421,Z6763,Z1421,Z1421⟩,⟨Z2596,Z7233,Z2596,Z2596⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4010 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z873,Z5243,Z873,Z873⟩,⟨(R u65 Z1701 65),Z6864,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2859,(R Z7459 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z321 71),Z4351,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1054 93),Z5416,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),Z6977,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3117,(R Z7688 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4789 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u84 Z1225 84),Z5862,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z7132 u28 28),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3446,(R Z7817 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z654,(R (R Z4983 u78 78) u109 109),Z654,Z654⟩,⟨Z1439,(R Z6783 u28 28),Z1439,Z1439⟩,⟨Z2643,Z7268,Z2643,Z2643⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4070 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z5320 u112 112),Z908,Z908⟩,⟨(R u107 Z1805 107),(R Z6883 u52 52),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7488 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4582 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,Z5502,Z1105,Z1105⟩,⟨(R u102 Z2059 102),Z7009,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7723,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z529 107),Z4834,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6725,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2446 107),(R Z7156 u52 52),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3519⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5029 u78 78) u109 109) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6806,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2663,(R Z7305 u52 52),Z2663,Z2663⟩,Z3805⟩⟩,⟨⟨⟨Z141,(R Z4114 u78 78),Z141,Z141⟩,⟨(R u84 Z997 84),(R (R Z5375 u106 106) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z6899 u52 52),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u57 Z2947 57),(R Z7568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4683,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5632 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2219 107),Z7061,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3352,(R Z7750 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z572 u28 28),(R Z4922 u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1363 u28 28),Z6744,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2538 121),Z7187,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨Z774,(R Z5045 u78 78),Z774,Z774⟩,⟨Z1589,(R Z6829 u28 28),Z1589,Z1589⟩,⟨(R (R Z2740 u54 54) u61 61),Z7377,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5205,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6850,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2837,Z7427,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z305 7),(R Z4288 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),Z5404,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),(R Z6936 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3055 121),Z7614,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z452,(R Z4749 u78 78),Z452,Z452⟩,⟨(R u84 Z1209 84),(R Z5780 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,Z7110,Z2242,Z2242⟩,⟨Z3418,(R Z7780 u52 52),Z3418,Z3418⟩⟩,⟨⟨Z594,(R Z4950 u78 78),Z594,Z594⟩,⟨(R u84 Z1425 84),Z6767,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7243,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R (R Z5270 u106 106) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,Z6868,Z1712,Z1712⟩,⟨Z2864,(R Z7466 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z326 71),(R Z4442 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1067 93),Z5439,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2019 71),(R Z6982 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3121 u122 122),(R Z7693 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4794,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1232,Z5869,Z1232,Z1232⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7136 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,Z7829,Z3470,Z3470⟩⟩,⟨⟨(R u30 Z664 30),(R Z4987 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1485 93),Z6787,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2647,Z7274,Z2647,Z2647⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4084 u78 78) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z928,Z5325,Z928,Z928⟩,⟨(R u36 Z1820 36),Z6887,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2911,Z7515,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z342 7),(R Z4631 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5609 u106 106) u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z7020 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,(R Z7736 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z4862 u106 106),Z546,Z546⟩,⟨Z1317,Z6731,Z1317,Z1317⟩,⟨Z2463,Z7162,Z2463,Z2463⟩,Z3528⟩,⟨⟨(R u71 Z739 71),(R (R Z5033 u78 78) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1571,Z6810,Z1571,Z1571⟩,⟨Z2694,Z7325,Z2694,Z2694⟩,Z3818⟩⟩,⟨⟨⟨Z194,(R Z4119 u78 78),Z194,Z194⟩,⟨(R u84 Z1001 84),(R Z5379 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1897,Z6909,Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z7588 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5636 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2223 107),(R Z7072 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3359,(R Z7754 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z577,(R (R Z4930 u78 78) u112 112),Z577,Z577⟩,⟨Z1370,Z6748,Z1370,Z1370⟩,⟨(R u121 Z2547 121),Z7197,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨Z783,(R Z5049 u78 78),Z783,Z783⟩,⟨(R u93 Z1594 93),Z6833,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2757,(R Z7390 u52 52),Z2757,Z2757⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u78 78) u112 112),(R Z5054 u78 78),(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,⟨Z1606,(R Z6839 u28 28),Z1606,Z1606⟩,⟨(R (R Z2767 u118 118) u125 125),Z7400,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4235,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1006 84),(R Z5393 u109 109),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6916,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z3018,(R Z7593 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4734 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5648,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),Z7079,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3378,(R (R Z7761 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨Z582,(R Z4935 u78 78),Z582,Z582⟩,⟨Z1386,Z6756,Z1386,Z1386⟩,⟨Z2560,Z7210,Z2560,Z2560⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5220,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z6857,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2852,(R Z7445 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z314 7),Z4300,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1022 84),Z5409,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1992 7),(R Z6944 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7636,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z461,(R Z4774 u106 106),Z461,Z461⟩,⟨Z1217,(R Z5788 u106 106),Z1217,Z1217⟩,⟨(R u36 Z2257 36),Z7120,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3428,(R Z7801 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z599,(R Z4960 u78 78),Z599,Z599⟩,⟨(R u84 Z1431 84),Z6773,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2632,(R Z7253 u28 28),Z2632,Z2632⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4055 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,Z5301,Z897,Z897⟩,⟨(R u102 Z1744 102),Z6874,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2873,(R Z7472 u52 52),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4561 u106 106) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R Z5470 u106 106),Z1079,Z1079⟩,⟨Z2030,(R Z6993 u28 28),Z2030,Z2030⟩,⟨(R (R Z3233 u61 61) u64 64),Z7705,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4800,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6715,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2404,Z7147,Z2404,Z2404⟩,⟨Z3498,Z7845,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5014 u78 78) u106 106) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6792,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2656,(R Z7285 u52 52),Z2656,Z2656⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4098 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z5346,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1829 36),Z6892,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7529 u28 28) u52 52),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4655 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5614 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z7048,Z2151,Z2151⟩,⟨Z3326,(R Z7743 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z553,(R Z4867 u106 106),Z553,Z553⟩,⟨(R Z1338 u122 122),Z6737,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2507,(R Z7168 u52 52),Z2507,Z2507⟩,Z3563⟩,⟨⟨(R u71 Z748 71),(R (R Z5038 u78 78) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1579 u29 29),(R Z6816 u52 52),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2703,Z7348,Z2703,Z2703⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z5195,Z811,Z811⟩,⟨Z1637,(R Z6843 u28 28),Z1637,Z1637⟩,⟨Z2826,Z7406,Z2826,Z2826⟩⟩,⟨⟨Z268,Z4262,Z268,Z268⟩,⟨(R u84 Z1010 84),(R Z5397 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6926,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u57 Z3029 57),Z7601,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4741 u78 78) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5768 u106 106) u112 112),Z1182,Z1182⟩,⟨(R u107 Z2235 107),Z7088,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3385,(R Z7765 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z586,(R (R Z4942 u78 78) u106 106),Z586,Z586⟩,⟨Z1391,Z6760,Z1391,Z1391⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7220,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5240 u112 112),Z859,Z859⟩,⟨(R u65 Z1695 65),(R Z6861 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2856,(R (R Z7451 u28 28) u52 52),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z318 71),(R Z4330 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1047 u29 29),Z5413,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1997 7),Z6963,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7650 u28 28) u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z469,Z4783,Z469,Z469⟩,⟨Z1222,(R Z5846 u112 112),Z1222,Z1222⟩,⟨Z2261,(R Z7126 u52 52),Z2261,Z2261⟩,⟨Z3441,(R Z7813 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u93 Z637 93),(R Z4964 u78 78),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1435 84),Z6779,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2637 u52 52),Z7265,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4060 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5312,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1768 36),(R Z6879 u52 52),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2877,Z7483,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z335 7),(R Z4567 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1090 30),(R Z5492 u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z2048 36),(R (R Z6999 u28 28) u52 52),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3256,Z7713,Z3256,Z3256⟩⟩,⟨⟨Z522,(R Z4831 u112 112),Z522,Z522⟩,⟨(R u121 Z1276 121),(R Z6721 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2426 u43 43),Z7152,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R (R Z5018 u78 78) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6801,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2660,Z7293,Z2660,Z2660⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4105 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z5350,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6896,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u57 Z2940 57),Z7547,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4670 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5628 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7056,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3337,(R Z7747 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z561,(R Z4886 u112 112),Z561,Z561⟩,⟨Z1353,Z6741,Z1353,Z1353⟩,⟨(R u57 Z2518 57),Z7180,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3609⟩,⟨⟨Z768,(R Z5042 u78 78),Z768,Z768⟩,⟨(R u93 Z1583 93),Z6822,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2713 u100 100),(R Z7357 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5202,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1653 u94 94),(R Z6847 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2833,Z7416,Z2833,Z2833⟩⟩,⟨⟨(R u102 Z292 102),(R Z4283 u109 109),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1014 84),(R Z5401 u112 112),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6932,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u121 Z3046 121),(R Z7610 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4746 u78 78),Z436,Z436⟩,⟨(R Z1204 u20 20),(R (R Z5773 u106 106) u112 112),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2239 107),Z7100,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3412,Z7772,Z3412,Z3412⟩⟩,⟨⟨Z590,(R Z4947 u78 78),Z590,Z590⟩,⟨(R u84 Z1422 84),Z6764,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2602,Z7234,Z2602,Z2602⟩,Z3707⟩⟩,⟨⟨⟨Z35,(R Z4012 u106 106),Z35,Z35⟩,⟨Z882,Z5244,Z882,Z882⟩,⟨(R u65 Z1703 65),Z6865,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2860,Z7461,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z322 71),Z4355,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,Z5417,Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z6978,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z7689 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4791 u109 109),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u84 Z1226 84),Z5864,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,(R Z7133 u28 28),Z2310,Z2310⟩,⟨Z3449,Z7823,Z3449,Z3449⟩⟩,⟨⟨Z657,(R (R Z4984 u78 78) u112 112),Z657,Z657⟩,⟨(R u84 Z1440 84),Z6784,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2644,(R Z7270 u52 52),Z2644,Z2644⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4071 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5321,Z909,Z909⟩,⟨(R u107 Z1808 107),Z6884,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7491 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4622 u109 109) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,Z5506,Z1108,Z1108⟩,⟨(R u102 Z2072 102),(R Z7014 u52 52),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7727,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),Z4835,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1288,Z6726,Z1288,Z1288⟩,⟨(R (R Z2451 u109 109) u112 112),Z7157,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3521⟩,⟨⟨(R u7 Z725 7),(R (R Z5030 u78 78) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6807,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2664,Z7306,Z2664,Z2664⟩,Z3806⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4115 u78 78),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z998 84),(R Z5376 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7578 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z386,Z4686,Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5633 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2220 107),Z7063,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3353,(R Z7751 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z573,(R Z4924 u78 78),Z573,Z573⟩,⟨(R Z1364 u28 28),Z6745,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),(R Z7192 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨Z777,(R Z5046 u78 78),Z777,Z777⟩,⟨(R u93 Z1590 93),Z6830,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7378,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5206,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6851,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2838,(R Z7432 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z306 7),Z4291,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1018 84),Z5405,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1984 7),Z6938,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7616 u52 52),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z453,(R Z4750 u78 78),Z453,Z453⟩,⟨Z1210,(R Z5782 u106 106),Z1210,Z1210⟩,⟨(R u36 Z2253 36),Z7111,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3422,Z7787,Z3422,Z3422⟩⟩,⟨⟨Z595,(R Z4951 u78 78),Z595,Z595⟩,⟨Z1426,Z6768,Z1426,Z1426⟩,⟨(R (R Z2612 u118 118) u122 122),Z7244,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z888 u20 20),(R Z5274 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1714 36),Z6869,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2865,Z7468,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z327 71),Z4450,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1072,Z5440,Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z6984,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3123 u122 122) u128 128),(R (R Z7695 u28 28) u52 52),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z493,Z4795,Z493,Z493⟩,⟨Z1235,Z5871,Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z7138,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,(R Z7830 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u30 Z669 30),(R Z4988 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1487 93),Z6788,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2649,Z7275,Z2649,Z2649⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4091 u78 78) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z5326,Z932,Z932⟩,⟨(R u36 Z1822 36),Z6888,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2914,Z7518,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z343 7),(R Z4638 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5610 u106 106) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z7032 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3321,(R Z7737 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z4863 u106 106),Z547,Z547⟩,⟨Z1322,Z6732,Z1322,Z1322⟩,⟨Z2472,Z7163,Z2472,Z2472⟩,Z3545⟩,⟨⟨(R u71 Z740 71),(R (R Z5034 u78 78) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1572,Z6811,Z1572,Z1572⟩,⟨(R u84 Z2696 84),Z7327,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4189,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5380 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1900 102),Z6910,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2961 121),(R Z7589 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4703,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5637 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2224 107),Z7073,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3372,(R Z7755 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z578,(R Z4931 u78 78),Z578,Z578⟩,⟨Z1372,Z6749,Z1372,Z1372⟩,⟨(R u121 Z2548 121),Z7198,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨Z784,(R Z5050 u78 78),Z784,Z784⟩,⟨(R u93 Z1595 93),Z6834,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2758,Z7391,Z2758,Z2758⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z808 u78 78) u112 112),(R Z5055 u78 78),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1614,(R Z6840 u28 28),Z1614,Z1614⟩,⟨(R (R Z2769 u118 118) u125 125),Z7402,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4246,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5394 u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1954 102),Z6920,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3019 57),(R Z7594 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4735 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5650,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2232 107),(R Z7080 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3380,(R Z7762 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z583,(R Z4936 u78 78),Z583,Z583⟩,⟨Z1388,Z6757,Z1388,Z1388⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7211,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3975 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5221,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z6858,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2853,(R Z7446 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z315 7),Z4306,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z6949 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7639,Z3071,Z3071⟩⟩,⟨⟨Z462,(R Z4777 u112 112),Z462,Z462⟩,⟨(R u84 Z1219 84),(R Z5826 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2258,Z7121,Z2258,Z2258⟩,⟨Z3430,(R Z7806 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R Z620 u29 29),(R Z4961 u78 78),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1432,Z6774,Z1432,Z1432⟩,⟨Z2633,(R (R Z7255 u28 28) u52 52),Z2633,Z2633⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4057 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5305,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1757 102),Z6875,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2874,Z7474,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4562 u106 106) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R Z5471 u106 106),Z1082,Z1082⟩,⟨(R u36 Z2035 36),(R Z6994 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7707,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4803 u106 106),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1270 121),Z6716,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2409,Z7148,Z2409,Z2409⟩,⟨Z3500,(R Z7846 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5015 u78 78) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6795,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2657,(R Z7288 u52 52),Z2657,Z2657⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4099 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5347,Z943,Z943⟩,⟨(R u36 Z1831 36),Z6893,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2929 u128 128),(R Z7530 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4662 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5615 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7049,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3327,(R Z7744 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z555,(R Z4883 u112 112),Z555,Z555⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6738 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2509 57),Z7169,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩,⟨⟨(R u71 Z749 71),(R (R Z5039 u78 78) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1580 93),Z6818,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u84 Z2705 84),Z7349,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5198 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,(R Z6844 u28 28),Z1638,Z1638⟩,⟨Z2827,(R Z7409 u52 52),Z2827,Z2827⟩⟩,⟨⟨(R Z269 u38 38),Z4263,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1011 84),(R Z5398 u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6927,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u57 Z3031 57),Z7605,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4743 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,(R (R Z5770 u106 106) u112 112),Z1197,Z1197⟩,⟨(R u107 Z2236 107),Z7090,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3386,(R (R Z7766 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z587,(R (R Z4944 u78 78) u109 109),Z587,Z587⟩,⟨Z1392,Z6761,Z1392,Z1392⟩,⟨Z2589,Z7222,Z2589,Z2589⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5241,Z864,Z864⟩,⟨(R u65 Z1698 65),Z6862,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2857,(R Z7452 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z319 71),(R Z4339 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1049 u29 29),Z5414,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2007 71),Z6965,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7668,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z480,Z4784,Z480,Z480⟩,⟨Z1223,(R Z5850 u112 112),Z1223,Z1223⟩,⟨(R u36 Z2262 36),(R Z7129 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3443,Z7814,Z3443,Z3443⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4965 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u84 Z1437 84),Z6780,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2640,Z7266,Z2640,Z2640⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4062 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),Z5314,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1771 36),Z6880,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2878,(R Z7484 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),(R Z4571 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1099 u54 54),Z5494,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u36 Z2049 36),(R Z7000 u28 28),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3257,Z7714,Z3257,Z3257⟩⟩,⟨⟨(R u107 Z523 107),Z4832,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1277 121),Z6723,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2427 u43 43),Z7153,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3506⟩,⟨⟨(R u7 Z720 7),(R (R Z5019 u78 78) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6802,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2661,(R Z7297 u28 28),Z2661,Z2661⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4107 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),Z5351,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6897,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u57 Z2945 57),Z7548,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4675,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5629 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2216 107),(R Z7058 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3341,(R Z7748 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z564,(R Z4887 u112 112),Z564,Z564⟩,⟨Z1358,Z6742,Z1358,Z1358⟩,⟨(R u57 Z2525 57),Z7181,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3611⟩,⟨⟨Z770,(R Z5043 u78 78),Z770,Z770⟩,⟨Z1586,Z6823,Z1586,Z1586⟩,⟨Z2719,Z7370,Z2719,Z2719⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z5203,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6848,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2834,Z7418,Z2834,Z2834⟩⟩,⟨⟨(R Z294 u78 78),(R Z4284 u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1015 84),(R Z5402 u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6933,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7611,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z440,(R Z4747 u78 78),Z440,Z440⟩,⟨(R Z1205 u20 20),(R Z5777 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2240 107),Z7102,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3413,Z7777,Z3413,Z3413⟩⟩,⟨⟨Z591,(R Z4948 u78 78),Z591,Z591⟩,⟨Z1423,Z6765,Z1423,Z1423⟩,⟨(R (R Z2607 u118 118) u122 122),Z7240,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4022 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,Z5245,Z884,Z884⟩,⟨(R u65 Z1704 65),Z6866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2862,Z7463,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z324 71),Z4367,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1058 93),Z5437,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2016 71),(R Z6980 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7690 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4792 u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1227 84),Z5866,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2313,(R Z7134 u28 28),Z2313,Z2313⟩,⟨Z3458,(R Z7825 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u30 Z658 30),(R Z4985 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1443,Z6785,Z1443,Z1443⟩,⟨Z2645,Z7271,Z2645,Z2645⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4082 u78 78) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z5322,Z915,Z915⟩,⟨(R Z1814 u100 100),Z6885,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7505,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4623 u109 109) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z5507,Z1114,Z1114⟩,⟨(R (R Z2081 u100 100) u112 112),Z7017,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7729,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4860 u106 106) u109 109),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u30 Z1305 30),Z6727,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2459,Z7158,Z2459,Z2459⟩,Z3524⟩,⟨⟨(R u71 Z733 71),(R (R Z5031 u78 78) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z6808 u28 28),Z1553,Z1553⟩,⟨Z2665,Z7313,Z2665,Z2665⟩,Z3808⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4116 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),(R Z5377 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1893 u38 38),Z6905,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2955 121),Z7580,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4695,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5634 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2221 107),Z7064,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3355,(R (R Z7752 u28 28) u52 52),Z3355,Z3355⟩⟩,⟨⟨Z574,(R (R Z4927 u78 78) u106 106),Z574,Z574⟩,⟨(R Z1365 u28 28),(R Z6746 u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2542 121),Z7194,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩,⟨⟨Z779,(R Z5047 u78 78),Z779,Z779⟩,⟨(R u93 Z1591 93),Z6831,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7379,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3947 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z5207,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z6852,Z1659,Z1659⟩,⟨Z2848,Z7437,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z308 7),Z4294,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1019 84),Z5406,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1986 7),Z6939,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3057 121),Z7623,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z456,Z4768,Z456,Z456⟩,⟨Z1212,(R Z5783 u106 106),Z1212,Z1212⟩,⟨Z2254,Z7113,Z2254,Z2254⟩,⟨Z3424,Z7791,Z3424,Z3424⟩⟩,⟨⟨Z596,(R Z4953 u78 78),Z596,Z596⟩,⟨Z1427,(R Z6769 u28 28),Z1427,Z1427⟩,⟨Z2613,(R Z7249 u28 28),Z2613,Z2613⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4038,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z5275 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1720,Z6870,Z1720,Z1720⟩,⟨Z2866,Z7469,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z328 71),Z4451,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6985,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3211,(R Z7696 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z496,Z4796,Z496,Z496⟩,⟨(R u57 Z1239 57),Z5872,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7140,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,(R Z7835 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z674 u46 46),(R Z4989 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1490 93),Z6789,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2651,(R Z7276 u52 52),Z2651,Z2651⟩,Z3776⟩⟩,⟨⟨⟨Z87,(R (R Z4093 u78 78) u112 112),Z87,Z87⟩,⟨Z935,(R Z5342 u106 106),Z935,Z935⟩,⟨(R u36 Z1823 36),Z6889,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2923,(R Z7524 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z344 7),(R Z4647 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5611 u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,(R (R Z7739 u28 28) u52 52),Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z4864 u106 106),Z548,Z548⟩,⟨Z1328,Z6733,Z1328,Z1328⟩,⟨(R (R Z2475 u46 46) u64 64),Z7164,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R (R Z5035 u78 78) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1574 u29 29),Z6812,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2697,Z7338,Z2697,Z2697⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4215 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5381 u106 106),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u102 Z1903 102),Z6911,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2962 121),(R Z7590 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4707,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1165 71),Z5639,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2225 107),Z7075,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3373,(R (R Z7757 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨Z579,(R Z4932 u78 78),Z579,Z579⟩,⟨Z1373,Z6752,Z1373,Z1373⟩,⟨(R u121 Z2550 121),(R Z7200 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩,⟨⟨Z801,(R Z5051 u78 78),Z801,Z801⟩,⟨Z1597,Z6835,Z1597,Z1597⟩,⟨Z2761,Z7394,Z2761,Z2761⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29754 ok29754)
