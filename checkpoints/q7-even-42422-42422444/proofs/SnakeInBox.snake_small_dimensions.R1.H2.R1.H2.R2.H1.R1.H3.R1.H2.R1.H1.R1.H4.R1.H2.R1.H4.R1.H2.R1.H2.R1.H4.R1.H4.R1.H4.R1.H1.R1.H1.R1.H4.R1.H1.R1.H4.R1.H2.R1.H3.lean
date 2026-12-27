import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s32240 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8560226109981379395658) (lf 90117)) (node (lf 123708011454617) (lf 8855211860285916020764) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276495052932) (lf 9371954912317672259668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1044961022799544484) (lf 7674584206371291693076) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 828759099600830600) (lf 8486322023603420708908) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966989007) (lf 5903588682303826657288) (lf 14966989007) (lf 14966989007)) (node (lf 131407411962027) (lf 7969876227838769135638) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161207443) (lf 1053947875249963072) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8633941017687197483062) (lf 11879702701) (lf 11879702701)) (node (lf 16577667271) (lf 6272640657369000624136) (lf 16577667271) (lf 16577667271)) (node (lf 132507057660081) (lf 7969876235535350530084) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 8855419045659984740416) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321435) (lf 7305577262904345001996) (lf 15101321435) (lf 15101321435)) (node (lf 3227907) (lf 8781695110963702595632) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 8412580074508629049372) (lf 15235113123) (lf 15235113123)) (node (lf 5436399625) (lf 8412724223781565628506) (lf 5436399625) (lf 5436399625)) (node (lf 135805324288199) (lf 7674701299961603538964) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385055) (lf 774702707851493400) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 981879282807177260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7584096337) (lf 6493920521460625080328) (lf 7584096337) (lf 7584096337)) (node (lf 62129856929895) (lf 891813891624452122) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108525670533) (lf 1080980467862077524) (lf 117108525670533) (lf 117108525670533)) (node (lf 1507476) (lf 8855392018564662329398) (lf 1507476) (lf 1507476)) (node (lf 53332287332377) (lf 7231916385199915925512) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859795) (lf 936849888703545382) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 1008889885857775640) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 9150620994035402981440) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 8560009903114404757516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 972888582535184458) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 8634031075386093895708) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 9371999951612480929882) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 8781587009179482718228) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600842271574581133446) (lf 954857684640038919) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 8265123224305089069100) (lf 130304007577765) (lf 130304007577765)) (node (lf 1745107) (lf 7231799291609604079624) (lf 1745107) (lf 1745107)) (node (lf 132507192058063) (lf 7305703374689027883040) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 1035953267681312868) (lf 1253401) (lf 1253401)) (node (lf 1107989974287311014) (lf 9150611981338590085174) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1794139) (lf 7305766411889671651336) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 8560262118987189125158) (lf 2023655) (lf 2023655))) (node (node (lf 2080595991) (lf 8634058094784834912280) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 1117012562409111628) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764496) (lf 7305793435686459179020) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424537) (lf 8191327250706466537534) (lf 3424537) (lf 3424537)))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 9371972895929856196636) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920104516) (lf 9371981942711529554020) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175145189) (lf 7305658333195195957270) (lf 16175145189) (lf 16175145189))) (node (node (lf 10805715081) (lf 1053942377691824182) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 8634112148975479734316) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 7231844327605877866504) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 7674737335355692335136) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462613) (lf 8633778871607937433624) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515673) (lf 1053947873035124800) (lf 1515673) (lf 1515673)) (node (lf 999919527894007962) (lf 8781541966586139164680) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2089087) (lf 936849889374634032) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793625) (lf 9150620972045170425880) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 1117021358502264908) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7231799298206673846292) (lf 15772442819) (lf 15772442819)) (node (lf 3162411) (lf 8560289157077627813956) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 8560289163674697580624) (lf 155659)) (node (lf 8265006124671624773784) (lf 819740899189112860) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6912860231) (lf 9150611997831264501844) (lf 6912860231) (lf 6912860231)) (node (lf 61029942616135) (lf 8781397857995132813332) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936280432230536) (lf 9371765739143089799212) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16040714443) (lf 828739306377019400) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458690218) (lf 7674737329858134196246) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 46731190542357) (lf 116557292929100) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 954863182198439990) (lf 12953460909) (lf 12953460909)) (node (lf 14967005335) (lf 7305658325498614562824) (lf 14967005335) (lf 14967005335)) (node (lf 1085498367919390896) (lf 8191246171619522560036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10537361555) (lf 9150404799263056248856) (lf 10537361555) (lf 10537361555)) (node (lf 69823216672799) (lf 8486511185782886891584) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114603743) (lf 6051207673089068548108) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 891820490707484740) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 1315106069726666786) (lf 9150449837458353291292) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 5973352517) (lf 9150593986731289870426) (lf 5973352517) (lf 5973352517)) (node (lf 127008828350631) (lf 7969876226739257507860) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302673) (lf 954846692946640920) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 1053936877918847020) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 7305577260705321746440) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826572574823) (lf 7674737332057157451802) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 1035947770123173978) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8412697182392592056374) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 7969786148149640167432) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 7969876236634862157862) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682645) (lf 1116976278525280280) (lf 121506840682645) (lf 121506840682645)) (node (lf 9371810785588483047582) (lf 9371999937318829768768) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457250336) (lf 6494019602851450667020) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293455) (lf 1044949475108126800) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 8412697168098940895260) (lf 30239724199971) (lf 30239724199971)) (node (lf 99739700883462732043010058) (lf 8634103170363527299168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161895) (lf 8560289130689348747284) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288473613) (lf 981879282806915083) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 8855419034664868462636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794259) (lf 7969669054559328321544) (lf 1794259) (lf 1794259)) (node (lf 140203773485287) (lf 936849888300892192) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143619768329) (lf 1080990363466727526) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526455) (lf 9150620988537844842550) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275482) (lf 7305793433487435923464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1693419988264484952) (lf 8560081977201117233194) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375596055) (lf 8486511163792654336024) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 1117015860944044108) (lf 5570617411) (lf 5570617411)) (node (lf 1013430876934635680) (lf 7453376395475658784780) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 7969885260326791331908) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 9371981903129110954012) (lf 12416589991) (lf 12416589991)) (node (lf 5436465227) (lf 9150666049822886068324) (lf 5436465227) (lf 5436465227)) (node (lf 1925227) (lf 7969759134248457289750) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 105562176585792) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 8855491092258906521644) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 7969714090555602108424) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662138960) (lf 7969903254934091546656) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88520954912905) (lf 6715389545532692463640) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688377) (lf 8043735284817523802176) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 8781559980984648679432) (lf 15101305045) (lf 15101305045)) (node (lf 1720444884563509310) (lf 7674728336952530599984) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 53328528744465) (lf 9150666008041444212760) (lf 53328528744465) (lf 53328528744465)) (node (lf 5704884293) (lf 1144050653250650188) (lf 5704884293) (lf 5704884293)) (node (lf 1603338648727339076) (lf 7969669061156398088212) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3178801) (lf 8191264204709729747014) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 8412535038512355262492) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 9150621005030519259220) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 828759098391920660) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 83571943604235) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8265006130714777223212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 7969624018563054534664) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 7969903249436533407766) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537312403) (lf 136348502523980) (lf 10537312403) (lf 10537312403)) (node (lf 12953460881) (lf 1080963973643862070) (lf 12953460881) (lf 12953460881)) (node (lf 999917878626533526) (lf 8781397851398063046664) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 974931) (lf 8191291207615796346916) (lf 974931) (lf 974931))) (node (node (lf 8043492070650799079562) (lf 8265006119719660945432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 7305586270103599759372) (lf 14967070927) (lf 14967070927)) (node (lf 3211529) (lf 1044942878038360132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 1026906483658948636) (lf 15369281699) (lf 15369281699)) (node (lf 5973254153) (lf 8855464095949909688410) (lf 5973254153) (lf 5973254153)) (node (lf 135805189808295) (lf 7674737328758622568468) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 1035911486239457304) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 8043735273822407524396) (lf 3288703013) (lf 3288703013)) (node (lf 123159329751184) (lf 8191020976244990836744) (lf 123159329751184) (lf 123159329751184)) (node (lf 69826438324271) (lf 7969732118148251156512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256524826167014998022) (lf 1144034161180262490) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 65424633159703) (lf 9150566945342316298294) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 882806691161735176) (lf 15101272277) (lf 15101272277)) (node (lf 7986798647) (lf 7453376409769309945894) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489084564) (lf 8412670144302153367576) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356162593) (lf 1026937269984591948) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 7231916387398939181068) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227925) (lf 7674728344649111994430) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 8634085118581622439964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 9150621011627589025888) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032805) (lf 7305631311597431685142) (lf 8121032805) (lf 8121032805))) (node (node (lf 5435957257) (lf 1116987274648551468) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 8634085127377715462188) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 7231817306008113594376) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452495) (lf 7674701306558673305632) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 48929945329673) (lf 6346382606463792283672) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526455) (lf 9371999931821271629878) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350171) (lf 8191237149027105013768) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905775325369) (lf 7305793452179133595690) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966595743) (lf 9371954879332323426328) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1080989262411497548) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7674755338759085572108) (lf 7181492323) (lf 7181492323)) (node (lf 3227941) (lf 7969903274725300846660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9731907717) (lf 3375481) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 9372026939125384740892) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 9150666050922397696102) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545428901930) (lf 882806692101259286) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3422724115) (lf 981890280943468608) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 9372026947921477763116) (lf 16040583343) (lf 16040583343)) (node (lf 972894631594852500) (lf 6493992579054663139336) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507192107241) (lf 8560262115688654241824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119307280490633) (lf 8043555118842196099096) (lf 119307280490633) (lf 119307280490633)) (node (lf 1556650) (lf 8634031095177303195712) (lf 1556650) (lf 1556650)) (node (lf 1826911) (lf 8781587002582412951560) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 7674737344151785357360) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123705863954589) (lf 7084324429206577840156) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 8634058127770183745620) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132963) (lf 7305604288900155785236) (lf 130307766132963) (lf 130307766132963)) (node (lf 3359031) (lf 8560226107782356140102) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 9150404801462079504412) (lf 6644097059) (lf 6644097059)) (node (lf 7047012421) (lf 9371999948313946046548) (lf 7047012421) (lf 7047012421)) (node (lf 131407277777123) (lf 7969786154746709934100) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 774698310208405636) (lf 123154362793995) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15772000427) (lf 8855301941074556616748) (lf 15772000427) (lf 15772000427)) (node (lf 6510223437) (lf 5903624711100845686792) (lf 6510223437) (lf 6510223437)) (node (lf 16175177901) (lf 8560262110191096102934) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525703317) (lf 1035944471588290644) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 8265096208204882935862) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568218308758) (lf 7674611221371986198536) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 679987) (lf 7305676356389798494246) (lf 679987) (lf 679987))) (node (node (lf 15944730714125) (lf 8855301930079440338968) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 9150611986836148224064) (lf 106115691372703) (lf 106115691372703)) (node (lf 9371954918371161129118) (lf 7453178237092054122508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178765) (lf 999907981276201030) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 1144000075715411996) (lf 11611185285) (lf 11611185285)) (node (lf 7047094281) (lf 9150621008329054142554) (lf 7047094281) (lf 7047094281)) (node (lf 9076843046387410583718) (lf 7969903248337021779988) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695879) (lf 1143997877296545816) (lf 1695879) (lf 1695879)) (node (lf 130304007577771) (lf 8634031084182186917932) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 6272568599774962565128) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 8560036935707285307424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282175639) (lf 1053965467167572064) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 9150593966940080570422) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272217) (lf 999900281473581064) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 7674755353052736733222) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 9150539907251877609496) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 1117009263874179148) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961617) (lf 882806691430170636) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 8560181067388035842110) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 8486529180390187106332) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 9372063005305799114848) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257893) (lf 6493992586751244533782) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 8634103141776224976940) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 6051252706886319079432) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8855513644349823500462) (lf 7674728328156437577760) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330573015638421454856) (lf 7822122132363240767512) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711622839) (lf 981890277923455040) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867210) (lf 7674737322161552801800) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 136905708208312) (lf 8781623050071129653290) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12819095703) (lf 9150611964845915668504) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1080990361923141708) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 8781695091172493295628) (lf 15369789603) (lf 15369789603)) (node (lf 3227943) (lf 8560226106682844512324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 221195) (lf 3473785) (lf 221195) (lf 221195)) (node (lf 15637717129) (lf 7822239236948668891180) (lf 15637717129) (lf 15637717129)) (node (lf 7449731143) (lf 9372063014101892137072) (lf 7449731143) (lf 7449731143)) (node (lf 131407546245291) (lf 1044936278686892054) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10134659219) (lf 1026926274868150283) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 8043645207327418089526) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564352151) (lf 7674584199774221926408) (lf 14564352151) (lf 14564352151)) (node (lf 132507192074417) (lf 891813892295540772) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6789122479188201341064) (lf 8633850929201975492632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 532525) (lf 8265123235300205346880) (lf 532525) (lf 532525)) (node (lf 69825498701903) (lf 8560289124092278980616) (lf 69825498701903) (lf 69825498701903)) (node (lf 140203706269886) (lf 7969903263730184568880) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 123705863938193) (lf 8264916049926136627228) (lf 123705863938193) (lf 123705863938193)) (node (lf 125358554259650) (lf 8486511196778003169364) (lf 125358554259650) (lf 125358554259650)) (node (lf 128108474179749) (lf 7674566191972782178324) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 8781623065464292442182) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8191327260602071187536) (lf 155653)) (node (lf 123708011454609) (lf 9150359765465805717532) (lf 123708011454609) (lf 123708011454609)) (node (lf 125358554259588) (lf 8486529211176512684116) (lf 125358554259588) (lf 125358554259588)) (node (lf 1062975421309026468) (lf 7231871355800711905300) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 1044936280432230564) (lf 8633895976193365557292) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16040730831) (lf 6051162634893771505672) (lf 16040730831) (lf 16040730831)) (node (lf 131407411765419) (lf 8191237156723686408214) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 1116998268757737479) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 8855301946572114755638) (lf 12953460911) (lf 12953460911)) (node (lf 14564253847) (lf 6494001586253917896712) (lf 14564253847) (lf 14564253847)) (node (lf 132506789224625) (lf 8560172045895129923620) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10404098780955983101962) (lf 7822239225953552613400) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356211743) (lf 9150566950839874437184) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195727) (lf 7453151215494289850380) (lf 123710025195727) (lf 123710025195727)) (node (lf 3252619) (lf 891817192172601406) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 1017906985415508131) (lf 8486367050803601473564) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 7047159879) (lf 8486511200076538052698) (lf 7047159879) (lf 7047159879)) (node (lf 128108608413863) (lf 8560145015501272629268) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 819738704125280280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 1008900880974053420) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 828743704423596040) (lf 6510223377) (lf 6510223377)) (node (lf 69826572574827) (lf 7305793443383040573466) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 14295474325) (lf 14295474325)) (node (lf 12349374612) (lf 9150539923744552026166) (lf 12349374612) (lf 12349374612)) (node (lf 8120901717) (lf 7305703361494888349704) (lf 8120901717) (lf 8120901717)) (node (lf 16510632146) (lf 972878685722574886) (lf 16510632146) (lf 16510632146))) (node (node (lf 121506572230805) (lf 1026904284635693080) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325175) (lf 9371981922920320254016) (lf 17114325175) (lf 17114325175)) (node (lf 53332287299617) (lf 8560027917512914272268) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 1044946176573243466) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 8855392004271011168284) (lf 15369347237) (lf 15369347237)) (node (lf 58829174317131) (lf 9372026973210245202010) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500755045) (lf 8191327227616722354196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 954857688062918700) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 8412697176895033917484) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 7305586267904576503816) (lf 14698586323) (lf 14698586323)) (node (lf 132507192058031) (lf 7969786161343779700768) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768341) (lf 1053967666190827620) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974287310998) (lf 9371972910223507357750) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 52232909905995) (lf 7674701293364533772296) (lf 52232909905995) (lf 52232909905995)) (node (lf 16577781943) (lf 8781695105466144456742) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112411) (lf 9150566928849641881624) (lf 4228112411) (lf 4228112411)) (node (lf 106115221553312) (lf 1144034160575987788) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976714764448) (lf 7674728317161321299980) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490073) (lf 8781695118660283990078) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 8634112140179386712092) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920104460) (lf 8855491123045232099428) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712016101) (lf 7674593214670058078230) (lf 16712016101) (lf 16712016101))) (node (node (lf 14026940553) (lf 1080963975187660854) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 8855473077860397006892) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 7305631303900850290696) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856913489) (lf 7969885240535582031904) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280507029) (lf 8855139800492854706200) (lf 119307280507029) (lf 119307280507029)) (node (lf 2039993) (lf 1080969471202000960) (lf 2039993) (lf 2039993)) (node (lf 15101305051) (lf 7674755336560062316552) (lf 15101305051) (lf 15101305051)) (node (lf 69826438225983) (lf 972878686393663536) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 35736342732825) (lf 9371981900930087698456) (lf 35736342732825) (lf 35736342732825)) (node (lf 5167947843) (lf 1144042956669141068) (lf 5167947843) (lf 5167947843)) (node (lf 15772442787) (lf 7305586274501646270484) (lf 15772442787) (lf 15772442787)) (node (lf 3195179) (lf 8781695121958818873412) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 8781695128555888640080) (lf 286731)) (node (lf 8265006124671624773776) (lf 7822239228152575868956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106338197510) (lf 9371972926716181774420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 7305676346494193844244) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044936280432214152) (lf 864785691555921964) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14966972615) (lf 7231754255613330292744) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458493610) (lf 7969885235038023893014) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182728842672787832836) (lf 123154362794060) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879686289) (lf 981884780365316150) (lf 11879686289) (lf 11879686289)) (node (lf 16577716423) (lf 7674593206973476683784) (lf 16577716423) (lf 16577716423)) (node (lf 1085498367650955440) (lf 8560181053094384680996) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14698127515) (lf 864774696439644184) (lf 14698127515) (lf 14698127515)) (node (lf 11732696719620923834398) (lf 8634085138372831739968) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321375) (lf 6272568601973985820684) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 909834889216999492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 9371810766343270563868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047094341) (lf 9371954915616207143002) (lf 7047094341) (lf 7047094341)) (node (lf 135805726941383) (lf 8191237155624174780436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433745) (lf 981868290710913048) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 1080958476085723180) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353743) (lf 7453151213295266594824) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856897071) (lf 7969885237237047148570) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 30238247673875) (lf 1053962168632688730) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307680295) (lf 8486484158687564480566) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 8560081958509419560968) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 8191237165519779430438) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 1143997876692156440) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 7231889365801174908940) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326223) (lf 1044953873154637912) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 8634058096983858167836) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 8855464099248444571744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 8781695095570539806740) (lf 8121032807) (lf 8121032807))) (node (node (lf 5435957261) (lf 1008900883591462956) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 9150566939844758159404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 8559964864919107715080) (lf 1728707) (lf 1728707)) (node (lf 131407411994831) (lf 972878685319921696) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48930482233367) (lf 1117019160485757030) (lf 48930482233367) (lf 48930482233367)) (node (lf 1515703) (lf 9371981917422762115126) (lf 1515703) (lf 1515703)) (node (lf 1558297154224209946) (lf 7453367386077380771848) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 206716307161192) (lf 882806693443436586) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805829787) (lf 8634085116382599184408) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 1144037459110920268) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 7674737324360576057356) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 8191246189211708604484) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1677795333) (lf 3359091) (lf 1677795333) (lf 1677795333)) (node (lf 12416508041) (lf 8855491083462813499420) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 9372026978707803340900) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 7305703369191469744150) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7674638256168252833928) (lf 954868679756480519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 9150638997438796218412) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 8191075019440519381000) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662138928) (lf 7969930276531855818784) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 101715631349909) (lf 7084324427007554584600) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184537) (lf 8265096213702441074752) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304989) (lf 7969930263337716285448) (lf 15101304989) (lf 15101304989)) (node (lf 1720444884026638398) (lf 7969876242132420296752) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 53330676293657) (lf 9372026936926361485336) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778626117) (lf 8265123246295321624660) (lf 6778626117) (lf 6778626117)) (node (lf 1603338648727339044) (lf 8191029990041315360788) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211569) (lf 8560199086184591867974) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8486322014807327686684) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 9371981933915436531796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 65427854647335) (lf 7231916391796985692180) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293049477) (lf 85770966892555) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783114616842) (lf 8412580083304722071596) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6510223439) (lf 8559919828922833928200) (lf 6510223439) (lf 6510223439)) (node (lf 15906726117) (lf 7969930271034297679894) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108525670547) (lf 981901276059746388) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174817457) (lf 1116992771199696950) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568621060246) (lf 6494019600652427411464) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 974899) (lf 8560262117887677497380) (lf 974899) (lf 974899))) (node (node (lf 1286173) (lf 8412580072309605793816) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 8486529200181396406336) (lf 12953575583) (lf 12953575583)) (node (lf 17114587355) (lf 7674521151578461880332) (lf 17114587355) (lf 17114587355)) (node (lf 3227913) (lf 1071964475802632260) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1053928081825824796) (lf 125905692565667) (lf 125905692565667)) (node (lf 7046995977) (lf 9150612001129799385178) (lf 7046995977) (lf 7046995977)) (node (lf 9076870068535266394310) (lf 7969885233938512265236) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695883) (lf 1053925884748972056) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 8265096202707324796972) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955422773392) (lf 8559955857719852957704) (lf 131955422773392) (lf 131955422773392)) (node (lf 110620845065368920025317422) (lf 7231871362397781671968) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10256632915856673923078) (lf 1144034161448697946) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437260579116744491030) (lf 9371927874227233570870) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885013) (lf 891813890416492552) (lf 16711885013) (lf 16711885013)) (node (lf 17114800375) (lf 7674737338654227218470) (lf 17114800375) (lf 17114800375))) (node (node (lf 990879889489084556) (lf 8486457120597125791768) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362477601) (lf 1035944469373550668) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179345) (lf 7305703363693911605260) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293461) (lf 8560172060188781084734) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 8855446047466539712540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053955576127045770) (lf 9150639026026098540640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121098345) (lf 7969714098252183502870) (lf 8121098345) (lf 8121098345))) (node (node (lf 3288604689) (lf 100064618446902) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 9150593961442522431532) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 7305604282303086018568) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 7969849211738563002400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48930482233353) (lf 6715317487938654404632) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719513) (lf 9150666024534118629430) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733373595) (lf 8560172030501967134728) (lf 121510733373595) (lf 121510733373595)) (node (lf 136904835801273) (lf 7674728333653995716650) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579287) (lf 8486529178191163850776) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1117018059967332428) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 8781559983183671934988) (lf 15504023779) (lf 15504023779)) (node (lf 3309861) (lf 8560199085085080240196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10268844169) (lf 3408249) (lf 10268844169) (lf 10268844169)) (node (lf 15637815461) (lf 9372062967922403770396) (lf 15637815461) (lf 15637815461)) (node (lf 6375989323) (lf 9372063008604333998182) (lf 6375989323) (lf 6375989323)) (node (lf 1630361895557480490) (lf 891813891356016662) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1812127763) (lf 1008911878707740736) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 9372062976718496792620) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 7010501413119470108680) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107217) (lf 8781695102167609573408) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428007061) (lf 8264916047727113371672) (lf 119309428007061) (lf 119309428007061)) (node (lf 1556634) (lf 8855392024062220468288) (lf 1556634) (lf 1556634)) (node (lf 53332690034767) (lf 8191327221019652587528) (lf 53332690034767) (lf 53332690034767)) (node (lf 140204243271902) (lf 7969885249331675054128) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 123705863954585) (lf 774704902915325980) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042021381) (lf 9150566961834990714964) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425541) (lf 828750302298767380) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 8781587036667273412678) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 864776895462899740) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 9150666041026793046100) (lf 4765294601) (lf 4765294601)) (node (lf 128108608643271) (lf 891813891221798932) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 774704907278172292) (lf 125353386082315) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745452195) (lf 9150449846254446313516) (lf 11745452195) (lf 11745452195)) (node (lf 7583965261) (lf 6051198663690790535176) (lf 7583965261) (lf 7583965261)) (node (lf 15906676909) (lf 8781623039076013375510) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268876933) (lf 1053958868151468039) (lf 10268876933) (lf 10268876933)) (node (lf 3691405347) (lf 8412670160794827784246) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 7969759126551875895304) (lf 1777753) (lf 1777753)) (node (lf 1666396739890462770) (lf 7969759143044550311974) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888187405) (lf 9150449835259330035736) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117047) (lf 9371972915721065496640) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 6272613637970259607564) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 1044943977549987910) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 8265096193911231774748) (lf 15369347237) (lf 15369347237)) (node (lf 7047159817) (lf 9371981937213971415130) (lf 7047159817) (lf 7047159817)) (node (lf 9076870068535266164902) (lf 7969930269934786052116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433759) (lf 774704907143184412) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 8855392013067104190508) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090831) (lf 7305676353091263610912) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546515) (lf 1080987064931844192) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 8486529194683838267446) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711884953) (lf 1044936277747367944) (lf 16711884953) (lf 16711884953)) (node (lf 17114783975) (lf 7969903258232626429990) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846487) (lf 9371900836136794882072) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 1144030862041055308) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961569) (lf 891813890684928012) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 7969930293024530235454) (lf 3277079) (lf 3277079)))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 8634103132980131954716) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 8634112179761805312100) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803303) (lf 7305649325995941199894) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 1008906381149601846) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 8855464070661142249516) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 6493974564656153624584) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9372026984762365821102) (lf 7969876233336327274528) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330573015638421438472) (lf 8264843990133075312664) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581241) (lf 1008911876090331200) (lf 1581241) (lf 1581241)) (node (lf 999920078253867162) (lf 7969885227341442498568) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 136904768684216) (lf 8781695107665167712298) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 14966579351) (lf 9371972893730832941080) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1117019159478976588) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 6272568606372032331796) (lf 15772475619) (lf 15772475619)) (node (lf 3260711) (lf 8191327254005001420868) (lf 3260711) (lf 3260711)))) (node (node (node (lf 352267) (lf 3506553) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 8043600165833586163756) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 5460866824533992112136) (lf 7449862223) (lf 7449862223)) (node (lf 130307900334251) (lf 8560145016600784257046) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 10403094675) (lf 1026926277485690944) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 8265006136212335362102) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967054535) (lf 7969732104954111623176) (lf 14967054535) (lf 14967054535)) (node (lf 132507191877809) (lf 936849888569327652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969714099905612644488) (lf 8855211858086892765208) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532509) (lf 8412697187890150195264) (lf 532509) (lf 532509)) (node (lf 69825498701855) (lf 8781695088973470040072) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148553160883421374) (lf 7969930285327948841008) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123708011454621) (lf 8412490002516081475612) (lf 123708011454621) (lf 123708011454621)) (node (lf 116561454579844) (lf 8634085149367948017748) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307497435301) (lf 7969714097152671875092) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440961) (lf 8560289158177139441734) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8560262142076933308496) (lf 286725)) (node (lf 7084274890716363292816) (lf 9371720694350722990108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1630279) (lf 8634103163766457532500) (lf 1630279) (lf 1630279)) (node (lf 1062977070777794724) (lf 7305658332095684329492) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 1044931881714614408) (lf 8855256905078282829868) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893198023) (lf 6272523563778688778248) (lf 13893198023) (lf 13893198023)) (node (lf 129207851638955) (lf 8560172038198548529174) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 945840594210685075) (lf 1116998269764829248) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16174686383) (lf 9150449851752004452406) (lf 16174686383) (lf 16174686383)) (node (lf 16577667223) (lf 828753600028393480) (lf 16577667223) (lf 16577667223)) (node (lf 1085498367919587536) (lf 7674737337554715590692) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85232590831888008332066826) (lf 8412535036313332006936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 9371927879724791709760) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 7674512144379207122956) (lf 140202833862875) (lf 140202833862875)) (node (lf 3318163) (lf 972881985465417790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 8633941003393546321948) (lf 1351717) (lf 1351717)) (node (lf 5973270537) (lf 8634085152666482901082) (lf 5973270537) (lf 5973270537)) (node (lf 131407143526599) (lf 7305793440084505690132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187979) (lf 864774700399067160) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 1026915279751970860) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 7010429355525432049672) (lf 7583965201) (lf 7583965201)) (node (lf 62129856929871) (lf 7674728324857902694426) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408773) (lf 1144030862645379156) (lf 14295408773) (lf 14295408773)) (node (lf 1343636) (lf 9371900852629469298742) (lf 1343636) (lf 1343636)) (node (lf 5973385241) (lf 7453277314084833198088) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 7305793449980110340134) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230797) (lf 1035911484024651800) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 8855491103254022799424) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 7231871351402665394188) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244303) (lf 972891881070067792) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 9150539909450900865052) (lf 15369281669) (lf 15369281669)) (node (lf 58829040083011) (lf 9372063002007264231514) (lf 58829040083011) (lf 58829040083011)) (node (lf 7047274597) (lf 8560262109091584475156) (lf 7047274597) (lf 7047274597))) (node (node (lf 1140957193) (lf 981879282806915079) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8486484153190006341676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 7453160220494521352200) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735759) (lf 882806692772347936) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13745439023113) (lf 1117018060974129252) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986675685179542) (lf 8634112154473037873206) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909840411) (lf 7969849198544423469064) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023607) (lf 7305703380186586021930) (lf 2023607) (lf 2023607))) (node (node (lf 6375596059) (lf 9371927857734559154200) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1026943867054456908) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 7969876222341210996748) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195163) (lf 7453376426261984362564) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 8855473069064303984668) (lf 11208532105) (lf 11208532105)) (node (lf 1495237412451287052) (lf 9150639028225121796196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712081641) (lf 8560036930209727168534) (lf 16712081641) (lf 16712081641))) (node (node (lf 11879587985) (lf 1080963975456096310) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 9150620983040286703660) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 7453205256490795139080) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856913457) (lf 8191246169420499304480) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715631349911) (lf 9150287705672744402968) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622809) (lf 1116998268757835840) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 7969903241739952013320) (lf 14832853205) (lf 14832853205)) (node (lf 1720444884563640414) (lf 7305766433879904206896) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 53328528777241) (lf 9150638986443679940632) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704818755) (lf 1117024657037197388) (lf 5704818755) (lf 5704818755)) (node (lf 8634112179769926238370) (lf 7453160227091591118868) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244331) (lf 7674755370644922777670) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 8781695132953935151192) (lf 548875)) (node (lf 8265006124671624741008) (lf 8043600157037493141532) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165251) (lf 8634112170965712289876) (lf 13893165251) (lf 13893165251)) (node (lf 57731273252903) (lf 7674611227969055965204) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 7305541231908302716936) (lf 16040714439) (lf 16040714439)) (node (lf 1062978719843958954) (lf 8191246163922941165590) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 83418980732527781374738436) (lf 125353386082380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686381) (lf 1035927976699068470) (lf 16174686381) (lf 16174686381)) (node (lf 16577519767) (lf 7969741112153366380552) (lf 16577519767) (lf 16577519767)) (node (lf 1085497268139327664) (lf 7674755351953225105444) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14698143899) (lf 7822284261949826400280) (lf 14698143899) (lf 14698143899)) (node (lf 96114251527134608588390430) (lf 8855446067257749012544) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862863) (lf 6493929530858903093260) (lf 140202833862863) (lf 140202833862863)) (node (lf 3547567) (lf 936856486981271620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 1315106069256880132) (lf 954848888547278876) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436383241) (lf 8486529214475047567450) (lf 5436383241) (lf 5436383241)) (node (lf 135805726941351) (lf 8560172037099036901396) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 1008889888475185176) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 1116987273641558060) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 7674512142180183867400) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438324327) (lf 8560181047596826542106) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 30238650343447) (lf 1080983766396960858) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 8634058111277509328950) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 8781442887394336833544) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800679) (lf 8560172046994641551398) (lf 8523800679) (lf 8523800679))) (node (node (lf 121506572181645) (lf 8043735262827291246616) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592305) (lf 9372026958916594040896) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401054597152) (lf 8560054939110678544396) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 1071984267011932264) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 8412724189696705167388) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461699) (lf 9150612004428334268512) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642341) (lf 828750302432985110) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731785) (lf 1026915282100977708) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 9371927868729675431980) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728659) (lf 8781325793804024987656) (lf 1728659) (lf 1728659)) (node (lf 131407411994799) (lf 1044936279357980704) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48929945346057) (lf 1117021359509012586) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 8855491097756464660534) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 7674728314962298044424) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 206716307161176) (lf 891813892698193962) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805829783) (lf 8855446045267516456984) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1035953265466703948) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 7969885229540465754124) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677860873) (lf 3391859) (lf 1677860873) (lf 1677860873)) (node (lf 15637880999) (lf 9150638988642703196188) (lf 15637880999) (lf 15637880999)) (node (lf 6376005711) (lf 9372063007504822370404) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098570) (lf 7674638250666331865110) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1543675923) (lf 954868683179196480) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 9371999926323713490988) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217476) (lf 8560009900915381501960) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577312605488242360368) (lf 8560226086891635212320) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119307817394325) (lf 774702703892070424) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711622809) (lf 8412670166292385923136) (lf 16711622809) (lf 16711622809)) (node (lf 14832803997) (lf 8191291192222633558024) (lf 14832803997) (lf 14832803997)) (node (lf 140204310388927) (lf 8191237171017337569328) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87045020344130017658339344) (lf 9372062965723380514840) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6778691653) (lf 8412697198885266473044) (lf 6778691653) (lf 6778691653)) (node (lf 1603336999258325028) (lf 8559964871516177481748) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244337) (lf 7969930297422576746566) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 8633895967397272535068) (lf 2886000675) (lf 2886000675)) (node (lf 5436399685) (lf 8855491114249139077204) (lf 5436399685) (lf 5436399685)) (node (lf 108203214782563847118798918) (lf 7305703368091958116372) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6346382602072256233604) (lf 100064618266635) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 8486367059599694495788) (lf 11745468587) (lf 11745468587)) (node (lf 7583965263) (lf 8781280757807751200776) (lf 7583965263) (lf 7583965263)) (node (lf 15906726061) (lf 8191291199919214952470) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 14295408787) (lf 14295408787)) (node (lf 16174686353) (lf 1144014369366573110) (lf 16174686353) (lf 16174686353)) (node (lf 1108004269683425430) (lf 7231889363602151653384) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 811091) (lf 8781623046772594769956) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 8486367048604578218008) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 8634103152771341254720) (lf 17114341567) (lf 17114341567)) (node (lf 17114587343) (lf 7969669056758351577100) (lf 17114587343) (lf 17114587343)) (node (lf 3260681) (lf 936857586492899398) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 1080949679992700956) (lf 15369281699) (lf 15369281699)) (node (lf 7047159889) (lf 9371972930014716657754) (lf 7047159889) (lf 7047159889)) (node (lf 9076870068535266394278) (lf 8191246162823429537812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302663) (lf 1080947482513244184) (lf 1302663) (lf 1302663)) (node (lf 3020201997) (lf 8412670155297269645356) (lf 3020201997) (lf 3020201997)) (node (lf 1080987069898670224) (lf 8781316786604770230280) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 110621361578709332299202606) (lf 7305658338692754096160) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10256632915856606773254) (lf 1026943869403299936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 8412724203990356328502) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368537) (lf 936849886690279432) (lf 14564368537) (lf 14564368537)) (node (lf 16712130791) (lf 7969885243834116915238) (lf 16712130791) (lf 16712130791))) (node (node (lf 990878240020267148) (lf 8634031073187070640152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047604256) (lf 1053958868151468108) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 7674638245168773726220) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 7674737351848366751806) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 9150593952646429409308) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173398212746) (lf 9371999954911015813216) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132506789404901) (lf 8560009908611962896406) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436088337) (lf 954863185621057590) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 9371954890327439704108) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 7674539163777948139528) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017742) (lf 8191210140623480274976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573015638421454868) (lf 7084252369413516525592) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184567) (lf 9372026953419035902006) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066955) (lf 8781532959386884407304) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905708339416) (lf 7674737340853250474026) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12819095707) (lf 8634103130781108699160) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1144039658134208588) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7969930265536739541004) (lf 15772459235) (lf 15772459235)) (node (lf 3162407) (lf 7969930296323065118788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416491657) (lf 7084369473998944649260) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 9150666053121420951658) (lf 7449731147) (lf 7449731147)) (node (lf 131407546245347) (lf 936849887629803542) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 3422740499) (lf 1026926274868150279) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446959) (lf 864791189114060854) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967054547) (lf 7231862342004387381256) (lf 14967054547) (lf 14967054547)) (node (lf 132507192107185) (lf 8560054952304818077732) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119307817394313) (lf 8412490000317058220056) (lf 119307817394313) (lf 119307817394313)) (node (lf 12752076954) (lf 9150539929242110165056) (lf 12752076954) (lf 12752076954)) (node (lf 69825498701915) (lf 8560262102494514708488) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204243271870) (lf 8560181059691454447664) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 123708011454623) (lf 7822194192156302082076) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 9371927890719907987540) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132933) (lf 7231844334202947633172) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277119) (lf 8191327255104513048646) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 7822284264148849655836) (lf 11476967587) (lf 11476967587)) (node (lf 5973352519) (lf 9372026969911710318676) (lf 5973352519) (lf 5973352519)) (node (lf 135805726957799) (lf 936849887495585812) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 253969) (lf 126452897726475) (lf 253969) (lf 253969)) (node (lf 15772016811) (lf 9371810775139363586092) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192781) (lf 6124985639985762959368) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152620) (lf 8781695096670051434518) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295441557) (lf 1053958870097805396) (lf 14295441557) (lf 14295441557)) (node (lf 12416491669) (lf 8486457137089800208438) (lf 12416491669) (lf 12416491669)) (node (lf 6510288981) (lf 8781415865796572561416) (lf 6510288981) (lf 6510288981)) (node (lf 2023651) (lf 882806693175001126) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397525) (lf 9371810764144247308312) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117039) (lf 8634112159970596012096) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 7305631306099873546252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 1071965575314260038) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 1351813) (lf 8412670146501176623132) (lf 1351813) (lf 1351813)) (node (lf 12101532535098593296452) (lf 8855491117547673960538) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 9076870067985174806694) (lf 8191291198819703324692) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 85770967285788) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 9150539918246993887276) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933395) (lf 828744803935240200) (lf 5704933395) (lf 5704933395)) (node (lf 132507192090799) (lf 828759099197227040) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159251) (lf 1117015861950873696) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 8634103147273783115830) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493337) (lf 1071957875511640072) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089207) (lf 7969930279830390702118) (lf 2089207) (lf 2089207))) (node (node (lf 4228128799) (lf 8265123213309972791320) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 1026940568519524428) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709890896033) (lf 909828289194442764) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293463) (lf 8191291221909447508030) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 8855464061865049227292) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 8855473108646722584676) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 7674584207470803320854) (lf 16175145191) (lf 16175145191))) (node (node (lf 11879456909) (lf 1026920779659116598) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 828750301493461000) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762097385646) (lf 8191237162221244547104) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520954929301) (lf 8412417942723020161048) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526425) (lf 1026926274868248640) (lf 12953526425) (lf 12953526425)) (node (lf 999920078253801626) (lf 8191246156226359771144) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1941725) (lf 882806693846089776) (lf 1941725) (lf 1941725))) (node (node (lf 14966841503) (lf 8634112137980363456536) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1144040757645852748) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 6493929535256949604372) (lf 15504007363) (lf 15504007363)) (node (lf 3309863) (lf 8560262135479863541828) (lf 3309863) (lf 3309863)))) (node (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 15637881009) (lf 8264961094718503436332) (lf 15637881009) (lf 15637881009)) (node (lf 14027448523) (lf 5534653800828964536328) (lf 14027448523) (lf 14027448523)) (node (lf 130307900137643) (lf 7305793441184017317910) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161191059) (lf 1053947873035026439) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 8412580088802280210486) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577716441) (lf 8560027915313891016712) (lf 16577716441) (lf 16577716441)) (node (lf 132507057856721) (lf 7305793448880598712356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822186296669536392) (lf 9150359763266782461976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 368669) (lf 8486484164185122619456) (lf 368669) (lf 368669)) (node (lf 12913153249393756454942) (lf 5534689831825006821388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162371) (lf 8560262124484747264048) (lf 3162371) (lf 3162371))) (node (node (lf 106113677861009) (lf 8486276978811053899804) (lf 106113677861009) (lf 106113677861009)) (node (lf 125357547602052) (lf 8855446078252865290324) (lf 125357547602052) (lf 125357547602052)) (node (lf 1062977070778040516) (lf 8560009907512451268628) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522881) (lf 8781695123058330501190) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 8781623070961850581072) (lf 548869)) (node (lf 8264866511433774596240) (lf 7084369465202851627036) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6912794691) (lf 8855464092651374805076) (lf 6912794691) (lf 6912794691)) (node (lf 1892455) (lf 7674593213570546450452) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 1044936279761125512) (lf 9150404810258172526636) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14966972619) (lf 6493884492663606050824) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458690250) (lf 8781532967083465801750) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1220629) (lf 1116998268757737483) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 9371810780636921724982) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967005383) (lf 7231871349203642138632) (lf 14967005383) (lf 14967005383)) (node (lf 1085498367919587504) (lf 7969885242734605287460) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671595675) (lf 8633895965198249279512) (lf 10671595675) (lf 10671595675)) (node (lf 69823216672815) (lf 8412724209487914467392) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321423) (lf 7969660049559096819724) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 1044939579503476798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1315075282931302404) (lf 8855301932278463594524) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7047012361) (lf 8855446081551400173658) (lf 7047012361) (lf 7047012361)) (node (lf 131407143526567) (lf 7674728321559367811092) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187975) (lf 83571944030232) (lf 1187975) (lf 1187975)) (node (lf 3288703019) (lf 1035922479140929580) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192721) (lf 7231790284410349322248) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929839) (lf 8560172040397571784730) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822122132367603810436) (lf 1026940570868416602) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12349374612) (lf 8265123229802647207990) (lf 12349374612) (lf 12349374612)) (node (lf 66526426865689) (lf 7674638242969750470664) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523817079) (lf 7674728331454972461094) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521223348365) (lf 1080947480969445400) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325151) (lf 9150639008433912496192) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315872) (lf 7305658327697637818380) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260687) (lf 999913478834339920) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 9371900838335818137628) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 8486529217773582450784) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642343) (lf 8781623037976501747732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 981879285827190828) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 8634058105779951190060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 7674521149379438624776) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 891813892027105312) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48929945346069) (lf 1053968765702455398) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220062870) (lf 8855473083357955145782) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224275530) (lf 8560145008904202862600) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2039929) (lf 7969786166841337839658) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 8412724187497681911832) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1053965465221333068) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976446263456) (lf 8560172032700990390284) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244315) (lf 7674737355146901635140) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 15637733541) (lf 9150620974244193681436) (lf 15637733541) (lf 15637733541)) (node (lf 1495239061920055308) (lf 9371999957110039068772) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1117024664621465828) (lf 6494019608349008805910) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14027071633) (lf 1144014369970962486) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 9371981911925203976236) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 7674566185375712411656) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856716849) (lf 8560181050895361425440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307817394327) (lf 9371648634557661675544) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953526425) (lf 1144019866924712000) (lf 12953526425) (lf 12953526425)) (node (lf 14832853149) (lf 8560199052099731406856) (lf 14832853149) (lf 14832853149)) (node (lf 1720444884563640382) (lf 7305793455477668479024) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 53330676293661) (lf 9371999915328597213208) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 1144046255204073548) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 7674521155976508391444) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 7969903275824812474438) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 8265006124671490523280) (lf 8264961085922410414108) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15503777987) (lf 8855473099850629562452) (lf 15503777987) (lf 15503777987)) (node (lf 56631493189671) (lf 7969759133148945661972) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 8043645201829859950636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 7674476113383164837896) (lf 16040845519) (lf 16040845519)) (node (lf 1071985919098699946) (lf 8560181045397803286550) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10268876947) (lf 131950455947340) (lf 10268876947) (lf 10268876947)) (node (lf 132504104607917) (lf 1053942375476985910) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568621060294) (lf 8560036922513145774088) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 974947) (lf 7969930278730879074340) (lf 974947) (lf 974947))) (node (node (lf 14698111123) (lf 8043645190834743672856) (lf 14698111123) (lf 14698111123)) (node (lf 12953575607) (lf 9150593972437638709312) (lf 12953575607) (lf 12953575607)) (node (lf 140202833862815) (lf 7231799293808627335180) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178761) (lf 972885284000301124) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1008892084881031196) (lf 1351843) (lf 1351843)) (node (lf 7047159877) (lf 8634103167064992415834) (lf 7047159877) (lf 7047159877)) (node (lf 131407143297191) (lf 7453376399873705295892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 1026904286984699928) (lf 1302667) (lf 1302667)) (node (lf 3020251149) (lf 1144008871808434220) (lf 3020251149) (lf 3020251149)) (node (lf 131956429430990) (lf 7969660047360073564168) (lf 131956429430990) (lf 131956429430990)) (node (lf 61030076833839) (lf 7305649331493499338784) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 84022336846697872777953286) (lf 1117012563415990362) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 8855419040162426601526) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901657) (lf 855785093397463048) (lf 8120901657) (lf 8120901657)) (node (lf 8523800631) (lf 8781532975879558823974) (lf 8523800631) (lf 8523800631))) (node (node (lf 720662262378037388) (lf 8265096191712208519192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592289) (lf 9372062987713613070400) (lf 4362592289) (lf 4362592289)) (node (lf 123710025212121) (lf 828759097855049740) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195157) (lf 7305793463174249873470) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 8486511165991677591580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 9371972933313251541088) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584161893) (lf 7010483406417541988374) (lf 7584161893) (lf 7584161893))) (node (node (lf 3288473609) (lf 1026915282369413164) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 8412724198492798189612) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 5903651732698609958920) (lf 14698569923) (lf 14698569923)) (node (lf 140203773485263) (lf 7305766425083811184672) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 18143619751945) (lf 1144050653854679160) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 7969876220142187741192) (lf 122610379350219) (lf 122610379350219)) (node (lf 206716307046488) (lf 1044936280029069354) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12819112095) (lf 9150593950447406153752) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1053967664244621388) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 8560181039900245147660) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 7674755369545411149892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 9150666010240467468316) (lf 12416589989) (lf 12416589989)) (node (lf 7449747535) (lf 9150639029324633423974) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098538) (lf 7969786155846221561878) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812111379) (lf 954868679756480523) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573217428) (lf 6272631650169745866760) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1657386792259289136) (lf 8781587015776552484896) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 101715094446217) (lf 7822194189957278826520) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819194011) (lf 8486457142587358347328) (lf 12819194011) (lf 12819194011)) (node (lf 1008927827197329564) (lf 8560226073697495678984) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140204310257855) (lf 8560172052492199690288) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87046200935750735069642768) (lf 6715389547731715719196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6778560517) (lf 8486484175180238897236) (lf 6778560517) (lf 6778560517)) (node (lf 1603338648727093284) (lf 8781325800401094754324) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309873) (lf 8191291226307494019142) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 8855256896282189807644) (lf 3422871587) (lf 3422871587)) (node (lf 5973270597) (lf 9150639019429028773972) (lf 5973270597) (lf 5973270597)) (node (lf 108203214782563847118798886) (lf 7674638249566820237332) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 702640716170477700) (lf 9060319243) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11611234467) (lf 8633941012189639344172) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192783) (lf 5534689829625983565832) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 8560226081394077073430) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537345173) (lf 1026937272333533268) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607889) (lf 8043735279319965663286) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568620961942) (lf 7305676339897124077576) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 811059) (lf 8781695104366632828964) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 8633941001194523066392) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 8855464081656258527296) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587295) (lf 7305604284502109274124) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 972886383511928902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 1417381) (lf 1116978477548535836) (lf 1417381) (lf 1417381)) (node (lf 5973352457) (lf 8634112174264247173210) (lf 5973352457) (lf 5973352457)) (node (lf 8781695141208057757862) (lf 8560181044298291658772) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 8486457131592242069548) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429430928) (lf 5903633718300100444168) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192090855) (lf 7969741125347505913888) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671562903) (lf 1035951068658057312) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544503578646) (lf 8634085132875273601078) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 972878683709308936) (lf 16711950553) (lf 16711950553)) (node (lf 2040055) (lf 8560181054193896308774) (lf 2040055) (lf 2040055))) (node (node (lf 990879889489035404) (lf 8855392002071987912728) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691389089) (lf 1080980466318344268) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 8560081960708442816524) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 7969885257028256448574) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3506539) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 9371954881531346681884) (lf 12282290339) (lf 12282290339)) (node (lf 8634058124478159274122) (lf 9150666047623862812768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835916005) (lf 6272631657866327261206) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436219409) (lf 981884783385329718) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 8486529189186280128556) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 8559982879317617229832) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9372026984762366017710) (lf 7305793446681575456800) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330573011789929414664) (lf 702645109854011416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639129) (lf 954868679756578880) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 7453376393276635529224) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905708339384) (lf 7969885246033140170794) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14966579355) (lf 8855464059666025971736) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1053968763756265548) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 8560262104693537964044) (lf 15369789635) (lf 15369789635)) (node (lf 3211559) (lf 8191291225207982391364) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106507) (lf 3449251) (lf 106507) (lf 106507)) (node (lf 15637880997) (lf 819749695282135084) (lf 15637880997) (lf 15637880997)) (node (lf 6375989319) (lf 9372063010803357253738) (lf 6375989319) (lf 6375989319)) (node (lf 131407546245323) (lf 972878684648833046) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5570224147) (lf 1026926277217255488) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 7822284278442500816950) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564352199) (lf 7305649318299359805448) (lf 14564352199) (lf 14564352199)) (node (lf 132507192074449) (lf 8560081973902582349860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428072601) (lf 8486276976612030644248) (lf 119309428072601) (lf 119309428072601)) (node (lf 1392794) (lf 9371900858127027437632) (lf 1392794) (lf 1392794)) (node (lf 53332690034719) (lf 8781623031379431981064) (lf 53332690034719) (lf 53332690034719)) (node (lf 140204243140798) (lf 7674755358550294872112) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 123705863938201) (lf 8043555121041219354652) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182341) (lf 8412724220483030745172) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132901) (lf 7305631310497920057364) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309887) (lf 8560262136579375169606) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8265006121918684200988) (lf 11476983971) (lf 11476983971)) (node (lf 7047094343) (lf 9372062998708729348180) (lf 7047094343) (lf 7047094343)) (node (lf 131407277777095) (lf 7305766418486741418004) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647179) (lf 702645113813434392) (lf 647179) (lf 647179)) (node (lf 15771984035) (lf 954857684640301100) (lf 15771984035) (lf 15771984035)) (node (lf 62127843418129) (lf 6272559592575707807752) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 7305631313796454940698) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 1053958868151468043) (lf 10537312389) (lf 10537312389)) (node (lf 1507492) (lf 8634031089679745056822) (lf 1507492) (lf 1507492)) (node (lf 66526963769429) (lf 828759097586614280) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 954846689524023320) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117023) (lf 8855473088855513284672) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018337) (lf 7969714092754625363980) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293453) (lf 936859785516154954) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (node (lf 1876133) (lf 8486457122796149047324) (lf 1876133) (lf 1876133)) (node (lf 12101532535098593280008) (lf 9150639022727563657306) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1908841) (lf 8560226080294565445652) (lf 1908841) (lf 1908841))) (node (node (lf 1695919) (lf 94567060308012) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 9371900847131911159852) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 7010438362724686807048) (lf 6107586627) (lf 6107586627)) (node (lf 140203907735783) (lf 7231916398394055458848) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6715326495144419672198) (lf 1144037459715145824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855785096552431766) (lf 8855464076158700388406) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1117015867454554264) (lf 7231979435594699227144) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 17114783927) (lf 8560226090190170095654) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375612447) (lf 8412697165899917639704) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272032) (lf 1080983764853276748) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709622460577) (lf 936849886958714892) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 8560226103384309628990) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 9150611967044938924060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 9150621013826612281444) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 7969732112650693017622) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940557) (lf 1053942377423388726) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 9371972904725949218860) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 7010483398720960593928) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9372022478413690945710) (lf 8560172043696106668064) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84122774184073) (lf 8486204919017992585240) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 1035933474257207360) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 8560181037701221892104) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1933532) (lf 891813893100847152) (lf 1933532) (lf 1933532))) (node (node (lf 1318945) (lf 8855473066865280729112) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1080992560946430028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 828744804740546580) (lf 15504007331) (lf 15504007331)) (node (lf 3326247) (lf 8781623064364780814404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 15637880969) (lf 8412535047308448284716) (lf 15637880969) (lf 15637880969)) (node (lf 14027448519) (lf 5682227753418909384712) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962059) (lf 7674728322658879438870) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 1053947873035026443) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 8486367065097252634678) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967054487) (lf 8781388844198808289288) (lf 14967054487) (lf 14967054487)) (node (lf 132507057856689) (lf 7674728330355460833316) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161576584) (lf 9371720692151699734552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 8634058116775067467840) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 7231790286609372577804) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195139) (lf 8781623053369664536624) (lf 3195139) (lf 3195139))) (node (node (lf 123705863905425) (lf 8633850931400998748188) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026937276495052932) (lf 9150593983432754987092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1062977070778040484) (lf 7305649324896429572116) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3547567) (lf 8191291228506517274698) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p32240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c602e813082670174099412f80ba04ba224c07d0891023603b808c90ab1274230429380f60a4a425ca99144d210e43b884a8f8321dc3e0483b90ee210a408c88310211f4643787d08f6321bc3d847a190fe1e823bec87f0ef91ffe43f88588ffb1ffc3fe4839907620e2416c83b1059208e41d8822902f20ec40b484f90d22152426c869109920564348814901721a4405484590d2211238dc8870e352126443884e9063221c42447f98ff2217a417c7f910611f4e417885c8f9f20bc3e947cb90b61f2a009c88100251dfe44087ce8e3721ac38d40138efe004a3bec77d00254286066805b214143860dc90eea0eb15b483a50878e6e421a82fc08320bd0b9e04182e688a30214228409b80fe026a04cc07f0131114e042845284bf019c12f42a181060a82209c069082504fe032813e812b01fc04a41038102040a0c8c081032141960b090e082eb1cd4832404b809605d2808c0672021432617890cc82cb01940e68165027d4286864806e82bb0734032815d214143be03c80ef032a060a3f3c5e1005d1e9606787a48fc7036c04bc07f012d1e7e14887e30fce220441787eb0f3e0bec04583ab21dd42c685887e2a11b0114031908ca20b16ec3af510383a216d410351018b3243fe264855ea1fb039c25947f7905e1fda87dc07701920acc01d808aa1f303b40a1812e8f4f0bac36f425180be094203ac06300e9028e3d380a28f03004c3c0808aa1ef03a423f80c0a1eb03a424080c08f031e043ce50c1a182023a879c305018143c62da8514a1df064c10247a381461e8c406c881101943b604182e1018111560428454a1d703941034457810a115a0e1c1c300f243aa3eec32f0fb943ae079832f0f0543a6018808e8fcb1e4c3f247ab8f56028a3c0c86f0f01439e02d814902611e863d080a2a12b4254128486d910621b438d50b780b600d4037509f8292033416987dd80b642dc41787dd049e003c002909ea16f016c3cb87bd216d1fd642d87f4a1cb42b43e350a78026028c853877ea1c720bc3f350e181f20cea404c7f91011430686080a2a1bf1e8c05150c98f7207b2147c07b051d20663f3882f0f3d0afe03f80dd057e43223fdc8750ff51e1e3c38818a10b12ec29390848f171e2c41150dd896e169a86dc7270e95436644488279106209a43ac87710e91ea63d480a2903b220c40e50d7891a146286ac2610681434e0fd83c0a1a31734867c6432045429606d90a4910b221c442907aa19b120c0604867815202bc433433b80ca076419d813e8fc321fc3f047d990de1f623dcc7c90f2721bc3c947a580be43323c1c05d01461e943c187b902694336019806e8f3722043cd47e98fd20bf2865d019107d43260278094a17301ec02f821521720a443eb90c791021f8a862c1fb0785430e02f90b8a1831e8443f8798a17f1a8c571478781461e1c3d550bd8f4a028a401c86f100542ee3ee882f100d42e610a825082d3011c0b450b780de000c09750b581160bec859c79b216322043f550af810a11f406050aba156028a3f7c7ef014542b643787b8a1571ee443787a48fdf1e9c3dd812e8f0b1e143f750a580fe069c43347b590fe1ed284dc05d2149424602e8035019a052403780a321221e3a3ead09b0fa942a643f87d48f8b22043e250a791021e8a852c0f32147028c3d287830f7204c2850c0f9027d427e097806f213b1ed484dc87f0f1d1ebe44087aea1331e143ee5097911221464418850a12b1f7405187850f51424e17d87e981461fa4848c87f0f41423e13983c290cf013404a47898f12219a846c0d900e9422e393876720361d22844c23f20a14076393901c8fe71afc3ba478d8f1a1fca843c5330eb1421626c908390461d343c5c78b10f542060f285a6a0ff04e41a2507d8e52192c3a4507b8e4e1da283cc0e7041541de3328756a0eb13042999070a0e71cbc3b44365822e0d92838c12309dd1fc644387f086cb0d94190506f8b4a41b640e88831069046626085350ada0464277506b86c241a608e8320903f21dc40f47c38f161f0a833c81b104b221c41250658cb61d5218bc317060e0302831c6f10ebd4186014802b0bc9417e11082eb05410b9e17382a0a0bb169425bc87510ee20da257c4af015a12da82dc01700560fea82cc21d06ed415e1b9837720ab020c10e82e90541414e1ca8372a0a30d6c18f4bd9a0a22f64320864d17b52f665f2864317b141465e98bd10c8e2f32827d04f1ad6107c6ad504fa09635bc2118d58a09b02b405e8206a09710d420e8d5ea087410c28a416980c603840b480748f77216c3dd50498826411e30d86210e4541160418376a087074439e8598a08302cc05c802ea07f1d4c0bb853ea07b123c060503b8e3a1c8428945a98aea16a20bac0e100c605d403a503982da14fa81bc15d206b03e4093420f814e02d41054209841e02a4104451785ca1b72288c5170e3e1442819c5bd0ebd40c62d8875ea05f08fc302502d8a2614443a0902aa04f02141e79026a05711fc814c069079a104a813c47d08a108d61228235005d4096395852d0e9919c62238670a0471d2c2f5902190e621064418840a03f111c2a6501d8e961d9c80dc8712033221c44241038206064280bc72b0e9940565b9837915752a661bd837d1531289e51383791401404e26284c7005d404610f82e704bd403e24d84a11791) (ReplayFast.packedGroup 6 0x3d5421b8f568f031e042128f588f0318444f186a30cca277a018c29318f600c43c08c851a3a340468c8d170c22116c4d2478180ba01f43358c951ac2344465a80c900720aa41e3821501da1e0263dcd631aae10746b24293800e0a4c6558d65028e3312149c00700620a4c64f866b19690a4e0a391f4806332e43358ccc800f3794003814502a23a6c3358e68800f001c0a68ddb0cd637ba003ce0f0cd6391a002d1ff000a47e401880331b0e05346be4005800a47d40a38c7d197200e41494005a24632a463d8c9f196a32b464e800708d60324154861100c2001440051f9a3fa47e40a691faa3fb05140a891fca3ff279c4e0898720e643642a451f788a21a3a8f7c737041a14dc3ac8165040a15ac8fb85c10a0e47ba8fecd95052639a28fdcd7d0526376a8fccd870526383a40cc14502a239ba149c0c90552022c40c8292a24731ec64f8c9d0192085489151f7841a1cdc29b87550b6e144c265865f082547d66488d0d1aee346c6b280c900720aa433590c0a28332ec6898d2d194234a46928d210cd6051c26a89b4a1930e942c487730b82144424191408e27073c10685370e6e08142b5808305d20ea42c487730b82432438991f380d21442389c737039e08348f485370b12144419cc48d0ee50cce19987130671382616982d71c1147c627d83d90ee6189420951ef8e6e1c8c28a875507b222028f6c53307f542ce01d90b2a3d716dc25851e981060ba406051e78066016a851c05d21451f963f2828ea3cb0aa48f1c215051d478602b802e9c2305347088ca123bf09d419251dd8bba1d0c39150b185a20bec858828ea167116c159808f21660bf28d6c485235937ae6f48deb09f6378a855c1bb215604ca8edc5a5106a20dc40e887509be136420c87110e91476633791d786fe47561468370a3a720b4447882b109e1a8c336870f0ec9474629883faa39f0e3c1b851cba3960f0a8e6d0190ec9472e87a85c8a39317342f54831906220fa8e3c839111d47161b18320a387045c19051c1846e0c7a8dfc11706c20c828dec11d06ba0c828ddc56909d946e63939084a36f13242ad51b58d461d9a8d9c2e9075146c626184eca35f1a443af51ad87aa104a8d5c7370eb146a62f484039076214a1fcc3f90036100a8d3c565098613ba8d2c81d108217a438a84d6a347090c19251a1902220d28cfc7450a3146763a28342a33713042785199909e19ca8cbc7210bfe17f402b83d107f5465626084eea3271d1409c8342a323090c18f518f85320dda8c6c5d50d0d462e0fd83bea31320d42d251878aea152a8c2c3130785460e2b391818316156a8bfc835106e207443a84d90e221d328bec1eb0b5945ee2ec85d7005d45e62618558a2ef1b1c36280c122e612b42e251758d8e03028b9c1f903e203028b8c123064945be17886d8a2db1cf43bb516b847e0c7a8b4c2990d110c3e1878708a2cf0bac8b2c21d0541458e43a88528edf1dbc1b9516190ea1d328afc481095a03028aec5cf0ce5201e25d854c8017017c4038803213242f40058250a2b701fc06d80c080a3014404b513181ce44c26dac0d1018a033c6da4dd38ad606da6e4cdd30c223722022c045012d45662648558a2af074c0b0813e825f071c197812e85230b6410a8290a2ab13242b185810ab1430616c8215218144a63499128800b1e6c8638004a2a702fc2594fff8b721d7a3f3c5e30fcd3fa67f4846d08ee3f927f4cfff08d63fa2315c6250c561c8a71cc04d012d37966f2814502a23a426f2cde5029a38e28a8c56d0ebd453e1718318a29b0f641eb8722835706ac04b514ba16a0fea8a4c1ab0ebd451e23f8412a28b130427651438d8a1dca8a0c06901811f5610890b70faa093a89fc78f08da1e8289ec06503b2030289dc73d0b121dda0edc1db027d44e636787728f9b1f3411351378d721a2a89ac7010ebd44ce07284b109661c0481951318b6e082a897c393018143d617181dd21e940f60ee903ca25b1aec06050c983b20194864512ba16a0ffa850c031032e428281ec2f1207944a62ea868ca24f447425a47b98f7207ba892c45f0119448e15490c0a23f447488f512188fe12c288fc0db0965447637e875ea1df43bc3c7511b879a0fea88cc02d07f90a463d2878f0fc20a4288bc2f10db94396088822f005d061609890e50309444e88987ac85230a9c1484d83819e1e9402d80311b051e7e06782d100f60aa4018879ea22b1e3c889c7b5026101260248074a2231cf43b9510f83b2443607c813ea21717348115109838204c2883c77105e20ea287cc5f907fd0016045800505211e4e3c9805aa1ef0f341fe50ef8f6a2172874c0df0131439e3f2805aa183022c40c8290a173039c103509da13a016a85ac3d307a21c8a84fc04f0586026284ac73d0b121dca848c2d3144f032401d82b3144d413e07384b0a0970fa426b50498f7604d23f1c04d034e1f8a822c7d9049d2a661518098944f01dc85a488780ee4302441c05f21292206034904890ff011c03a4877837642420e1c2db038521be31f904e90d702048224869837643e242fc06921ed21760dd90e690b706ec84f485980ee43a2225c2d9217101be21b904a80b7016c037418380f2060a127c05f049d023e03b808e852301ec148418580f20612045c0770115102e03e844a80c30184205425380be094a09ac05d0269)) (q (ReplayFast.packedGroup 6 0xc9a334c66905410b3e396876685270394148c1cf0181059607281d10181001e7c7842d1f49001600281cf041a08141678291121a44442b581cf121a1cc4389819306fe0ea405880b7017e0bb417182e906ee06740cf8189064a05941128275047a08bc11b823f005e132c65c8ae70e0e1a4438583f908aa16fc28987251956001c62f8c1113c231bc1f6852505263daa003c3f9000e31f44f68c1f0a4a19141f68fdc98fb304c356864518f9001e6368bd318ca30cc4ec84470d5a001c6b44cab87f232ac868864b07f2340480e86ad15b2340e1bc8b949a03302c5ea852307d23f72655ccab0ca2408c2e78ae106f22e72655c9d318b60a4c003914095cf32ac6808ae71a0619443298c5c9a07436c43988411a0634465c9837915ad340e2f78d0306f20fb455b4d0387da2dba573cae706f22e8a680c7290c9634043a588731082472456f837917353406394874b203a21cc354884123922b6c1bc8b96995732ac666cba1198b0de45724cb98e82177431a4cab962632ac324864518d132ae63e86a9193f2eac64ac37915dd31f67c08e4b1bb23a746bd8f5b055205144be490d8e26073c2b5837f0ae216042c485b70b6a0ea43af80b1016e0b8c174870b06ee06040ce8189064a0594112823d045e08dc11f802f0996234c28a871d0e4a1d04486869c910b22144384c7b8c223fda609caeb17df0de45d34bd9897615224d9c64d0bde251e810874a921b1a3c220890d128e26cc589caf313bb0de45d749b38ed22224413880712d327745c149478a461d344398871104e4064403876912872e14493c3791599243648e890d0a5e26cc86889b0923b2af4489c37916e924363a6887120321da460990d11815234e265850b07b21c8a461c06523e50a460e78205041a1c4c2b5910705221cc626491808e2715ac29882bb898241c2148c1cf05e20ea439e9107059e0014102820d0ad60dfc0ef829110d60aec8bb854d091a1b3c3688713064a4194088819d023e05a428c8377099640440178285052e0c62389c75f046e08fc34e42bb80c6019c46a88ed1152248c297901710fa1ff41da837905e6230c11b82848523073c2b5875f05e20ea439e910705221b1437986b90d7e1a5c34c86f50a9a170400f806300ca019c03488190a360a84142851906ee089425c81810e26135c410881b108a209415d901f121a115e2e785ec8577250c4a386450bdd0a460e782f107521cf42b5875f220e0a4434d8693047e0c6422b83250a9a06740b486d106ee40441424291839e15ac3af82f107521cf4883819307f20aec1bb8081030206740cf8189064a0594112827504de098c11b90c90d3a16fc36786c901822064389866905211c4e49488d7125e249c39890d08a9b47a4060808106ed115e032806700d202e428c86d90e4218e2148c4bb0b82146c22b84d70e26206c411882510f61534469845b1b5636c46458d8f05223692469c91111a62f64395874890330fa41f6890c8e273d4c6a68e7f1e4e3da4148c1450521115e03484bb09b2206c412854d08ae20643898cad1c2e36147138e071b6a00dc15490c09033244440c88d28e27116c22c8d7e88af382c7068421193d0aee0e786790d3a0aec15c832502d20a1403390110da247a2167c005039e0814106856b0326077c13e827704da0c9408390650246067408f81a706ee0a3404182e907521cf42c48773236e1d7c864869f0cf21bc428d85bf059e1c4c368861f0cb247a428c802109720ffc22b891312d2247440c894c92d32064497491d89b22084427866f0ce2173c4864913923a245c49089091226126c1f584471f9d1c4e378869f0c7e1b64333848d09121a6c28c84b90e2625a4586cb7113c70de455c496992d22dfc5ce8ba7132e1cc4842496990320de457547138e2625a440c89dd09b22084427866f0ce217445ed49dd86f22b2a4b4c96916fa2e0c39885d1134a1d224b4c4d91042213c33786710ba22d7a389c71316d22d5c5b9844709363ce47868f7721223742389c9690e262fbc5f985d1202e26968b1866e92d32a7c5db8bb905ee405c46ec6eb10871e2443c47138ce2214c428887510c6405c55e87131835206680b86ed90e6207426c42cf8de219e434f82e907520a3416788190cce1bb434d898106f225a240cc69f0e7a0a34368861f0cb247a428c88dd11aa12e42e783ed0cde136c3c0c81f10a51bb631f86670d361e043768b2b163a42145a446ed8ba219bc429885110ea1f0442188630e92056c30a8a8716a62c1421086ec8f031c3c337885110c61e043948a8716262d4c3898b048f032c345408b4715fe1c4e24d86ed85ee1bb2167c2e90752237c4c38b1f165a2d3c8f490850da21ca45a240318b9a174459e40058e261cdc0e7820d040a15ac29b87590eaa0ddc0408181033a067c0c5818902ca43241d480bf05da0b8c17891ef0a2a144425c8721099616dc31e91f708ae477c00280311a4632ec6898d031a5a32846948d250c22051c33589dc806314442b8837f006247fc1678f7f1e8e19ac7bc42cf884a10dc7b84031903237747088e18800b073c10685b70ae20ea417882ed059e08140c9837f000a0a4c01889a50f023cec2128f308f031e046c182150f1e1f84854828f21860aa46e449a5934a19ac4f18ff3086e3fe24f1c4250842401a4d2c7811e32109478d47818f02) (ReplayFast.packedGroup 6 0x200c23a90631aa907b6031841500ca1084660841d1a9e14fc81f814102e613f467090a7037603b409887b70f7a42b440687d30f9207b42a0818519a2155c6a583c7089107b60318065198206ec0338d07017202d400e85990ec2426c66881910326488c0f69251075634fc8838d5505ba184435a509b80f2070c84d8d3f05ba1dc46aa4ccf80420054667866107fd333e927841d199e487492a92578e7a48aa92ac0b9016a1664929c5650ebd494602c832f05b622548554ccfa49e3206272875e98ff31fc6408199199d31fe0cd819518fd493e0108015247f17d41fe52338d22114a90bd0a30a6a22426d5c2dd05a634f437c8d1e86db0db46d592330ea614cc03480630042005491f8d33242e46aa91fc063004200542108415247d49368d58d3291c7238c46d524b80d2018c699841f1a75492603480631966107c654524780d201940318ccb083e330a922c06900c633b420f8ce28e671ccc3ab52438b9a17a2920c42d1cf948fe90b8d30a47b22b491cc499114d487e0318d30a14f01a48538421085a3892853c06900c632a420a8ca69bbf01940318dde91c71284471412b825a04ac85351ab884210b47c450c1804200542fa83fe86ab1ce41aa8756a00f108420f8d789cbf1cdc8604dab9b56397c1b691ab06d2401a90ec06900c635cc2108ff4a00f02d4053820d00d2018c01080150e6e1d543328663200e48546ad84151a9e3bb41ff521580d201942108e8b02923b8a803c8ad094222d272fcdab0e6e397a1a7c739069e487a776c737245514ee034806700c6107421b8d0886db3bb41b6853a9aef01a40318d770c22356a758c0b500d201947498fed065e18447dd9107200d14ee39b853b0eaa485477680b9016a029c034806700ca018c106827d04ee197c33284b51cbe35ac7498f3d1fda3c3c7758f7b02920b4c44888b1081221da72fce5f2456487272fc8ad245614744544cfb9cbe33ec0a48eb0a45701a403284c10a294876292852b122948561b48eed8a7646aa6f9cd37029632f229dc53b1dda48526efcddf1be6328c0328063028632f26f9c0651bbe018c66e4ddf9be605240a78dde9be737cc0a28e4c9ddb14cc91c921d0ea6195c010801507f648f4776806900ca0524915523d80d2018c6b78d59247710646a6521d8172029c258921ca47302d429984fd0282029c0348021002a083432b83690eae198c1ff921300c634d291bc69308a548d60a28e74a437029c258521586c63e9c32bc0a7017212c229dc6572466485428d853b115a22e439685a5106640643b286a90cca22d232bd2330ea6146c29d88b10cb6195c843921aa4670d8c918c7370ead48561b19214a45f05240a78de69ddb3b642198eeca45b01a403386bf0c7548ae74484271d2d48a63af856d07f5489e90c88aea44b159c3af522380ce01941d18346a42b421c90a522180d201940318e731a660524763521f80ce01941a252158e661d5c01080150cca198c1ff80b9014e12d490a521d80ca018c73a8d3502923b2290dc8b5115a22bc8c488a8a43301a403385d30c71485e33183fea42b018c69a806924273e54908c41b1f19462686891889e3702e40538f1a80170b4c005488385a6220a907c721044548368208412a417123420952098bb61a3a0bec3cf08a1039607283b9041608142da817ca40f1cfc3ba4b1180ba07243d448e581b6067c04a43dd89960f7439147df80aa0ff21c5c7610ee2350c1d8838a830b0704079819502860612225c61105f301f433582151106094422587df05f21fe435940918e4a1cac394913b212a16241ca92090c4a0bc41d183a7168e2394471920716062c8436886c901820de41bd8a85142e02443989173036e06cc59785c50ebe0dbc074869b1622115416283f907d2111c18e8f8aa41315ac1d18a1706f62c0a903cb470d922d32902c4890cfe0f7422946258b12425429885c10982143c276902b0c4a1c8a901d17323514806427882aa3ff21cc8fec8410bd147ee35f91f98e761dca8fac7290e9147ce26091ef8e8a1c8a8f4c3ed23a7173c2f451a98ad617128a0c34d064144de1f586510bd1448e0e791e89f2715d47c987150e2219b484b87649f2715d48e98f92a1ff1c9c3a450d18a3a193c864c3ed234943061b48756a1431d740d981b1009a0262838c817108d3fe635185cf235219b27cec11506493e4e2ba85469eff1a842e8866c9ef30bcc3754f779f2634f420d8f9c9eb720ec4324f5980fe020c34d824305953d4e11b83268fe71cec3f94f47820e136279dc73720ed3ce624d86e89e63021404085670ab906e60dc90a08e6b1cd43ab4f1b8dee12d278cc53723553c3610083c29d3740643b34d8f8d22363a734c82309ad391e34b875e9c331a3434786910db938461f086009bcb01fc0408de49c1f15a429891949c1b1ad43e987a89bdf173c2f54de58ad607ec0d94ddd8e5642126edc5211ba312ec26c4dc98eba06ca6d8c5710a91186630c87229b570db48d54da58f121ba26c7c085010644da6c3c23705951e3639583370e9a1e3443e4d838b12170a6bec5750a9135a6042808121fd349603f80810ad607dc0d947598e6e14ec3ac4d1d84421c8a68cc72304420dda680c07b05a21ea23bec05f04221df223ac475078e32e63088060995701f423987a098fb03240698c8095cf0844113490d8236))) (q (q (ReplayFast.packedGroup 6 0x12d290ac5290a3a248c82ec7412455410e82e836d199e410c20d91e78cae3f6282ec43b0866109c05c80a700d24172700c63b0266039405c80a700d23804821843b0866417682e910989623fb282ec36d00d2333c32b8fc6a08701a4720c6571fe1380607280b9014e106c2138e0109623f62700c42506da04cc31d8ccf084e02e405380e5096240123f6ce9f129518ee07280b9014e1fb431d8427096238fa31dc0e50172029c0348e008c6f18ec38e86368fdb039405c80a700d21fb4700c4b11c611fb609980e50042005420d84250cae389c3f683fc9b0b09dc700485b80ce381c16980cf042201946f380b50d6a37e491781bb10b642dc3ee83290f1e3884854910704a2184472046b5816a029c35a47ed80ce381c1b680b5014e179c2fc8e01006a08446c282a304561f443bf87ed0f2209f470b80cf05a60bec02d83ab03d605041068df89b0b18fc05380150132361482182b304fa385a821c8d11d3f41743a7413381ca02e4053813309623872099c0e51d3e04cc0b690aa8267039405c80a7208601a407280b9014e109409950f9a1f210ec2128f9aa1f33e5c2138faaa1570db4034853f09d2195c9094e9f86da019474f81410a56488420d90ab0a7e13a4860ce7102923b12855ce7702923b2a74fc0e506da02e4053806500c63a7c0bf88b70a52410e2588fa48017002c0304e9f81ca0db405c80a700d23a7c29f84e909ce484c8938ea39d463ede219841b1f353a8e7c484271f213a7e0728021002a14d40f6841b084e195c7d38f8d09463ea242cc021002a43e20f6c0b9014e01a4099c4b11f2903960348063004200540f681331a663e6421b843923563e5c7cd80e51c3613a4251c3ff09fa13d42f9872281cb04cc03481ed00c634cc7cc80651ce6019c78f84990946128405a8107028a03b474f878f0f221e5c3da879b0f0a04bc7c188591b763a8c7db817901ca067c8848ea09f6f07b40318069026634cc0328e73028a48e2751c06900ce3c7c05380151ebe0b4c54c82fc90b3018c0348d330066041c05a8065011a21640c9819b03323b1c750836f01ca3d341548f5e9d3f018c0348d3300660194739814500b5365e6cb8e9f033236726cbc19b032a365a37cd0c10ebd061633083fc82670614216843703da124c24c84a309420db403480650266050437c8ea3242a333c73e8ee582923b5a751c0b5014e01a4033806500420054103820d033a06a41db890f07fa39f47928deb9f5e070c751490f8ebe1a5c48746f9826605040c2842d087210dc0f6836d016a029c03480651bd6387c1038ee5028a3a2c7478e7d0a7e138437c4ee583da06140998065086e37ac70f80b50282029c103843906da01a48538e351c6e38cc27a853f0df31be42b68eab8bea1d7a6f5c14f029237aa70fc06900ca39440a28df68df302d40538021002a081c2b683fd09e5083e8ff874e82670614216843703da124c24c84a300d2019401080150df248e4705813307fe083a705c0b900d201940318535098248740bd91a7208504ce099842d086e01a4032820f9f92429c73e8177006603b44728ed6826710e421b806900ca04cc7478ff71c6e05dc01980ed11ca3b9a099c5e700d2019c03285f9041e05dc0998e611d6a381401980ed11cb427442e41338bf217cc03480650266239474641339d5601a4099878f216e479c6ff413380d201643da81310266002407680f3065e1e846f88e1f05b20dbc7054eab82ee01a40dd8ee511cb13f427a8722841f01a4033806500c600547458f351c6605ec783803301da084485b878f0f221ed43cd877f026204bc11581c11f6e0a8c75583b711ca083c6e6819301193d5e32a87412431244639387648df306142168439086e07b424984a30df248f245ec32f05b642aa37cc069004200540b9816b1fee3f2477188bd0df20ffa45ec06500d23a2c0dd80671e6a17e478390b70f1e1ed442e8133001203cc19788771d563edc16c836f1ead1be603480671e6a019474580b7016a495c915874524a20d9c1d48fb6830b12641b681850a5224420c2c49903da018c0348d5d112e124c2518d5b0df205040b981771952338c031806900ca330c0dd80ed00ce342405c80b521460b7416c82db1ac2345c6a087710b3215041b7818519a51be603481ed00c6019c68480651986124c25180b5014e1be46718207041a0edc6a081c7065e0b6c0e18cd3033e06746468ca900ee03b43c146f986da01a40f680631ab6019466184990df2357c2158d49199e32a40a188a68df3018c0f6806900ca330c0dd836d1ab614fc0338d09092612642519255117a32a40768143242e0b741698d610df2348a45ec8a703ca048c45e52558932128448741ed894207b424c890ea49f0edc10652338cce09f413b86071a4233d4916c211110507b620a8421083e018c010801503da354c1fd8063083e10742108d75082a354c2728e0d8ebe334601080150d2e0ff2667c17309d214fa3d1c73b24591ad60bb820c88931e8c22441ed882a10842498499094612841b680b9016a018c00e8ccf1a6235440f686b50b3213047068cd10322426e2b6812309e538363b0806300ca33040338d0700b201e40e081c31a7e1dc46aa82dd0c22383235ac0631aa2130c2b286b50abe203e3af87d38172008491946b58a82018c0338d070aae352c1e38449101e) (ReplayFast.packedGroup 6 0xcbc46d44a39b0a0d9c13e885b1c2d0036004841b084a108400643cb8a7a1be2099c65907fd00360108015001a390c8e88e2a801b383c0108015001a0fec713400d804200542d983fb1c510026031800906da14dc65784170792329a004c06300ce3274658800b0172029c0068133127a00249248cb3195a183432884b5126e3d5c49a40098016018c658800d0266328c0108015001232b4853841d1c16128c657413380ca018c099853902f500260a0806300ce327403480651e36002465a8c990c2205dc49b87410c7a1c8428a400d80c6003420b8ca7079222b4297893c8793008400a8e0f07f500360318caf09ea13f41e48e0f0b5e16cc00643c980c6019c64e8065192e328c05a8059113222b449e8657195a4924235841f079216ac38d860f0f5232d484c83cb0c261d2443d87c302b609f4650827719360d6c10888f3049e0ec4194910719490f2e44c83cb126d1c6e05a80a700c6035406b8c9919420eec10645ab80ca018c64b80b5014e071c0dd8ca5249e32621e5c06300ce32740328c9700b2183c30c8cb48793018c0338c9d05a609f465042178432085c38d4011a17a200c030801107960f243c183310b55183e30882dd217a200c030801107960f243c18331065a16ae3a482878e3621c2099c5b50b6e32bc20e8cac801b32b485386f92491002e031859b01ca04cc0058657195900260328063192e06ec05c80a7096a019c64e8069195201643818f1b194232d470480d308f218440048061001a00448514009900a200c3dd90bd001204c207ac60f1295002e2cd813301ca01a4031800b0cae3562005c36d2442195c072813301ea002c095836d00ce018c6858d6b0c22333c91d828682570db4031812b19aa333c32b923b1add04ae031812b00c63c6c13b8cfe850f002c072813301ea0a1c34f836d01ca01a403386370fd90a1e0318657025709dc67c400b82560db40728133050e02e4053806700ca018c69a8d05197a34dc2d584b5037614fc69d84e91e361c0c6988d3d1a3e0f1423c861101a6002a095c36d01ca04cc05c80a700ce018c3e08d351a0a16ac25a8d3b1e3604ac69e47c18266039405c80a700c605cc4a745ab8172029c031813301ca34d425a8d3700ce34141b68021002a10643068d3109d20ffc7ab894b23b62462143c0630b5620dc43a87c102b625040b5c8b70e9a41f43a78725116218fc328922681eb04cc072836d00ce018c11280f5244216ac41b88750f82056c449863f08320a1c31d816b0c1a22dc45886510e9a22bc3929218912704cc1b680e501ea48842d588370f82056c43a80631c021d3c45b817311253806099836d01ca488466ac0b9014e018c4a7c4b11ad525060b58d37112705b466e416b82e605ac67447db8cae35ba31dc06700c634346828ccf1a0d183e325865112810e2e390871d0a2903d605c80a7026612c407a412b8c2219743f640f581ca0db405c80b700d2019c0318d0b01ea21bc6b58d6f0a52147490a84171246252c6a684eb24ae18446b890630db903d603180e51ada34d41b6851b199e05cc6a683c5008610646b780f501ef027c13e8d26813f01940318cc70376019c685821101a6027c07940f580c601dc03c8891191e33540f281a1112503ce169805921be1ea444180132132184c30780f501ee093c38d812b10e21d2445b409f80ce018c68582d300ca331c0dd80b9016a016404f8479081211c46b882511ac61f5c3ed80130fea03cc66a855707161662099c0e506da019c03281330c7638044a78ccf02e614fc273921d24b2106c84880cd24b63c9c73f8211029242dc448878f04fa42a47b482d310ee1024128525b8172029c893509186da05cc29f84e7199e424488e8dc382e602d405380671db23c9c35a82070776370a848c173017202d40538067096a3b64793827d0d6a081c6e1c1a71ed20eac0c990911b8549661b681730a7e139c28d80b9016a029c034806724b2496c25a8f331dc209f435a8207034e3dc41d5819324bb42446e5525b86da05cc29f84e7017202d4053806924b63fbc77084fd0d6a081c3af83b7033a1f4c37887752201496e1b681730a7e139c88e525986da496488e80cd0c7e01a40328e89029222dc85b874f0f1e198432e88710f6a22bc458885d0b9a1ca407a80f70e35496631f836d0172029c0348065096a3a240a48e9f116d487631d894f02663804072921d083609dc92ac36d02e614fc27380b9014e01a48938f04a43b18ec4a7836d026605cc29f84e7199e3804072921d026609dc700521d8172029c8938efe929f380431f80e5243a109474f894ea4570b6c3ee51fd84fa3dea6eac25106523ac24a7d21d084a380431d813301ca0db405c80a700ce253c46184b51e7a09dc7878035042209f47bd80cf05a6375445b805b0faa0d9c1ab878f1d6242a41284dd580ce3cf416980651d2602d4053814102923bac103820d0326069c1d58a271ba9253e90e84250836380431f80e506da008400a865d1296495492c8661128a0ffc2e692572456253c392876523fa222292ccfd51e363f7a92ac4250172029c0338611247312c479e521d8c760db490e92218a5214742958923023a22da90ec1330c763804072836d017202d405380691fda12d490e92211dc605ac10381a92239488603480651d1605241b088b6a43b18fc74f52178cba)) (q (ReplayFast.packedGroup 6 0x1f6e06680651cfe3bfc3d4c1bb025518ee0348021002a03dc0f6ced708423b620abc021002a055c0f6842101ee184e7eb85bf1db907b60348021002a03dc7e54157813e01a4032801d002a03340ab8fcb1f323a3427481730376049c18e819302563c220abc09f0842109c0ab85b90a6207b21f7c27d1ed907b605c80a70796128c7f04157819a019400e80151fae3e9c74a900909d205cc0dd8859024e3c440c9812b8f7242da04fc021002a027c07bc4e907f5027e0348065013e10847e58e7d0b6a3b9204fc09f1fae39fc2da81491db1027e2d985bf1d06052476e406d8012002c1b6893d00da07b428d809f126e192c394874910e6207407b8421083604ac855851b0a6a0fba095c93d0c96019466781730a7e22b4273812b04ee496c73f8eff0292370a095cccf23cd03de005806d013e24dc1b6893d0c9607b4004806301ee1ea43ed40f780160db449e809f126e192c0f6851b0e521d2443d87c300da226400480b9014e019c0318613199e05cc29f88ad09ce055c0ad863b082a03dc8938d0a81ef1054204840706da018c308812b00861fd478d80f71ad91fd610881bb0172029c0318d71096a1c0c69680d301e503de0318f1b01ed18ee0dd836d127a24dc32587290e9221c480c88791016102444c806300b218ec6a8843f0c2203546aa827d1a420b4c05187f511261d9449f489385a606ec3b087711a7e0cbc1d8838c8c27002c1b6893d013e24dc32581ed0a361ca43a48873103a01b4004806700c634143088d3d1e3634d420a8d3109d20fbe26f8914813f07b428d806d00160db449e8899001202e4053806900ce019403180590042005430988930c7e027c1f08ccf09d218ec69c8cbd207214fc1ff874119ba050432a85f3096a24ec31e8d35094a1a7c23588bd1a5e422c3b8893e813f002c004806d03da224c30980b9014e018c04f8d31082a485c69a409f8016002403681ed112618fc309851b06da24f444c806500c605cc456809f0c7633041f78d4d08d6197449d84a50e9e21ec3e1815b0376196491943ef8172029c90b409f83da0db4004817300d201943a0853f09c6146400588ad00da224c31f86130a3624f432e874f10f61f0c0ad86590c7e24f449d874f10f21e2405c80a7096a0f1420a889900c624d41f782770dde027c67c48938c260db449e80630f5224643edcd53082a1f6a42dcd3b083234c23d4c93d00c6333c48c8d3a8c2702e405380690042005421084270c26410c7518fa909d212d47ab83fe8c27008400a861309d204ca309c41b084202e4053806900ca197425a92131cfe05cc45681492122086613b8efe83db01b400581ed0f52108421384250c2602e40538067043248e23d4c1ed00160db449e80630f52417449b864b10b635d23d4c1ed00da002c03380630c7e216c68682190c27417449b421986da24f430986110e92495c43891cd127d07b6036800b06da24f405c80a700ce018c48a852303da34341e58d4f082a10641f68d6b1aea24d410c84b48797008400a83fa84333c6c32a8d77126d07b6005836d127a2454291806d0836109c48a87a90e9d01b6005836d127a002405c80a700d2018c1e5806d122a148c0f68d5b1f9210b421983ed1fda3fdc49a8661096907b61b6806900c614fc0b98d33235607b2036c3cb001201a44498c9700da18fc21c90431d4501b664b80091126139c1e5800b023a01b449a8e47115a326c28d836d127a02e405384b512761d3c43c8789193a250449d406d915a326c036851b06da24f444c80b9016a029c034806700ca242c25a893b0e9e21cc43c88410f12327421684951f9a3c9473e85e904fa05242e682191ece3b5c441820d038e0edc7d74c9d816a029c034806700ca3a247f88f330dde052413b8ee124aa081c1068193034e0eac92e4c9b80d246ac855490b80d2242c7e6842d1c81242e1b6851b127a197449b87290b9a1d244398841226e242a64cc745068d325e1e5800b06da01a40318d49129e24d41f5890a929f01a4031893d1232357c05c80a70cc212d449d8d591283126c48549198c9619443298937126a3d5c49d489380d2018c449885b1ab5224e1e580b9014e01a442d8fc9085a44221e5c00b06da24f41e5800890b7002c1b6893d001214bc08e88ac879702e4053806900c6008400a84b112160fec1fe84e91126216c1e58d58912702e405384b1004200541fd84e907fa242c03480631ab60f2e1e585aa90b701a403183cb00dd14ee03480671e6a14ec79947ed9e0e10dc78245ab8b5610dc21c8ff68b573fb421d8ff0879718fc3308659127624dc24d87290e9621e43c492570dd21aa449f4009801601a40318021002a002465485ab1c62429c21c8e3707961f0648583fd0936198449d43cb801201a40318ca90b5638c421c8e37086e38cc21690a71c6a16bc1e5806300d232a40328de31c6a38cc2da8df7029238dc70d8753116e383c45485891172436c3d4c8730e37207426f46f980d2018c65484391c6e10dc71990a7004200541fd83fd0a7a229c24d8661116916ae0318069001232a471a86570b6638cc21883c91c49128e88e84b2801b130427940098172029c0048421084e10940068e451c7e39242d984b0801b0024210800b001a195c71e8425084202d4053806700ca379c70e8e071c76128c45681491bf208341db83511c42) (q (ReplayFast.packedGroup 6 0x1ac76c81490fb501ae0008421083605f40328e7f039232947c6875300ce3c9c23b851b033a069c13e8ea51b6a3da403c806b080e220a3c3c0b9014e12c437cc4b3095316e488e424b884e108420d800108ee05f465280b9014e01a4033806500b23a8c7168fd91d0a3cb40b984b1096607242df85b91dbe05244488003226a3dba0becca50172029c010801502fa0fec274824b095210842138e3f23a212c2254c063004200541fd84e909ca492464e8cac8497005401083fd0bea329464083fa81e7019403181bf039232da035c2d3019e109c02c8003217a0504035880301e60184007824b0f0508b63c384a882fb328c652800100d2018c0108015199e224c7188ca9087238dc0be859b0b42128424c8df7207e139448783fc82fb01a40318ca9087238dc69680651bc6072423680d100ce381402c8021002a1be40be90bd0fa20ff42f385f91bfe00d4108822c8df301a40318ca9087238dc696846d00ca378c01080151a5e37dc0a483fd0df217e444c88771bfd34be2a0806900c632a421c8e371a5a01946f181c908da034402c8d2f1ae71eac417857c9a5f029c034801500ee01e46c08df1033e025a696c06700d23814169827d1c2905f605c806900fa05f471748939126329267fc06900ca1c8467cc71d0a3133563548385059d333e6528cb58cae16e464e4ca3996a3274652806900c60f2c2748ca31c36108470e4cb5994a008400a84e507f532c621284171a611e2e3c584d6994b0004650c5711185000e06782d30f42428c3c7800300b5325e307908a924b108c2178d4891ab01a446a890b921610942108fa492173e5c07bc4371f29002e0348063001221bc005841d1add027e04f8fc908763f3204fc43108663fda036c41b084e10947ee4009884a0022005c06900c621bc6ba40098842109c8024001801201b4000800b1216108420d842501ee027c7ed85b11fa903de005890b000203dc2128427083602e4053875f1936128c7ee40f7884a109c20d8421200a03dc7ea490b8012000400580690042005449285ab121610c421b8fc7013e48fc3af490b80d216ac7f6842d12163f22492c00900da0004005892500d216c46508c971fee10cc64e8fc8830b06142594ca1801610ec218806d0012000449285b100d2325c7e68c9d8ebe326e05c80a719a212ca64bc00b00da00240008925128a16c488e4945814e02e425949258172029c0348ff5086210ec21b8fcb1ff63fbc04f84a29233071c3ee400b800200240348063001621bc48c8d5b1ab2357c214890b1a912466034806310de24646b58d75082a242c6a7491980d2018c437841d082e35bc6a6890b813e03de1e5875f19a217d407b48d580d2018c6998d37083a34d2005c06d0012000400580b9014e01a403184b311aa242c211842f12323522485c8d5014e02e42598925121525063bf87ea924b029c05c84b3123333448184917814e02e4259801500420612485c5b1223a2426034806311cf357c20b8d5291ab029c05c84b30b62018c0348d5b223a1d7c6ba8cd10832353a3fac01521d217c634c875e8b5f0b4c10882b3110e023c204879d0fb2094207bd05d1dda199a005c06900c635cc6ae84171aa2002c04fc021002a13ac1fd400b80c601a46ae8d73084635e420e87a91ad90006036800900d2018c0108015001600042d985b91aba1ea46bc841901ed0006005800900c6008400a809f000235b420a80f781ee3542000c00900da002c04f87f50b6a16bc2f8841500c6008400a88d5000203dc69848d580ce018c010801501ee341a000c8d50ebe000423580a700ca018c00a88931aa633046708753037603544518d15089648cc34d85f7013233d401d8c8a88970b64031844a91ab0194031875f1126354c6608ce1037603543a986ff88d6018c02c88a31a2a01ec16c87a10f3222f446a923308971bc43e986ff1aaa352c2258d2091ab02e405380630042005434d85f70132114c67a8c8b1a960ab422d808e917b1a443499232914702dc031801f11460a8434886930cfa48cc03e8d4a91471a6c34c82bd246601dc645489389d20f2a2f8c09f0016018c004806d0fea35bc29880630b5e1d7c27e84f507961c8c6a685f11033206448483eb122d1fd60318021002a107c20c80f71a99027e005800900d2018c01080151ab2027c21580f71a91027e031800b00d2357427a809e82571cfc911409f8016018c0348d331abe1d4c0368d5d0b5e027c29884fd12461d7c1e587231a9217c41f68944813f027c005806300d201b46ae800900ce34240328cc30a3604ac198832f0e9221cc438881d203241ec28d85310b1224946e889308257018c0348d33016e02d40958d410b120d2c1ad83a88257018c0348d3306fe16240b9806700ca14c427e83471146235447391b911ad027e005806300d201b42c08d5c801701b4004800b013e14c409547a98ebe18ee05c80a702af1bf4259412b883610cc21683e10172029c034812b0b6616e42518ffa825701a4032801d002a484c7f78e8902e616d40938ee1063a064c0668149037604ac782409f80da0024005806902ae16cc04f81730a7a0f2c31d409f80da002c00481570b6601a40108015013e03dc31dd1ab1f19027e004806d0016055c2d985b50c76027c29880cd00d2019400e8015024e0c740c983cb0fb6108473e87a91df9) (ReplayFast.packedGroup 6 0xdc0be806900c600046998d31082a34d2000c17d006e1f8c3dc803d194a00042b8806900ce0194031805902e61d4c37f853f08e603cc271889b0a321d0439e88a30c1e35846a48d091ab211ec16e80d50b42226449b893f129e1aa449a83eb0459183e0be80370f721f8c65281730ea611cc000857100d2019401e853f09c614643a0873d11461bfc44d80f30c7e146c033806308ee200c30784150b42341c6aa8611126d183e033806300b2342c6b88611126e22c44a5889d03d2183a451c0b9016e1b7c8d786dc913701a4031889399c2339c20a8ce28fc701a403187a91a9235642158d5e8f531f2c6a984151add1bfe01b817d0f7232940b980b5007a029c10683b7040e06741b9444b882a342a07acc8f082a322a035cd21082a349a01ec03702fa329400080b700d201940318059003e166c03580f50f52224c2258d4919c6330c65485bf0ebe07246ac87e308da10ac6468d5f00ee00f4065845f04fa348c169822d110e1b9c15182a91ac2345c33c82a08897224c032806308ee226c6538cc119c207242df875f0f9635343f185371aa6322c03b80cb0dfe228c01d8d1519ea112c2fb92329137018c44d85bf083233b44498700913710641e2841508ee224c2cd80b9016e018c02c87b91006339c6b781c90ebe1f8c647827d1a4e1f4c404882f00c215fc30386110ec235c437886dc8fa701dc16980c90f551ea607a803702fa329403480631a6634c466e84150b7e34d207ac06b0b3600dc0be8ca5000201a403181bf01ea34cc698847710b610541e28d350b720be43d4878719111ea605c80a700c6016403b80c70f5636ac25942f980c601a46998477017202dc404882f00c215fc30386110ec21be469e40f580d600dc0be8ca5000201a4031889301ea352417c8d5f03be1c062b887a90b89182e3c38c8c85f3018c034842b1ab206fc3af80b700d2018c00f89450e021a4434c86f30fa6348c1508d611aae0b4c68b847b0c160be23fac2a9055a348c1378cf681eb329429880f48f0f02e405387f5096503d6000857103be32940be803711261d7c2e2806301ea226c65340f580d605f40008571063a1e1c31f860d06c633fc30080f5121f01a403387410c711e1e65280010ae2077c0be803711261714031890f0f0e354a487cca502fa00dc000857103be224c3af85c5113702e405384b30d2e2062449c01d002a16e42b4856b0f7205cc093480380ca018c66087d9882a331a3e5c41f24751ee603190a719591e7e42186e88df31bdc36e44a38172029c3ae84a30b89092e05c80a700ca018c66084150832331c37c8cca80d700dc0be8ca500d2019c0318d091a0e105420c8d0b1a1e16e43d44037994a02e4053806900ce01ac125842d086600dc78f8e051e663cdc0b9875308e6128a01bcca5006e1e7c7ff80b924361e7e01b824b086610b40358ca500d23e547188ff102e61d4c239875e8cef052431dc7b900b511ce00e801509ce049c2b5853e806f092c219842d00d601a42398677006e08443cf863b04ee3c123cfc069063a3c2a33bc0691c6218ec71b4473849610b40be80b9014e01a490981571d4509463c7805a806f092c01b8433085a01ac652800100d2019400e801502e609447478ff10392195c441859b1dce03340a4805b0f2a1f2c0f781930a62049a128cca50ea605cc125842d00d6000405c80a704fa09440ab875d0ae201a403280591d123dc477085c50392052429f8891115a138c00185790a321cf445c4251849610b40358ca500d2220c7b8824b085a01940358069194a220c74480010ae202e401080cf05a61e7c3ec86070cb2094484c8803162211cc23d8fe91fe619dc229408f8566023a441c5bf0cad200e44d83eb112d1e7e05b80b5014e01a400a801f0dfa1a4434c86f10fa61e7a3ecc0b9016e02d405380690042005400f86670d261a6c25984530db21e7e15080991fca3fcc7aa879f1b95092e035817d194a0004053806900ce01947c48e251cfa3c940b981c910063f1c068846d08723f34441824b1dae16ec3af889304fa3d9c16987d9049e0ca41978faf116b0edc002489380d2019c792821104ee3bf23ecc06900ce3c9416980590fb2426485e8d0100ee3d446e082bd21491e7e335879e849701a47c48fc708da38940b980651cfa0524125488380d23f1c23680d102e6019473e888303da16840a488ac910701a40338f2500ca39f405a80a7041a081c1db819d1bd5200e05c80a7096201a40be806b1f123294712817300ca39f42df8ed70292200c43b8363116d21de31f864b0ca6194445888b5115e1a5c2e985fc900705f4035806900ca39f465285bf1dae05242488f891c4a05cc28d8fcd087a1d4c40588b70fb721e43a744db84fa3da2125c1c90a36166c29b8531116e22a43a78873103a136c25e84bb043304c42be882f0f7d01ae1258421083605f465280010172029c034821900d605cc29c84b12425086623b80b9014e019c03280591c4e37847018657096607242df85b90e061fd46fa8e131afe052403b800280d700042b8824b084e108420d847702fa329428d806900ce01943c38f8d1cfe3c9c3a981c900d614fc27185190e8a1cf42038dc30431101e02c80cd0292224445b9251192e22e2035c421083605f40328e7f00ce3c9c7c68ca5003a00542cd8531024e064c18e8eff0422))))) (q (q (q (ReplayFast.packedGroup 6 0x14034800f071a00fc2dd875f06b6003c002806900020e3401f875302ee0f8c0a288b70a3618fc08388a507ca383c45443e58e9e21cc42083e506f222821f2c69b0d2a22bc8f488b287c701a403292411d110e3644183298cae0b662db88c2845b16fc25841ef8172029c0cfd033096100f601e83bb00d209f40788883026a06660cc842d08663fc20cccfc708723f3209ac0b7014e008400a8cd106321a6c1fe40f180d216ac64d809e807b01a408380b9014e008400a827d007a16ac04f84b107f60ff42de84ef0e42023613785fe807b0eec01e403f807e10dc2188fc6807f3f242168fec807b441435a400f800a0004034800f1d8e00f4760803f011a01a405c80a7087610e47718ee1033212c2046c27d1dcd00fe03480651ca203b40338eb5020e387c0198059004200546ce8077018a00fc078879d011a09bc75790b704221e4400987af07c6043476b84d307f503c60348d9d018a041c70f8134807f01a46ce80c500ca39440338eb5020e387c0198d97007e3b3c050c1c7245500fe034836f1d7600fc156826f1d5d00fe03380691d6a085416c80c521ce0a3a01ec00100d201940078e5101da019c75a8ec7020e001470f87a505a61e3c3f087b5025e3b3c01e803f1b3a365c1b791e51d7500fe0008005001e01a4763803d0326041c70f80671d6a1e943cb878505a6033c0538015012a0a8c1bd82fa807b01a40328e5101da041c70f80671d6a1e943c787910f5e00cc08684d307963b5c21983e907ca3b9c13b8eaf112e1df2007c001000a00cc034806700ca053c01f803d033e07bc05081bb037a39cc7308e891cd610b421b8439013a1e9473e8e8b1d1e1e3c3c8875321521ebc1e584d3021a003c078824f0f1a24f429e88b683df0014000814f00d2019c03281ef1e663a247b881c381da070a0f7c0050002053c0668033013a18ea0d2c4d30219067e01e8005019a0004019806900ca069404e81ef033e39ca0f7c1a5013a001421c803d00020334019819f03dd02762cd809c83df01a4032827d1d1d069601f8005000201940348e8901da053c0cac0cd0066239201ec03f000a00040a780cd014e01a40338065002a064c0cd8195007a3ccc7448dcb1d5206ec04a82a3034a0afc15b8f051eaa42dc10882d90fc9069603280691d12019c7998f71034a1e943ee878f1f6a1f841b791e31ea900f6000819b032601a40538065002a00f404b8d90807b064c000819b00d2029c0338015007a025c6d3403d800203b40c980050872066c0a78069007a36ec6e7827d1b66070e87787a4834b01a416982db05b23d941b78f44833f06ec33b40c78376033433b403f818e06ec0328069037e3a340028001029e018c08386570b6616c401f817b0f0e06dc44f40c78172029c06384b0826b00cc3c940c7800a00040a780cd006604d406341998b721e1a09ac7930f91031e2cd80050002053c06681ef007f02d40c9801d00d20004002803f1b2e06442b1819b0ebe326c6e08431086637346e785b3094500fe0c9803d814e005404b400580d2018c00080651a66330c076803f1ab600146718143037604c485687c9007a04d46ac85b90332031c30541998b72166c031806900ca330c0dd814303de066c30541358b36018c0348065198606ec0768143026242b43e480a7002a03540f781930336025c646403d80c601a40328cc3000234cc0028ce3037603b40a18131215a1f2432b8d5901aa02740f78193033600f4646409d8b42039201ec0d500c601a40328cc3037603b40a181310f7a1e143dd80671a12029c02c8015012a0a8c04e8d17007a0adc25084951a46226416980a2813b018c0348065198606ec076814302621edc86380671a120b648f1403d814e005404a82a300ce01a40318d09056e348c16980d305f900160348063007e356c0328cc301da02e40538005007a12c46ac403d8d6a0eac031806900ca330c1db8d41038e019c68483bb1a460b4c19781350f7a1fdc1c68761013a035c01e8783038601dc669819f191900f60318069017202d4236849308d212546ae8d57127616642a7880e800b01a4031803f1ab605dc2df8065198616d46ae81c91ab211b4076809d03f6019c68480a70a6206646698079007a0f2c3f1827d1a46035c0e187831a820ca4002403d80c601a40338d0905a6348c13e803c8333018c0348d590326019c6848059033e323403b803901960f2c6a487e3224a09f43cc8d2305a61e8204ec17700ce01a40318d0900ca330c05a80a7220608141038d5d07760edc2df81c91a4635046ac82d301ae0cbc23687831932225201fc06300d2008400a803f09a613541fd8d48807f018c03480651986051c28d8107016a0074116809d191a00fc6698191034a067c0bd9195115100fe031806900ca330c0a38107045a027464680a7002a025c031806900ca330c0a380ed038204c43db87af013a323428d81070326043401f8cf7033205ec454856d23290666053909f22910276031806900ca330c076809d19a607048898198813b00e4031806900ca330c07680671a1202d400e8191032604343d687b10f6a1e7409781311a8202741b7808b0fea345a116c51b00d201948d385110ae216041b689150a52248a0ccc039033204320bec7b10f8d03ce01080150ad20fea01ec3cb0fc500de3d18936800302e4053803d0962) (ReplayFast.packedGroup 6 0x19403180a3018a05ec069846b081211c46b588b11aca417423d88a91a9e04361f488a681a7028c0318001020e0194062817b112233a40068005021a034c6ba8419007e353a086c0630002041c032817b19d200146b58415013a353c45680f30b91034e0dd806700c63434076827d1a520b4c06990a2818b018c00283291ad610546a780c5016a018c000800d01da028c00283291ad611ac20a8d4f021a029c105820d02320f2a086c06700c6343402c83bb076e34a46a282d301ae0cbc0e387ef11220d4c44a40f18f5e042a051c063001a001400080b5014e05040a18ce90146353c20a8d6b06b60b6410640a380c600040a18ce90282019c686800d020e02d40538021002a028c6b580c5040e08341db8d45065e48a403380650eba0f2c66884ef11c61c7c1a340c581e6000408391950795028e64d81ee801b0004031800d014603140a281471a6d0316051800500ca018c65e84251ced028e0008107001a377c031800500ca028c65e8421110648d2051c001001a051405180630002041c0068ddf000a487c20a88831a69028e031800d000205140838ddf1106028c69a405b8002041c1e4400d80c6003402d88d51a6a001420a8d31014703c4925405b80c601940068cbd00ce34140028001020e00fc658885b1a6234dc1e2805b0f7e1eec40480c502f2337444881bb0146166c2d982f91a71028e0318065197a06ec002885b00ce341405c80a700d2016425a8f1b1b561c0c7bb8d1f08f2034c05140c5800a018c69883c5196234dc42d80671a0a01a42df8f1b1eee11e465c405b80c60034002803f196234dc05c80a7045a018c006800100ca32f40768cdd037604c201fcc9b0172029c258800f81e61d7a006c0050172029c0348421084e0034066800f21f23ea41168ecc801f003406680cf018a0014210800f1ec236bc0d58ebc801f02e4053800f0e0612ca007c069000a1084909800d018a36fc00080651cea03b40338f21006609cc77d8211014e008400a83fd0132067c2f382a30f661f3c115400d800200cc02d8005084e108405c80a700d2003475190f91f5208b4007400d801a00fc46a80f180420054072c3fb01a30ff42728eaa807f00341c6800f8f1e1ed43c8800100660014212810700ce0194031805902f2224401f8cb51d9639dc791847b10d206ec0768fa108e20f1c007403f800201943c787b5000a10847648e75037603b4098400f801e004a01ec1c90261003e12487a0801b1e3c3da80050842106c212800100ca3e3c7c68e7101da00342df885d1d890036002841b00ce3c742108f8d0f2e1e143c787ff215202e405b80a700d2018c00f84b51e361b843818f771eba11e430882d705fa430c35982a30cd23d2a002c0b9014e01a4002800f001a00f401f91ab01a100fe01e800500d2003400780b9014e00fc7cd843901a308b47ca403f807a00040328069001a39cc0028145001e00cc4418f9501a209440068005000201940348e73028a03b4007803d11063e54068803f0b6a3e640e4846d01ca16ec0788f5f077204d43af40f180d2019c78f805905a6043201fc005001a01a4000800f00ca39cc0a2803d11063e5406880ed00ce3c7c02c803f1f32072423680e501e23d7c16987a50f1e04363d0807b00f23d341b78ea081e30034002800100ca01a4739814501da003c01e88831f2a034401f8f99039211b407280b5014e0ee41058193026200140068069000200cc00780651ce6051401e88831f2a034407687b70f761ebc3ca810d216e134c42c8ef881cb01940348e7300ce3c7c02c833f1f060b6c19788950fdd00fe0068069001e0194739803d11063e5431f851b00ce3c7c2b8836d01ca24f401f80f106fe0cbc19f88da81e301a47af81df1f060ee447983b50ff61d3a01fc00500020194034800d1ce60514007803d11063e542b880e5115a019c03182f3050214d442c403d800a01a4006800f0652242a006c00f000a000405c80a700d2008400a803d001a00fc0788f73086e10ec7b881851ee903c601f800d001e0004002803302a20514076846901e206ac29d87a50f221ebc0cfc0a70042005404b83fb03260692078c0690172029c2d580f1033d11a60a88145019e041c05c80a700d2019c02c84730b5611ec249843b1e6e3fac16987a50f1e47ac2348ffa8927051406780b9014e01a403380591e6a3f9c16987a50f1e47ac2348ff488f7008400a9027234e0fea239c151028a00cc03489170a761e943c8877f04ee1fb42398dcb086e3732239c21100420054159822b0bce0ff2234c1c919550546067803300d20194745843702a210ec744805b1d1e1e5c3c281ab1b22019403480671cc20b4c05c80a70042005425983fd0dc217e417e82b31cb506ae05c80a7002a06ac88f43e38f3a1f44573408b8566022a01fc0050002003c44183e3007d0f96083832487c7041c0bbc277064900fe0bb803d00d2019c01f814501da22441f183b70d6a16d41f284391e663dc47f787a5039244521f2c14500d2019c02c8f371fe23dd47fd82d301a21e940e4913e87c700fc034806707c63cdc7f88f751f720b4c068891887c701a403384391e663dc47da82d3019e246201fc06900ca3a2421c8e8e801b003c0028069001a027c4418198801b003c0028001020e02d40538069071a00fc0bb83e3207e081c2b6800c87c7)) (q (ReplayFast.packedGroup 6 0x20e406981308007002c44180b9014e12c409a8001002205144488005084e106c019805b001603b400680670b66000c0dd801d1e56070c078401d8b3600040088145000a109c20d81350016146c076810708ee00f470787bf0a6e22a441788b7014615f2001c06700b23b747598edf039211dc13e80031d7d004602d813500160004006800500c600740a1808f002212442df85b30b7204cc675401180c6001402d800b0002003409a801d0286023c44d85b50022354420a8d6c80230004002800d001604d402d801d0286023c44d85bb01e61f8c08380ed1c1e043405a80a700c601640e484770ebe09f4008806b0e7a1d14169807b01ea01dc01c80c921be1e0c3cd832f025e0d6c102412f819202dc05a8063032607ec0458277075233ca008c00508ee0724000801d0286016c07987e3001a002c09a808f020e383c2cd810d00c6016413e806b05a601ec07a807701921f4c417857f0ec200440c28693103222f2008c00500b603cc0e4800101da11dc006800b026a00740a1808f0f060cb444d85b519fe018c3e5810d0a3601a40338059025e18f430880111295061605c80b70de21b6a03dc7e3014e018c00a80990d360af434c82c31032199c6a68d1519ea181c06b807b245904ce67084190e02067a086c0630ea61ea42488883033e1064670408f820e02e405a80a7021a14fc26084f30ada081c258889a803b016c09a800b001a0014000808f003a043429f401d820e02d40538063003a005426084f30ada1594103889f0322025c63f410d80c61d4c32b87a8811f04d4005808f0a6e22da047c13500b621dc005851b000203b400281071c1e22a43a78873103a023c20a846b02f6166c03188ab0b0235440e48218811f002c28d813500b621dc3a78879101610fc09a8001020e383c08688a880b70034047800b00b604d40008107004200540c28e0f026506163a98021002a034429f405b801a002c0478753026a016c29f84e50ebe33442fa866682f712ec26b41318a3616b4456408f811e002c00680050002041c05c80a700c604c40c28145033e0f2c299817b032a339c70784b0832b139403380631106342c306894b0ca638344a4417b828a0f2c076810700c6181c0ca8c9b02f6339c6b18471078e383c03380631a161ad41db80611a8620140e3832f2091067e0318d6f110633b20c2c00b030a14cc006800b030a1d44098808f07c204d428d806900ca22a429b88ad06da15c428c84b909ae207441a85ac830b0f2c09a8131011e002c28d8185115a05ac062c0c510f504c609880010286002c28d8135033e05ac43d883910f2202c45b859b0a7e13840dd808f07c2001405c80a700d2019c03284b10b4a15c423b8cff0a32243c3a2873d1162192c21f84071e7d067e0058021002a47b2098c001028604d400588ad0a6e00040a18135115a06ec1f0800b0a3603b40028021002a22dc0c283ff115204c43df882f034a067c3a68477002615f20d2c7250e524864458419f826a002c0008143116e061445488910376023c1f0851b01da001403480670e9a21cc43c8871103a202c80c819f11721da43b2869f08f20b7c31b90a311620334304843e833f01a4032873d0b12146425c84d6830b00040838e0e811f04d40058001004200540478143013a4744456408f800a107c210800b011e029c0318021002a0fec1fe84e50ebe17d434d80991925023e002813500160004006810700720f2c0cf8e0f09ca008400a81850d6a0eec3af923d07fa032c20f842100ce018c02c85f50bf6343c6b38d2b19fa116c04741858842008400a924507fa17d40c2419f82f6002c0cacc810795061600a802107fa021c03192450bf209f466c82cd19b60acc4658499117d05ee05c8021002a48dc1fe408f84220b4c04785af0f3a04b4822408d84fa02320bcc5570321054614790e31a0104d61b0800c825f35c420a8d5481e7019c031844b1a0d03c6066803f213a00f41f78fe081a70004076819481471d3c009c4bb0f15002e069800501461084212841b00263f54079800b0002003465090030b9247f40338f3d028a03b406787a505a61e3c3da90a904ee04bc7878fbb0faa08441db8dd48027034c00080a3028a001420d8033084a03b4083806700ca018c02c80f102f6224465081351c1e16242c088a9117222ac25d84d7103620942a3854908e20f1c0e081310f6e1efc3e2801310120184396821721c23ada09ac005084a106c01f8fda81e30b64069cca1000a034c051842500020514210803301da003408380b5014e019c032806306da22dc0bd865700163cf41b3820b032609f47bd87a501e21e42069c0b9014e12c400080a3028a0014213842108361094006810700d201940058fd50a2215c409a8e9f01a622b209ac06500d2144405c80b50269034e0338f3d004200541ff836706ae196446d8eb1126d031641c85ac81470014000810700c6028c20e8417018a35340698147817202d403480650042005428883fb026b469c92b859881a700140518417083a018c062805b1a99031600080a3000a0ca40a3810700d20194031817b0a2215c40698e0f07960312069c8ad06da14a445b40c580ca01a42888423082e041c05c80b700ce018c484919b1a0e22a428e8523115a22dc2c480c51162184437c8d54818b02e4053865b0965028e0008005020e) (ReplayFast.packedGroup 6 0x1ab48ec82ce903311848d085a4902f1d0c12e85d30cb218d2407c5d90ba64832404c8dd21b5201e35486470dd120160ee8372900715d40e8879915c51b5e1c791cf0e8a1b5a39ac65f0e691ffe1d183728ff70e8c1b847f78e521cac5a247f58ca6194463147ef8e4e1cac5a847ed833a06423f2ca6d06f62e9a3f1c005186d1f861c783bc8fbf2cc45c1838518891f762ba81c0812b013406e80948fab2e641bd8a5e8f8b15d40f587c48fa700f41b847d186ee0dcc17482a08f9f21cc3e5c841226d1f2632885290f8217aa3e3c51b2289108e21a842f08463f1a3e2d0dd0e991f0681087488c17194430547bf8aca130c27691a7079e1f7a3dec65120451eee2ec82310bfd1ee634b85d30caa17f23dbc7410e45195e62c865718a11ed680c90728f6715d4414888b230e1ec61f7907a8f5b1ab432b9097059d0b9e17382a08f5319443c1430f8d320c3a3d2c3a906e11e864a391d28f3b19b43cdc69f2129182e1f5860a8f33195c84b878e8f2f39a442347958ad606441bb479387e20e32173c5d905cd1e4614683768f1f1ab439687648f1b1d343c5c873108219da3c3c3f1234918ee12e863a8f07173c87f8873108221442f582ab22b91da61508370828f1cdc39141338eba04bc0a3848902651d66146915c8c131824423463d87e218f23a9c5cd0e52433a3a8c31307791cc63a183448e0702ec1024701862a030237fc3910a991b5e01e86d68df30c4c38446d786a20d0236ac2eb06e11ad618a90f28cef19448f443598e7219941ac875688cb119483885ec8cd719142f44669a0e2474a2fac7290be9196e027809a8caf1744356866c8c7b214c42b883b102e028c15a84648c771d0c1a0462585e60b1a309cb8f06f62952307c0df012d18361f886510c1717a481090fe8c13208c26f4287a34a0a1a303c045059917ee2e986550bfd0d4e23e83528ab713440c7855a8bf311f422945f58c861d2a2ddc3f1000916d61d1873f0eed16c61ea848508a516be25d8b7a8b5711f42e0457f8e7a1c8a2bec1e703c6271a2abc7410c7908b61168a208a9f02f41d4453b83ce258229ac8531076474a299c4a10b591396265802e89c30c3416644db8e5e0e143b344a38746128a26ac4910dd112de3a0850e800717443948002896b14dc39b850e89471cfc3bd44939046211a23dc73b0c79034639480d11efd11e632990fe88ef191c8fa44738e421c7428744718ca61d22235c34303a603fc0c8446987c2180a225c64d0dd5102624486da880f21cc3a7440387c213721f7c37f03020dca1e5c8630dd10f2625086e8878f1cb43548764878b2e943548b9c877700bc037c4cd0e450026004806e871b12ec403836da0ce135a003c0071a6d0dae412883286af461c2e7919910550d4e2448708867f420c26f432d8a3e137a194c64d20450bf62d682f9896e1d3a173c21d0c050b7e32c85fe85b31a8c84542c3909e22343b342bda036405a149c6a9059d0a3e33085fe850f21cc87f4251880617aa125c3ed136509264398748845b07944c9420b8396082a115c2eb0db5087e28091f0843308f4872421781f20c8201fc489007d0016321800483df038c43f408b8922022a005c6950015027e21387ca80db01b404f41d18d463e4a0e4c2e3052504c62b3813080d71594035403383ae00ca0bcc1d702f1071e39e8624819f033c63e41c38c8247220e0c38520e506ee0ee91068357159c39841a581fe455a0cfc1d122610656349918c830b045c8a0416b86d61d620abc68120bd051e22a845307b6460209ac27b04fe1c2a099c75d0ee61de438f836f0ab504c60c5855c825f062c1bb410d815602b4150802d08a503d624e85a481e70e548b640f183f646a2035c18b00d503b632f873281cb1c3c33940d98e7a1dd2069c01700560ff2068d1630e99032e2ea86930bfd02e637788430e9d02d62c991b6814f3e8c7d6866b1e9d028e1f88456813b25642918964811f193c324865318bd022e210819880130024437406f801235bc0378d74801300242d5407b8bde3d6c375404581b20112035c4c30ab501a6065846f110d016e39190b500b3177c017403f8d06114a01ec21f05cd00ce24385570b31007607f833a802b15ac2f840118e8218ca007c21b04bd003636a80bf0dad002e14c82c6800b1ca42e691ff0e95000e143874a8003002c001800500020194006842508363a04210803f1d2500360328063020e332420e8417198e330464d800f028d002e0328063000600340028021002a004400e8033196e220c0058cc7248e034481f403380ca02e40538021002a108421384b10016039474b401d8022000c0068005000200f40a780cd084e108401980650172029c0338021002a12c40058e631d2e0ff42f385f904fa39747368211216e1e443cd877f003a08ac54c8d92807b018c00180650022001432b800b198e02749238021002a1f0200ec19b0115004600180050022007420d84270b72019405c80a70ebe326c0ab8e84803b004400180051ffe326c12540118006001400081070792002e03288030836108473f4003800a01a4005805b0022106c2108003007a01640f685b50c26072400e4059801a0014008841b0842109c02d80031fb2019c7938001028a070c26d403d80160034002801108361084213805b00063f643a98001028a04d428d816b10f6))) (q (q (ReplayFast.packedGroup 6 0x2054427887b08c61d3415780e48bef32a445390150bee2aac1bc8b628bef11e428f86550bee25ec11f831f064a0d2c0838ddd150917de08b8185064a17dc542465588f2195411f831f064a0d2c083908506f21cac581465588f2147c1bc8999022e06141928b030bef415c395818122c220a44844479803e229c23c88b720a60e542fb818106e2315c6298c29179222c414684471056213c3388f7f0d3e195462848b788f2135c0e84479a11211e2400c5070c7111e623c84d712d111e623c908909ae304a23cd08908f1195639d87748bef17dc1af873288f3229c23c865509ae2af232ac479114e135c489447988f2195440091bf12f920061b2893712d9195623c84d706f246fc4cd447990023204012852109ae11e454d8aad11a207ac223849d11ca16b441a881d10a219547bf8ae488f324dc23c489f899615fa400c4d7193d1ec61bc8baa8f5f041c32bc34b064119563a087230972133426584d9046a0f922a2c35d2385135e1b1916a888b08fc300444381522b9a00fd089003d10f6265872287df0de455b436b87de23ca01cc5750e4e147c8b0882911161ec4479401f914e00e464c803900c2227400f834e80c32b541bc8b90803f00e400f8061194618fc1f481d10a46004c87f41d195a60de45c74061914e007c01c8c81004a22dc0c081891946111c1f48909071a20ac291884f121e195a01cc8a7003e0dac01c866319162c340308447194101862ba863f03a21e64030852921fe21d43d940619822195460d403986d618fc00f8039195612ec0308be3191e24d42a28b5080c314742ba889f10e643fc5a88be080730dac31f801f1216250c64e851d03260fa424c896921fe21cc43c887110f6204440e88511016406441c846108ce135c26f882f087e10f42d68445088612f401c814f00c2042c3d7880099370de45c1490b86d6007c485893719352f6e82b831e921718fc2ba851d16a2227c43990ff1005227e25d881d104e135c26c88f307c2041c0c0890a90072ab423cc37916c90dae453801f1902009445b8181031211e43318c8b06d62c323dcc37916e1198e55f837916ed0dae6508575088e12643cc836b0a52243c6084479914e007c45b81890302320423c86970cc6147465584bb0f72206c41288f310051ee6640802509ae0f842fe800111c9198e3318943003e229c331851d190222dc0c484790d2e465c012890f0f722e0c5be907d10e621c44289019105d1ee66408379158a2b2c44f864b0d5a1c8c8458745070a29ea331c8a7003e320445b818908f2060465384bb0aea23cc414882d104e21d440f888f106a1e3c28e8c8f09ae16941f0842b0f7243fc5ed4479916e0604331847919572dfc644c379158d11e623c8803991e2f8a23cc51d0aea23cc414882710ea20d42d2849917c211e45ef4663916e06043318943116e06043318c9d116e060433180251006243e2e98741121e1c8c2658c8899532e041bc8ac890071264257800d10061a8c80586530c9230e2401c80306f22e02331c663194f323c64d4663897615d44798829104e21d440f88350a3a323c26b85a5094210ac87f8be4803f198c00f45f786be0c7c19090570bee32960d1875e99472a8c1bc8b5a99432a7c1bc8b56993b2d641bc8aa099372abc1bc8b66803f397c00f4c9995660de45b5489d95820de45bc434f97160de4568401f9902229c45b81870312009444f889d1912007c1a780b699130fec11a8600913b132c64440b7804a00bc44e80b70f49325e4128908991f0fa45a8851d0aea0e342238c8d97520de45764c8b96d20de45584c898e6e227c3914c81823e31fe122832498fb0d8c3ab4b5187d2126428e8b4ba0de05ea578c829103e05ea401caf11592111c40148b7916e1f4482b8019005a0fec3004b31a29a18e258ccae70152073c8504ae786ee46cc1b94a9985ee1baa52fc8b70c0126ce17083708ed7218c430885120321d943b5870f23b12696351872f0ec9253e264874510b10b9e1bb837305d20b9a4a5c6a305ee20224a4c28d0cdd03ce0798bd8928f04e443749458ba618022fdc6970bf524fe34b860481e715c407949378976111c49ac51d07d2126426b8461102a2082491c72b1233420c0bd491787d205ea485c8b720ae1f4430180190eba036a458cbc9116230a480f8c5281b706c40da80db0131242625d901e85cf0b9c15085b5803200b41fd450990de1cfc1d185b5240e055c284872291e712ec6be48e58bb2175c2d148e38b2606aa46dc525115923564d2874a91971cac3948b1c918714a460048bd8a3a2ce244fc189030e062c04085d90bae410444f85a29173057481648b78bb21f42459c52916d522c661484bb17fd22be2918b18915b273c28e89b8913b22742d14025810200943e848ab8e4e1cac3948b4a9153062482b48a78246229611f832491471744350866e86d716941b5854a91431264374479f89361e7a44fc59919fd227605b82a09137221c1b98899839e06c21bac08101060dd244bc4c10afd168e017859f83121f422cec59d1f7a168c76a459d8b3e167476845a19da63eec2d08fc0912b020403f81b491230e541df4887836206d406d820c91070b84150487785d61dd2437c3a30e7e1f4c1a344a389460e8c39f886986e2055c391485d872a1dda42dc6a3122121662ec872290af1fbc3a6482f8ba2) (ReplayFast.packedGroup 6 0x2a3453c91bf12de07ac812852d10e621ec42882b5107245742a185a685a32d443dc88e306f20dc41468b6905a221cc4288aab22b90b468128b4a856b209c4288549193a15c434f877a82a3238c1bf8c8b056a2ae44608a8d14f2173c39591bf12de07ac812852d079221c443d887d0fe220e43fe85ad0b4e0ed42b980d705a21c6419b8335025a150c339821502a10b463958a8d0b9e23040f590250a5a0f24439887b10fa21b441c87fd063616b42d383b50aee15cc06b815122ba111c54f415185a2054216bc0d70dce0b5c3f442b596a20ad43dc4b5186f22bda5a5d1bf13190ad64718c8b0e562d2c1b78b5106f2089415582b505620c7c1928361034a06840ce898d1b1636a46cd814904f632125a8c5cf0f912d2e1bc85cf20ae0ddc192828d022e2634812887310a219cc555c44716ad297e08688e317e6305c39e8979123926ae1d1897f86961d624bcd053072a21740c0877506e215c434f8869051a12e464e92010a9125de1b880c5043a414249ac749124f40846f7490b908220746f7857b09b123c608681d0913b2e0c485899a90c30de4543485586f225f241ec3eb00091f4e34e875e8f330de4541476b95ee0de453c4493931a0de44b743c990a621d4812891c86cb124c22b410d8792043400f83650e672b3c1bc8b8688cb3a6c430436587920d94086834e86cb2f6c086836520ea0f242328ac1154625cc55985250719119664c85a906f2149439942af855e11923acc7d306811cd66158bcb071a30022cfc0290b3d1cce5bc838d16b516a64c8837912e504361e4810c8af3147452f43c98e6e0d7c42a831f06421d5c0ce908e85d30fc40bd417586d21cd2086c01f17b604344a7817506f22a9456c9075126e2ad20bad0750eb22db2086c10d0e660d941e4857920ea0ba42ba85a90ed620f4223879906f225dc4bd896f02ea146c1c6483d96a226d23b5c57503d60de43b58b5115711dae2ba84470f32329455d8ab702ea146c24c83eb11e2169a2d4c83d03d614ac2d38379106a2a7c40e8aaa85d341d439b83650b521dac4f382e913751dae83a83790ed62bb22d4c5a917cd20f61bc896c8af30f241b2810d0e662f6c39b9075124e227441e83850af241cc4478379107225c4558890f83d614842d3483d87920de45ed810d19520d6453d46b189be028c2bdc107044a0c922bccc8920ea0d94487872f070a15e42bd81eb06f223144648ab107e2148424c85ad106a20cc41e881120321ff42338767076a032435887e8913b16a45df4819868a099c3ab43c986ca04345ed8733079241d4653857510322d845a88b70903315d444e84470f32206428e838c90332dcc5b781750a3612641f58818913b1cdc5b185a98cca31f21e4cbdb06ca2d645bf907516d20fc41e4889d08ad0f264c7852107e2211c411893509bd04363998bdb06ca043483a897f135615d41bc8ca307922aa44bc849d07e207ac2908cad0b5125fe83a8365124e0de45578aed12fe1dae6528abe821b0d9483a8ca7194215d4370876b07922d844cb810d07e214845a54cada0da05ea1e4c5750791329e5b38b85175226745bb8ca58a420e32651c3c9157126ae1bc8ab113562b1a128c5cf0dd60a9c158825119391dae5b883c98d461dac32783c899432dfc5b489ab8d4626aa44ec225113901ee327807a81030624040812300b613ca161c2c3193b173c3374c8f8d5a42fa5edc18b0e6e2bc62648ad59a321f42555c3ed02f529f61bc8ab494bf12848c449ab8942193c86883ca92171484485494f96f60de45614935820e4712487c37912e1137626e849323a5242e5788bd891e3468423048e586f22b623accb5d126e2e52399c01f06c62394399438d888e0fc40bd838d10420604427875906ed23961b18665063e0c8434e8ca520ad22de1b18732914b209441f489d86c60c7a42ac35f17b520ae1f48fd51fa2116c6e242e9926e26aa086cba5016b12745b0401f803e062c2b380b50316415c1b9837705d20c7c3e8810d0356253c40283a8876f12748be410d8ace062c1c983b70ebe4284056810d220204c240ac1eb0a65100e25d83250c06041c2014479817a12c200fc01f05cf391c45382e703462292062c39506e2031415042e78d2e0b9a00fd089003e229c64c801f113a11e400f823f063e0c941a58361020e19c41bc8a7d1bba25ca338cafb1bba264232ac4cb046917de84289cc803f422400f40c585d6036200fc479114e03142fb8b0d003e1954338823f063e0c941a58361020e2a0c6ee89788ce30de411f831f064a0d2c1b08107160237744cb45f795d20de45d240c588f2229c00f85f7018a322c32acc9d0a3e320424e823f063e0c941a58361020e45fc2d6865506f207ac4b846558a3e00944788af9131e23948128873103a039626c84b90afd03162fb8479114e03946508c81004a229c223849d047e0c7c1a583610caa0de453c896f0a5a07ac06290248cab23b457b898d11ca14b481280d110e62dbc40886591c222152072c5f708f2039432a823f063e0c941a58361020e29dc6ee896c8cab147c25d8447047e0c9408384d91042206c4118815104a21ec42a89090e9e0f840c0863f14bd039623c851f0976039411f831f064a0d2c1b0810709b20de44118af51316118e43d902481cb11e428f84bb0bee111c24e823f064a041c26c88211046)) (q (ReplayFast.packedGroup 6 0x8763268c1d20a20d6c82b8321033a46120efc0f3018a077c331821d191a198c28f84a7044a1944168421d991a147c4a1821d06f20ad4544421d8b9e2c1c395821d044a1f22183c3a905e20bb431b421d864a041c08b90851339077e07980c50cc6147c24b818b06ee0a341b9856701e603145738805039e460c2ae81b10972110408384d91042208c427887b22ba215a079c01f021a03cc6048c4d018a31b41f98b9908a630cc2ba8c650a8a1b5c4ec8b410a420dac40d88331bb6169c08381df064a415c0c088f3089220b41bf888f06e2269410e8c6905420c1c1e0445381e6043400f83f307022e621f9c37915b907460c587d1031600b42b381ab09921644229855e81e703cc08683f318a607441c09051044a415c0c08bc91162229405141d1821a07441f9c3f30dae03cc1f983810a8a031408685730af230fc5a789e506d6206c338436b8aea4064412836b20e515e608680c501e60fcc1c085730a8a15e4828822520ae060447988291076207c05189a90ce3376c31ec1070a1115e608680f307e60e042848545138614848288225020e15e45e0457b899617743db457987e21824051457398ee31142a289ed194a2fa2284c35b06410fce079810d018a0fcc0c2850915d625f424b8acb194a2ab2284c10d092e27741bc85088a6b132c8ee4509821a2e0c0c285750a1206041f6889c8a13415c253c34b063d125e0c5837320ae0c7c19e8af087e703cc062810d06ae0fcc5798acb15362a1c2ba8385038211244448181103a415c1928107022e376c4be43f3821a031407983f306f22c121f9cbef06ae0fcc1b9818113ba0de45c188f3105220ec40f8497064a08941f68456892f041c08b8ddb13350fce1ab837f07e6415c0c089dd193611262ba88f321b241ca1f9c325020e045c4ee837913362e0c6ed85750f6a206a1abc18b15ce20140d540f381e604345ff80c5183e0fcc5f983570dae2c8a1abcc17092e0604224837f06e20a345dc844706ad11260c0857520e622244138449230d125e2ba8c1706e60ddc1bf828d20e62224428915d0893111c5dc43f381e60e060c5905720a103ce086891c81cb15c425c9182818b007c05c80f301ca2fdc00f838120a60e542a2818b06e2271c61080c5043a0c7c1928349020e377459a4381803e1cca072c0f30172007c1c083f30a3e0e541b880c5007a0874110831f064a0d2408380e5104621ec3a6874f0e4a1ca4395863f10ba1dd4434880116750fce00f80b90702414c0c58bed03020e540798371018a151410e822113620c7c1a48b1b204a21cc413873d0afe217425c8db0870303cc05c801f076a0fcc00f83810a3e29fc80b8873103a209c4718ac309761364083873d06420c9482b818117b215c42538571119a11221f9c0f3003e02e41da8379003e0e0428f8afd0e56238c5bd916110520fcc82b818117b215c439e8497094f0dc48b3877a892f147c57e872b0976458441483f320ae06045ec857111ee1d34439881d09b2041c190844986c2167c012833b045e08f42d184cb229a14621f9c325020e045c8428992876b29f45b6438187461cfc4bf40f38172043400f8c09003e0434626838120a60e542a2818103160dc44ec8c33018a087419281071bb6206c41280f28703007c086833795ba05461bc8b9881730cdc0a880b9076a2b444718ac107022a8c1c68527237e25ca1dac38102a202e41f9837906e214241da43f387460de41da43e7a37e26f21dac8e317162de457d85cf0e560e0c1d6c2250f790e0e1928107022e19c21c0c337017232620a8c8e301721cf40868c53185225e447840b98172054215ac78b202d0946326825085571afc8fd870721ea1c1205cc33711c60aac29a857301720ad45638ae90fe62b8432183b4856b238c155853506e20dcc2b980b9051a060428f873d070212ec1da82b50c8621cc80b897f150a1fcc540438195921fcc3ba8ac50c7a2a8205cc8e306e20a3428f864d076a2a3c56380b9128e21bc4b8812903d61d3c439887b10821f0c6f7857b02a902e62e788c511922a3c326851f14f60fcc395901707020e0c1d688730f4202e442883f107ce129c24b84490ce515ce1bc82ab0a6a0dc447185790a1215ca2bcc57906e20a34471873d0dda19441da46ed97021fcc3ba8b7d16b218f634f864307e20c6a2bcc3790c9a0ed4471857916fd0ed61b9818106e2147c25d83b5044a087415082eb0ef215c45ec88291076458438785ea8af31934128869f0ef215c42bc45358a3e238c1d185350c7a2b1c174ca83202e21cc554881d05d118f647183a306fe19441f9c51f07e615de25d83b5044a0b4225ec8450fb50fce28f8a7b11921cac80b893510e21e8411287f107ce0fcc1da8719097a0cd43be82110f9914d61d188e30a6a0de42b9c51f0a872dfc580872b16c20fc448c453586f20e8c28f88e30ca20f2425d838d076a089449a872b15e90f2657c872b0e922d643c38872876b147c19281070dda1d3a155c8e3021a0aac5758acb155a0fc4652897d022e0c94112905708ae060464b883e855f16543b942ab821a2fbc47183790b9e2e0c5b2844707e218f433982ab055d09461288863108221446f782ab193905460a88337872a25da18dc5351939054652f873d021a26ac0a842d1924e1d3a0a8c8e30e7a05441b9837103020a341688ab91562) (q (ReplayFast.packedGroup 6 0x7c05b8021216a016c392874d10e621c44a7885120320e041bc8a7f0fba2b7a1c0cb9b105e2e4a19ec12101e600dc00f81d1067a253c1bc8ab500722b7a1a7cb1b165200e45a1433d96da2e6c01c8b7a84a32ca481289be8243167c01280c502460c94091856d0002124a079c037021a007c079812306422b741bc835b1731035618b83c281031d0439180598bba0162035c06b0b26020201bc0d5024200dc568812306420de41ad8b8a8103130c0c58ad50e8a0d5a01bc12102460c841ad8081006e048409183210e4e0c9482b81870ada1d842cf833d10e61d3428d825109dd0cf601b812102460c84192822520ae061c2b687610b3e210422b83e109e6094626280b68243020401b872701aa04845fd82510a8a272c1c084491849094606a8121069d04ae0c583728243020401b80d50b3e009409581210a8a0e0c1ad831f0642089482b819d0ca246146f7883f20322124417833d0a4e09444e643839566149c4b941218256020401b80d50b3e0094090831f238608943288def107e4064424882f07060cf648a8bf90af6114a090c081006e173c39380d5067a04841d683248707149c2d4433d8256020406a833d063e470c82b818b07050cf60958081006e1d8406a833d0282045c192905703160f9a19ec33d07072fac29389bc867b062c264835706e61f441bb833d1a3904ae04080370e4e0354095854507060d6c18f8321044a415c0838935033a19348c285f717f90e0e040803701721c9c06a835b20a20c841129057126a06743269185184d04ae04080370e4e04ac1c1831e825704ac04080370e4e035409083250707089432889348243041c08b831d024104ae040803701721c9c06a878d17d50486090834b06f20e0c5b5412192e646e455940b98e4e062c2b3837306ee0dfc146812a806f00dc05c80d98ada146c15d40b9806e020406a80c51802149c8df89d0806f03542cf8025006e24e462a80b90ada102a01bc0d9006e01860918508806f036404085cf01aa048c1928225078218fc321864d00c2048c192856d0b3e009424980371275036606c854101aa031439a40d98102035423180b90242130406c849688c70744615440b8246124c192408181aa04342058c5901e6048c192905718a6048c19282250ada173c49e84c109e60f8402b85ed107e4064424882f18a21d04040440b81aa04340798123064a15b449e859f004a124a02dc74100b509463518250878312f42f5432986a21d42095c74d10e621c4428901922ba41ec22085710ab9048609591f3098215b43a280250ff621bc25f84a3044213fc09084ed216a168a06cc3950e7a21a406c41df87461cfc3ac40d588c603cc0ef80d50e4e147c205803901ca1b5c2a283c113822cb48128873103a41441ad822520ae0c840ce8107230a136461e87150651118e091832106b6118c091832520ae061c0c08225064215b42cf85730ec21c9c2a585750aee02de117823d069602da2bbc4c509e613bc1f0851b0e9a21cc42088270bda1c542a4454b88c615cc393876102460c9482b818b030e0894190856d0b3e152c3a68873108208bc11e834b016e131427983e1216a115c3a087e28ae7048c19284630ada167c01285730002124c6464573844a13048ca84f30a360f8422b884510f219443a7449782460c9482b818b064215b42cf8025045e08f413b84970e5615cc620892b092515ce091874d10e6210419290570316061c112856d0b3e009449a84570c8619341f084f3098a404c05b892d0f4624a22a5c51b2329125e46b84931665118e091832106b6125c3b0810d02460c9482b818703020894190856d0b3e118c2ba822f047a0d2c05b84c509e60f844018c1308ae111c41f88250a95125e091832106b6125a25fc56d10de13048ca84ff0945125e09183250ada167c012810d092e2bcc4688492892f048c192810d0ada167c01284970926277224bc3791209124e11e822f08a6404c279873d2169118e0868123064a415c0c5896888a708bc11e802e8783147c39386510781102e28f80e5007232ac28f821d8e4e1e32072c72703160dcc82b837f064a041c3a6887310e2207480c84d901ca41ea06ac1df01e6074410e85450dae114c5f8891b123e26d458f85750a5a4094439887110f621d4413901910721ecc83d89110b4e16941bf8387071211bc06a837321be1eac0c0880d0ff2152425f840b093a116400286b288a708740e880f303be114c249852d08c5124e36b8545135a260c2ba905106b6089482b83211bde067441f9185203226944db44638e4e0f02229c0250c861934828835b20ae08bc11e8321033a46144908c0f0af6168a15ed057033a0c8210ecb0d03a203cc0ef821d030a0af42968492857b1c9c15e893507e7089425342bd830a1c9c32182bd06f22ac43e2896e857b00944768b6f06960c7c19085350431087610e852d16960de48df896e843b322c2ba821d0ca21e0c1bc8aaa843b2a3453c82bd0381077e062821d03be03cc0e886d70a8a0fcc62087ef13ce112631e908487e71b5c28f85cf07e615dc599872b06d6408a1f9c6d70a8a147c32683f3097641441ad90570642041c0ce84d9230a208c5aa846313d50fce2a289c51666409482888731786089442080a2843b077c07980c51832151436b89bb164a14b4395821d078324d41b5c22520a1) (ReplayFast.packedGroup 6 0x1dee09e85150916144a3bcc31505050d1e1a18263068d1d8618286c30e1517f62eb83f50bf91cd630285ff0bae0fea38ac62d0e4505ce0b98171051119c63a18638826f04dc0bf44bf8ce212fa089c56d2026044c01742338bb208cc2ff41af839e06ba380c50122991bfe017818906e50f7e26583de887b1d1421e46ed8b0246da36fc4470f5901be3a0806e8d67021435946d78b3200cc4024479815211e20e9c1d301fe04fa359c3cf005d19ce60f867318b11ac63588dfb195e05246f446b18d6233240a78e528d63050c0a28ce88ce731dc5f4893718890f6e1ed84508ce314a44574655a3de152c32a463d85e21b7a245c48b0825150e28d85108027150c00945498832356a0b3d14724161c2a089c5490226062408281b102ce226a2cfc70d0b3e1c1a080c34502021c8a306c17b1705182e7fd9007201117de2ff85d70bb20c942d2c111005d1476569851d1579141605e841289f3141427c87228b4702ac05686de8b3f120c258457b890212c22bcc6df0e1515de0f58573893216b22aec8db115a14ac5ff454b8e8a01ba2a4c56d202600bc08984ee8947128c29188c28a872d9c1f48b768a831d1483f44f5822e0c9a25fc8bd164512f625e8b750a3a2e3a25ec5231165128e60f851d18b1004e5d78ba316ee2e14009907c892f3e147b183b11d95124e5c18575171d118e07e872288c312641f4851d1fa90e461c8912e889315ac3af42bd857a0c7a205c64d07e70e1480e43e78a4614bc4b743cb8a4614bc4da43ad8a4a27b21c6c7410c690e0e8b2837086d739fc66084211cf9076e28a81db0a1d0ba62e79136856b062c2af41f183e206745734251815602a41d4421d895612b42a640f38512012414140e58c8a31c2010c02101731c4c00f40a383f60092035c8ab0e91008600f802103f60e0c012c35b230900860358021004a2c340518aed15521c9c1f880e512322b1a051c37917522d8439383f101ca24645bf402580420e0c03580b9003e15ac3af802501e608740c2837901460e34557836b12d9028e5668aa10e4e1d34439884107e6028a10ec379043a0e3415a8a76843b2a841748a7a804b007c2b5875f0b3e0094079821d075a0e345b388e90e4e4584429888b069620bc18f8b5f04a2114a1d6c5cf170a18345ac421d875a0e3410e8b66875b2be45ac82e98e560fc43a688731082207435840b9804201ac2e780b906f22afc3058a9e84a317743a1825d0cba2cc2079c18b20ae0dcc079831e81732ddc5468b5701722da422387a880430e0c0358021003e009412883ad07960f9c644837905d10f9e02d83e709760e341bc8a77117e405c439890b0c860f2455343e780b60de455088c707e200141e48ac4879709444f1837907950f268fd87f30cba0f241d2915e8797173c54f8a790f9e405a1e4d1fb0d7e0f2c3f943ad84a200841d6854304a200841e48251071a0ad457a43c98ca20f221d6cb7116ae2bdc39583ad10e619443a443cb8b1a1c2c1d28700875b173c3e54383803e15ac3e9436d88a60c7a1b5c7af23710d9635188dd21fd0cf61f0800484a3007c0e8c3a3227504862c491fa816f44742e4406b803e15ac0e88251016e2bac4a68bef0fa60d9403540b784a2074419e80b707da0dac09040b784a2074400f81ab067a15ac49780b70fa60d9625684ab03f615ac3af91352142434c0c386fe816f074400f81ab04a224bc19e81fb004a15ac0788587016e1d7c34e835b01a90d3e1ca913a867b007c0d58969071a200a128c1d1003e06ac55e8c1717722fcc22382510922244c1f58461102620ec1b5845684a32ee460b81ab17e6111c2b5891303f603c42e484fb0b0e11541fc83eb1f8a3f3c210841f1a963e2c13f8fd2835716040d541d1803e15ac3af85370e6e1a74332875480d7074461f84bb003e07ec2b580f10b9215c427a84fd15aa0604035413390820f2a090c36502f501ee1f6807a821b07dc45a40f386962c62062c267068902de0c3880480d70fb41b6854880b70e9c0c3837280af0e943638774806f0e9443b83708043007c2b58585026204cc3af401f80ae036402b8037003e00840868c4d17ee149c8df89c680af007c01b802100ae2b3c1bc8061170d015e01b8021003e2fdc02b8c21021a31340628c4f0e4e2b3c1bc8b870a8a11244e34057803e00dc0868021189a031462780e517ed008601b810d003e008463280570a3e14b4602811913a9015e01b801f0042015c56c80611a05015e00f810d006e008463280c518ce301402b801f021a00dc0108c65018a319c0728c0480af00e461740218042018401086d70042074406280f3006e007c1a7805700d62fb428f805a80d7151401c89b1204a21d43d984471761016e00f803701e6031401081d1069e015c2a28bed04a221cc438881d10a240644178c2d0e82016c0c3806b0ae21664247848b20e602fc1bf8371007a0a84110855680d7167c0108545003e074401b8bed01e60944439881d018a0d3c02b885110e240644178c2d0e82016c0c3813f021a01ac25c853f0a2501ae0108545003e074401b8bed01e60944439881d0c7a136202dd05715aa0c9425c8f4680af03cc395801f006e031401081d10a8a302c61a844913b5008619e812306420d2c19e8123064a13042b684f300ae009408c889b030e465428d832100d6167c09080f3006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c000837b074623649018a0c81bf1a7c395870f09221ba443188510cde0a341bc869f09221ba443188410f520e8c1d388d911ae29ec58b80c112da47a406f82c90d362ca24ddc7290e5626ea4dfc7290e56194c4d286bf137526f6394872b0d9226ee59581d1184526960488c2685530aa46db8da3054a36b2495c947085a356a414c691032a20a4343406780ce269241dc83b125526be08891a2935b1a8432486e88c071a6c30149ab8ca217ba3f6c241024a0c9216fc1cb064203ec3f642ad8d3608ec16f429185e20a42154c2a91e920ab477b42a985660aa477a41af83aa06ba37dc2e50df60c624d2c21b12bd261e2a8819092ff175430149798d2a0b324b6c0e912d9093e197824e92ef18a431887228e2b189c38a49738eda1a0439149718ee61c74343496d85ca43324b3c5c90eba1c324afd0b523c1187687885188c33187430c494d8e7e0e8c3ba86b90eb1251e4a38d4f08423f524a3c415083635aa2aec55d1287148c2978529135d24f618f832100a6049a49dc5270a5a2fda49cc699061a236a497c50109ee1c8a496c00f051524ae7658cdd029a39323f4c7e9055a0a946c647e99b120aa472c45218fd21482494c7450a2506360c683728fb71adc3ed492786ee07541b841f383e6171a491c1f30b850c8e22983229243108420a8d52923f10ac7f6491b847e0d8418f491989821eda48ac1230ada2252488c49d0b5901fe03f80831b0d17ee11f85fa921740cc3864905810a020c90441998c7e109c0cc48f79ffe1c32478c8f111ee320c1528c8691ef0aa41568cf091e702cc058808501063862478cc8519de0acc689456189921582476c7c123a523a6328886491c31a6c3af48df8106021489440dd8532002c16580dd012d236e11b82c691ab164c88848d187e2474a466c0e10091232686b8772918f1ab44f248c581be11f425948c38fc6267a460c1fb0b8522fe2ca9142917b148c2978651136122d64ec864f13d122ce28f85271399082e10583728b6f1b0c2db48b18ba21a8432388d48ea30d6c3a848af8396414a3eec6a10fba3dfa312c28d0c4922b6231802e914b0e541de489da34a0922447c0192231222e11d869b0bfd221e2168f6a910b152c0174165891e059243ec73d0b2e1dda143c3e90ca20a1a402c1d7100918d639d86c90c6921de26483da85ab0ec416a8a2690eb1d1409c851490df15d4488486d8ac615ac0c848698a3e248a432c6770a461f023ebce0f0ad214c402a84ec8eff1a8c33742278fae1dfc11348578f9a27b2427c661019521262e080e70b851d563aa86ee90870bc436d483b9be6054c0a48e76906720cc0a981491cdd20ce4198cba9037120440d4833829634a2416c5690ebd20a61e983fc903744d4409c0e90965203605480bd0965200e10982a521611686527895f03d6288a2cec59d0b41073644381cd036116ae2d58b91133a079451545ab8b56295c0f189d08b5707ac0f3896685bf174c16f45838b0616ac2ac480187220dc487683bc8ffb04e40bf47fb8e52442a3fcc02f021e0c821cdc5dd16610d0e1a6873f23861f243e5839b237a014c1a19037077d1fde09183208fdf1cf43b98593090e11423f4c7e912e6147c4b74521957a2b4c290897c8fd314b42938ab28fc70fac2f447dd88b21ba23edc5db0c690d4e1a986bb0d0d0da61b48f3a8fa7113c2ac47cf86b647023e6c2932196070a3e5c34906411f261a4831e8d8b035c23690928263173c422884f0d8a17aa07fc59302610196032837301fe00ba3e2c29d052a007a3dec50b0a0e3472115c68304551ee635c87068f573c8c1978f848edf1c7c0c5876f2305093612686168ec3106c7ec436786ce05fa3aac8430e95050e0a2814319d91bb6420885123921b1664e8225051a0b1a29bc69522d112d632e8760856b159c15a44758ac61bb2119c69b04650e7e2b291b084a7184423a90bb04a5071e224801e806300c40e3839f142a16248d4439f86f60d3c580439d80aa452a19dc05520b6049a0e3cb0f09220e740a087ab2276162484a873d05e21b145a686d9038e2d3c29b8f190eaa187c28884b5099a0cea0e3d0950d3e0e74329852f0dd2218c432881d10ea0e7c23881c70e22412c58f46c591c2425489d88df095a0e9c36247558a6e1d523d5c48321290e761ce87b8873f158c2b48b2d122e2c7a1cec39d06ce261a1cec7ab0062238446f87b9227642541cf839d0906030407483c28f732c043dc856b0d8d1ee63dc80311b051ee629c89868f57261c3d590948f6b01541fd47ab8f5644ea3d7c4591dd51eae01887710a72171a018c8e111be1cf42c487730eee073c17880310b6f039c866403180622d3c2c487b50a6e1702018c73d0b121ddc3b982f1069e2c042db8b4d0f6a238446f87af142a1d7c8b986d1168a1fdc01845b78e7a238446f85b70ee61ddc8a182f10f5645cc3d946c786f628522dbc5b70b1a1cf447088df0d8e1dd40e487090d322a0c3d5837916011eae10187aa8d8f16342c788e111be1b1c362917304061eca147c697051d00c6323874b10e621041bc8a830d362cf40189137161d1b1636291748f6b44ec1ca856b0f6728543d7c37b1601059617281648f570e7c1ce80c08f5315a40e345a783ce169a3c6c88521fd1e2e2ba90728f0702ac05686da8efb02ec05e86da8a9301b46a785491ae9) (ReplayFast.packedGroup 6 0x130a3e9c00109a21f4c01741b5864a062c0da918f01b51f9e00087e68ab3133c2ac4ab1821e0db2555c5850ee504be270812e955304a44dd436d80020db2553c001045e114c2f087768f731a443dc4231800208c2097c001025e460c14b84d08f3f1b248fc45a58002047c2d2447188e2194c3cf4aa388363c9a550c273063d2a7e13e831e84030d7410083be9523090c1664a89a35e007a541c41b1dc12a062b7875e94bf1ab416148dd8c8e237252bc2370649247e11b917091bb1ca435088dc8f571eac73b4877820e37423b0c6a10dd11a962e686410bd1130e268829f06ed040e26181028117022c6b787611fe1179e2638fc28117022c2f38d5e892b1a9424a86e890b31a8433686e8830721641dd417d82fa060a3fac7f518ca193c63a4485890a21da458c419123d15567ee8ff7082a401203ec07700fa3662243c555090e0f6a442c38b0ff51e4e22387929007404c27947fb887a22123bbc72309a31344267802e8c233bcc77386111d7103d62b880f481cf1ddc2e180e70b810a963a5887310a22374152866e8beb1ca435085f50dca1fec46e887910061e2406b86e88dcb1ca445844ad895a1c22371c6e31a561b9c6b746e38dc61b9469347958f2a1712082c18f09a20412513d03b0719272e5d983ed179919b622c866c938b405c80d84da91af11dc8b188a2915b235c81d405f80ba017c732406380c6011c45649bb8992144a4c3c08f0cce3eaa263c9c51375131626284c708a645c2317c3f10c1218ba3f1c6450b9a1f8a4a3c4130a31248632e82aa91af122c1c540cd898246ea050c0cd0141169e6fe81431ca907062d381c08a7714ec5c58a5103c6272a45fd2050ab122e635c88d48fe7194452e43398b2a0ce2073c0e7117106fe39681be85b70b4c8f2416181f20582127c2db049d179e20f89208b07158c2c143538d220d4a010c5e700410aae15587f289df018c27740df8b36037a3ebc74111ad1bee07486fa8c6b176c31a439b8e820e6a115c48904551e8e2b29178839706740e546d78e7a22fa237c4c10fad0b762b5917685af121c36b425388de0b5a064c0c92165007600e837683f30b74129410d83f204321abc8e306ad0aae3d182aa8f2b158c3ca480f8bae203a496c92d051105be0b781ee83af075c07d81a3130d0bae175868322c924ae4958947084a107420b8d4c925724ac513843108523562513cfc7086e3522495c92b1f9122769268f948a7714ec0f281eb144914ee29d89968d570fc428f889c85f314b417c908085fb0ecc17e42f585ea1aac3754a158d3245422d3d1c70b4d28362b591cb231511ae39f87ff074611aa46ec8dd0e951b6e24786da93cf10544ee48c18ad623024f1c523122d22e624182908da722e48dd423184621b4a177c2ef051127762e686450c290a1e2918286925724ac7f64849909212cc2e049d190ba40441b849c5938a31c43568c74938b1a8c3548c6e937731cc63c86a118ed089e10882b30076089a0dfc5d10d5a185a0dec1bf037a1e32099c6a30266474a346c68d0d0e0bac36e446588ca1ba23f4c9bb0fd2362a45cc5c11172170a0edc51501f2076a4e1c29f044527060c587d090bb0bb412f43a983aa0ea20b2c16510b925fe349897e937f0fb41f58bb68eeb0c441e146d18292052c648458d8e761634368877282cb0efc1de81650ee926f61be837b152126ee04387e91cae0acc7334019803200a4093470381561c0a4d2c11f0222016243ec05522551e9e3518c9c89df0384891416182c2419443e813e836b014c02781b489bb0fc426e44e581fa1392191c3610ad2047427784c5098e0c8a31ec7a70c7a0dc2334c3eb0c8a19a4233496da2f6090c301493381f60642307c04d0c1d072e07d81cb0321039634886950631023e04780e50ca2192c62e40e5811e31a42f3808f01c91f064d586510f8113d61b084f48da745ec30042cb8d2a0a6416544e1823e1b4a11cc69904721382498c11f0649236635c8774902f1af4896462f87e217a21a6c7c900a61f2a179c34d1219083e1a6919281bf083c06f9094841f037c394872b0e4e30ac5998c3b041e271412e8540841f14bc3938817186a1c3c328820f07da0bcc31748d78bba103c31948178e4e1cac5998729102e30ea2a0c34d0a810bce2608bf481bf1c9c06f82f318551de624d8da48c5f0f841f68bf50a6246ea179c7270e562ccc179862f1886193461a86bf869645aa317c72712661ca461d872b166624c439286c30d820d2c31742f38e561c9c599834b0e4e1ca461d82f318861b04361872b166624cc49887250c5f097432e8341068a0e6c09e913d08a61de2179c72b0e4e2ccc4998729187624c417985db087a152c1b6872b0e4e0d2c59942f38dc21cac3938b3312661ca461d89310f0631043178727138a14bc3948c3b0e562ccc34f870f0e9e21cc43c884110a21e2433786eb06960bcc12e877101e62b3432c82a51bde30d2317c1390a720d342a091930c5e40f428840df937a26fc4dd86bf134a037c46b872b07462c9a46bc9bd137e26ec35f89a501be30943958b270d3e1c3c46b86eb10c621448ea866e91af1c943b88ac106920bdc5bc4771846e129a1a4c7c9069243541de46d384820c92164c225078107462b485c881bf1cac06f81d11659037e39580df03a20d3c57c40df8da21b4c89d87710e56)) (q (ReplayFast.packedGroup 6 0x103c0ed40e182420384389801f01c30384328810313f60de451041038ca22e4459140e181c2028c00f80e1824246f4435863f01c20c4c012835b03ea080c5fc80c10d8212ac38540e1824246f4435863f062600943a8835b039e413446282910b6e0384145828902062d52090c121055a048411f88690c7e04843f986530ba621ac4a285b510960c9449887b690d3422409047f38bf60482183c37120ae075418342c381760e4c1c142ab86fa1fca0acc3850585048645e86510ca605642918529180e04845fb4159917a194c3288741043218fc48b82ab180e2cfc395823717ea275c3cf8b9702b20c940839085186213242b18bd90afd0566329865104322cfc80b887b10721f0c4eb8c070e8e2c5c29f890f03d615c42d6842b087221a40ac8aa918610aae435863f05552ad6166860f0e1922f645e886b0c7e2ad45a182370ca2194c635869915852d0e3288ab5117a086443586531686275c60382370f9e0c945cb8107237230c40978bff86f61fca5a1cab5117a21ac31f8699046e2b0e18682cd211a0a1412c8325009a139438a8706956b2b1c45ecbf5117a245e4358651161a08645f98b4315262ad480b8873103a2e4400f81ab1586245c5524b4384322fcc5a18379202e21cc40e8bff06fa28825ffc01f03562dec48b8b5c96870de45a14bfd88a60c925fcc0ab04b603ca5fac86b17e12fce57e837914fd2fc61b0831f064208bc11e810f00b21eda5f7c3e917a90d762978523136103561ae8393072207f406a4aab8d82104431b48bf8e42161445f8aaa97d702b418c46078c0e0a125f3c463024d2f665ec920511a92f6e2c485c497b3164c8ac42198d7e08625e1c23f17852f2e1d384ec97931a6c22448b391662ff429689b68eff21443bf4a918d362a425e1c86b0c7e180419285d70bb218ea5e0c63b23451dee2d286568cab1d143bd46058b42078c0f389c88bff11e483c43f790d618fc30285ff07ee2b8211ac2350bae1952596c5d71159268e830846292eb2e44596408992ba268c0448974977f192c5c9454ba0c2152a5d1c6b505090866325821897230dec1bc89fa971b0dec4ae4b7f970e0dec5264a6197360dec5304b79803e2a562f087fa8ce3271c28f89b08433194433882190ee23442194c37d1529086610c838f06512da6260851896b70e9c3914103a0ae007c0814b558e2a1c2a5a8c297058d2d3e02682cc8c77049431d4b4b8eba16e43824b3188de2cc25a1c65116d92cd63ae870696630ff40664b2d94422c8e1be8a928ce30d2c33842198ca208623d7c37b171908663a38219011d039e2c480e68c77045401742198f5e21ac31f8657094e09741cd821886a30e3c1a8863a8f5f194c52e877106fa2b6a235c73f07461ebc2354b1986fa2b5a338c31f047a21ac31f874304ba0d1410b836d00b2453433842f3847a0bca58bc65318952c361ad832120a208bc11e87cf09ca1edc04089a50bb604540878aec8f6f13943db4b078eba13b257cc45315e3132c040477584061dd23d3c871203221cc42887a723ae46d2576d05106b62a2611e90570642285607d8126941b0fc43d048f18bb62462097c18b025604bc0ee8ae6918b0c4c827870a91830f8444cc53101991b4e2b484c11c1e14c436947e98b0226ea15dc56d05751b362278686898b245426246cb918a374a0fdc1fb1bca283446040c78d961b340604035806a031a29eca150ada2a22191c53d06450d3e3f4814d11e106361a7818c8ee7130404040e781ce1dca3d7caa70eb1117e180830b0181081605680bd040911762ca80c088b311740a6814b19ca338422c8ce688bb11740a48d4f1ad611646b2445d9db61ebc774445b9d263a0422c8e9083d307a422e845b08b236e222ecf8b08be36f20f4cdbf1f3e11747c641e183c207a4849483390663b0a3cbc7bf0f45163e12c920e8987141488641cd83a60732177c2e505dd02be05780bb0f2d0e560ea889885bf00641924165872a0dd41ae873d02c906361ca835b05be2294448818d0622081a16fc39506e60d6c16f8890879347ec2c783c88003000426148038002200a442c00111091dde000877689a3000426840e78002039a3fdc0010ff5060e0008182898b00042624a0d800228320b2c00102c91ad600086b486470004191496d800225b2272c00109c92bae000920280b3000402c4081800202024d2c0011349205e000881695d30004857495f8002257a148c00105212b86000917a877700041dd45b7800216da400c00110011fe600087f88dff000437f45f7800217da089c00102251ace00086b28cab000432a439180020e421e4c00107910876000821c81ab000406a44538002114a0e4c00103912b4e000915a8a9b00048b942dd80020b7210cc00104310c5e0008316846b000411a40c180020302017c001005d0e9e000901285571a6415541ff8ad600548d7802080af000439e86d70b1244ec29c8057074e08742a681ff0b8d2b462f0889e959721ac2c281b4958f0d848e04ac5844a37ba3cbc001017a203490144078c9a101a387c3f10d561c3c38887970bd109263c38248916f199445b4ac1844a13d246cc0010d221ae438287b91b1e25c434390f50e3a23623cfc23706120d6c193828b0e3f05a41e144878a0e1e7a203c787080d0f6e38f83db090e44e20dac5670002062c0da9183023e) (ReplayFast.packedGroup 6 0x37634a80dc80cb0dd403242c985921472336cf5912d912962238b7a887f28844ae81eb14990b467c88f9b082a3ea2164c5230a522aca118c86b161900c65fa82310062146c4a189190ba621ac26089190bba177c31d832509e2034c2294031846200c400f823100621d0405189ff087e0b241688a070e562a5c43289750cb2174c11f8445073a0c92168c7470a7e08241bc837b13ea25444fc89ef03d61cac77888650cb225d2164c86b1232172c2ee85d30bbe18ec4ba82c9064908c6018823105a21c4c1f3c3e706f2112e291852f13190b46118803110d611bc1f3852306fa0de450e42318062028c435846f05a20084118823d20ae062457c423190d61d041928931020e2694088874f0e461edc43984b9103a13641da86590b6a08c221fc86b05f3290c25342d1806227fc05182f9044a08fc168897485f300c44ff886b08de028c19282df0fa21d3c07d8873024e210402a815512ea06661748a1a82ab19644a24129a45e10fa018c2370e8e066422580310aba112c018823703320c9408382ad0e82028c3a3874f10e621ec40e87c31072055417c8b871442264c5b684d9097204a439142f98e8e028c2258031046e1d3c439887b0f8620e40aa884103320c9408390c9094904a63a382f903ca04a2252cb6b16e228744c691d303ca12920aac81d089608dc0cc8325020e0ab43a0837b0cda293451e895d09b212e40aa87228cdb0dec40e8841046e06642258325020e1d04336878709b212e439186e912ae055648781eb025315c40aa812915711ba62258a2e8cdb0dec5208a3b12b2474c2c7c1eb094b056c21685ac889708dc19280e190d613844d281110b1d00c611b81990062148c297898d06f62562018c237064a1dc41568199020e03840188afd16da27f439583e9067d00c605182370e9e21cc40e82ad0ee20c940cc8a39020e00c451587110e4e1cac26c8b248063038405182370e9e21e43c4887310a221043b88325033228e4151909500620b4434f91d3137e327422586e9094a084c85840e1814608dc3a78873103a0ab43b88325033228e4083874106f6287c3368a5b147a284452e8dd109b227ec52484b914c2158c0708722943f1c4439584d9141519b605182370e9e21e43c4887310a221041568325033228e45158ac5212a173c8e9869f137e1ba433688e9145925564aa837d12d5281e503837d14e926f64de8a1e952f2a34545c37d1439286e4f98a1b06fa2a2a4f9c37906f627ca4ffc9ff152e0df451249ff86f20dec4ff4a2d945a0dec5ab4031814600c43958ac506f62ad65b0824916e128e634c865d061a005455a4a2b81461d2c5158a390f42288c1f88a34945728ac5354a398f4e28e41bd8b77080e2d9a51cca390492291a515c0a30e962afc562837b16c209245154ac5814628cc1248a4095871a644164a3596c60dec51a4a6b94d60dec5d24abf94b60dec5ca4ab98a7e40ea111c2590445163e3db858f01011e9649387a495633ee46a3841b1f651b9e7ea8f6b0dce3f7a200c0550801267e1f683eb133d230e39d8ab086bb028c1e5835d0a4614bc2e788c288df1304707846f022a0202558c05916b52aa64358321022a1dca54ec5dd113d2a266b484c90101290e3a1834b04ba0d1409e853508a513d656284f49297252c53c4a31a25621f411e832492972bdc4a58b2494572dc43d38b7693bf2a2418f48b386c2277a3d7ca230f5e22cc841832c9447290c1bd8b7287df0fbc5b74a1386f22ae44fd8abe917b096445e4a05980e37441ab8c3093fb28c41bd8b5c8f5f1ebc52949fb8d4627124efc7f900520db249dc11d1c1d245e6318c5d18d6231635689c4917f0d845588320917b0a5c11148af8b1e0e9a452d13b22de42522c7c2970b1d1f161b98371030e1f140604239812608e2303c30d0d3224e480882370c0d22464028ae68483090408d832490d3224445288af21d51e7e499905687530a0c1d44329865227f41bc8a2286530dec194473595fe0dec5094671927619c2007c31305160a2400782ed077917de18f822f0bed1c6e27a8325023e13940ed45f78b4a0c822dbc1dd03b21442141c37b05050ea6515837d15390a0e1bc8a0482430c7c09083a920ad04861c1831e819b0b8c4d940a3819a028c3a3808f043221ac31f86530c962d1c090869b04664644445902f06c2175c1f089df234614bc80b81070c7621cc38d8c0e8243033405186530c961d1c0478ae3047e0de48288b9e81470334141886b0c7e048405183f78d2e08fc155cc810bed028e32880cd0c960a0c56b812107ee028c15543f7819a0a0c00f81208507086431f81838d3224e411b830d20220b34142828306c24232090c12103061a5c11f8f9d07ed0aae1bc8bbe824318fc0668121047e1a5c817873500aa31fa090c64b0ca204820c1c64b0ca20334090cb1914b1038638e88be819b033415680cd02420aac07086530ca2060c5cb837b0e2629720c1c63f0f3d033609080e1055621ac2b4875f0d3a174c3a084c10a6211bc06683f503050aae15582ad01c216dc329801f10951fce11f84f48b6f4224155440f8a5e14a44e642ab81c2194c328812105561f3c5cb891f17fd0aae07086530ca22b6c00f82aa81c3038411b80e1024206664358f9d0fda1dca04fc199013e35242158d5881c3038409082918ba62462081ce0f1662))) (q (q (ReplayFast.packedGroup 6 0x1e24439881d0e8e08a4445902f07c2468c0838055067e1ebc570851d96de129607d879111ad08a611f82290a7e12548c8860304fa1c8438e818d1522468c0ed804d01f2203a24ac3e109be041c8d1446780060a9e34d823f087e0c94275875e82531cac0498003047e1ba41f080310fda0a9c09483b3894a0a92153c093000608fc37483e100621fb4094872b094a2a5a094c23f051e198434b87bb0bae0c94435863a8127000c39580a302521d24439881d054e00c404983b3114e08fc1bc801f064a06ac083846713f6284c6e88acc88cf40546e88ac88767028c0018129054e00c4049823f0765024e395874910e6214440e88110e8e08ec4d7823f05561a6c24a89fb232209f454888db010e024c146866d11460f845ee849b08cd12564d7823f0556229c24a919104fa2a4404984d38cda0f841f2c3e509bd125660e88c5181d0a9e0948003006208fc45382e90766007c051872b0e9221c480c887310a220741538365864a06ac0838dd116fa20bc5c242a796ee2a345b98b6f06ca0a9c46b43b3803e0cae2b5913b212a22942418bdb021a0c7a16cc8a316f909363958b7716e623ac4778b6f06ca0b6442d8389049a1b143b042e9847e0c7c11f82ab04fa2a4447081ad234508ee34d823f0556229c39e84490a7e2a7c4d7869b00fe229c11f8a91012619b42da83fb079a1c6a114cb6b16e62dbc10ac4a10ec106662e888d70c2e0854114412980060b9c068c66104760aaa001c0030332000c068812905d20ecc018832b01461cac3a488790f122134439881d06f22b5c56d88e30ba21a843b08615129e10540bd43b395262e5c0188b9311ae0a9c46e40d1800603440ccc19912e90e06194882f07510346001872b014600c406882e90e9221cc438885120320e04195c37915ae231456f42e980060082068c6d70042034400f913b212a162422482f10de62bac1bc88ce81a31b5c47d801f227642542c4844905e21bcc57540038146000c80b88790f12066401882e90766245c4fd8c610d420344220832b1142111c627915518690ece17482370062066409484d301461d1c39e86670766125484a88a5015a120c2468325146221fc04544958a7e08241168ef0876700c417487470cce04a426980a3076644ec84a8589114a120c24683f92352043416843b380620ba43a386670332000c09484d3014614fc25783b3092a40121d9c237202e21ec41c8873103a134c2b983b30a3a244462388e301a2111c6104573a02e21cc40e84d30e5614743aa88dd093a311a28ec325020e2812252c3e5067d0cae5ea88c517990ba611b8199025217c4167901710e620741748563064a041c6e884df07d22ef2174c4d307f21d1c104822d0a7e3b6c1f489fc859f17c411b8699061a0b340d68324837f1a843b080ff882a1852001c12901461cac0cc874910e620740018a211326042426f83e916b9000e0188b9301461cac3a48871203221e442680ff17361ab40df82cf06fe0cac09585af000503fe0188b9301fe2e5c2f880150ace2e1c5ae893716f503fe068844116ba03fc2524213973e20bc5d6419982521cac4744129825206641098a7d0252066410980210549084e5b68a8d00422a2a0ccc12900620664109901710e62104372421382521cac0518596833304a401880a30d4e405c439887110f6214480c8839033226c460185d106ae20bc5f68c0b176215dc223879d17ed066680b88790f1221344398841046e1cac47682e9176614745db830d0d320b3419281ad0be104a6094821312ea1cac051874910e621040cc4213817204a6018872b01461d24439887910e221443c490190252084c48f857306f6297452c882f135a298425087a916fd15ce3958749158621ec41c837b16fe25742bb89fc842704a4051872b0e9221cc42082370062474c1f084c504261d24439884123a60f8444c887b10721f0c43c8789109a0dec19281070ae614742d08533149d15ce529858f12c5084e051872b0e9204c643982371082474c1f084c510f204c419241e194e22314532412981461cac3a488790f12213411b80310bea2e4c09485310f522b0c5cd800d172e1aa41098f1482531cac3a4812910f620e45c3822d0ae62d72094c99310f620e443c880b054615b409184c50e2607341f08b8716ba078424c85730306447409446ef846e0c9405188731082474c1f084c5026221e22fac0a300621d24439884123a60f842628237064a1d2443c85f502630c3434c8131059a1a7c30787088beb1d24439884105d22d7c2fa8a348d4f1cac2cbc74910e621045b682e916ad040e3a084c10a62040a24acbd109422f1222ec59708b9078643d883910f21e24439884105d223e447a8b97092a3ce424d869f0d461a9c3778b9b212a2e1c0f089109003335460c47ed8cc2060a387cb1b05d22c22155cf590d360aaa372c37b145a28fc3f18a3c85f70dec50542a586f60de44fa4229854e42c2109c5d1049a1b9435088dd0ec2084c15280d705f6250411446e98cc224fa357c37b06f227ba2fec3e1098b131484d457d86f60de44a8424d8ba21abc126443f9f3a1fb433642339eb21a6c2fe8233178108b621f857d045a2e1a28ec6a113ce26b210fc07d043d06362e98b2c82cb05940c640e78e7a039a0dacf3103690ce628f870e80fb1cf419c407980f201f21bac86b1001) (ReplayFast.packedGroup 6 0x131458f8249161d00160018051160200143cc82ad0fd90016001805116022cf43cc800300a22c04363800300a2028c0188015168a2cdc3948b0f0d5600142fe8b1e80a3000c03f8051016901fe051800300fe00c411b80930d3602e4028873506f6285c46b862511b902e657f8b0308ee1a8446b8879051a1e247bc82c68127000c03f803100a2028c0498afd15fe2c0c2e7872908ee23b4439887910a21e2442c8af4816b1abc50340938e9e21cc43c8841109a1e241bd87351422285c39485d1037e1a9203fc0310006014405187ed00fe1d3c049887310820dec50586771421024e001805100fe00c43f680a306f604c4508407f80621fb40518aff15fa47d443988410dde47a438740518006028c018807f0e26024c05c80d1047e0cac035887310f221c440e88510f1240640f0871303560c9405a8107021237445978051153107864a58b20821329e46e88a7a81a3000c05c802117e502e6049807f0062000c0518237065601ac439881d10a202e411b82ab0d361c4c18f827d058e0a340948b2111462c7205cc0a3065601ac4558873103a1c4c0d58325020e02e46e88b2f16521e9c59940b996422c6c3d38b24816b1c4c1b28af6812701fc00a8713000600840cc8bf280ff007c049807f000600c405182e9046e0d5c19281070e9e21cc43c881d10a21e2405a8dd109b22c9c5948b0b0e221aaa05acb2111962c7458d8b090fba23b2049c2cf003d01fe48f801e80a32cbc3508b2a8007000c05a89ff016a01fc001805101461cac3a48873103a08dc04980b901a21a6c1bd8a41064a041c6e8875f0ac6292a05cca6b01461cac3a4887b10720dec4b0881514a1024e11b8031016a01fc001805101261ea444c83e101721a6c1198f5907ea2f048e0827d16a102e6051872b0e9202e44389019000a078205cc37b14c5024e05a807f0006028c395874910f620e404940b580fe000c02880a30e561d24438901910e6207405a80310172085411f801f0656042410983250356041c6e88c4119aa30da109c0a30e561d24439881d04250856051872b0e9221c480c88790f12007c0108ad918c607843cd8a98816b01fc001805101461cac3a48871203221cc40e8747123e00c411b80b504760424094c9af09c2134a05ac2370062247c03f800300a2028c395874910e2406405a832b02120784124812884270c940d581071ba230f20f0cc6318b63354633412997be2f5c66a8be2821330544008c0c816b028c395874910f620e405a810913aa318c62483b7179d0426051872b0e9221cc1248bdf21a22f1a05ac9b5182a2ed41db8bfa80ff000c03f89ff0006265c051872b0e9221cc03f8a25006201445d2881d016a04a45b8810909be0fa45b04129846e00c45d284c1046610fc5b085f30afe11c41e28ba8816b2e74051874910f620e44398841172a490c1f080b51569035e830857e816b22645c5853b016a16b203fc05100062e9447f88fd01461cac3a48871203221e43c48873103a04a40108b95006201fc11f8b9d16e2007c2cd832b17520f1414983c7100e20241c3838901ae11b419288771ae504a60288003174a1cac3a3803102522e5411d8ba9078a11c45b0412980622e74051874910e6210435283e1098a2ad2028c00300a204a44ff4199847e0a3c2eb86970cc240bc3da832482530144173800300a204a401088e48253014400189ff00060144480812902b719841fb412980422e5203fc031173a229c262833d172901460018051059e00c43f6807f01a103fe4d1812681a3028c395874910e60dec52090c914b501fe01887ed046e0b3c02880a30e56000c3a4887b10721f0c4398841158614ec1bd896114b6298c03f8a5081270dec4b08a510aee28ca028c0a30e56000c3a48873103a265c0288a2500621fb45ca809316e204241f684de8127000c4cb80a30e561d244398051046e00c43f68b95173a21ec41c87c310822b0c5c5853b00ff16b49218325020e10b40ad40518062000c0688b9501461cac3a4887310822e742e68b610f0e17a42fe8b7080071cac0518003012600c411f81290e9221e4426878900a2066403f884b065217443b086a101fe0eca0ccc05101461cac094874910e2406443c878910e62144018809300fe0de41bd884b0652286c1c087610f5212744fc407f82520144051872b0e9221e43c4884d0062024c395884b0652286c3b088dd0d42127c0cc405181461cac094874900061a6c109887308ce01fc428881d0062024c1bd821500a2222c81783e12346041c02a833f15c2288c2528a3e80a31a6c11f803100a24644301827d0b96236c146866f0d3e42540f089fb114629a2028c23f00620f8402881e113f60f94523421586f61a6c395874910f21e24114902f07c2468c08387af067e0852114c69b00fe1d2443c878910e6207411f87470a7e08a48c8849504fa180c548818d234603e40268ae08453288c10aca3f042a28ea109c46700061a6c03f80a30e5604a43a48871203221e43c4884d10e6214440e8031012608a4109888b205e0f848d1810700aa0cfc570851d1445084e34d82a3047e00c405185732322180c13e85cb1522236c8d1804d051a041c336866f01f61a7c23a9095049a084c6e882d88ae70a8c11f803101460f8402883e50499014611f88a5015a014454f8a9084531a6c03f874910f2)) (q (ReplayFast.packedGroup 6 0x9141ff43178ad644d418b80f088c3172440d85c288b713ec2d887a288b3275c1f689b6888f13a419d40a19aa63ecc76f8f2d059e028221dc5c90b8e162c43643178b16161c18b44398c3624ba07cc741024e13945f380f90c36146221ac5070b8d053e2d3814f029237b2217c92f01150e56004911b058f0e54163843b085e10d46a6406d8a9201b449281c4865b0cb466543f7a12a120c452409d813a14942978a4487e7176c1e243f18e82176c497863887cb12bc1fc82c6878b01bc578802e876f13c41d9d0f700110e561638383870610c42148d6e8707354c21b8fd883b72af4292897c831b1c8438e85d7031a0c9426181da870346bc2bc42cf9dbe354c0a48e8483bb233416740af83ba02ba1bacd291ef610847b9436b9b2a1b446cf4365803e0a7c1b8435f8c020c942ec85d70b490b1e163835f085610b46ba435f9ad610cc80241438286332a19ec45908b50cb674b842d1d09021604283cf01dd0cae19589cd09362682176c32d0eb5009601281f506261d4411782ed043a099c5aa885c83c30dac0f0833c86bb0a8405580bb017e0dd219ec7d919850cb627383208657126425089a6864700ac093832085fb3edc86041b98866106c7738ead0372373a17dc2fb1a1610c479342fb886e10a468342e9a01e2f9460d846118ad092e4b1895d12ca254c4ac872b04950b9e344868b010a1f9a16cc35f07850b3e0b48326858f3f747ea84391a9d0aae37e903321710a9e1fc80d08547221c7bd428f9dbe3a9c6e381b91aa509366868f29085a3cf205cc0b91d91084e6868f3508423cf20fbc1f7042509161e68008803700ac00d8126848702ac05d8206848321ac3bb423b8d3a3ffa10ac4c7001a4032109cd0b1a0e105468441f783ee10b42108f2483ef2a8c799409f851221741de408b813e022a0f0c42d08363a220e2c06d11cd06c63718d7a835710848054093812606ac21c842b1a6106ae69d842d1f2106960248075024a0c9a0bec6a308c9034644e80d1242234d207bc0f71a6a107469940f7884a03da0a0cc570a5627a208cc4af1255045e7d384371a7101fe435832100fe17742ef80ef8c760c8206fc3ed0c1247a206cc37d15dd03468d584151a6102e62168ec481470c7c19080532069024e7d48d3508663e3203fc4e30e45015e32085cd0c5d010605c852d0a4e2daa001c0030082013c3d940038082000c12180b48007024c05180030082015c03f80d115fa0de45638a7e81a3034456380b481a314e40fb856b022e03446c181b10e221c9c5928181162a234441f81ab104a407c06f40d18b9e2b04811407f80ae000c02081e101b202d202bc05700821d1c25f80a30e9e01fc020800301a22bec1bd87f3141d0346439881d00ae01fc020800301de02d410a80d080af01fc020800300ae090405a407f81de0104051807f042602d203fc07f06f6283c5048a110672282a03fcafb15ea2bf419c8af680af04640014041848601044ff804fa37e000a020c72b00060504051807f048624ec027805702fa0a943a5837b13e60de443989f7103a209c291804080af01fc02b80030486013c29c80a30ac645542c084c91ad216c407384b7034a0de41418c8f07e5069603f80030a724554121804f0216158c6b480e70882015c49d80a3047e2a5c50d884b075225d41f88ff8809f14e40fb856b022e360c6e98325009e026405582510705015e03f80031276090c39580a300ae46fc0be874b10e621c44289019034a17ec1c041a58e56028c3a58873108227cc15288d1172105f603f80031276090c8df872b01462a5c50d8a0d123625d2085c31f08ea45542c085b10a220694192408196e62d8c4f18b8080ff000c03f824301de02041bd837913f2147c83582a4810314a44de407f8e5601fc80b887310e2406412180ef10a2209c40e80030282028c1bd837913e627e445d8229109641ac1528249008225d44fb8697047613241229057031e2b84040857f070103be121801e808312ec6e8817b1212111c2a3804101de07140be810a80ff000c48d807e823b2d5c0bd8b5880ff000c121807f003e25d203fc72b014601fc50d89bd126a0ce41128a97023a0c9203fc72b00fd090e5638002848304748d1423b90d60c94083811b021e137c5708468800b1bfc002802e8453127417e8754842b090c1208325020e043c19683e10cd9084e00181e1823a0d847a941bf852e04c61bb892712650366692832281271fcc001407f81461d24439884109e9000e03f8003079601fc04989970006146c15d837b12c101fe049807f00060364291898281b301fc049898101b20dec4a940d981b2000a068c2fb15ed01fe03f80d107ce000a068c09300fe000c06880d90af9034603f80930006146c15d895480ff000c3a380d1012601fc098837b013904c6001807f089502e64c6851f132101fe15380b90126034439580a300fe1d2c439884111320f848e98b8c80ff02e4049872b014601fa05cc09301a2000c05c837b0a52256a068c0d117921cac051874b10e62104001851b05760d72068c0030a360aec4a1407f80fe264a05cc5291321024e297800280ff23043d040518c561462002c189072a2b9a001c00300a22c04363800300a200140518b010e9e21cc40e8031168a01fc3cc88a7163e08fc094407f8e522d34051874f10e6210459e86a507c2) (q (ReplayFast.packedGroup 6 0x1e410481fb064204840d480ab034a01fc41d80ce80ff003c1908115024202ec0dc8565063e02ac0d28305045e01fc27489d10512447410342018e5a297a0fdc079001e0c7c1908121047e045405d81b903f31a74929407f8e8201fa03cd1c100f10756332875a822f3cec29f4079863e003c08b823d00f208bc39b80a303aa00bc19083f3099a03ec0facae7017a20144a341d5847a0c8a08bc31f047a01e429f822f001e0c8c017832107e603ec1b980c395ce14142db4079863e030c3488079009209c413c80e30e19033e2be89548173276429489c680f3030c18f822f01de1a4405c86e124a601e205cc75f0cca0bb203cc321001e00ac0dc8867100a1784117823d155227440d4847903f20f5449783cd041220ec16382730546033c2d480b903aa001c03c852910aa0ffa05cc2a3041220ec0fa859d0412045c05c85ab076207ea05cc0b919b907ee4c78575132107e601581b908f220140d4851109d203420fac4970f562602061c00f063e08bc11e80ef0bc20e9c11f8aa90e461cdc0478667018601240718fa91096126c50d40c3801e0c7c117823f047a0c8455483a701de178439187370cce27440158289095e070c0dc8565018613b41e680f6838702ec05483188373064457341a983a6443c1b941978e7a1b3c157416b8b26235426885610cfe15fa0aec883007a0a22079c8f30ff503c62f082e720821b7206cc5e10d1d031642081c2818708f41178aa709fa1f4a060cc391ba23042057cd3b1d9a052473c409f81b229ba049c647202e2cea024c04900ea011c193400f86b6003a029d00b1e7e40040fc8ff0801f0c84007831f04e21c7a012d14d0a29003e1ad800f00a600948c58397073243140fd8de50f9604443e48449046a0c5c16085f70eea10f406085e10b0e08ec0784053801e00941ad918b218a379418b80af2112003c1ad8025218a462c17181fb0a721c4c6f285f70eea00ac26580c1027e161c20680f10a322ba438e83f907bd00963e79089001e0d6c012805307860c8400f81a9235d014e012886b001e0d6c2a28321063e0444091811f003e1f9c049855d0a7e014c1f24093823e1cdc16c8723033a41642724061848a0b1a029c66715e217da012c31310d64144012800f06b60c8408f81110a8a17dc1398af12462157429f8986804b0184007c02506b61f840128745001e0ee41a4400f804a003c1ad816b00a614e43fe40538e8a1f240518261068900961ad800f01263c341e181f50406014c43583bd063e08dc117823d0642139401280f305560e442c386d315da1a4440b86f881270c4c029c35b0642003c049886b20a2014c1ad83c301863c6411f822f09ca027c3a0815c81271424828886b001e08fc10083b902d60fe4828886b04020ee41398303001e0d6c3ba822f00a6024c29c87f906ce44f4206806c81270d6c007886b20a208041dc816b04e60c0c11f8053057e089478c83ab0146049c07d82310726023c04980c5051e092c0dc8c9319da065c66b42018606003c1ad877500a608041df81f50182161c369812701f60dca049c85f012506ae2988899079a2cc20aec15d0c3905d656e864f15dd05ae298856908c105962f0872111661f9c29f865482bb0574029822f078a186c314828882bb0a2c311828081ab3ff40d58d7a818b0bf469d400f86b603543e48745001e05ac843835501460312007c0d506b6003c3a2914d069a1f2c3e4822f06a248342458023022a133410b816d1251003e06a800f071e083a007c0d50d7e003c1a88667001e12bc06a80f70f95035606a815d20a20d6c39b875702d605d413982d9209a4534209415d86b60354843800f095e135c15340d5801e12bc1ad80d510d605740b29051045e08f4139839502db14fc49783d90ff10596118815d235a03541848311060621ac007835b0982414411780ef079a10341ec80c102ca0b0c4978517160e1a1a0aec00f095e0d6c0ae816d063e08fc0fec3f9011505b606a835b154102ce059851882bb035400784af06b646f4550832101ef022c223800881ab003c118835b20a208fc117866713a20a22059c1630a1d027e333809e801f0da4189835b07860ef400781fd01aa0d0c3e487cb069a150409c839702da084c07b80b304ba099c2cf875d070103561ad80d5001d046e17d824c81ab0f0c0fe83bd039e21ac06a8321063e046c0b6815d0426086c20688b2843714441c5848f0b220d4c187879e842744842bd8510801f003c1ad8213088e0c82109c35b0786003c29f904d209e0c8418f84e70be246bc82b81cb040f116c068400f86b60ef41c7800e81ef1d141a2821b110a1394133914d12ee059a061c15d0641003e1ad831f047e0d6c18f83bd0786073c1908053040e030c052904d209e090c56986e1075608c400787cf04ce08bc27282eb235e0d7457684ed205203dc109837505a60bfc3f590c705b63e942108f9685b7324416d8d1a85d70d6c190875d05d613ac1fc42eb86b60f0c826904f0e120ef40e78207014a0c8418f8053045e1394118800f04ce1f3c061824315a61b8417581270056220449542eb86b60c8418f910d10d20eac08a839f032216641bb82eb00f20a8c00383ff85f60b4c17f878507fe10c421b8f8c87ff34d42148cc11aa211b458842a385460ffc21884371ed10ffe69384291a410a8e1518d28848b) (ReplayFast.packedGroup 6 0x27448e1800f000e07c411f87f71e32199c04783f902be07bc10182d082bf4704007892d063202b4074842f02bd080e469892f0b8d057605f88430da901ee4f489d9137225f403d899a822f0024435831f064217dc11e811115e1001e00487f710d617dc8e183210352470400f85e1000e0574348868703aa0b5c1ea81170a2107560c58567099e113c2af415d8406002443585f72382007c2f081d50fee0c7c11f800702ba470c2ae87d7130d080e004886b0bee470400f85e10fee07548e1853e82bb00248e0801f10d617dc2f081d502b907f605f854e83ab132c0a3415d863e00248e0801f10d617dc2f0823d047e08bc1e2866682330ed46e8894e81d721ac1b987c5034206740754007801221ac2fb91c1003e178418f823d045e470c3fb800f000e075408c83c501e201240ae411980121fdc00381d5001e197c08c81f3a22e0bc42a7411980121fdc00381d5063e08fc1fc865f01e221ac2fb91c1003e17841b887c5045612341ef40078012470400f800f0fee0c7c43585f7047e0c848e181a90a7e157400381190d76092c1fc81f304a2012425882c683e70c7c11789d10012470c3fb855d0a7e003c19081a9047e21ac09583730f561f140ce8315092e004c57b8b0515ea0a1c57e411987f212bc15383d70c56261a003c00923861fdc2ae853f063e08fc43585f704f2046437b83f9000d0466333861f0c320f4408c41d583aa470c08b41cf982e30443568c1e8387173430a88310bd505e60bc81c31f5e10ac7da41799f72073c7df4173847e25fa078c0ab015a1b72058c00d0fce1a0433a80b101e105c6172831882db43a482781b682bb0bbc36e8beb125901ee17b807a81370cfc0ee40738ece1d943ef84930aea136c59c400981360024563886b117e00ac48d800f00e60f641ea914d02ba1c9420287410a1645540dc80bb124604843ae86870d3e286c4ba83290fc620c44ee41638c9619445df8c61138a2cea0afc39510260a220aec09b0a72002209bc84b12ea286c0f3864f04060a92039c009123641a41fc886b117e0c84007815d00e6057c015838b0a220f7c402817915cd01ce4358009117e00b456380730136058c0b889d102ba05b42558289226604dc35a4171863e003c125863704c2096c3838691024105b64358009117e00ac0168ac7001e07cc57381b910da133c2c191af0d6a048414484b513a105760b18009013601cc190831f10d622fc016891b20d22b1c007817103fa16e48d7913502ba05cc18389d082c7002404d8073123641a41fc831f10d622fc015800f04f2058c0b6892a83e720140f9416da23a158c2de81370371058e1fc84a901a101ce004891b20d20fe404d83210436058c43588bf005600b448d8ac7001e05b4036807302fe20342598ae7037211f4240886d0ab105fe147842305163f6420e8fcc82db05c404585b91ffe20342d9869d0fa606e20b1c09b1e32093204dc16d1e76003c004891b20d205b4563821b013621ac45f802d17ea27440b18271235a4534280850d081a05fc10981dd04e60fe44158a1a82ff0a240bf83150392082a138c163001205b448d906907f2003c190831f050205c4138815f04261c2c153c28f097e12f425184230516150c1c281bb1f65084e190800902be01cc0b88212851f0a3c2aa428182c621ac00488bf005a05b45fa89d1123641a40078ac705120c1418a81210bc20fe41ef844d0962022a0b1c86b001222fc0b6891b20d20fe40078321063e2b1c10d827902c64534280850d02fe17fc139800682c70fe40b1892b223a11e42b78ae70aa6154423983de82c700b41fc816309ca034488e84790ade2b9c2a9855119f20f7a125c6b70d8604820b6c00910d622fc190891b20d205b41258281095e07f40b8875a854b126c7ec428f91623f5420f8fc8851710a420b8ff084970c7c48d886b117e09e412582818e6e4532125d069095e0a9a0b6c4af10d6002445f802d049641a4563821b0642246c007824d07f205b44c3827385920de425e416d82e205b4045424d8496002448d8666849721ac5f88008848b351c7df84211f71090e1bd8a728477199c04784c7001a3f8a11ac667011e179a103c203040e3022118c4570fe9086e11e890c840f0fa41f68bd284070fac1f68bb883f7158c2ad41e7909625d450d840703bb0a9454b41d193d2278442b89d883830dfc081c9750752212c3e6832881c729bc1bd8baa80ff07940f18b8e80f3273c0f3899a80e331cc6288b4914ce07045d04009801e002402480a900e2040c03c800903ba012407181d100120124054800f00e201fc08141cf882a3eca0e1c41f08323ec2081c321016f2854573408583f622d2004c0791e320c840d4831f047a21ac03c800f03860024093801b01f62b9c1b98805039e080c2e3400983860c7c11791c100f2003c2b48009235e04843818305016e085a004c321022a21ac18f822f00f215a40e1823d074e13b431d83cd010a08fc0078207040a43f400481030ccd081e2b485c9101a45540dc41e98f8225d20e1c321063e08f411f822f238221ac03c800f00fe049c00d840101f611d482b8ae707e602f443381c3235e11442dc81e91435070e05d81c3040d085e1448bf913a1081e333892c840740ec288836d00de451a0fdc6530ca2275a0d2c49b08c901fe298807990d6470403c89df001e))))) (q (q (q (ReplayFast.packedGroup 6 0x18428d8741146204da037c00f000e0d84004801b00ee01bc029880d0bf20dcc8aa893280df003c03b85db0e8201bc07c872280b301644f4899b12fa0bdc0428f6e80ef001c1b0801901a20c740078363009600ec00482c7011603c420884f70c5625dc2ed828500ee02863ea864f01c501de16381a910d60cb403b837111060ae48828207014101de0e482071fc60b3c03b404b8096003c001810b90d60c94117823d07e5012e007800311e2001c18e800f0006176c1b1803b00120d8406880f102160dfc1b983710352032414c826900963ffc3a0892f0cf218ca025ca15009a034403686310fd2072c02583e71d3235d47788149019d042e00780030bb6001c1b0803b01a2045c08580c8822f03c44978053022d042e00185db01a203c4036897701fa03e6264880d0371012e04286530ca214bc0258ada81e310bc16340c990d60c74007828501920b941f8806d058e217c37d8299124d03262ed838c8077001c13b83250076001c136827704fa002400783610a620322069c37b1431032600c863f10d606a421c80c901a6005c07d889101f1034e3a080d30e42146440280d58b0206e2069c7410e46155c264877d037103260d4874101a2176c005872300de155c264869f037220340fb81e101920cbc05a40c98752212c05a8a1b0662069201dc00704ee00ec19240b986f629b2025c36b19f60acc419403b801e001c1b18361001209f413b826d009600ea03bc9e513d21a8c4f6404b824a3e74435877280770344025803b00ee2034573810b126501de10380d1020e18fc08d82a312560b4c30d861f0c4216c45f38723009a12e405c809d00ee27944ec89b909ba26a205ccfd51e02371437380c91fa100ee0d4803a813f01dc04e407993ca27a44ec89ed00b204ca03bc52500d70dec5ba405f94060dec54d405993b20fb44dc404b83520344001803b8076203457389330b02012c288405384a207f4259404b8c421fa201dc5db1256187c3108723090a1a1c3ae85070b810026003836106c6003c02c8667011e01ac846827b04ea09ac004803b0a7e048c262856d009606da01dc193057615747898dd71efa3d0401d90fb05660f8a004c66700f2423404783251f3a011c0b781a900ea02a412880f103720dc4929800909d2017c00184c708b6014a02fc4e910d61f9c14f867d125e0f7c31d40539fc6402c20a8ffc801303c41288667011e017c1cf83e10f7e1e5c1fe8571216a0f34392805300ee002404f405380a63efc79f832f1d2d027e8068f4118f601c203bc08f0cce1d2c439884100ee14bc207852901721a944e4407784123c4c8068dd71efa3bc48028077056616ac0de825280f30c940238075142a110a035c00706c601640478667001e01e41b0814f0ada0aec09181cd098a0f8448a891f064a226c257888f01a6089411e81870226257c1e6872509fa182c03580af0286083412880f1013e03543b18b1280d7146c03587c110f21e2409d8143041a0944078809f01aa1d8c6278bd518d608a45cd413b8656274c4ed880713ad027e1228503013d01e60af800f000e0d84104836300b2023c333886b03620c941128237047a07bc03c81e9015e050c0e984f915ce04ec3f341e9800e0d8c007815f06c20164333808f03620c9411b84af10d608940f7851b041222ac11883e103d108c60458503042b050c06740798006415c0e9807883df08f411783a7095e0eda0d8c86b011e199c09281a9022a06c427481ef00f21f9c257842e80f3082400684c71de635ec74e814900f225920f7c0030fce12bc49780f68363049433384af076608c20afc00706c20d8c02c814f8cce084a041c00304290166007800706c60d84041827504d621ac192804702de01d40548ae701f601640a7812307f2157429f819b0006270c1f9414f81f602a40c88a150aca2a220a1c14f028632ca04fcfbf1a8e388c73d81450655020e0f78083123e23c400f408390d607bc0af800706c6003c1b0891911e2177c2ee863b04960c94112823704de415c0e9818f12ea12bc50d83eb000608244ba81b10106027c41f83a9016a1a7c80c872f00e506c64ba864f1095027e04f81b1029e033a125c86b0c762ff2118c4af058d07be003836306c215740af81ee84571ac40674217805606e2109c55d03df14fc1f241d19db63bac2168ce882bf001c136827704fa003c1b18361095e057c2ae853f07f224ac30d861f0c42066c0018905064a270c8a685a50016079a0cdc2e9040e3f520afc00704ee3e744358325028304943b94117822e2ac2090c23f109d045e08b8d3f084e3eba08bc43308323502068c01b080101ee2f1807a819b04945e540b1847e19640654083846217ba03dc7e70162020c173404983362592004d00f0281001e0078009000e15ac03d91af0be204842b591af0be20c7c18280ab045e391c15e91bf0fee0fe40248217223a17242e284fb01a102be0e8898913da0e144cd407b822e0c7c1908009238606a4007800703e208fc11291c10fee033402781210156012478c8667011e131c057807a819b07bc004832102220c7c11e886b0fce470c0078007047e1fdc08b8f190cce023c066804904a23e1a066c31f047e0fe411789d1047a0a24066815e8417264c4c689991316015c4ca41ef86fe0dc414e80090642044418f823d10d61f9c2fb8117045e) (ReplayFast.packedGroup 6 0xc942ea80e9002602c445580cb0c7e1d2c439881d010221c480c806106f2015454284db06f61a7c500819502221aca040c05511be266429781330d6600bc1fa83d100360ad40404133820e0f8408a84df16e5004e0048173047e0c9400785d501d20184065863f0162001c1b1836100262c4c0998379001e001c1b18009016205cc030823f064a17540748361019618fc0098133026e2b945438cd5111a1e2479c8aac826f1aa46664133801e001c1b18361001202c40b9823f019618fc03083250baa03a4009869317422a6c354811d0216229c5c18b7508062d943bc8820823b0df4514401380aa22ac3a588790f12047400981330d66065434f8a991e722aba099c1110505004e02a88df133a14bc099802f07ea006c0ea8012826704441d4411d91561d2c438901910f21e2408e81331532136c79c8a76823b1d2c439881d00aa0f8446f8133203a0dfc1b980fb005e0fd400d81d5089611c408e413380aa1a7c35481950d660444194411b969231bc3978158815708dc192800f0f4a0ddc0558301058a068471c4117905e0a4c1e3885107120e1c43187610d8a1baa085c18b112206d201cc3b5129e00e43994099864a08f4117886b001e114c37f818904a22b9c04c81ae81f319c408c4061801e08dc14c8061001503a64e1829f01cb09543d240e38e960316439884b12ea031419440e183a62b9c0ec837281b3033c0ee852703cd035640281d715cd03462ef88bc8193000c3ea40b786f2017a057d1650f490256001833680770a14441803b06e1020e0ae877d08121b6c03dc7a3037101de03b8153029632fa03bccdf029a393a01ec25b007a1e9203ac86b0b4a01ae2ed8076809f28a41be8a9a809701ac522403b84a2453a01ac5ad0c250026003836106c6003c01d8667011e012c03d804f001a131c00483251c96089413a823720ae02bc06a8d7a8013003c01d800706c601ec025804f098e00340c9808f0cce00242cd8361063a047c0f881a91e2e3bcc74e80351af6423413d80751bb23e0412882d5046901ee004804b000e0d8c01d8361001e01ec13d827504d60c94846811f02d205bc03a80a504a2047c08887e702460fe42b581b312f2041c0c9808f0cce062c4e185a5040605fc0bc851b09ca1c8c39280831b8e3c0c76f82d51edd020e103874d10e240640418095137e0fac1f68bbb16122d5c4e586a9081502561da9085129d020e4cf84590416274c4ed8cd5130901ee004804b00f61c4c1fc407b809600242b5807b112a003c00383630076199c192822f047a00142b585e101e2020c03685bf0d960f7a041c5e108fe234c497884880f7012c09183f90096044408f800706c600ec333800901061a5403d80f11ffe02dc03640838096001c1b1803b0cce044408f8007063a003c43587e701e2031c142901113a20dc41bb802d03e607f40c591f68097001c1b1803b011e199c1b0800f0096000c00684c7010635ec846827b04ea09ac6ec8f81064a3c5c7a181a9008e08441138e9d00ea093c12882348107003c01d800706c6012c1b08003098e00340478667012a3f8c064808301a20c947258225046e415c05780d583a6051474e40d189d20342064c437084a402c8158ffc812b000c263800d0862106c21680831ffa402c38091468097001c02591df009602540048e0f07f102de8d6847f0d190256025800706c600ec0048361001e295c0478667012a203457381d3016e01b42df8214816f46b48a39155042d02567078667011e0e0c09b404b800e00241b0800f063a012c023816902de01d4054809501a23e7427480d50b8d025644c80b680a7104c0d5801a8097001c1b1803b00120d84007804b0cce014c44789d080a7404404a80f700a60dc204ac8990036006420980bf04bd012e003831d06c600ec333800f050a012c04a82b700c30c043d2404b800e0d8c01d8667063a0a140048361001e0b2c333804b00aa0ff41e680c701ed012e025806101ee3ffc074915301c9018603080ad0e02104a030d1ad02e20c6405f82e101b2104a025c06d058e11fc409403b8012001c1b0803b04fe09d4135804b00c20c940238075014a1e0c03cc9a507190186192856b02d205bc1f885c88097001c01d8275064a003c0038361001200ec0238075014a02a4573846f142900ee004803b0e26012c3a08a308097012c11b83250076012c11b80e08097012c01d8079001215ac44a800f064a08bc11e9057000a0624578404b8076003c03c800706c6012c030803b023e001c18e800f10d62694063828504b21eda063c0e9229e26cc18c406181920b1a025c03b000e003c03c8363098a00241b0827d018e12440d481f10192013c0258061004220cc6348b9905ee2b72063c1f1018e24ac064c04f0a36008419b40c7a08e10e421a40798216001c01d8079023e176c3a08723099621ac0648259077501e601d8007063a09b408f85db10d6270c3db403b807601e4004409f97322d041c28c6c810b02fc0fe876880f321ac237407784b2270a037c86b0bb608dc005853705320c2c49380c680c3076c29289128097021403c403b809600ec004800706c20d8c007886b00de0c941178237047a09bc030807720ae0fe40e98059078a027c04585bf028605d40a8864f0f61022e81d819f0d6101de037810a80c3001c1b1806f064a08dc11e800f0076)) (q (ReplayFast.packedGroup 6 0x8aa027c00706c6003c01d800706c2003c0708009235e035400980330036482c2a18107009d014e0048035235e001c1b18013001e00cc35d836101c209dc192810701aa014c2a1803b009f22ac03c8974806b001c1b18361001e004c01d855d115625d419481dd1436190c1244033809e004c4358009000e003c0458033047e1a5c06587bb00d900ce0038363001e00cc01a408da0220392036c9d1010a01245d14033800e0024045804f00260d843488033235e20b4383870507f22d2c13783250036451c036408b84ea04d40b7832480670024348804f0026003c003836101c221ac1b18033063a08bc11e826f166a1c2c046808b1006409c414408d847a21ac08284530fce1b32045c53f0e1611e41fc81b90056059c0364033800e0024348804f00260d84435832500663e7409282e70fce404414f8687050a18ec1ea844d062a12c407b4033864a001c1b1800f00121a4400983610065020e098822100fd013e0038363001e0d8400480130cc209f413b827f009e00d2040d1ad0f46234c245407f8fa20124499404f864a0384348804f235e20b438480d5003612a48a38510809f1a4431f804e80f3026c1f681dc809f0824192886b00663e7409284c105ce1f9c391829f0d0e1c9431d83d50d66113c0dc8479009e00f405b805f933601fc514404f8e9621cc420897500970ca43f18a1a807b224c0f6842d150500ce070801b0a7e22b434391ad0a2220140198ae6802f0b5c8d68510802721ac0048017002608dc11c812b064a26943db4013802e00242fd800f0026000c32e886b000e0d8c00f81c7007a1b0c36086f30dea1e9457591650a9a259c15081bb22e2146c1fc80210f7a013a01ec0090cba003c009803d002e001c025831d07360262025c86b00f20c9200bc0090cba21ac0038361002e012c11b830d0d320b34192908d009a0a1431687150c4e22bc5f3404f813e05e2025c00f0026001c1b18035800600ea00bc0090cba005c1868b350be1005e435803508de001c1b1800f0026002401a8199007a020432e8741071a45543908ad50302005c28d80030096286c4ba89ff0f2625a2024c0bb0542249a00bc7410026002432e800f007a0e343908ad5006a02048aa8aab000e0d8c0cc800307f20d84070886b144e201402f86b5126606e43858325002e43a40cf8275040e01241be809c8093022c6e28edb009238a201ac00f002600f4040808d000e0d8c00780090cba004c01e863700060d84070886b07360e3426082910106172c2ef851b09f618ec3d18325044a09bc59a870b09e612441f089750bda20fc4239019107200d41d480cf016a25a403f804f070a1e2c52a404f8006013a046c00f000e0d841b18009002600f4070853f01071974435874115560e6c1c68a270e42177c4028ad50d6a16640c78453005e0c9402382848103002432e8637002616c201dc05f06f2013a009c0070012197435b85db071a09a459a91ae801300ec0038363001e004c0018009175631e45a98c75098e31c426d85d11112214464a8949015500ee05880828013002401d88a70102003c0098003047e001c1b08363016202346398c77183e0eb41bc8af301560a34451878102510236009800f0006001c1b1803b0162131c004823f126221ac192811115c2229c040810701a602e434d80ab025e04ac046828d0b4a2a441e690b503421c94573837306fe16dc3b3851b1112207442881290182228c60b40b9801e001c1b18013010200ec0588003098e03a405c800f00060d8c09940d38006131c1af86030c7e331408b80b9870a2182058c009047e0c9408888a7126221ac05881548077020400780130006001c1b182430102002411f8325001e004c001800706c20d8c04184c70076015405c83f51f3a092c095811d01a604ce324811682570a5c05540b9800628541b9837706fe0a3408e82931112214445180b8823b000c1bd8a668077004c0078003000e0d8c04184c70102002411f803b087e2f0c662811701a70e1405a403b8026003c001800706c6020c0408009047e0d8416f89d1007604741c280d28077001c1b08009047e0b7c1928013001e111481787210e3a1a6c56a8a15008e00ea08ec009047e0c9400383610036004c007836301060204070863f04fa04743018a910e421c740268a1503e9047600184c701d2045e396829308ca22343c48a9909362ab2074c0031999020e004823f064a004c0038361001e19642e98155055a0cec01e8f9d01060e32040c00f000e0d8407080090026000c1b18ba7175e02040068ba101d2003c1b188a716ea21ac582872f06c2266c3248525022e0f8408e91b5105e0dfc429812b103e183208ec889103a05ec1ab8b82822f003c1b188a716ea1cbc351823f06be09b45b2849b07d205f4797832f1d0d03a600780130006001c1b18a29001e004c001800706c602045d0864906fa003c0098003000e0d8c5d38081174217445d786a3120e240c5828a9b022e02ac444828d0efd0206004823f064a21ac0aa80550102229c08880b195e20fea040c00f0026000c003836300120ab454d80030239004e007800706c601840098c9f0026002411f8325020e003c2ea80e9019618fc0b980b1000e0d84455874b10e62074040813313d604dc08588a71886421460e413786f629c2099c00f000e0d840048173047e) (q (ReplayFast.packedGroup 6 0x3c019803d16e500ce0078361020e00cc435811f02221f9c002831d0c9a00d2030c73d0b1242540cb80370d3e1354575405380020014027856b10d6003c4a783b50976014c02ec325047a036c0c48ad108a5014e002810700a61364411887b0e9a1d3c049809080a721ac08f81110fce0c7439d86c900ea453423d826d0c65013e1b0800f01b1012e2c2856303f61f4a000c86b000a0004025831f045e013c56880ee809f001443591af008222e42b7404b800a000443586911242003c00b804b0a7a0ca450d883d12e9012e192886b0d22248435c800f008a489449881110fce1a1c1ed857e808b0ca450d89750b76077200bc27704de1ee2000c86b000a005c000804195a217da014c5e10e761b248a6847b04ce18ca000c00f000a0004192822500260104014837915b61d4c5714041802e00041928043000a004c11e822f044a46fc435804106f21484022864d0782172c39e8ad1077501161bc8acf14fe2b5c395864704522a92020c325044a003c02087530c9a2dbc5c4833916bd010600791bf00820c9411e822f10d600145c38afd0e56458441b873d15a20eec229818906ee1a140ab867b12e203d45ae4043847a08bc4358005001e2b440894029972e1d4c5cf4001802e46fc007886b000a041c0918111023e1f9c0008029202a00f41bc897b150a3774564403d960626646ee8b808053005c002886b023e04443f3800102460c7408391bf0052193401e83790a421d3c439887910e221ec420881d109a1e243f8883902122b4439583790c9a21ac08f81110fce048c18e8107237e00bc03a89c3053e0d94123826d06ee0dfc19a8333033a068438b871900ba17a41e084d900862acc4b78ab7045207ac09682f50c2e16b40348da0807b0014435811f02221f9c0008123063a041c8df800f006600d601a803995a2169201ac9c3053e09a4136837703420aa2019ca7512d62a3c6ee8a8c805321ac00780f90ce2208c43d874f012601ac1e240018ede062c0008722802f003c05a8017063e08f411782250e56003c43589751096193481180e30b960f1200bc00f016a1cac4ba884b0c9a0d843a580cf10f620e400b837906f627e40f5852d0a65005e007800512ea212c32680b50e56005c192874b10f620e41b080cf10d626f40148115024a00cc0f289f1006a0ac4071806b118500d63aa849d143500ce2968533109500a629681e6802f0894071801384ee098c31a400983d6078c52a40058012004c00287ed000e0d8c009800500c2003c001886b002e04bc11b8009061a005434c82cd064a06841b9837f00522b9c05e845506c2247c0d3810712720a3407081830aba14fc1fc8673211a11e431f80330402037c608403393ca0cf45f0402998ca2f4c62f8c6d0dbe30ca00bc005046e0c940048699061a0b3402680610026005c04b85a30959005e0028237064a002434c830d059a0134043800f00c2000c00383630256004c1b080e110d6082400b8f9d0c76025c3078045030602a4128863f0372020406480290f4615c43f2803313c22e845a48c7300e20e1403b4033806631645f484990cd100ce3c786ad0dda2222014c209000611041e7803d0b5614ec02f8605075e1eb200bc005046e0c940048699061a0b340268013000e0d841b1800f003628541b9853f0185001643580090052056c0148005003e1c4c0048029000a007c2b581c70026001c1b1800f012a07fc28d80170c7a1bcc24785c0802f00a40078357001e0014001800706c60024014801f002602540ff851b0ad60d8407083f90116005c1928099044a08bc11e827704de132c01280850e161c74392845521d20f7c0db8405021a0dc41468033006a2e8408d8c72806b19140e140338006073c1d68ccd0a4a231a00bc0090052007c2b5801310d6001c007831d03e211842e4911d00da023414240058052004c007800706c221ac00483630d22042c22480170ada45c409184c505760894117823d000a0f841e990b5079e146c39286870d3e00cc19b8035106a222403989ed175e31642bb8be8806b21042f685cd199900ce3a68873108226ac3a6887b107221c480c80350066253a01acbd5189e276c2bb8b9a806721bc3994017805200243488449000e0d841b1855d002e001c1b18029001e0024348844900260d8429f83f9123a0cdc1f68033020e0c9413b8fdd0c8a3332019c4df199a20842e688450cd5005e0038363001e00a400486910892004c455874d10e6042c1b0853f002e1a7c01988ab0e9a21cc40e83b5129e00e45f7817a806721040b190c907de198c3b587e3138a2d5a00bc02900121a442248007002e0c7411e827704de026459a870b0bc205b423e8686802f00243488449001e042c009800706c203844358325126204443f380170d0d00a60098009000e0d8400780330052048401a40298c7a02fc05e80850912123c057802900f60b7a01ac00706c2003c02580350a5e033a025c00f000e0d8c01d4035806a003c00988ab0e9a21cc420804a806b003c003836100121a4401a882d041200cc34f801301c208b40b1804f063a09d413b865b028602246d0404f801e002435e87a50d021a0c14f886b000e0c9431d804f1de213a449783de809f09fc37b91af09ce13ac0e84035800e0d8c00780090d220d84070803500a6013c192827504de23dc485803b07ce) (ReplayFast.packedGroup 6 0x17c308400980ae002402e401b86c2002c0018237064a21ac1a581bf009a06a400b80050e7a1ea42c488a507ee006c03e833b0a321c8403180f0802b00540294017800608dc192802f0055000e007834b00060d5c025400390d60d2c0028361002e000c00c805b003e015484a858905b900660418897003201fa001c00b0696001456880030dae114446c4003801e00041a5836306c20014005886b002e0c7401a801d15a2032c0d481070062047c08885a50fce0a7c4e1837704d209ac0d0803717562a6c4cd834f000500de02083790a41007639e80cb10fa06a484a913b0b121ae401d810d2352023c063816f040e0b3c02c401790d60d2c002873d064a08bc11f80170092415c03380690322114c84a913b0b12014c086889f006e055c022401780860c9413a823d047e08bc435834b000a1cf4005836106c6005c56883bb04261c8439e909522761624340801d0a32087c2894043864a08fc117834b000a1ea402180698092007c82b80670321010e1a580050f52003c1b18001064a010c01d4067899a035a020c04119290186005806080cb0cec81740618d36222c119902f0e3a0e72026c00b0696181a022c371043a1e52011c131040a072c1b981c909de0a12010c325020a114a005c1770046002c13b827d004217c434c81ad059900861b1866702ee002c011827d00422a42005c02302ee002c13e8277069600141b0873d008a01343308699169e03fa026c3630cce002c0bb8023008a09f413b834b000a0d841b18a910676013404b8603015a0634452853e808b0d2c002873d098215fc02285f102c2139c01288ac808b0454092834b000a13042bf80451eb22b8202bc7e506f6299c51b8a6f14aa1a8424e8eee8047002c1a5800500ae00c4011801e80bb0dec4b2405780160d2c002803100ab007c029d13b0b120fdc08691a880970d8c01cc0010075002e13b803904fa002a022c3630ccd01061bc8aad15ca010455e40398696001413b832510d600c4136893102221f9c4e180388083015c56e403380020032018c00106c60036007803a80072e645d08b6500ae2dd2000c00f00021dc40018237001a0c94017d18f03420b2a006c001001e1dc40018237001a00ae06e804d059500860d688e0801b295c000c0010d7e000411f800f0006213c2ea80cb0d2605cc46f8005063e246c192827d04da09fc02a89c3001a416c19d914b0d6611240ca84af0d9e1db4075400d87ea18ea000c00f00660034000865d00621adc34889051242001c3a1825d0fb50006000874500660c8418f802120ae03ec435823d045e00bc1ee800d007a01fc3ac837f12be253410c800f005615943d187c7008900f63a2875907420c7c11780490642415c07d894d10d60af400f81a3043a10ec8d484ff0b0e0d1435a8267070100ae010800100661d143ac837f06420c7c82b80fb10d608f4117802f229a1394006894d0432003c50a88750166146c022402787b202ca011c4490de24252010c04b004200040198023047a08bc3a280f3068a178409e886b08a5008e025823d045e0004019802310d600f2011c04b047a0004117802101e6099c1308027001a1a440198747004624f43f38449014a167a011c32101e61784348802300c223dc0b240278002009c435802b117d009e179854110d6095c0294021801a0004019894c801b003c000800d00ba0004019800d0fee008428d87450642129c1178065004e01fc2b28040804f009c2f291f280cb00cc000800d094e08bc190811523e617841254041822a049401790b5019900f601e802b01dd00360008033001e00343a1825d0062176c080853510d60db2006c0210002086401987470082019400680670e8a21ac18f87590a960db482a83dd0cce029c1e540678082008428d800100660614179886b063e0c8445f822f00fe13443a2914d10e9019602080010066077a020c0210a36000410c803310d60c7c190822f047a010407984e50bc219543f340418e7e0e8c3ff8341068e03ec0338065229a0102030c0fd0ca9010628d826504ce0712010c001001e0084020805d8062176c8f940418066008418f822500021fdc10c800f0081012e2538000807b1f9c8f94021800200cc18f802110d6290a010c001006600f418f822f0cae047c0838111001e21ac3bd804f0432014c01089c1009621cc40e811880a71f9c3fd404f95a2077a025d0ff23ea318201ec001006600f4025825d01461cc2025c00f00020864019831f044a01060208729065100f6019800105e60c8418f822f10d622fc01e8a9500fd00f600082f310d600cc18f822f09a2003c190810f007a22fc10c8745041e04e48a6837f233e01162b8878d075101060628748807b0c7c435846a800300cc0078005000621ac0208001000a1ea40028033063e08bc0078003000221ac11e804b064204c401e8a15024e0dcc07e8973212900f6002800f000621ac45f8033063e00a40224001801e000c3a38000806b130408a8125006900ce1a5800f00061d1c000803306961ea400240358fce15fa019c00f0696000c3a38005000221ac00780330d2211241e4804480670014000886b009e15ac56580330a36039a019c001009e15ac002886b00ba014c027800500020d84435810700660de401a809115922aec842897a806b19343a788790f120182019c10706c2)))) (q (q (ReplayFast.packedGroup 4 0x1c8e08001001e002c001831f2382002400d8007047e0894000800f00761ce40e08758801b0fe4103823a80170d6401d4009801a000c00d8007063e08f443580170642002c39c8aa7021e0022006c003063e08f411783210002470400a800c8037000c18f823d10d608bc00b84d1047e0c8400d857f0e7a164c00e80ff004e179200ec73d047a08bc4358aa7031e05aa00dc01700060c7c11e823f045e4704190800b002a22dc0fc401780060c848e0831f047a08fc117822510d6003c03f8017000e03cc3a287e7027a46741bf800b20ee040a00bc003063e08bc4358321047a13948e0807f02622b442bf80ef02ae19ec84a8a80802b21ac08a83a70fce051a005c003238200ca004c73901462062001c34b06c60d84002873d000608dc00b886b064a06a40048931123e005400585a509ca14fc012400b80b61cf414b837706e206841d282c504d20c2c22f920f08ba2322004c34b06c2000c11b83250352005c002873d0012164c26489bb00c214642bf845b229a0b7c2f24009800601341a58361046e0c9400b80050e7a002c1b1801b0012007407f80470425007634d806480130d8c000801b001e0d840058003046e0c94435834b037e27440118131052a005c02681a9000a1cf41198115049645345b484af011e165436c80091742) (ReplayFast.packedGroup 3 0x18ec000806f001e0f2484a869f040e0284098828d0faa0c6c3f2401180062a74006873b10d600642ed86c908c61c8c1b6848708f609b400840158e7642542c48050801b000c39d886b06c22b1c45f91bf04360c7c190802d0bba00a4120807e80130c9411e822f10d6000c12085dd0041001e0078325046e00e2001c003001221ac18f85f7238208bc11e800d002a001c78c8b78801b0024001831f047a08fc11791c110d617dc3fb8001002a001c3fd85e1007a003200ac00900060c84088831f047a08bc8df91c110d617dc02d804f027e1cf42728ad1229a007c2c4851880170fe4257855d0a7e066a004c0030036)) (q (ReplayFast.packedGroup 2 0x1634224810d06de2bac8748dc8801321ac2fb800308a6004c45440078006001454e8593000e0ddc2b0803f0fdd001e002800d099215fc2c980030e7621ac0e9818f001200540a08ab88003000c002800d153a21ac0008007002208dc068863b001e15bc2f882ad0015003e0018011055a2a74435823701a2) (q (ReplayFast.packedGroup 1 0x3b2000c00510d6000c54e80070002002411b80d10b4a0c92004c003000a2a744358007000217dc0048325126201d44d285a5003e088c14d913b0b12) (ReplayFast.packedGroup 0 0x1886b05f2000c002800106c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32240 : (runProg 6 (evenMask 217) (s32240,get4 s32240 0) p32240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h84 h90 h93 h100 h102 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32240 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7835,(R u1 Z4 1)⟩,⟨Z803,Z4934,Z803,Z803⟩,⟨(R Z1763 u102 102),Z5773,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2610 u122 122),Z7090,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),Z5217,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2012 71),Z6716,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2758,Z7268,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z428 65),Z4456,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5439,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2223 107),Z6806,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2920,Z7542,Z2920,Z2920⟩⟩,⟨⟨Z599,Z4800,Z599,Z599⟩,⟨Z1558,Z5629,Z1558,Z1558⟩,⟨(R u107 Z2428 107),Z6894,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3321,Z7732,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4985,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1825 36),Z5817,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2647,Z7140,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z314 7),Z3982,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,(R Z5260 u102 102),Z1072,Z1072⟩,⟨(R u36 Z2047 36),Z6737,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2826,(R Z7355 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z484,Z4578,Z484,Z484⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5470,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2255,Z6831,Z2255,Z2255⟩,⟨(R u121 Z2961 121),(R Z7592 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z683,(R Z4852 u102 102),Z683,Z683⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2463,Z6944,Z2463,Z2463⟩,⟨Z3382,(R Z7755 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z907 90),Z5017,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨Z2667,Z7166,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z333 71),Z4213,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,Z5285,Z1115,Z1115⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6756,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2857,Z7437,Z2857,Z2857⟩⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨(R Z1389 u89 89),Z5497,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2295,Z6849,Z2295,Z2295⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7628,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4879,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5730 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2501 u128 128),Z7009,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3434,Z7791,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),Z5046,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5856,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u84 Z2705 84),Z7220,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4356,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z5303,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z6785,Z2164,Z2164⟩,⟨Z2878,Z7469,Z2878,Z2878⟩⟩,⟨⟨Z575,Z4747,Z575,Z575⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5604 u102 102),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R Z2347 u125 125),Z6868,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3211,(R Z7692 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z765,Z4896,Z765,Z765⟩,⟨Z1712,(R Z5748 u102 102),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7045,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3517,Z7815,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7846,(R u1 Z12 1)⟩,⟨Z807,(R Z4955 u102 102),Z807,Z807⟩,⟨(R u36 Z1771 36),Z5777,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2619,Z7106,Z2619,Z2619⟩⟩,⟨⟨Z267,Z3882,Z267,Z267⟩,⟨(R u84 Z1021 84),Z5221,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u71 Z2019 71),(R Z6721 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2767 u125 125),Z7273,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z453,(R Z4514 u102 102),Z453,Z453⟩,⟨(R u84 Z1219 84),(R Z5454 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2228 107),Z6811,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2928 u128 128),Z7549,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u93 Z631 93),Z4811,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1572,Z5633,Z1572,Z1572⟩,⟨(R u107 Z2433 107),Z6903,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3335,(R Z7741 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4989,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u36 Z1829 36),Z5821,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2655,Z7148,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R Z5264 u102 102),Z1079,Z1079⟩,⟨Z2054,Z6741,Z2054,Z2054⟩,⟨Z2830,Z7378,Z2830,Z2830⟩⟩,⟨⟨Z493,Z4630,Z493,Z493⟩,⟨Z1341,Z5482,Z1341,Z1341⟩,⟨(R u36 Z2259 36),Z6835,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u57 Z3020 57),Z7608,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z691,(R Z4857 u102 102),Z691,Z691⟩,⟨Z1604,Z5649,Z1604,Z1604⟩,⟨(R (R Z2478 u46 46) u64 64),Z6971,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3388,(R Z7761 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,Z5030,Z928,Z928⟩,⟨Z1893,Z5839,Z1893,Z1893⟩,⟨(R u36 Z2672 36),Z7170,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z337 7),Z4223,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z5289,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6760,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2862,(R Z7448 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z551,Z4698,Z551,Z551⟩,⟨(R u90 Z1421 90),Z5501,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6856,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7641,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4884,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),(R Z5736 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2506 u128 128),Z7016,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3471,Z7799,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),Z5050,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1981 7),Z5860,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2719,Z7234,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z370 71),(R Z4426 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z5307,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6789,Z2177,Z2177⟩,⟨(R (R Z2899 u54 54) u64 64),Z7475,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z583,Z4769,Z583,Z583⟩,⟨(R u84 Z1438 84),Z5609,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),Z6873,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7707,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z776,Z4901,Z776,Z776⟩,⟨(R u36 Z1723 36),(R Z5752 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7049,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3545,Z7820,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4960,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),Z5781,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2632,(R Z7118 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z287,Z3895,Z287,Z287⟩,⟨Z1046,Z5240,Z1046,Z1046⟩,⟨Z2030,Z6727,Z2030,Z2030⟩,⟨(R u126 Z2800 126),Z7279,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4546 u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u84 Z1225 84),(R Z5461 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2237 107),Z6817,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u57 Z2940 57),Z7558,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z647,Z4831,Z647,Z647⟩,⟨(R u93 Z1581 93),Z5637,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u107 Z2438 107),Z6910,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3352,(R Z7746 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5006 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1833 36),Z5825,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2659,Z7153,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),Z4030,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1087 30),Z5269,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6745,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2840,Z7407,Z2840,Z2840⟩⟩,⟨⟨(R Z515 u43 43),Z4646,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1361,Z5486,Z1361,Z1361⟩,⟨(R u107 Z2269 107),(R Z6840 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u57 Z3033 57),Z7612,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4862,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1614,(R Z5711 u102 102),Z1614,Z1614⟩,⟨Z2482,Z6984,Z2482,Z2482⟩,⟨Z3415,Z7771,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z5038,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u102 102),Z5845,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u36 Z2680 36),Z7195,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z341 7),Z4246,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6771,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2868,Z7456,Z2868,Z2868⟩⟩,⟨⟨Z561,Z4734,Z561,Z561⟩,⟨(R u84 Z1425 84),Z5505,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2325,Z6860,Z2325,Z2325⟩,⟨Z3107,Z7660,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z740 71),Z4888,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5740 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z7022,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3491,Z7804,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3858,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),Z5055,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),Z5866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7249 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),Z4438,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1175 71),Z5311,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u122 122),Z6795,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2905,Z7484,Z2905,Z2905⟩⟩,⟨⟨Z587,Z4776,Z587,Z587⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5613,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2401,Z6877,Z2401,Z2401⟩,⟨Z3257,Z7713,Z3257,Z3257⟩⟩,⟨⟨Z788,Z4924,Z788,Z788⟩,⟨Z1729,Z5764,Z1729,Z1729⟩,⟨Z2587,Z7061,Z2587,Z2587⟩,⟨Z3572,Z7825,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z4964,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1821 36),Z5785,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2640,Z7124,Z2640,Z2640⟩⟩,⟨⟨(R Z296 u102 102),Z3947,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1058 93),Z5244,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u36 Z2041 36),Z6733,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z2813 126),Z7288,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z479,Z4570,Z479,Z479⟩,⟨Z1232,Z5466,Z1232,Z1232⟩,⟨(R u107 Z2241 107),Z6824,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z2947 57),Z7571,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,Z4835,Z657,Z657⟩,⟨Z1585,Z5641,Z1585,Z1585⟩,⟨Z2451,Z6926,Z2451,Z2451⟩,⟨Z3372,(R Z7751 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R Z5011 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1837 36),Z5830,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2663,Z7159,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z329 71),Z4046,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1106,Z5273,Z1106,Z1106⟩,⟨Z2083,Z6752,Z2083,Z2083⟩,⟨Z2853,Z7421,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z529 107),Z4658,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1366 u28 28),Z5492,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2275 107),(R Z6845 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u121 Z3048 121),Z7618,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4866,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,(R Z5715 u102 102),Z1640,Z1640⟩,⟨Z2491,(R Z6993 u28 28),Z2491,Z2491⟩,⟨Z3425,Z7780,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨(R u84 Z947 84),Z5042,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,Z5852,Z1925,Z1925⟩,⟨(R u84 Z2696 84),Z7204,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5299,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6779,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2874,Z7463,Z2874,Z2874⟩⟩,⟨⟨(R Z571 u28 28),Z4741,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u84 Z1429 84),(R Z5600 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2342 u125 125),Z6864,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7684,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4892,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5744 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z7036,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3501,Z7810,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1012 84),Z5212,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1996 7),Z5872,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2749,(R Z7255 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z415 65),Z4447,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,Z5435,Z1198,Z1198⟩,⟨(R u107 Z2219 107),Z6801,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2911,(R Z7524 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z593,Z4780,Z593,Z593⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5625,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2409,Z6881,Z2409,Z2409⟩,⟨(R (R Z3261 u125 125) u128 128),Z7719,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z799,Z4930,Z799,Z799⟩,⟨(R (R Z1759 u100 100) u102 102),Z5769,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2602,Z7077,Z2602,Z2602⟩,⟨Z3613,Z7829,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7843,(R u1 Z5 1)⟩,⟨Z804,Z4935,Z804,Z804⟩,⟨(R (R Z1764 u100 100) u102 102),Z5774,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2611 u122 122),Z7099,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1018 84),Z5218,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2013 71),Z6717,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2761,Z7269,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),Z4461,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5440,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2224 107),Z6807,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2923,Z7544,Z2923,Z2923⟩⟩,⟨⟨(R Z620 u29 29),Z4803,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1559,Z5630,Z1559,Z1559⟩,⟨Z2429,Z6895,Z2429,Z2429⟩,⟨Z3322,(R Z7734 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z859 u89 89),Z4986,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u36 Z1826 36),Z5818,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2649,Z7143,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),Z3990,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5261 u102 102),Z1076,Z1076⟩,⟨(R u36 Z2048 36),(R Z6738 u28 28),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2827,Z7370,Z2827,Z2827⟩⟩,⟨⟨(R u90 Z485 90),Z4582,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5471,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u36 Z2256 36),Z6832,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7593 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z685,(R Z4853 u102 102),Z685,Z685⟩,⟨(R u93 Z1592 93),Z5646,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2472,Z6957,Z2472,Z2472⟩,⟨Z3384,(R Z7757 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z908 90),Z5018,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1874,Z5836,Z1874,Z1874⟩,⟨Z2668,Z7167,Z2668,Z2668⟩⟩,⟨⟨Z334,Z4214,Z334,Z334⟩,⟨Z1121,Z5286,Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2858,Z7440,Z2858,Z2858⟩⟩,⟨⟨Z547,Z4678,Z547,Z547⟩,⟨(R Z1390 u89 89),Z5498,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2306,Z6851,Z2306,Z2306⟩,⟨(R u121 Z3059 121),Z7632,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4881,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5731 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2503 u128 128),Z7011,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3437,Z7796,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),Z5047,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5857,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u84 Z2707 84),Z7222,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z367 71),Z4358,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z5304,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z6786,Z2166,Z2166⟩,⟨Z2884,Z7470,Z2884,Z2884⟩⟩,⟨⟨Z576,Z4748,Z576,Z576⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5605 u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u126 Z2377 126),Z6869,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3231,(R Z7693 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z770,Z4897,Z770,Z770⟩,⟨(R u36 Z1713 36),(R Z5749 u102 102),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u121 Z2551 121),Z7046,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3519,Z7817,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,Z7848,(R u1 Z13 1)⟩,⟨Z808,Z4956,Z808,Z808⟩,⟨(R Z1791 u43 43),Z5778,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,Z7111,Z2620,Z2620⟩⟩,⟨⟨Z268,Z3883,Z268,Z268⟩,⟨(R u84 Z1022 84),(R Z5236 u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u71 Z2021 71),Z6723,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2769 u125 125),Z7274,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4526 u102 102),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u84 Z1220 84),(R Z5456 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2232 107),Z6813,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2929 u128 128),Z7550,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4827 u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1577 u29 29),Z5634,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u107 Z2434 107),Z6905,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3337,(R Z7742 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z4990,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1830 36),Z5822,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2656,Z7149,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z321 71),Z4018,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1081 30),(R Z5265 u102 102),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2064,Z6742,Z2064,Z2064⟩,⟨Z2832,Z7379,Z2832,Z2832⟩⟩,⟨⟨Z496,Z4634,Z496,Z496⟩,⟨Z1352,Z5483,Z1352,Z1352⟩,⟨(R u36 Z2260 36),Z6837,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u57 Z3022 57),Z7609,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z693,(R Z4858 u102 102),Z693,Z693⟩,⟨Z1606,Z5650,Z1606,Z1606⟩,⟨(R Z2479 u64 64),Z6974,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3390,(R Z7764 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,Z5032,Z932,Z932⟩,⟨Z1894,Z5840,Z1894,Z1894⟩,⟨(R u36 Z2674 36),Z7172,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z338 7),Z4226,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z5290,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6762,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2863,(R Z7449 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z553,Z4702,Z553,Z553⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5502,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6857,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7644 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4885,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R Z5737 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,Z7017,Z2507,Z2507⟩,⟨Z3472,Z7800,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3833,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u84 Z1004 84),Z5051,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),Z5861,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,Z7241,Z2735,Z2735⟩⟩,⟨⟨Z386,Z4429,Z386,Z386⟩,⟨(R u71 Z1171 71),Z5308,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6790,Z2180,Z2180⟩,⟨(R (R Z2900 u54 54) u64 64),Z7479,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z584,Z4771,Z584,Z584⟩,⟨Z1439,Z5610,Z1439,Z1439⟩,⟨(R u126 Z2390 126),Z6874,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7708,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z777,Z4902,Z777,Z777⟩,⟨(R u36 Z1724 36),Z5761,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7050,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3546,Z7821,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4961,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),Z5782,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2633,Z7120,Z2633,Z2633⟩⟩,⟨⟨Z290,Z3899,Z290,Z290⟩,⟨(R Z1047 u29 29),Z5241,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u36 Z2035 36),Z6729,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z2803 126),Z7283,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z473,Z4558,Z473,Z473⟩,⟨(R u84 Z1226 84),(R Z5462 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2238 107),Z6818,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u57 Z2941 57),Z7562,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z652,Z4832,Z652,Z652⟩,⟨(R u93 Z1582 93),Z5638,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2439 107),Z6912,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3353,(R Z7747 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5008 u102 102),Z897,Z897⟩,⟨(R u36 Z1834 36),Z5826,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2660,Z7154,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z326 71),Z4034,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,Z5270,Z1088,Z1088⟩,⟨(R (R Z2079 u100 100) u102 102),Z6746,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2848,Z7415,Z2848,Z2848⟩⟩,⟨⟨(R Z518 u43 43),Z4648,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1362 u28 28),Z5487,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2271 107),(R Z6841 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z3045 121),Z7613,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4863,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u30 Z1620 30),(R Z5712 u102 102),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2485,Z6985,Z2485,Z2485⟩,⟨Z3418,Z7774,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),Z5039,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1920 u102 102),Z5848,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u36 Z2683 36),Z7198,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4326 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5296,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6772,Z2136,Z2136⟩,⟨Z2869,Z7457,Z2869,Z2869⟩⟩,⟨⟨Z564,Z4736,Z564,Z564⟩,⟨Z1426,Z5506,Z1426,Z1426⟩,⟨Z2330,Z6861,Z2330,Z2330⟩,⟨Z3117,Z7662,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z742 71),Z4889,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5741 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z7026,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3495,Z7806,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3859,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1009 84),Z5056,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1992 7),Z5868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7250 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4442,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R Z2187 u122 122),Z6797,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2907,Z7488,Z2907,Z2907⟩⟩,⟨⟨Z588,Z4777,Z588,Z588⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5614,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2403,Z6878,Z2403,Z2403⟩,⟨(R (R Z3258 u125 125) u128 128),Z7714,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z791,(R Z4926 u102 102),Z791,Z791⟩,⟨Z1732,Z5766,Z1732,Z1732⟩,⟨Z2589,(R Z7072 u28 28),Z2589,Z2589⟩,⟨Z3579,Z7826,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4980 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),Z5786,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2642,(R Z7130 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R Z298 u102 102),Z3951,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1060 93),Z5245,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u36 Z2042 36),Z6734,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z2816 126),Z7289,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z480 90),Z4573,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u57 Z1250 57),Z5467,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7574,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z663,Z4836,Z663,Z663⟩,⟨Z1586,Z5642,Z1586,Z1586⟩,⟨Z2454,Z6934,Z2454,Z2454⟩,⟨Z3373,(R Z7752 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),Z5014,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1838 36),Z5831,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2664,Z7163,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z330 71),Z4056,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,Z5274,Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2854,Z7427,Z2854,Z2854⟩⟩,⟨⟨(R u107 Z532 107),Z4662,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1373,Z5494,Z1373,Z1373⟩,⟨(R u107 Z2278 107),(R Z6846 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u121 Z3055 121),Z7619,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4867,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z5716 u102 102),Z1649,Z1649⟩,⟨Z2493,(R Z6994 u28 28),Z2493,Z2493⟩,⟨Z3427,Z7787,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),Z5043,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,Z5853,Z1928,Z1928⟩,⟨Z2697,Z7208,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z362 71),Z4342,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),Z6782,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2875,Z7464,Z2875,Z2875⟩⟩,⟨⟨(R Z572 u28 28),Z4744,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5601 u102 102),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R Z2344 u125 125),Z6865,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7687,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4893,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5745 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z7041,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3503,Z7812,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),Z5214,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),Z6713,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2752,Z7263,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z418 65),Z4448,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z5436,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2220 107),Z6802,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z2914,(R Z7526 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z594,Z4781,Z594,Z594⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5626,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2411,Z6883,Z2411,Z2411⟩,⟨(R Z3263 u125 125),Z7723,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z800,Z4931,Z800,Z800⟩,⟨(R (R Z1760 u100 100) u102 102),Z5770,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2605,Z7078,Z2605,Z2605⟩,⟨Z3616,Z7830,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7844,(R u1 Z6 1)⟩,⟨Z805,Z4936,Z805,Z805⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R Z2612 u122 122),Z7100,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1019 84),Z5219,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2016 71),Z6719,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2764,Z7270,Z2764,Z2764⟩⟩,⟨⟨(R Z436 u89 89),Z4462,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u84 Z1215 84),Z5441,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2225 107),(R Z6808 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z2925 u128 128),Z7547,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z621,Z4807,Z621,Z621⟩,⟨Z1560,Z5631,Z1560,Z1560⟩,⟨Z2430,Z6896,Z2430,Z2430⟩,⟨Z3326,(R Z7737 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z4987,Z864,Z864⟩,⟨(R u36 Z1827 36),Z5819,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2651,Z7145,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z318 71),Z3998,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,(R Z5262 u102 102),Z1077,Z1077⟩,⟨(R u36 Z2049 36),Z6739,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2828,Z7372,Z2828,Z2828⟩⟩,⟨⟨(R u90 Z486 90),Z4586,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5472,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u36 Z2257 36),Z6833,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3018,Z7605,Z3018,Z3018⟩⟩,⟨⟨Z687,(R Z4854 u102 102),Z687,Z687⟩,⟨(R u93 Z1594 93),Z5647,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6963,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3385,(R Z7759 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z910 90),Z5019,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1877,Z5837,Z1877,Z1877⟩,⟨(R u36 Z2669 36),Z7168,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z335 7),Z4221,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z5287,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2859,(R Z7445 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z548,Z4686,Z548,Z548⟩,⟨(R Z1391 u89 89),Z5499,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2310,Z6852,Z2310,Z2310⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7636,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4882,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5732 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),Z7012,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3443,Z7797,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z5048,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5858,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u84 Z2710 84),Z7225,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z368 71),Z4360,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z5305,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,Z6787,Z2173,Z2173⟩,⟨Z2885,Z7471,Z2885,Z2885⟩⟩,⟨⟨Z578,Z4749,Z578,Z578⟩,⟨(R u90 Z1436 90),(R Z5606 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u126 Z2380 126),Z6870,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7698,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z771,Z4899,Z771,Z771⟩,⟨(R u36 Z1714 36),(R Z5750 u102 102),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2556,Z7047,Z2556,Z2556⟩,⟨Z3521,Z7818,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,Z7851,(R u1 Z14 1)⟩,⟨Z809,Z4958,Z809,Z809⟩,⟨(R u107 Z1802 107),Z5779,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2623,Z7113,Z2623,Z2623⟩⟩,⟨⟨Z269,Z3884,Z269,Z269⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6724,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2770 u125 125),Z7275,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z462,(R Z4530 u102 102),Z462,Z462⟩,⟨(R u84 Z1221 84),(R Z5459 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2235 107),Z6814,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2930 u128 128),Z7552,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u93 Z641 93),Z4828,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1578,Z5635,Z1578,Z1578⟩,⟨Z2435,Z6906,Z2435,Z2435⟩,⟨Z3339,(R Z7743 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5002 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u36 Z1831 36),Z5823,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2657,Z7150,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),Z4022,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R Z5266 u102 102),Z1082,Z1082⟩,⟨Z2076,Z6743,Z2076,Z2076⟩,⟨Z2836,Z7381,Z2836,Z2836⟩⟩,⟨⟨Z499,Z4638,Z499,Z499⟩,⟨Z1355,Z5484,Z1355,Z1355⟩,⟨Z2261,Z6838,Z2261,Z2261⟩,⟨(R u57 Z3029 57),Z7610,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z696,Z4860,Z696,Z696⟩,⟨(R u30 Z1608 30),Z5651,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6980,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,(R Z7768 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z5036,Z935,Z935⟩,⟨Z1909,Z5841,Z1909,Z1909⟩,⟨Z2677,(R Z7192 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z339 7),Z4230,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z5291,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6763,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2864,(R Z7451 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z555,Z4714,Z555,Z555⟩,⟨(R u90 Z1423 90),Z5503,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7645 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4886,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z5738 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z7018,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3835,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z1005 84),Z5052,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1986 7),Z5862,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7243,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4430,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5309,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u122 122),Z6791,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2901 u54 54),Z7481,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z585,(R Z4773 u102 102),Z585,Z585⟩,⟨(R u84 Z1440 84),Z5611,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2393 126),Z6875,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3255,Z7709,Z3255,Z3255⟩⟩,⟨⟨Z779,Z4903,Z779,Z779⟩,⟨(R u36 Z1726 36),Z5762,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7051,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3547,Z7823,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4962,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1819 36),Z5783,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2634,Z7121,Z2634,Z2634⟩⟩,⟨⟨Z294,Z3915,Z294,Z294⟩,⟨(R u93 Z1051 93),Z5242,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u36 Z2036 36),Z6730,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 Z2807 126),Z7284,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4562,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u84 Z1227 84),(R Z5463 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2239 107),Z6821,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u57 Z2945 57),Z7563,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z653,Z4833,Z653,Z653⟩,⟨(R u93 Z1583 93),Z5639,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2444 107),Z6913,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3355,(R Z7749 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z899 90),(R Z5009 u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u36 Z1835 36),Z5827,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2661,Z7155,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z327 71),Z4038,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1093 30),Z5271,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2081 u100 100),Z6747,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2850,Z7416,Z2850,Z2850⟩⟩,⟨⟨(R Z519 u43 43),Z4650,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1363 u28 28),Z5488,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2272 107),(R Z6843 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u121 Z3046 121),Z7614,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4864,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5713 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2487,Z6987,Z2487,Z2487⟩,⟨Z3422,Z7777,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z5040,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1921 u102 102),Z5849,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2693,Z7200,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z343 7),Z4330,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5297,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6774,Z2151,Z2151⟩,⟨Z2872,Z7458,Z2872,Z2872⟩⟩,⟨⟨(R Z569 u28 28),Z4738,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1427,Z5507,Z1427,Z1427⟩,⟨Z2332,Z6862,Z2332,Z2332⟩,⟨(R (R Z3118 u122 122) u128 128),Z7668,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4890,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5742 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z7027,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3498,Z7808,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3860,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1010 84),Z5209,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),Z5869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2746,(R Z7252 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z401 1),Z4445,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1191,(R Z5432 u102 102),Z1191,Z1191⟩,⟨(R u107 Z2216 107),Z6798,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2908,Z7510,Z2908,Z2908⟩⟩,⟨⟨Z590,Z4778,Z590,Z590⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5615,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2404,Z6879,Z2404,Z2404⟩,⟨(R (R Z3259 u125 125) u128 128),Z7716,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z794,Z4927,Z794,Z794⟩,⟨Z1746,Z5767,Z1746,Z1746⟩,⟨Z2598,Z7074,Z2598,Z2598⟩,⟨Z3610,Z7827,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4981,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1823 36),Z5787,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2644,(R Z7132 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z304 7),Z3955,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1064 93),Z5246,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2044,Z6735,Z2044,Z2044⟩,⟨(R Z2821 u102 102),Z7292,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u90 Z482 90),Z4574,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u90 Z1328 90),Z5468,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u36 Z2253 36),Z6828,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u121 Z2955 121),(R Z7589 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z679,Z4837,Z679,Z679⟩,⟨Z1588,Z5643,Z1588,Z1588⟩,⟨Z2459,Z6939,Z2459,Z2459⟩,⟨Z3375,(R Z7753 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u84 Z904 84) 90),Z5015,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u36 Z1839 36),Z5832,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2665,Z7164,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),(R Z4078 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,Z5275,Z1112,Z1112⟩,⟨(R u57 Z2093 57),(R Z6754 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2855,(R Z7434 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u107 Z535 107),Z4666,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1374,Z5495,Z1374,Z1374⟩,⟨Z2281,(R Z6847 u28 28),Z2281,Z2281⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7623,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4876,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5726 u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2495,(R Z6995 u28 28),Z2495,Z2495⟩,⟨Z3428,Z7788,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),Z5044,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,Z5854,Z1931,Z1931⟩,⟨(R u84 Z2699 84),Z7210,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z363 71),Z4346,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6783 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2876,Z7465,Z2876,Z2876⟩⟩,⟨⟨Z573,Z4745,Z573,Z573⟩,⟨(R u90 Z1432 90),(R Z5602 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2345 u125 125),Z6866,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3207 126),(R Z7689 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4894,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5746 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z7042,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3505,Z7813,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1014 84),Z5215,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2007 71),Z6714,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2755,Z7265,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z422 65),Z4453,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z5437,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2221 107),Z6804,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z2916,Z7539,Z2916,Z2916⟩⟩,⟨⟨Z596,Z4782,Z596,Z596⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5627,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2423 u43 43),Z6884,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3317,Z7728,Z3317,Z3317⟩⟩,⟨⟨Z801,Z4932,Z801,Z801⟩,⟨(R (R Z1761 u100 100) u102 102),Z5771,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2607 u122 122),Z7080,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3619,Z7832,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7845,(R u1 Z7 1)⟩,⟨Z806,Z4953,Z806,Z806⟩,⟨(R u36 Z1768 36),Z5776,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2613,Z7102,Z2613,Z2613⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u84 Z1020 84),Z5220,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2018 71),Z6720,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2766 u125 125),Z7271,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z440,Z4463,Z440,Z440⟩,⟨Z1217,Z5442,Z1217,Z1217⟩,⟨(R u107 Z2226 107),Z6810,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2926 u128 128),Z7548,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u93 Z628 93),Z4809,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1571,Z5632,Z1571,Z1571⟩,⟨(R u107 Z2432 107),Z6897,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3328,(R Z7739 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4988,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u36 Z1828 36),Z5820,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2652,Z7147,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z319 71),(R Z4006 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1078 30),(R Z5263 u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2050,Z6740,Z2050,Z2050⟩,⟨Z2829,Z7375,Z2829,Z2829⟩⟩,⟨⟨Z488,Z4626,Z488,Z488⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5481,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2258,Z6834,Z2258,Z2258⟩,⟨(R u57 Z3019 57),Z7607,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z689,(R Z4856 u102 102),Z689,Z689⟩,⟨(R u93 Z1595 93),Z5648,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6964,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3386,(R Z7760 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5020,Z917,Z917⟩,⟨Z1879,Z5838,Z1879,Z1879⟩,⟨Z2671,Z7169,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z336 7),Z4222,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z5288,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2860,(R Z7446 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z550,Z4694,Z550,Z550⟩,⟨(R Z1393 u89 89),Z5500,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6854,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3071,Z7639,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),Z4883,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5734 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u128 128),Z7014,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3445,Z7798,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1000 84),Z5049,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5859,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2713 u100 100),Z7227,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z369 71),Z4366,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z5306,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z6788,Z2175,Z2175⟩,⟨Z2888,Z7472,Z2888,Z2888⟩⟩,⟨⟨Z579,Z4750,Z579,Z579⟩,⟨(R u84 Z1437 84),(R Z5607 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2384 126),Z6872,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7705,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z774,Z4900,Z774,Z774⟩,⟨Z1720,(R Z5751 u102 102),Z1720,Z1720⟩,⟨Z2560,Z7048,Z2560,Z2560⟩,⟨Z3524,Z7819,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z810,Z4959,Z810,Z810⟩,⟨(R u107 Z1805 107),Z5780,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2629,Z7114,Z2629,Z2629⟩⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨(R Z1044 u29 29),Z5239,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2023 71),Z6726,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2771 u125 125),Z7276,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4542 u102 102),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1223,(R Z5460 u102 102),Z1223,Z1223⟩,⟨(R u107 Z2236 107),Z6816,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u57 Z2939 57),Z7557,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4830,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1580 93),Z5636,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2437,Z6909,Z2437,Z2437⟩,⟨Z3351,(R Z7744 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u84 Z892 84) 90),(R Z5005 u102 102),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨(R u36 Z1832 36),Z5824,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2658,Z7152,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),Z4026,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1084 30),(R Z5267 u102 102),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6744,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2838,Z7404,Z2838,Z2838⟩⟩,⟨⟨Z514,Z4642,Z514,Z514⟩,⟨Z1358,Z5485,Z1358,Z1358⟩,⟨(R u36 Z2262 36),(R Z6839 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u57 Z3031 57),Z7611,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4861,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u30 Z1609 30),Z5652,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2481,(R Z6982 u28 28),Z2481,Z2481⟩,⟨Z3413,Z7769,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z5037,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,Z5842,Z1914,Z1914⟩,⟨(R u36 Z2678 36),Z7193,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4232,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6764,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2865,Z7454,Z2865,Z2865⟩⟩,⟨⟨Z557,Z4730,Z557,Z557⟩,⟨(R u90 Z1424 90),Z5504,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2323,Z6859,Z2323,Z2323⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7650 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4887,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5739 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z7020,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z7803,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),Z5054,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1987 7),Z5864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7244,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4431,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u122 122),Z6794,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7482,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z586,Z4774,Z586,Z586⟩,⟨(R u93 Z1487 93),Z5612,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2396 u102 102),Z6876,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3256,Z7710,Z3256,Z3256⟩⟩,⟨⟨Z780,Z4922,Z780,Z780⟩,⟨(R u36 Z1728 36),Z5763,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7052,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3550,Z7824,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z4963,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1820 36),Z5784,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2635,Z7123,Z2635,Z2635⟩⟩,⟨⟨(R Z295 u102 102),(R Z3931 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1054 93),Z5243,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2038,Z6731,Z2038,Z2038⟩,⟨(R u126 Z2809 126),Z7285,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u90 Z478 90),Z4566,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1228,Z5465,Z1228,Z1228⟩,⟨(R u107 Z2240 107),Z6822,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 Z2946 57),Z7566,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z654,Z4834,Z654,Z654⟩,⟨Z1584,Z5640,Z1584,Z1584⟩,⟨(R u107 Z2446 107),Z6925,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3357,(R Z7750 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u84 Z901 84) 90),(R Z5010 u102 102),(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u36 Z1836 36),Z5828,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2662,Z7156,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨(R (R Z2082 u100 100) u102 102),Z6749,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2852,Z7419,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z526 107),Z4654,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1364 u28 28),Z5490,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2274 107),(R Z6844 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7616,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4865,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1638,(R Z5714 u102 102),Z1638,Z1638⟩,⟨Z2489,Z6990,Z2489,Z2489⟩,⟨Z3424,Z7778,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3808,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z5041,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1923,Z5850,Z1923,Z1923⟩,⟨Z2694,Z7203,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z344 7),Z4338,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z5298,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6777,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2873,Z7461,Z2873,Z2873⟩⟩,⟨⟨(R Z570 u28 28),(R Z4740 u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1428 84),(R Z5598 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2336,Z6863,Z2336,Z2336⟩,⟨(R (R Z3119 u122 122) u128 128),Z7669,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4891,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5743 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z7032,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3500,Z7809,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1011 84),(R Z5211 u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1995 7),Z5871,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2748,(R Z7253 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z402 1),Z4446,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,Z5433,Z1197,Z1197⟩,⟨(R u107 Z2217 107),Z6799,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2910,Z7520,Z2910,Z2910⟩⟩,⟨⟨Z591,Z4779,Z591,Z591⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5616,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2405,Z6880,Z2405,Z2405⟩,⟨(R (R Z3260 u125 125) u128 128),Z7718,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z797,Z4929,Z797,Z797⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨Z2599,Z7075,Z2599,Z2599⟩,⟨Z3611,Z7828,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4984,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1824 36),Z5788,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2645,Z7138,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z310 7),Z3974,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u93 Z1067 93),(R Z5258 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2046,Z6736,Z2046,Z2046⟩,⟨Z2825,Z7300,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z483 90),Z4575,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5469,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2254,(R Z6829 u28 28),Z2254,Z2254⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z680,(R Z4849 u102 102),Z680,Z680⟩,⟨Z1589,Z5644,Z1589,Z1589⟩,⟨Z2461,Z6942,Z2461,Z2461⟩,⟨Z3378,(R Z7754 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 (R u84 Z905 84) 90),Z5016,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u36 Z1844 36),Z5833,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2666,Z7165,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z332 71),(R Z4210 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5276,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z6755,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2856,Z7436,Z2856,Z2856⟩⟩,⟨⟨Z540,Z4670,Z540,Z540⟩,⟨(R Z1388 u89 89),Z5496,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2294 u100 100),Z6848,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u121 Z3057 121),Z7625,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4877,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5729 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2498,(R Z6996 u28 28),Z2498,Z2498⟩,⟨Z3430,Z7789,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5045,Z969,Z969⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨(R u84 Z2701 84),Z7211,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z364 71),Z4354,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z5302,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6784,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2877,Z7466,Z2877,Z2877⟩⟩,⟨⟨Z574,Z4746,Z574,Z574⟩,⟨(R u90 Z1433 90),(R Z5603 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2346 u125 125),Z6867,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7690 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z758,Z4895,Z758,Z758⟩,⟨Z1706,(R Z5747 u102 102),Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z7043 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3506,Z7814,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1016 84),Z5216,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2010 71),Z6715,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2757,Z7267,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),Z4455,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5438,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2222 107),Z6805,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z2917,Z7541,Z2917,Z2917⟩⟩,⟨⟨Z597,Z4783,Z597,Z597⟩,⟨Z1553,Z5628,Z1553,Z1553⟩,⟨(R Z2426 u43 43),Z6893,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3319,Z7729,Z3319,Z3319⟩⟩,⟨⟨Z802,Z4933,Z802,Z802⟩,⟨(R Z1762 u100 100),Z5772,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2608 u122 122),Z7088,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3620,Z7834,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32240 ok32240)
