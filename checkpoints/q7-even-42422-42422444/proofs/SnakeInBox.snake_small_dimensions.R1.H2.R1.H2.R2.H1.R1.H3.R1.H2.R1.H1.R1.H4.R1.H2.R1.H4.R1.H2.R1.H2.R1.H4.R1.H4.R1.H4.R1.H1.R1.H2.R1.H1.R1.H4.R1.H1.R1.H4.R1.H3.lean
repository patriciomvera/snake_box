import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s27387 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8855401018067335692328) (lf 286739) (lf 286739)) (node (lf 8120606761) (lf 9150611997831264501844) (lf 8120606761) (lf 8120606761)) (lf 1008928926708973726) (lf 3178809)) (node (node (lf 5972959257) (lf 8634103141776224976940) (lf 5972959257) (lf 5972959257)) (node (lf 7047094341) (lf 104457765552136) (lf 7047094341) (lf 7047094341)) (lf 8121032807) (lf 3441009)) (node (node (lf 1008894837821505688) (lf 131953610063926) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6510223377) (lf 936859778536783884) (lf 6510223377) (lf 6510223377)) (lf 132507192090799) (lf 1053962166686400523)) (node (node (lf 11812577450) (lf 128657491050586) (lf 11812577450) (lf 11812577450)) (node (lf 66526426882073) (lf 7969849220534656024624) (lf 66526426882073) (lf 66526426882073)) (lf 8121032793) (lf 7822230220953321111580))) (node (node (node (lf 253969) (lf 7896017206044386557996) (lf 253969) (lf 253969)) (node (lf 104466155389082) (lf 8855473100950141190230) (lf 104466155389082) (lf 104466155389082)) (lf 15101272225) (lf 3342667)) (node (node (lf 102265185861787) (lf 123157382692916) (lf 102265185861787) (lf 102265185861787)) (node (lf 99740291233317385788735498) (lf 855775192826560520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132506789404841) (lf 3187075)) (node (node (lf 125356406571176) (lf 8634103147273783115830) (lf 125356406571176) (lf 125356406571176)) (node (lf 6107619411) (lf 1044949469739221012) (lf 6107619411) (lf 6107619411)) (lf 13577312605488510992432) (lf 8412526029114077249560)) (node (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930389) (lf 7674737351848366751806) (lf 136904298930389) (lf 136904298930389)) (lf 2040049) (lf 128653330300956))) (node (node (node (lf 5436088337) (lf 117659287601196) (lf 5436088337) (lf 5436088337)) (node (lf 105015911309471) (lf 8855464099248444571744) (lf 105015911309471) (lf 105015911309471)) (lf 59930430972003) (lf 3490135)) (node (node (lf 4228128799) (lf 8855392017465150701620) (lf 4228128799) (lf 4228128799)) (node (lf 100344827939109294114897932) (lf 1044939574134423560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13355938164705535279146) (lf 10200743947)) (node (node (lf 26940786663433) (lf 9150593969139103825978) (lf 26940786663433) (lf 26940786663433)) (node (lf 1745106) (lf 8560226083593100328986) (lf 1745106) (lf 1745106)) (lf 811059) (lf 136349643374616)) (node (node (lf 3959857203) (lf 8634085144969901506636) (lf 3959857203) (lf 3959857203)) (node (lf 12765561280206010400794) (lf 999913472794427460) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211535) (lf 8634085118581622439964))) (node (node (node (lf 84022336846697872777953286) (lf 8412670155297269645356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14362984647) (lf 9150666053121420951658) (lf 14362984647) (lf 14362984647)) (lf 131407277777095) (lf 3424613)) (node (node (lf 8191210140627843104918) (lf 8855464075059188760628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16040730831) (lf 1044953867785797640) (lf 16040730831) (lf 16040730831)) (lf 7584194637) (lf 14630469639)) (node (node (lf 129204361732267) (lf 123159530176596) (lf 129204361732267) (lf 129204361732267)) (node (lf 9076798002144061571270) (lf 855775193229410342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147495) (lf 9150593950447406153752)) (node (node (lf 105015642841239) (lf 8486466160781729382484) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241755165) (lf 8560226109981379395658) (lf 6241755165) (lf 6241755165)) (lf 3178785) (lf 123156577386536)))) (node (node (node (node (lf 319495) (lf 8634085125178692206632) (lf 319495) (lf 319495)) (node (lf 1531963) (lf 8855491114249139077204) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 3506491)) (node (node (lf 118757994471574) (lf 8855491092258906521644) (lf 118757994471574) (lf 118757994471574)) (node (lf 7046995977) (lf 792716001010696200) (lf 7046995977) (lf 7046995977)) (lf 7584161893) (lf 3359091)) (node (node (lf 2886000675) (lf 8265060179407863906358) (lf 2886000675) (lf 2886000675)) (node (lf 132506252353741) (lf 999913472794427404) (lf 132506252353741) (lf 132506252353741)) (lf 1080995317913796814) (lf 1117015860944044043)) (node (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (node (lf 8120901717) (lf 1071953475719954480) (lf 8120901717) (lf 8120901717)) (lf 16712016089) (lf 100066027552796))) (node (node (node (lf 1302673) (lf 7527091331768779194412) (lf 1302673) (lf 1302673)) (node (lf 4094124077) (lf 9150666042126304673878) (lf 4094124077) (lf 4094124077)) (lf 6913040483) (lf 3457357)) (node (node (lf 15944730714125) (lf 131953475846196) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314800843) (lf 972868784883023880) (lf 129207314800843) (lf 129207314800843)) (lf 136904835899561) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 112162668904506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1744981) (lf 6494001593950499291158) (lf 1744981) (lf 1744981)) (lf 132507192074449) (lf 7822239225953552613400)) (node (node (lf 132503030849709) (lf 8486457149184428113996) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867454570708) (lf 7969930293024530235454) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260675) (lf 8265060165114212745244))) (node (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (node (lf 105015575691422) (lf 9150621011627589025888) (lf 105015575691422) (lf 105015575691422)) (lf 13134604257418583777378) (lf 3473755)) (node (node (lf 4228112407) (lf 8412679166894570913844) (lf 4228112407) (lf 4228112407)) (node (lf 1704141) (lf 118753161936904) (lf 1704141) (lf 1704141)) (lf 131407411765419) (lf 11543085067)) (node (node (lf 7046832169) (lf 9150666026733141884986) (lf 7046832169) (lf 7046832169)) (node (lf 52232775721031) (lf 7674701306558673305632) (lf 52232775721031) (lf 52232775721031)) (lf 2023635) (lf 8265096191712208519192)) (node (node (lf 12550856883) (lf 8634103159368411021388) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244826) (lf 1071975465952673860) (lf 122060489244826) (lf 122060489244826)) (lf 3162391) (lf 94569274638376))) (node (node (node (lf 117658348617879) (lf 8043744281021662281772) (lf 117658348617879) (lf 117658348617879)) (node (lf 126458200178887) (lf 891800695001890848) (lf 126458200178887) (lf 126458200178887)) (lf 9076870068535266394278) (lf 3408231)) (node (node (lf 53328528777241) (lf 8855491096656953032756) (lf 53328528777241) (lf 53328528777241)) (node (lf 14966972615) (lf 909811792090447884) (lf 14966972615) (lf 14966972615)) (lf 7315497005) (lf 15301640203)) (node (node (lf 128654538801323) (lf 131955623329876) (lf 128654538801323) (lf 128654538801323)) (node (lf 9076798002144061472918) (lf 936839987327434790) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 974935) (lf 7822176177757792567324)) (node (node (lf 1107989974220161190) (lf 8412697198885266473044) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 8781623070961850581072) (lf 6510338135) (lf 6510338135)) (lf 3506473) (lf 131952670539816)))) (node (node (node (node (lf 106507) (lf 9150611973642008690728) (lf 106507) (lf 106507)) (node (lf 11584834534455804051482) (lf 8634058128869695373398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53332287299617) (lf 3547567)) (node (node (lf 1269787) (lf 7896026217641687826484) (lf 1269787) (lf 1269787)) (node (lf 7047159817) (lf 936831191234035720) (lf 7047159817) (lf 7047159817)) (lf 7047258153) (lf 3506547)) (node (node (lf 15369347241) (lf 9150503894947532996662) (lf 15369347241) (lf 15369347241)) (node (lf 1008921229322190992) (lf 720658405899026452) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1974385) (lf 85772107743256)) (node (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (node (lf 6510288921) (lf 8781587024572645507120) (lf 6510288921) (lf 6510288921)) (lf 892989) (lf 8264979100320919928860))) (node (node (node (lf 1695903) (lf 8412535047308448284716) (lf 1695903) (lf 1695903)) (node (lf 4094009373) (lf 9150612001129799385178) (lf 4094009373) (lf 4094009373)) (lf 7181492323) (lf 3424597)) (node (node (lf 85837127663781805736280084) (lf 8043699249423435006004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128657491869899) (lf 891809487940616200) (lf 128657491869899) (lf 128657491869899)) (lf 1117020816129425576) (lf 3539325)) (node (node (lf 127005875314855) (lf 126456320278586) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995510293) (lf 936831191234412566) (lf 51132995510293) (lf 51132995510293)) (lf 1085498367650955440) (lf 116558433779736)) (node (node (lf 132503030833297) (lf 8265105227498765598796) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 8781695118660283990078) (lf 1794139) (lf 1794139)) (lf 3514795) (lf 8265096193911231774748))) (node (node (node (lf 1812127763) (lf 7822338316140471222316) (lf 1812127763) (lf 1812127763)) (node (lf 5704884293) (lf 8634112179761805312100) (lf 5704884293) (lf 5704884293)) (lf 15571132642) (lf 3318163)) (node (node (lf 12819112095) (lf 8412697181293080428596) (lf 12819112095) (lf 12819112095)) (node (lf 5302214727) (lf 972886377069330440) (lf 5302214727) (lf 5302214727)) (lf 130857655943338) (lf 12214255627)) (node (node (lf 15637749927) (lf 123158993305676) (lf 15637749927) (lf 15637749927)) (node (lf 103367511405016791359471638) (lf 8781587015776552484896) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1728691) (lf 9150539907251877609496)) (node (node (lf 11363716799950764785684) (lf 8855473095452583051340) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6241869909) (lf 8560226107782356140102) (lf 6241869909) (lf 6241869909)) (lf 3293463) (lf 7822230227550390878248))) (node (node (node (lf 1253401) (lf 9150548925446248644652) (lf 1253401) (lf 1253401)) (node (lf 4765294601) (lf 936853183950094398) (lf 4765294601) (lf 4765294601)) (lf 9076870067985174806694) (lf 3391851)) (node (node (lf 88521357631641) (lf 112162400469046) (lf 88521357631641) (lf 88521357631641)) (node (lf 1712209) (lf 855777391849848844) (lf 1712209) (lf 1712209)) (lf 7584211047) (lf 16107044871)) (node (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (node (lf 5973401685) (lf 7969930279830390702118) (lf 5973401685) (lf 5973401685)) (lf 7986667575) (lf 6715389547731715719196)) (node (node (lf 9076653868811560468630) (lf 8412724220483030745172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054815) (lf 8781650096957661364312) (lf 6376054815) (lf 6376054815)) (lf 3506477) (lf 8412634124301227360296)))) (node (node (node (node (lf 42333143965709) (lf 6715425585324827770924) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015911211163) (lf 8855446079352376918102) (lf 105015911211163) (lf 105015911211163)) (lf 12986944728738332016672) (lf 3457353)) (node (node (lf 102815008792731) (lf 112162266251316) (lf 102815008792731) (lf 102815008792731)) (node (lf 1663051) (lf 1044919782924828680) (lf 1663051) (lf 1663051)) (lf 132506789404901) (lf 3424633)) (node (node (lf 1482925) (lf 9150548930943806783542) (lf 1482925) (lf 1482925)) (node (lf 1728595) (lf 104458168549396) (lf 1728595) (lf 1728595)) (lf 62129856913489) (lf 94568200896536)) (node (node (lf 16040452267) (lf 128658296356966) (lf 16040452267) (lf 16040452267)) (node (lf 119311441764505) (lf 891817184522174526) (lf 119311441764505) (lf 119311441764505)) (lf 210014640652382) (lf 119857237147676))) (node (node (node (lf 3288473613) (lf 102266124582956) (lf 3288473613) (lf 3288473613)) (node (lf 4228309039) (lf 8855491117547673960538) (lf 4228309039) (lf 4228309039)) (lf 15772459235) (lf 3359063)) (node (node (lf 10738704538) (lf 8265096207105371308084) (lf 10738704538) (lf 10738704538)) (node (lf 42336231399437) (lf 104458168549384) (lf 42336231399437) (lf 42336231399437)) (lf 61030211084387) (lf 3441023)) (node (node (lf 1035927981531660455) (lf 8412670162993851039802) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102762974726246480931749908) (lf 7674701303260138422298) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 958515) (lf 125354526933016)) (node (node (lf 1080961229026295952) (lf 8855419052257054507084) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 50033349713947) (lf 1044943972181000260) (lf 50033349713947) (lf 50033349713947)) (lf 3293449) (lf 8265123215508996046876))) (node (node (node (lf 46732801155093) (lf 8855355984270085161004) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630279) (lf 9150639028225121796196) (lf 1630279) (lf 1630279)) (lf 108203214782563847118798886) (lf 3490145)) (node (node (lf 14966579355) (lf 8855446060660679245876) (lf 14966579355) (lf 14966579355)) (node (lf 7449862223) (lf 1044946171204288520) (lf 7449862223) (lf 7449862223)) (lf 7315742821) (lf 14227767303)) (node (node (lf 58827026571307) (lf 131955086458956) (lf 58827026571307) (lf 58827026571307)) (node (lf 122610110881943) (lf 7305703377987562766374) (lf 122610110881943) (lf 122610110881943)) (lf 958549) (lf 8486466127796380549144)) (node (node (lf 4228309031) (lf 9150666036628746534988) (lf 4228309031) (lf 4228309031)) (node (lf 6510321741) (lf 8560289158177139441734) (lf 6510321741) (lf 6510321741)) (lf 3440925) (lf 112161460944936))) (node (node (node (lf 5972893719) (lf 8634085127377715462188) (lf 5972893719) (lf 5972893719)) (node (lf 7047159879) (lf 999913474338046032) (lf 7047159879) (lf 7047159879)) (lf 7047274597) (lf 3285391)) (node (node (lf 123705863938201) (lf 123157516910646) (lf 123705863938201) (lf 123705863938201)) (node (lf 6510223437) (lf 909831583300042764) (lf 6510223437) (lf 6510223437)) (lf 7449927727) (lf 981896874993221643)) (node (node (lf 90673421238059478307651596) (lf 136353804124246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526963769431) (lf 8781505956480817807402) (lf 66526963769431) (lf 66526963769431)) (lf 16577781975) (lf 8043555121041219354652)) (node (node (lf 3691323417) (lf 9150593983432754987092) (lf 3691323417) (lf 3691323417)) (lf 123710025195679) (lf 3391797) (lf 8265096200508301541416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 8265123222106065813544) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 8120606745) (lf 8634112170965712289876) (lf 8120606745) (lf 8120606745)) (lf 1008928926708908190) (lf 3309881)) (node (node (lf 5972893705) (lf 8855464070661142249516) (lf 5972893705) (lf 5972893705)) (node (lf 5436383241) (lf 118753161543688) (lf 5436383241) (lf 5436383241)) (lf 66527500754985) (lf 3457393)) (node (node (lf 1008894837821505680) (lf 136351656640566) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7583965201) (lf 972888576092618764) (lf 7583965201) (lf 7583965201)) (lf 132507192058031) (lf 1053965465221333003)) (node (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (node (lf 6510288981) (lf 891809487940780080) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466164312) (lf 8043591149838238384156))) (node (node (node (lf 385041) (lf 8264952087519248678956) (lf 385041) (lf 385041)) (node (lf 102816283967642) (lf 9150621006130030886998) (lf 102816283967642) (lf 102816283967642)) (lf 15101206689) (lf 3375437)) (node (node (lf 119859250970779) (lf 125356405981236) (lf 119859250970779) (lf 119859250970779)) (node (lf 120410416455883) (lf 91264028819464) (lf 120410416455883) (lf 120410416455883)) (lf 136904835915945) (lf 3219847)) (node (node (lf 1368103) (lf 8634112154473037873206) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 999917870841004052) (lf 14430150867) (lf 14430150867)) (lf 13577312605488510795824) (lf 8486313005409049673752)) (node (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622493337) (lf 7969885257028256448574) (lf 123709622493337) (lf 123709622493337)) (lf 2040033) (lf 131951865233436))) (node (node (node (lf 5436219409) (lf 119858310889516) (lf 5436219409) (lf 5436219409)) (node (lf 105015844192430) (lf 9150612004428334268512) (lf 105015844192430) (lf 105015844192430)) (lf 57731139264581) (lf 3359067)) (node (node (lf 6375612447) (lf 9150539922645040398388) (lf 6375612447) (lf 6375612447)) (node (lf 13960323274) (lf 108856349327368) (lf 13960323274) (lf 13960323274)) (lf 13355929156955920744490) (lf 10469212171)) (node (node (lf 2751782921) (lf 8634103149472806371386) (lf 2751782921) (lf 2751782921)) (node (lf 1769685) (lf 7010555469509138186272) (lf 1769685) (lf 1769685)) (lf 679987) (lf 7822338305145354944536)) (node (node (lf 3959873587) (lf 8855446073854818779212) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1044949469739221060) (lf 122610245001371) (lf 122610245001371)) (lf 3260687) (lf 9150593952646429409308))) (node (node (node (lf 100615985504407) (lf 8486457131592242069548) (lf 100615985504407) (lf 100615985504407)) (node (lf 15436726471) (lf 96764875374604) (lf 15436726471) (lf 15436726471)) (lf 131407277777063) (lf 3457381)) (node (node (lf 1318945) (lf 9150611980239078457396) (lf 1318945) (lf 1318945)) (node (lf 13893198023) (lf 1044957166320730120) (lf 13893198023) (lf 13893198023)) (lf 7584194605) (lf 14630469643)) (node (node (lf 129205167038635) (lf 125358553464916) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191327264458147414166) (lf 7674701309857208188966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121147479) (lf 8855473066865280729112)) (node (node (lf 100617327796375) (lf 8634040113371674230868) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 8560262138778398425162) (lf 1826911) (lf 1826911)) (lf 3162407) (lf 125355600674856)))) (node (node (node (node (lf 581639) (lf 8855446054063609479208) (lf 581639) (lf 581639)) (node (lf 34638710399003) (lf 9150639019429028773972) (lf 34638710399003) (lf 34638710399003)) (lf 53332690018385) (lf 3522875)) (node (node (lf 14496768150) (lf 9150638997438796218412) (lf 14496768150) (lf 14496768150)) (node (lf 7047159889) (lf 855766396733407240) (lf 7047159889) (lf 7047159889)) (lf 62129454227497) (lf 3391859)) (node (node (lf 6644129827) (lf 8412634131997808754742) (lf 6644129827) (lf 6644129827)) (node (lf 123709085556881) (lf 1071971067906097164) (lf 123709085556881) (lf 123709085556881)) (lf 1080995317913796782) (lf 1053967664244621323)) (node (node (lf 7449600047) (lf 128657893703776) (lf 7449600047) (lf 7449600047)) (node (lf 5973385241) (lf 7674737344151785357360) (lf 5973385241) (lf 5973385241)) (lf 136905708339416) (lf 8043600157037493141532))) (node (node (node (lf 1433745) (lf 7822239236948668891180) (lf 1433745) (lf 1433745)) (node (lf 4094124061) (lf 8412724223781565628506) (lf 4094124061) (lf 4094124061)) (lf 7181475939) (lf 3490125)) (node (node (lf 18143888187405) (lf 136351522422836) (lf 18143888187405) (lf 18143888187405)) (node (lf 119860593524939) (lf 1044926379994693640) (lf 119860593524939) (lf 119860593524939)) (lf 136905372803241) (lf 3441021)) (node (node (lf 88859811120685952419553286) (lf 116560715481146) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 46734814781461) (lf 855766397136388118) (lf 46734814781461) (lf 46734814781461)) (lf 16175194321) (lf 102264782405656)) (node (node (lf 132503030849705) (lf 8634031101774372962380) (lf 132503030849705) (lf 132503030849705)) (node (lf 1008925627905638552) (lf 8191291221909447508030) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293443) (lf 8486421093999130017820))) (node (node (node (lf 114361021759633) (lf 128654404042796) (lf 114361021759633) (lf 114361021759633)) (node (lf 5033730115) (lf 8855491120846208843872) (lf 5033730115) (lf 5033730115)) (lf 13134604255219359170628) (lf 3490139)) (node (node (lf 6375858207) (lf 8634040095779488186420) (lf 6375858207) (lf 6375858207)) (node (lf 5436465227) (lf 122052099473416) (lf 5436465227) (lf 5436465227)) (lf 129207851638955) (lf 12080021511)) (node (node (lf 7046766601) (lf 116561923440716) (lf 7046766601) (lf 7046766601)) (node (lf 52232775720983) (lf 7969849211738563002400) (lf 52232775720983) (lf 52232775720983)) (lf 2023603) (lf 8412670144302153367576)) (node (node (lf 1482805) (lf 8855464088253328293964) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 1044957166320730180) (lf 122060489179290) (lf 122060489179290)) (lf 3211543) (lf 8486276985408123666472))) (node (node (node (lf 117659959230615) (lf 8265105209906579554348) (lf 117659959230615) (lf 117659959230615)) (node (lf 5436399685) (lf 936836691275677728) (lf 5436399685) (lf 5436399685)) (lf 8781695141208057757862) (lf 3424615)) (node (node (lf 53328528777233) (lf 9150639001836842729524) (lf 53328528777233) (lf 53328528777233)) (node (lf 16040714439) (lf 999883785980035084) (lf 16040714439) (lf 16040714439)) (lf 1957999) (lf 15435874315)) (node (node (lf 1053944579064430763) (lf 136353669906516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9076798001593970114710) (lf 7674737338654227218470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974903) (lf 8043537106642709839900)) (node (node (lf 1107989974220161174) (lf 8486484175180238897236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338127) (lf 8560289163674697580624) (lf 6510338127) (lf 6510338127)) (lf 3260715) (lf 136350717116456)))) (node (node (node (node (lf 221195) (lf 8855473075661373751336) (lf 221195) (lf 221195)) (node (lf 11584825526706189451290) (lf 8855419057754612645974) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12986944728738600517712) (lf 3211591)) (node (node (lf 50031738724379) (lf 9150404814656219037748) (lf 50031738724379) (lf 50031738724379)) (node (lf 12101532535098593296452) (lf 972859988789870600) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 8121098345) (lf 3252619)) (node (node (lf 1482921) (lf 8043735279319965663286) (lf 1482921) (lf 1482921)) (node (lf 8855446076609906966672) (lf 855766396733407252) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856946281) (lf 8412417942723020161048)) (node (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (node (lf 8120901657) (lf 8560262124484747264048) (lf 8120901657) (lf 8120901657)) (lf 761917) (lf 112160655638556))) (node (node (node (lf 1695919) (lf 8633895976193365557292) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 8634112174264247173210) (lf 1564735) (lf 1564735)) (lf 7181459523) (lf 3473749)) (node (node (lf 85837127663781805736280076) (lf 8855355988668131672116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1679437) (lf 936845484885409800) (lf 1679437) (lf 1679437)) (lf 1117024664621465768) (lf 3359103)) (node (node (lf 100067236446375) (lf 128655343566906) (lf 100067236446375) (lf 100067236446375)) (node (lf 102762974726248130400632900) (lf 7674737329858134196246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974965) (lf 117657945423896)) (node (node (lf 797232803100295312) (lf 9150548943038434689100) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52233044189211) (lf 936857579513495620) (lf 52233044189211) (lf 52233044189211)) (lf 3178761) (lf 8412670146501176623132))) (node (node (node (lf 46732801122323) (lf 8265060173910305767468) (lf 46732801122323) (lf 46732801122323)) (node (lf 6778626117) (lf 8855473108646722584676) (lf 6778626117) (lf 6778626117)) (lf 1892455) (lf 3375457)) (node (node (lf 14966595743) (lf 8634058110177997701172) (lf 14966595743) (lf 14966595743)) (node (lf 6375989323) (lf 999907975236206600) (lf 6375989323) (lf 6375989323)) (lf 129207784521898) (lf 12482723851)) (node (node (lf 128104984289447) (lf 125358016593996) (lf 128104984289447) (lf 128104984289447)) (node (lf 103367511432038939215052822) (lf 8560262115688654241824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 135255098540210) (lf 8043744270026546003992)) (node (node (lf 1482930) (lf 9150621000632472748108) (lf 1482930) (lf 1482930)) (node (lf 6241869901) (lf 8191327255104513048646) (lf 6241869901) (lf 6241869901)) (lf 3277083) (lf 100066832859176))) (node (node (node (lf 1677910037) (lf 8265123224305089069100) (lf 1677910037) (lf 1677910037)) (node (lf 5973352519) (lf 936857581996605510) (lf 5973352519) (lf 5973352519)) (lf 1908841) (lf 3441003)) (node (node (lf 123705863954589) (lf 116560447045686) (lf 123705863954589) (lf 123705863954589)) (node (lf 6510223439) (lf 909820588183601164) (lf 6510223439) (lf 6510223439)) (lf 7584211023) (lf 16107044875)) (node (node (lf 33538393350187) (lf 126458199326806) (lf 33538393350187) (lf 33538393350187)) (node (lf 66526426882133) (lf 8560262118987189125158) (lf 66526426882133) (lf 66526426882133)) (lf 16712130791) (lf 94568469331996)) (node (node (lf 3691421737) (lf 8486511196778003169364) (lf 3691421737) (lf 3691421737)) (lf 105784551419033653416149022) (lf 3522861) (lf 9150503887250951602216)))) (node (node (node (node (lf 42334217805837) (lf 98967589650476) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816351084699) (lf 9150593984532266614870) (lf 102816351084699) (lf 102816351084699)) (lf 12986944727638820388896) (lf 3490121)) (node (node (lf 120407194837147) (lf 116560312827956) (lf 120407194837147) (lf 120407194837147)) (node (lf 58829979623499) (lf 855771894291628040) (lf 58829979623499) (lf 58829979623499)) (lf 136904835916005) (lf 3449251)) (node (node (lf 15369412781) (lf 8265123229802647207990) (lf 15369412781) (lf 15369412781)) (node (lf 5839167571) (lf 936853181466918932) (lf 5839167571) (lf 5839167571)) (lf 62129856716849) (lf 7822194189957278826520)) (node (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930391) (lf 936853181466968126) (lf 136904298930391) (lf 136904298930391)) (lf 210014640652350) (lf 123155772080156))) (node (node (node (lf 3288473609) (lf 9150422824656682041388) (lf 3288473609) (lf 3288473609)) (node (lf 4228309023) (lf 9150639022727563657306) (lf 4228309023) (lf 4228309023)) (lf 15772475619) (lf 3408215)) (node (node (lf 10738704538) (lf 8412670159695316156468) (lf 10738704538) (lf 10738704538)) (node (lf 100344827939109294114947140) (lf 891817184522125320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 61030076801099) (lf 3473791)) (node (node (lf 126456052433063) (lf 8855392020763685584954) (lf 126456052433063) (lf 126456052433063)) (node (lf 102762974726248130400518164) (lf 936833390257668122) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974947) (lf 126454038577176)) (node (node (lf 1080961228892078224) (lf 9150566957436944203852) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12765570287955625001034) (lf 936859778536783940) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178765) (lf 8412697168098940895260))) (node (node (node (lf 46732801187861) (lf 9150503889449974857772) (lf 46732801187861) (lf 46732801187861)) (node (lf 6912925767) (lf 9150666049822886068324) (lf 6912925767) (lf 6912925767)) (lf 108203214755541699262988326) (lf 3514795)) (node (node (lf 12819095703) (lf 9150593965840568942644) (lf 12819095703) (lf 12819095703)) (node (lf 14027448523) (lf 972891874627551240) (lf 14027448523) (lf 14027448523)) (lf 7315742797) (lf 14227767307)) (node (node (lf 58827831877675) (lf 136353133035596) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804250415303) (lf 7969786164642314584102) (lf 135804250415303) (lf 135804250415303)) (lf 958517) (lf 9150548914451132366872)) (node (node (lf 4228309015) (lf 8043744303011894837332) (lf 4228309015) (lf 4228309015)) (node (lf 6510321693) (lf 8781650087062056714310) (lf 6510321693) (lf 6510321693)) (lf 3473693) (lf 116559507521576))) (node (node (node (lf 2214797333) (lf 8855446056262632734764) (lf 2214797333) (lf 2214797333)) (node (lf 5973270537) (lf 1071971068376105040) (lf 5973270537) (lf 5973270537)) (lf 57731273498665) (lf 3309935)) (node (node (lf 123705863938193) (lf 125356540198966) (lf 123705863938193) (lf 123705863938193)) (node (lf 7583965261) (lf 936853181466918924) (lf 7583965261) (lf 7583965261)) (lf 110620845065368920025317422) (lf 1008918473160097803)) (node (node (lf 11068532865973856059404) (lf 123159932829786) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332287348761) (lf 936842186350690346) (lf 53332287348761) (lf 53332287348761)) (lf 16577781943) (lf 9150359765465805717532)) (node (node (lf 8120623145) (lf 8486529211176512684116) (lf 8120623145) (lf 8120623145)) (lf 122610245099727) (lf 3424565) (lf 8412670153098246389800))))) (node (node (node (node (node (lf 73735) (lf 8634058103580927934504) (lf 73735) (lf 73735)) (node (lf 8120508441) (lf 8855473099850629562452) (lf 8120508441) (lf 8120508441)) (lf 1008928926440472734) (lf 3359035)) (node (node (lf 119307817394327) (lf 9150611975841031946284) (lf 119307817394327) (lf 119307817394327)) (node (lf 7047159877) (lf 720658405899026440) (lf 7047159877) (lf 7047159877)) (lf 7047274537) (lf 3482023)) (node (node (lf 1008894837821472912) (lf 7822338321638029361206) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 123709085573325) (lf 999910174259494924) (lf 123709085573325) (lf 123709085573325)) (lf 131407411994831) (lf 1080987063388209163)) (node (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 936845484885573680) (lf 66526963769429) (lf 66526963769429)) (lf 16712130777) (lf 8264952078723155656732))) (node (node (node (lf 385055) (lf 9150395803058917769260) (lf 385055) (lf 385055)) (node (lf 855786745484361882) (lf 8855491115348650704982) (lf 855786745484361882) (lf 855786745484361882)) (lf 1013431976446263456) (lf 3391821)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (node (lf 129206509478091) (lf 891803990382395400) (lf 129206509478091) (lf 129206509478091)) (lf 136905372803301) (lf 3375485)) (node (node (lf 56628003282983) (lf 9150620988537844842550) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698586323) (lf 1071984262045827092) (lf 14698586323) (lf 14698586323)) (lf 13577312604388730732592) (lf 8633886957998994522136)) (node (node (lf 11215841098488869093392) (lf 8043735291414593568844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762026649) (lf 8191246185913173721150) (lf 136903762026649) (lf 136903762026649)) (lf 1974497) (lf 136349911810076))) (node (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (node (lf 105015844192414) (lf 8634112177562782056544) (lf 105015844192414) (lf 105015844192414)) (lf 59930430971973) (lf 3391835)) (node (node (lf 2080595991) (lf 8043744285419708792884) (lf 2080595991) (lf 2080595991)) (node (lf 13960323274) (lf 111055641018376) (lf 13960323274) (lf 13960323274)) (lf 13355938164155175485482) (lf 11274616843)) (node (node (lf 7046766631) (lf 9150620990736868098106) (lf 7046766631) (lf 7046766631)) (node (lf 1761367) (lf 7969786161343779700768) (lf 1761367) (lf 1761367)) (lf 13651122103079349665842) (lf 7896161310237346398232)) (node (node (lf 12282405043) (lf 9150593979034708475980) (lf 12282405043) (lf 12282405043)) (node (lf 120410684874907) (lf 999917870841004100) (lf 120410684874907) (lf 120410684874907)) (lf 3293455) (lf 9150638988642703196188))) (node (node (node (lf 118209782161559) (lf 8634031084182186917932) (lf 118209782161559) (lf 118209782161559)) (node (lf 15436792007) (lf 936831193717538838) (lf 15436792007) (lf 15436792007)) (lf 128108608413863) (lf 3506533)) (node (node (lf 53328528793629) (lf 8855473082258443518004) (lf 53328528793629) (lf 53328528793629)) (node (lf 14966972619) (lf 765696601867108364) (lf 14966972619) (lf 14966972619)) (lf 7315693645) (lf 15033171975)) (node (node (lf 129205167055019) (lf 126458065109076) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571222) (lf 8560145025396877279270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121147447) (lf 8855491081263790243864)) (node (node (lf 135802505322647) (lf 9150548947436481200212) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 8191327260602071187536) (lf 53332690034775) (lf 53332690034775)) (lf 3260711) (lf 126455112319016)))) (node (node (node (node (lf 2751668233) (lf 8486529186987256873000) (lf 2751668233) (lf 2751668233)) (node (lf 34638576115739) (lf 9150666041026793046100) (lf 34638576115739) (lf 34638576115739)) (lf 53332690018337) (lf 3309887)) (node (node (lf 118757994471574) (lf 9150666019036560490540) (lf 118757994471574) (lf 118757994471574)) (node (lf 5973352457) (lf 82467935666184) (lf 5973352457) (lf 5973352457)) (lf 8121032805) (lf 3424627)) (node (node (lf 12148121769) (lf 8486421108292781178934) (lf 12148121769) (lf 12148121769)) (node (lf 132505178579089) (lf 1044953867785797644) (lf 132505178579089) (lf 132505178579089)) (lf 1080995317913600174) (lf 1080992560946429963)) (node (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865689) (lf 7969885249331675054128) (lf 66526426865689) (lf 66526426865689)) (lf 958557) (lf 8264961085922410414108))) (node (node (node (lf 1695889) (lf 8043600165833586163756) (lf 1695889) (lf 1695889)) (node (lf 4094074925) (lf 8855446081551400173658) (lf 4094074925) (lf 4094074925)) (lf 6778806339) (lf 3375445)) (node (node (lf 33537319477269) (lf 7822338320538517733428) (lf 33537319477269) (lf 33537319477269)) (node (lf 128656686547147) (lf 855780690384781320) (lf 128656686547147) (lf 128656686547147)) (lf 1117024664621465828) (lf 3473789)) (node (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (node (lf 51133264076869) (lf 7674701301061115166742) (lf 51133264076869) (lf 51133264076869)) (lf 16175194289) (lf 8412553050711841521688)) (node (node (lf 97318390276241) (lf 8855392030659290234956) (lf 97318390276241) (lf 97318390276241)) (node (lf 1117015867454570648) (lf 8560226103384309628990) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3318163) (lf 9150503880653881835548))) (node (node (node (lf 1543675923) (lf 131952938975276) (lf 1543675923) (lf 1543675923)) (node (lf 5033746499) (lf 9150639026026098540640) (lf 5033746499) (lf 5033746499)) (lf 13134604257418382426180) (lf 3539291)) (node (node (lf 10805829787) (lf 9150548929844295155764) (lf 10805829787) (lf 10805829787)) (node (lf 6376005711) (lf 127550328700936) (lf 6376005711) (lf 6376005711)) (lf 130857656139978) (lf 12080021515)) (node (node (lf 10920940892388331929608) (lf 117661435084876) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 103367511432038939215151174) (lf 8191210140623480274976) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1859795) (lf 8486457120597125791768)) (node (node (lf 3557187605) (lf 9150611993433217990732) (lf 3557187605) (lf 3557187605)) (node (lf 120410617757850) (lf 7969930297422576746566) (lf 120410617757850) (lf 120410617757850)) (lf 3227927) (lf 9150359772062875484200))) (node (node (node (lf 963870386419859607) (lf 8412679162496524402732) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 5973270597) (lf 972865488294707232) (lf 5973270597) (lf 5973270597)) (lf 9076843046387410583718) (lf 3457383)) (node (node (lf 53328528744465) (lf 9150666023434607001652) (lf 53328528744465) (lf 53328528744465)) (node (lf 16040845519) (lf 1071941381091704844) (lf 16040845519) (lf 16040845519)) (lf 62129856929895) (lf 15704342535)) (node (node (lf 128655344107691) (lf 119861129461846) (lf 128655344107691) (lf 128655344107691)) (node (lf 1777753) (lf 7969885243834116915238) (lf 1777753) (lf 1777753)) (lf 7986798679) (lf 8264898035527627112476)) (node (node (lf 1107986125593821334) (lf 8634058127770183745620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338079) (lf 8781650092559614853200) (lf 6510338079) (lf 6510338079)) (lf 3391789) (lf 7822338313941447966760)))) (node (node (node (node (lf 352267) (lf 9150620980841263448104) (lf 352267) (lf 352267)) (node (lf 11584834533905444192282) (lf 9150566962934502342742) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12986944728738600517664) (lf 3408201)) (node (node (lf 85231410240267290920763402) (lf 102266661453876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12101532535097922191368) (lf 84666958954504) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 7584161833) (lf 3375481)) (node (node (lf 15369412777) (lf 8265096208204882935862) (lf 15369412777) (lf 15369412777)) (node (lf 1080987069898670224) (lf 855771894291628052) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 62129856946257) (lf 92369177608216)) (node (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509781) (lf 8781623053369664536624) (lf 123709622509781) (lf 123709622509781)) (lf 1711431637323710524) (lf 116558702215196))) (node (node (node (lf 113261375897744) (lf 8855256905078282829868) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228341815) (lf 8855473103149164445786) (lf 4228341815) (lf 4228341815)) (lf 7181459491) (lf 3490133)) (node (node (lf 85837127663780156267462668) (lf 7896161325630509187124) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535388921925) (lf 972874282441244680) (lf 44535388921925) (lf 44535388921925)) (lf 1117024664621449384) (lf 3383707)) (node (node (lf 126455515512999) (lf 131953878499386) (lf 126455515512999) (lf 126455515512999)) (node (lf 102762974726248130400632852) (lf 8560181045397803286550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958563) (lf 119856968712216)) (node (node (lf 1080961229026328744) (lf 8265123241897275113548) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 51133398212635) (lf 972886377069330500) (lf 51133398212635) (lf 51133398212635)) (lf 3227913) (lf 9150539909450900865052))) (node (node (node (lf 29139004497941) (lf 8412634126500250615852) (lf 29139004497941) (lf 29139004497941)) (node (lf 6778691653) (lf 9150621013826612281444) (lf 6778691653) (lf 6778691653)) (lf 61029808136231) (lf 3408225)) (node (node (lf 10671579287) (lf 8855419039062914973748) (lf 10671579287) (lf 10671579287)) (node (lf 7449731147) (lf 1044943972181000200) (lf 7449731147) (lf 7449731147)) (lf 1071985919098699946) (lf 1053944574500093963)) (node (node (lf 127555161366694) (lf 126457528238156) (lf 127555161366694) (lf 127555161366694)) (node (lf 119311441748167) (lf 8781695102167609573408) (lf 119311441748167) (lf 119311441748167)) (lf 991349) (lf 8265105198911463276568)) (node (node (lf 1499191) (lf 8855491109851092566092) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 8560262136579375169606) (lf 6241869853) (lf 6241869853)) (lf 3375389) (lf 102265856147496))) (node (node (node (lf 2214797335) (lf 8412697176895033917484) (lf 2214797335) (lf 2214797335)) (node (lf 7047094343) (lf 936859781019861066) (lf 7047094343) (lf 7047094343)) (lf 62129454243941) (lf 3457387)) (node (node (lf 123705863954585) (lf 117659958689846) (lf 123705863954585) (lf 123705863954585)) (node (lf 7583965263) (lf 972874282441244684) (lf 7583965263) (lf 7583965263)) (lf 7584210991) (lf 16643981319)) (node (node (lf 26941055131661) (lf 128657222615126) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106603545) (lf 8560289140584953397286) (lf 48934106603545) (lf 48934106603545)) (lf 16712130775) (lf 7822194192156302082076)) (node (node (lf 3691421721) (lf 8634085149367948017748) (lf 3691421721) (lf 3691421721)) (lf 123710025195735) (lf 3178801) (lf 7896161319033439420456)))) (node (node (node (node (lf 9887652997286160605194) (lf 7527082324569524437036) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 104466155454634) (lf 8486529212276024311894) (lf 104466155454634) (lf 104466155454634)) (lf 123710025113761) (lf 3195211)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (node (lf 99739700883462732043010058) (lf 972865486348091400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 128108608659625) (lf 3473785)) (node (node (lf 1876141) (lf 8486511180285328752694) (lf 1876141) (lf 1876141)) (node (lf 6107603027) (lf 999907975236206612) (lf 6107603027) (lf 6107603027)) (lf 62129722695761) (lf 98966247473176)) (node (node (lf 16040452263) (lf 136354877866086) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509721) (lf 972881979022803006) (lf 123709622509721) (lf 123709622509721)) (lf 210014640521278) (lf 125354795368476))) (node (node (node (lf 5435957257) (lf 112161729380396) (lf 5435957257) (lf 5435957257)) (node (lf 11732412989545260630046) (lf 9150666044325327929434) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 128658297356515) (lf 3424599)) (node (node (lf 1286298) (lf 8486457135990288580660) (lf 1286298) (lf 1286298)) (node (lf 100344827939109294114947084) (lf 936853181466918920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13355938164705535475786) (lf 3506559)) (node (node (lf 1384489) (lf 8634085135074296856634) (lf 1384489) (lf 1384489)) (node (lf 14497259730) (lf 1044919782925172762) (lf 14497259730) (lf 14497259730)) (lf 974931) (lf 128653061865496)) (node (node (lf 1466419) (lf 8412724216084984234060) (lf 1466419) (lf 1466419)) (node (lf 12765570287955625000986) (lf 1044946171204288580) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244301) (lf 9150566931048665137180))) (node (node (node (lf 1237015) (lf 8043735273822407524396) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768159698950) (lf 9150639029324633423974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 108203214782563847118569510) (lf 3375461)) (node (node (lf 14966579351) (lf 8486529193584326639668) (lf 14966579351) (lf 14966579351)) (node (lf 14027448519) (lf 999913472794427400) (lf 14027448519) (lf 14027448519)) (lf 7315742765) (lf 14362001415)) (node (node (lf 90068884532267569981440010) (lf 117661971955796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311441649815) (lf 8560081975002093977638) (lf 119311441649815) (lf 119311441649815)) (lf 2023543) (lf 8265123213309972791320)) (node (node (lf 3691307031) (lf 8265105231896812109908) (lf 3691307031) (lf 3691307031)) (node (lf 6241820749) (lf 8781695123058330501190) (lf 6241820749) (lf 6241820749)) (lf 3490077) (lf 117659019165736))) (node (node (node (lf 1677893641) (lf 9150593961442522431532) (lf 1677893641) (lf 1677893641)) (node (lf 7047012361) (lf 999917872384557144) (lf 7047012361) (lf 7047012361)) (lf 66528037642343) (lf 3375473)) (node (node (lf 123705863905425) (lf 126456051843126) (lf 123705863905425) (lf 123705863905425)) (node (lf 62128917192781) (lf 972881979022753804) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090855) (lf 1053954470104891403)) (node (node (lf 11068532865974057410572) (lf 125358956118106) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8120901719) (lf 7969930282029413957674) (lf 8120901719) (lf 8120901719)) (lf 16577650871) (lf 6715425576528734748700)) (node (node (lf 8120623129) (lf 8634103163766457532500) (lf 8120623129) (lf 8120623129)) (lf 122610245099679) (lf 3522869) (lf 8855392010868080934952))))) (node (node (node (node (node (lf 188423) (lf 8486511172588747358248) (lf 188423) (lf 188423)) (node (lf 1405189058061467672) (lf 9150621005030519259220) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 1004422578034032798) (lf 3391803)) (node (node (lf 10738671766) (lf 9150620983040286703660) (lf 10738671766) (lf 10738671766)) (node (lf 5973254153) (lf 747680004065902600) (lf 5973254153) (lf 5973254153)) (lf 66528037642341) (lf 3506545)) (node (node (lf 1008894837687255184) (lf 8043699250522946633782) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 132505178595533) (lf 1071967769371164684) (lf 132505178595533) (lf 132505178595533)) (lf 131407411994799) (lf 1117015860944044039)) (node (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 972874282441408560) (lf 53332287332377) (lf 53332287332377)) (lf 136905775456473) (lf 9150395794262824747036))) (node (node (node (lf 81605370723245044590002182) (lf 100067101294636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4094124085) (lf 9150639020528540401750) (lf 4094124085) (lf 4094124085)) (lf 1859683) (lf 3440973)) (node (node (lf 18143888236565) (lf 128654940913716) (lf 18143888236565) (lf 18143888236565)) (node (lf 129207314784459) (lf 936839987327189000) (lf 129207314784459) (lf 129207314784459)) (lf 132506789388457) (lf 3391869)) (node (node (lf 56628540153895) (lf 8855491097756464660534) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698602707) (lf 7969714098252183502870) (lf 14698602707) (lf 14698602707)) (lf 16175194345) (lf 100065759117336)) (node (node (lf 97318524526761) (lf 8265096220299510841420) (lf 97318524526761) (lf 97318524526761)) (node (lf 136904298930329) (lf 8560181067388035842110) (lf 136904298930329) (lf 136904298930329)) (lf 16644964576) (lf 7822338307344378200092))) (node (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (node (lf 105015844126878) (lf 8855473106447699329120) (lf 105015844126878) (lf 105015844126878)) (lf 107598678076773038304280644) (lf 3440987)) (node (node (lf 6375596059) (lf 8265105214304626065460) (lf 6375596059) (lf 6375596059)) (node (lf 1679562) (lf 114354578554888) (lf 1679562) (lf 1679562)) (lf 131407411962059) (lf 963862685005709323)) (node (node (lf 3288670217) (lf 9150639005135377612858) (lf 3288670217) (lf 3288670217)) (node (lf 52232775721043) (lf 855771894694527008) (lf 52232775721043) (lf 52232775721043)) (lf 2023651) (lf 8043735262827291246616)) (node (node (lf 12550840499) (lf 8486529206778466173004) (lf 12550840499) (lf 12550840499)) (node (lf 122060489244874) (lf 1044953867785797700) (lf 122060489244874) (lf 122060489244874)) (lf 3326223) (lf 9150666010240467468316))) (node (node (node (lf 100066162573463) (lf 9150539918246993887276) (lf 100066162573463) (lf 100066162573463)) (node (lf 126458200178887) (lf 936833392740794394) (lf 126458200178887) (lf 126458200178887)) (lf 9076870068535266394310) (lf 3359079)) (node (node (lf 53328528793625) (lf 9150620987438333214772) (lf 53328528793625) (lf 53328528793625)) (node (lf 16040714443) (lf 855768595756695564) (lf 16040714443) (lf 16040714443)) (lf 7315693613) (lf 15033171979)) (node (node (lf 102266259734699) (lf 128657088397396) (lf 102266259734699) (lf 102266259734699)) (node (lf 9076770979996205891734) (lf 891803990382641190) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 974951) (lf 92369446043676)) (node (node (lf 855784546461073558) (lf 8265123246295321624660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338139) (lf 8560262142076933308496) (lf 6510338139) (lf 6510338139)) (lf 3309863) (lf 128654135607336)))) (node (node (node (node (lf 9740061028098951421958) (lf 8855464068462118993960) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11584834534455804051498) (lf 8412697199984778100822) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 53332689952801) (lf 3350935)) (node (node (lf 14496825497) (lf 100067638165556) (lf 14496825497) (lf 14496825497)) (node (lf 7047094281) (lf 891795194289242120) (lf 7047094281) (lf 7047094281)) (lf 66527500738601) (lf 3473779)) (node (node (lf 1417385) (lf 8633995060882726027318) (lf 1417385) (lf 1417385)) (node (lf 1080987069898670284) (lf 1071975465952673804) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1080995317645164718) (lf 6346382606463792283672)) (node (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (node (lf 8120967257) (lf 7969930285327948841008) (lf 8120967257) (lf 8120967257)) (lf 893021) (lf 102265050841116))) (node (node (node (lf 1433759) (lf 8264961094718503436332) (lf 1433759) (lf 1433759)) (node (lf 4094074909) (lf 9150593986731289870426) (lf 4094074909) (lf 4094074909)) (lf 6778806307) (lf 3391829)) (node (node (lf 33537050976269) (lf 7896125296833490157620) (lf 33537050976269) (lf 33537050976269)) (node (lf 128657491853515) (lf 96761587040264) (lf 128657491853515) (lf 128657491853515)) (lf 1080992019110461608) (lf 3506557)) (node (node (lf 127005338443943) (lf 125356808634426) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933972254741) (lf 891795194289618966) (lf 48933972254741) (lf 48933972254741)) (lf 16175145169) (lf 112160387203096)) (node (node (lf 132503030833321) (lf 9150539935839179931724) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867454554264) (lf 8191327250706466537534) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3482023) (lf 8043735265026314502172))) (node (node (node (lf 1812111379) (lf 136350985551916) (lf 1812111379) (lf 1812111379)) (node (lf 5704818755) (lf 9150666047623862812768) (lf 5704818755) (lf 5704818755)) (lf 13134604257418583777348) (lf 3277151)) (node (node (lf 10805829783) (lf 8265123228703135580212) (lf 10805829783) (lf 10805829783)) (node (lf 7449747535) (lf 936857579513495560) (lf 7449747535) (lf 7449747535)) (lf 130857656139946) (lf 12214255623)) (node (node (lf 11879653543) (lf 119860458373196) (lf 11879653543) (lf 11879653543)) (node (lf 103367511432038939215151126) (lf 8781505950983259668512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1859763) (lf 8855392002071987912728)) (node (node (lf 4094074901) (lf 8634112166567665778764) (lf 4094074901) (lf 4094074901)) (node (lf 6510321755) (lf 8191291226307494019142) (lf 6510321755) (lf 6510321755)) (lf 3277079) (lf 98967321215016))) (node (node (node (lf 117659959279767) (lf 8855401020266358947884) (lf 117659959279767) (lf 117659959279767)) (node (lf 7047012421) (lf 999887086058979360) (lf 7047012421) (lf 7047012421)) (lf 9076870068535266164902) (lf 3359083)) (node (node (lf 10625473221738958618640) (lf 102266795671606) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8781650092566125297862) (lf 1071944679626637324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211051) (lf 15704342539)) (node (node (lf 128655344124075) (lf 123159664394326) (lf 128655344124075) (lf 128655344124075)) (node (lf 53332287348821) (lf 8191246172719034187814) (lf 53332287348821) (lf 53332287348821)) (lf 7986798647) (lf 6641602571436743295004)) (node (node (lf 1107989974220062870) (lf 9150566961834990714964) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087639) (lf 8560289168072744091736) (lf 6376087639) (lf 6376087639)) (lf 3457325) (lf 8265060171711282511912)))) (node (node (node (node (lf 614411) (lf 9150666016837537234984) (lf 614411) (lf 614411)) (node (lf 105015911276699) (lf 8412724221582542372950) (lf 105015911276699) (lf 105015911276699)) (lf 12986944728738600452128) (lf 3424585)) (node (node (lf 85232590957989897410068490) (lf 9150422829054728552500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12101532535098593280008) (lf 936833390257324040) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 8121032745) (lf 3408249)) (node (node (lf 1876137) (lf 8634031089679745056822) (lf 1876137) (lf 1876137)) (node (lf 1080987069898653840) (lf 972865486348091412) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 62129856946225) (lf 6641602569237720039448)) (node (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (node (lf 136903762043093) (lf 8781695110963702595632) (lf 136903762043093) (lf 136903762043093)) (lf 7449862207) (lf 117658213859356))) (node (node (node (lf 1140957193) (lf 9150404810258172526636) (lf 1140957193) (lf 1140957193)) (node (lf 4228341791) (lf 9150621008329054142554) (lf 4228341791) (lf 4228341791)) (lf 15504023779) (lf 3539285)) (node (node (lf 10738704538) (lf 8043735278220454035508) (lf 10738704538) (lf 10738704538)) (node (lf 44535388921869) (lf 1044931877552914440) (lf 44535388921869) (lf 44535388921869)) (lf 1925227) (lf 3408255)) (node (node (lf 126456052383911) (lf 136351925076026) (lf 126456052383911) (lf 126456052383911)) (node (lf 102762974708232082422267924) (lf 7969930271034297679894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 958547) (lf 123155503644696)) (node (node (lf 1080961229026328720) (lf 8634058123372137234508) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 999907975236206660) (lf 52232909840411) (lf 52232909840411)) (lf 3260681) (lf 9150548916650155622428))) (node (node (node (lf 46731190542357) (lf 8633995055385167888428) (lf 46731190542357) (lf 46731190542357)) (node (lf 55531042086981) (lf 8855491123045232099428) (lf 55531042086981) (lf 55531042086981)) (lf 108203214782563847118798918) (lf 3440993)) (node (node (lf 12819095707) (lf 9150566944242804670516) (lf 12819095707) (lf 12819095707)) (node (lf 7449731143) (lf 936859778536783880) (lf 7449731143) (lf 7449731143)) (lf 7584194667) (lf 13690830859)) (node (node (lf 1400875) (lf 128656551526476) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 7010555472807673069606) (lf 119311441748119) (lf 119311441748119)) (lf 958565) (lf 8412679151501408124952)) (node (node (lf 3691405335) (lf 9150639015030982262860) (lf 3691405335) (lf 3691405335)) (node (lf 6510321749) (lf 8781623065464292442182) (lf 6510321749) (lf 6510321749)) (lf 3391773) (lf 8633913988392851816488))) (node (node (node (lf 1677910025) (lf 9150566939844758159404) (lf 1677910025) (lf 1677910025)) (node (lf 5436399625) (lf 972891876573773904) (lf 5436399625) (lf 5436399625)) (lf 66527500755045) (lf 3506539)) (node (node (lf 88521223381137) (lf 119858981978166) (lf 88521223381137) (lf 88521223381137)) (node (lf 62128917192783) (lf 1044931877552914444) (lf 62128917192783) (lf 62128917192783)) (lf 7449960551) (lf 16643981323)) (node (node (lf 11068532865974057410602) (lf 131955757547606) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6510288983) (lf 7969849217236121141290) (lf 6510288983) (lf 6510288983)) (lf 16712130743) (lf 7895981168451274506268)) (node (node (lf 8120623157) (lf 8855446078252865290324) (lf 8120623157) (lf 8120623157)) (lf 123710025195727) (lf 3375413) (lf 8043735271623384268840)))) (node (node (node (node (lf 9887797112474236461066) (lf 7822230229749414133804) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 104466155454618) (lf 8855464093750886432854) (lf 104466155454618) (lf 104466155454618)) (lf 15101321377) (lf 3244363)) (node (node (lf 120409073901723) (lf 119858847760436) (lf 120409073901723) (lf 120409073901723)) (node (lf 99740291179273090748661770) (lf 792724797103849480) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 136905372803303) (lf 3506553)) (node (node (lf 1876149) (lf 9150593966940080570422) (lf 1876149) (lf 1876149)) (node (lf 5704933443) (lf 972891874627551252) (lf 5704933443) (lf 5704933443)) (lf 13577312605488510992464) (lf 7896017195049270280216)) (node (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (node (lf 136903762043033) (lf 999903577189679166) (lf 136903762043033) (lf 136903762043033)) (lf 210014103650366) (lf 126454307012636))) (node (node (node (lf 3288604689) (lf 116559775957036) (lf 3288604689) (lf 3288604689)) (node (lf 105015911309487) (lf 8634103170363527299168) (lf 105015911309487) (lf 105015911309487)) (lf 1876069) (lf 3473751)) (node (node (lf 1310877) (lf 8634031088580233429044) (lf 1310877) (lf 1310877)) (node (lf 100344827939107644646129676) (lf 972881979022753800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13355938164705535475754) (lf 3539327)) (node (node (lf 3288670247) (lf 8855446063959214129210) (lf 3288670247) (lf 3288670247)) (node (lf 14497259730) (lf 7969930273233320935450) (lf 14497259730) (lf 14497259730)) (lf 811091) (lf 131951596797976)) (node (node (lf 3691421747) (lf 8486511192379956658252) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287955624935450) (lf 972891874627551300) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162383) (lf 8412724189696705167388))) (node (node (node (lf 47832447000599) (lf 8265096202707324796972) (lf 47832447000599) (lf 47832447000599)) (node (lf 127008023109831) (lf 9150666050922397696102) (lf 127008023109831) (lf 127008023109831)) (lf 128108608643271) (lf 3391845)) (node (node (lf 14966841503) (lf 8634103146174271488052) (lf 14966841503) (lf 14966841503)) (node (lf 14966989007) (lf 1044949469739221000) (lf 14966989007) (lf 14966989007)) (lf 7584194661) (lf 14362001419)) (node (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804250415255) (lf 8781442903887011250214) (lf 135804250415255) (lf 135804250415255)) (lf 991351) (lf 8412697165899917639704)) (node (node (lf 93696104730988573316399126) (lf 8412679184486756958292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820701) (lf 8191291228506517274698) (lf 6241820701) (lf 6241820701)) (lf 3522845) (lf 119858042454056))) (node (node (node (lf 2214797321) (lf 8486529189186280128556) (lf 2214797321) (lf 2214797321)) (node (lf 5973352517) (lf 1071978764957499486) (lf 5973352517) (lf 5973352517)) (lf 7584161895) (lf 3408241)) (node (node (lf 8264866511433774596240) (lf 128655075131446) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7584096337) (lf 1044939574134423564) (lf 7584096337) (lf 7584096337)) (lf 132507192090831) (lf 1008926169741606923)) (node (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (node (lf 5973401625) (lf 7674701315354766327856) (lf 5973401625) (lf 5973401625)) (lf 2039929) (lf 98966515908636)) (node (node (lf 3557105689) (lf 8855464092651374805076) (lf 3557105689) (lf 3557105689)) (lf 1008928926708973774) (lf 3424567) (lf 8265105207707556298792))))))
set_option maxRecDepth 524288 in
private def p27387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f403281ea99c3058c1114cdf89de130266ec4390999336e15383c699b319bc3114cd78c5e0fa466ac6550825334e2be806507320d92668c09d0791333e1f383be999b191c665c631066933260cb8246857b0bf427082bc998f19bc3454cc585e2104a661c385198302fc16480e305e2106a0d8c325078d06a60d481b081f703ec0798034997f016c05a4cbd82c6133a65dc68b038218141094c939926160a65cc163043932de0e3821c996b07041094cb1802e00446584cb38d3219ca658c2fd057932be21584c2842b070c11a82148bc319b42f0418781a6011c0c3460d8876133211ec5c50c1a08f2656c3fb19570c9c1e34ca981aa0282653c43b0a1932960ed806099470c9c1fa83c686b3019c0378359011d32860c881b6993f0c8c19e4c9d81a2091a613c2eb04c52ffe06d803497ef10e422848698b4a06e235ac03306211abe06f86ae8d6313fc01a41e585da1aa20f0c1e503c2154a357c19f184d1ab621d846c8d570b7c20246a9833e143a353c19f048d173e616829e821304242e780508d4b19042a246a380fa003a350c19f04911a6e348868f8cb2104a346c04706211a1617d867b857618ac34841ef80d215f40f441e783ce152c0f7444d97fa2fda007c005001d112e2ab844a853f155c22640958026025200ec0110039097600b829e8257002c12e4009801204aa030c00700c10a7600b829c803f004400f467985fa2ffa0e8c55b03a10cde2ac83368677156419d43398ab20ce219ac55906690a8600b82a086671564199444f8aae113a223c557088d11262ab84488cd71a6c34646618d3619aa31ec69b0c79185e34d86168bff1a6c2ff465b8d361982312c6a90d1d184635486248bdb1aa42f645d78d52175a2dcc6a10b71182e308860a8bfb18442fe45f38c2217ca2efc6110bbd196632d86588c97196c32546418cb6190231ac65b0c6918ae32d862a8c37196c30d45dd8cb6177233ac6850ce919b6342866c8c531a1431446198d0a1862331c6850cc516ae35a85aa8cdf1ad433746678d6a199a328c6510cf5180e32886028c9f19e432745958d621652348c6af0b291a3e35385948d171a942ca46898d5a16522f7c6ab0b29151634885448bc31a3c2a245ab8d121512001c5ab000516a62d4800282130024084405180a2001c2f0441d808e10722e9c0f90b4d057634285ee812f004c04b85d302b9188620184050bd70c9c1e645d38bd6174a306c6510c1900060ee80008c1f0fa443443b98c1e18821dac3b9076a306a2e1c47f1881009e2e180268c3b07ec49b418785be00d2084c1870211184e30985e78d4618720d8c1b10069172625d8c1a8b8f00b40dc45bf8b8e009a2dcc5bf004d04a6354868b0a89000600285b90ca2179c09480010b9116e600285b9001d326e01983148b83170401345bd805206ca2dac5b50b7932661e7832107ca0ef264bc191048d325635b86078d52181a2f5c6790bd5324e2ca86970d521a9a2d8c5b10c6932460c78132991f1adc322c6a90c891a6634d86988b8b17140134c8d8c82196c35e462f8d5218ba645c13103d132262b483e90b39321e0e1823504211ace35a86b318cd1a4e17080348b6b1a4c2da46058d6a181260dc5450b2a306c3444c8599021672641c55518ce32062ca8c1b0d6531fe602865c98fb112463cc54518f2197263dc0510bc931d616d80348bcb179401345cd8d2617322f2c5c3186601822f1c6790ba516ce2d985e28bc3031403040ef81de009c63a85e08b9f173c33c85e48b93018400785c90b671a842d94c798d6a1a2263bc03f034916b62d685e68ce31adc2fac6a90ce104260848128834b069401385f518eb1a842df4c73833604ca638c19b02691a0e35d85210b5f16bc3414c6f8abe166c603cc070b05091617882c28487091401782428b6316c434f4c6d87b603a420a4c6b80ca07b2634c5610902160a633c55f0b39319607b80be8bf31aa42fc4c638ada096c1a641c5838a074a62bc595082e315c3534c61882a156418d86570c620cd262fc323072e0cfa62ec56b0b39316e2098c598c5e315e354865498ab0c8c1cc833e98a7071c0e9468d8d1a1512318c69b0c61314631686438d6a190a627c6430d6a1a52626c0450365312e1a6862d0c731ad431c4c4982d208822fdc69b0bf5017e2b8837b00be0d3a623c19702cd31160ca816898870a9c1614c418b32147c35986b50cf930fe2c18c3d88260c5e34c869b0cad0c3e187802d062d30ee2ac837106360cca61cc21f044630de0cb8168986b00a4016840281ff00b401880fe986719e42e74c3189be30be2ab844f185b1654330869b0d5530ae171826098530b941584c2785da00d2612c5470a9a0d92611c5730b15041e1f384168203041c0148100883b1074200c2df06290da617182aa86c70da42a4836287ff100401883fe98430f4c14d84db183f0eec60ec5950c86306e35a86a482d706640b54c1989b60a6c2604c178d2e197e354865e982b16542f786850d59304e2a88549182304c40f64c0f8aa2152406a80d703d530361e9829b0781302e2a881d298130f3c1de4c078d2a301635a86b29807065409d4c01879e0f9419083ba97ff13841ec82ba97fb0df41c7896e97f32fe40fd8bfb91ea0de447c4bf98fba0de43f04bf792f20ddc4c745838aaa160a5fac2fb05fe27125f9c25b0525) (q (ReplayFast.packedGroup 6 0x226c11787949c8f22ec45f8e458aae389a721c4891a5539064cf8993186312246184e3f86ee277a719c55b12c6259c719892a9c7b265c71dc1f711f523a645188ab198e12344744e39832a05ba71bc16f005e0282541c387150538d626b84d9148138ce26c8cba9c63057c04f80349c5f259c716ce2712c538ae26b84d913fd389e26c8e269c53089c65d4e27885633a2712c227045e1e3a711c1f711fd388653084df14b1387e0cc850c9c171dfc44a88a9045632ca663c8a709b2228a659ccc719bd23a645588a7114635d42158cb30985237e47488df09ae2382474c4df09b223a21acc0dd06b1347e23a8d1e9bcf159c6f3400182860002168c2df05a1381e26f8d6e9bc713647054de185e2381a6edc27d1bb536d66f08de29ad70f446b54da989de36a2695c4d91b69333e26b8d2a99630f3c66742cb89c232c2083c3cf020d092e165824a9bf703646fd4d4189b235026a2c4751a8934861eb8d208ba3089c2e84e1d832a059a70dc4a104c5386601982ac9c2f02741e54c33813a1a8e1e48551044517460098015196916de17685b3833200d22d6c54b04390dd604e8e0080c307240f4402580b20dd2011c5690b31008623d84e71a45003e26f84468013077403b8143009a008c0308025004200242d9800e8047050c2e88c330b5a16dc00480230d4538562a881ec9c27071c10f4c91829e3242708c08f00d9383e113871c9c1b24ac11587949c17095c6a04b11845e08c44124a8396222a4c0398a829c13122423f849314a9381e13b8bb89c0b016c6894e03892a124c4084e01864a0f22603c55f180e16626ffc3d7056b0e14649424b84960ad414e401d806e00740074dfd878a028a6fdc2e50786100a434c04510d204126fccdf912c20dcc4c74df986de0de44b5450b81b60922284c5090066142a68fc4291a8a13c468f4df789ca111a6fac26b15b937ce1e8831d066534f669e841a97732ee4141828917a12ee65d9828f177137c62288def8a9a0d026f6c3af075a37ae1918340952309ac5484ddb84ea376a6f4c43708a1379e27884568b6316c42c14de58a960daa13cc279050a2b0a6f1cde3176a0a445dc4de3850e0a245ea4de184e209f413d8bc69bbf2b541368acc9b8702746e14d6987a235a26eec5ab0d29376e1378ac69bb310ac26c84489baf15342a3836688df10a4223446b88de151c2354dd58abe16626e9c2a70999374607180869b9f139c2274dcd879e3212653c31b06652a162368ca708dd01e603c8a84962301fc03e80771621372e04e80b8836705fc0d94dc986563352352c56d0d4a318a6e3c31b18c6104c31c86529b8b13242658466800301dc0004dc38392087a6e0c031005a02140824dbf8a0a10ec23340ef818203ba652c0c9009a01cc65244c785ce131c1564dbd81220a641e54dbb8d1219d425e4db9864636de2be85529b5b13946d64db584aa36ce21584469b6301942be8daf864e0f1c699836a9b5b094c24684469b57034469d4da989ae0f9c6d4853f0a7a12f433885989b530f9c26b8d2b1b3d0cae26f83d70706122412a8cf6853f14fc195829e9a270f5c6894da78cfe14926d2c2a7058d0b0634486290581368e2be83609b430a941624d0789be13bc2158d070979367e1e783e70775367603f80830835366e32d86809b330e3c6344d978c5a365631c834e9b2715bc6c8c4311835363e1eb85591a9d363617d851e9b1710a42ab8c1a8c070bf434d40038c06000a6c4cd3d0829361e67f8d6a9b0b30142cd4d838a8a360631a83329aff0a6c6004d7d87c6320a6a7c1c3046a353a6bdc4eb0b3535e63128d778d2e35d62af85829ae71a5c6344d71885611226b7c48b089135b60ad84be9ad70e1c6b4c31d06690dd618d83750669359e11a8d668c6f17f431b4d6787c631726b2c6890b5e147a6b1c6891ac3198c2234d5f886e154a6aecc810b35353e1148d4e9ab70f9c1de4d598b5e1a22665cccb0bdd355e67f8332992715546494d55832a04d23fdc7fb04a61fb26a9c53b0a7e0d326a8c4dd09ee189435b8d4a9a9f13740ad868b0c0a083a309c15102690b462028029062504ae168824d0256184c15042d3802e0b4c2dc4d4d81ae08640504d4b8ace166a6a4c2eb04cd351e0c6817f02cd2ade6a38ab702862d726a3c149027e051c5554d4589be348a359c6b30d29350e1938cd0872b0e5464f4d4188560a7a69fc5af0d3916d664783bc803b16d400e4d3d8cb21a4269dc197006934e6016802b0a1934de06a806e9a6b0ba41334d3385c6098a698c219188d34be25f8d2d8466055c10e4d2b8c961af4324867509de12f40ddc53b0b3106d60dd802b03692de60ad84ef16f134a660285989a4f0ddc5f24d258b462282630c59306de3182691c4290891348618d836f0669347e22c8d1d8cce1972689c31b1a25346e35b84290cbe112263ec42918f934662c9836f07d2322468bc4151a2b196435e4d1386de322419a86310d71344624785829a1f0c9c1e44d0d89de166a685c67519bd34260cb82489a0f111c682c65b0ce5340e67f833a9a031a242d7852499ff18d43484cfd87ce0f3c20a4cfb864a0cfa67cc2a7194533de317865f088e14fc1994cdf89ae337a67ac09d017933ce192834099e3184432a4cef80ca33b62be836a99d715f40f54ce98d1219d42614ce7813a339615383cc99c7) (ReplayFast.packedGroup 6 0x152c06a836a941f0c7418d8a0e9deb10ac26c81f1985a11220d4c1f105461a8c04f81a89b77331c6bc88aa95db10ac26c8dba835306a40c04ae795ce2bb42cb8aea9de70b6c18a4ef1892e12044064bed85fe0f9c7318bec9ddf080c39b4eed87de0eea775c56907de3212774cd1508253b9e2468d7491d3055c4744e4f9c9e1e72772c03104910c5e20a83170b052a0e54188a69dc70fa45074ee1844e24aa76fc5590bde33a476ec5fb1d213b6e11389349db3065c76bc0d7048d3b563228cd49da7089c49b4ed18b4622aa767c57f0b4d3b3610087de9d9716844554ec984061cc2763c1f711e53b1610187349d8707dc47b4ec185fe125428f4ebf84061cf275ec0f9017d3aee2d189a09d730cec14f8332995f13646574eb78b42261275ac5a113413ace07180be9d6303c401a4eaf85920b6c1584cc38d3e19646614ead8c961af42cc4e4d812202f2712ce251c993aae1c485829d5315d41b04ea78c6a1992460c8b7118222fa752c31d070a38e474486469d473a344554e619cc222a2750c05b0f413a7e14084129d3b0cd474dc54303a13a662a6854706c13a5e24985829d2b11cc228447d89e211f46374e9383ee2402748c54103a13a3e02383149d1b08bc3d24e8b85ce1432744c631039e0cd2666ce39063a0e146664e878ab6389c3ce41f183e20b6c1644e8584663a0e048821e9d03126c21b8e649cff137c4c94e7d885211d426f8d629cf7126c6f44e7999fe0ce273bc2ff1a7939d60de821e9ce717d4738c67f0a3d39be2188ce89cdb0bfc28f4bdb87de2f6a735c56709e21662460c8c11b5222e272fce5f141139a602481b89ccf09040f54e658ae6119a731c99f09e22662730c22f0f452f6e12d8bda9cbf13c45014e5d8fd207cc4804e4789de13dc5234e4189de13dc5024e39863a367a627c31d1b3e0e146278d749c670ccc1a6826b082538be6cf8c51066538b612a8cf70d2d07c60f882b09c1b39247174d1183f61f9a660c451196b14bc16449438c86194a3ebc5fb0c8d16167248e4683e307c44a182a319ea16143eb4947870a0cea4a1c0bf08460b2249ece1101191f5e0b7802b0fad232e1138cb48faf0c54164458582ae33d405e80910b0a047444d892b044e38ca392c02f0209161667a81570532024408e810f05920c242d085850e4a1f5c11387d5040224da3ebc5591c4e24bc65a86090cb2232c4c3472585920bc405f80e30fae262c1138cb50e4a232e1c18cc08faf250c49e89470fae0e0c2af8d11062e106a2c2c8a1070623a20f8c585119607c40ab82991c1a226c4b3811d0ab638b271ac25b08ad07c62c288cb07920c64687829903e238e4720811d1c69131621884f7098938d60ab8e251c69390608e8e250ab2055c14c85a50b42389c7128559132e25c43ce8987125e158c02d83e9038234843168635180a16ac34884b98972166271cce4d02ae0a6408e85591c4e228a71bc255187524ce17882c883e3161446583c90aa2152418c8d0f114e38e449981f10b4638da0f8ce3903e124ce2d281f091bf098423841f19266262c3d0897511be0dbc1f4805b0ad208cc11a833511fe18b40f886391a2701741a748e1980a1e42465c3c90aa2343c0ab8299043e08cc465855b11c216942d18e411c92344c4b34e41853238dc08e8e35045e1e743d287a30f2e121c1b984ef18dd38de541811d0ab625d44cf89931342137c1b984871af123860ab88e09a2704747138cb313fd32ee0fb878891c308cc4708e49045e1e6c3cb81cf1a2523862ad8233053204744708e2712c6261c3ce805b1a2625c2470c9671316237e3d0805b1a2625d2465c3c90aa2087c1198d0f02ae0a6465d88cb0b46229c4548cdf09de19d435d859b0abe15a446648cb84660a644658e49023a391a465c559015a0a6408e88df11421a2c602866f1196389c26084ef11c1232e64488ca9a3319d435d859a99770f242a8821f0466343c0ab85a50b42229c65d8e49015b22843bf889d1a2602b468c4cbb9a0a0a64713811d114516160ab82990b0a16942d18e371952353465d855b1c4a39046598ca91a9a38e44d181f703ce2402720ce39134207dc0f388fe99770a640ab8cbb114d38de1518e3106160b2271ac55b1c81342e33586729a0b15542ac88c29977226c2ac8d048f2313c46a5458581220a642c28d0b195238e46a688a10f22263c0fb81e711f11e463c885a11975342e08e82a302ae0a64450855b1c6238ac4c58e0b1a1538ae18682c89a1738d471386891a162902705c22f0f3532ee2ad81571316382c65d898c9c1732cc49f4791844e08bc3c845858b0a38da65dc4d71975341645484d71c151c9630286528b0b047416482a302ae0a642c28e31061a1c942ad89671c56392471386891a1627fa392c8bb118222fc46f842b0912130c391cd050891161616482990b0a1c8c3924e5b89ae296a72cc2010ecd395e4d08d0784021f9a392c55902ae1c94720822f0f461e7424482551a0d39067138cb313291c963928a83845e1e82392c99304aa3902391c2a3061a38c22c2c09f04360b241e282a302ae0a647188047061a169c72b84270aa616142ba85770ae638440438a830e4a10c43914e5791be229c26186730cb6228c72ac2551a81394e0cc816e9ca31a5c2c14cb389ae32ca727c0e90e71393644a822b0efd392e0cc85309c93))) (q (q (ReplayFast.packedGroup 6 0xe144744d0b815a36ec6858eb51326016c11783df0ab216944c5884b070a139c72cc5ef0bf618c474e4e578afa01941b24e5583fe1c62012c6350049342e0568dbb1a1638c4117855907be1364724c5ef1c8b196c72a4e318b42265a685c0ad1b760a6402d822f07be15646858e311c75342e2d2805b045e0f7c2ac81c91a1638c626c85ef0bf618c46744d0b80b608bc1ef8559108e261c26e85ef0d12080410186310cea1f8c39c8d2118d225c46858990982301946084e198ab20e24706c48d1af1382e119821c9bf313dc4734061988a01826f2c48d1a5536ee1ef85590b4a16844e488a3115622841c2848d1b75342e03281310afa07b2431c85110c6136c685490583ee24126f1c1f7105536b62d0877a9b3316843c34d0b8d1219d46344cff83ee20a2677c091079133b62d0884e99d3156477a81d10a86160419a4cc7870a21121e2c4d9078931a621884f709792a0e26e84db103927d62d08b10939308c440d49478b4225aa3d4c22d107d1a8e0df81d08b5b15ec030458d8b1a139c27288568b1b220427489c8878b137426d8854815b02b41e286a3013a16942c6843d887a25822c6c3d707be16b21e2c0ad19ea1ea41e2843d87b61e521e2c7a9078a168421e43c58f520f140568e2b0b1a16940af815705460a6445c89f50abe00d47188ef90792090418c8915023a06fc4f8842b1a1632ba3d4c0ad07be0f5c67a85ac8f4f1ea44a387a707b21ec24a3c3db07c2269a3d4c3dd07ae0f7c3d443c599ea02b41e28946937b1ed41f089ae928f252c1f08794878b0f741ef8792815b168405641a992d602be763889a815b02b44b381a919ea02b40578e4911360f144b5443d8b4a27e21e2c55b1c320f1477e894b09b61a2c60285a508791f062158dac887b156c4b0843d1af207dc479820103921f6c10e81110466258c644847712ba1f044b2443d86da37e421e895c8a17142c0e845ad8b4a1e6a21ecda30b5902b62d280ad087a22844c78111117b08043f045ad9bca0d8412485ac815b102421e80ad0222120e72b88a6815b33d4204843d022202b43d28e590efd0f162a883c5044502b6057843d022215640d48efd19ea02b44ad88ab0fd6136c02d822f0d2218d46908979064e120c1b68da303e6240a241c251067502b60888559070a02b402d822f0cee136c3488201040607dc31a87d30e2a348419a87dd063233ba056c1110f9e02b40fd888e815b226426d8385039222f411186b9078a1a640568d750906229245ec89909b6157c0e48223043a0f1411980ad0b36123e27b88a4887b06a467a843d091e262a285c5430671123e3cd848f0ab222844c3850b12a1123e26d84d9137910f60d48cf5087a268454187a10ab2229c4c9895700b6139412b86910c6a251a21ec1a919ea10f43d2848f0ab2265c4ad88ab0a1708bc34486631bc5123e26d84d9139910f61c280af035233d435183c5117a10f43ce87930856095c285848f18d21d9a285cdf7182e35d221ec5591dfa016c117843d198e142c26d86911c7618d412b8946998f1a8c117805b078a0e142ac81c9043a08cc3e08e0512e2253426c82571a05161631a833a887b1a8c11783c5070a156414c843d198e161426d8d791c7607dc23b88fc8b0b254c2c28954998f08bc2ac81c9043a154c119857d1c0a25c42c28972917b22f477e8cc7015a223c0fd87cf18d306bc0c040ad8392087411987c1113a02b41f48c828f8315ec1b087c106d522f61c288a3198e2264452825708ee18ae67b8d768b0b13dc576450b83ee23c2262c1fb0f9d02be0d480af0b42142c2d2815719ea0afc4b38e49053218ac2ad84c5135e161450344c58ab60a64262858512c9131614c89a71352131433986991b3118ae68288ad0b0a22f2285c50b0c56268251fcced1b461f0603283ae8c5702bc28588a7040204443f3450b815e06a431585a502ae33d414c82bf0f82136c51f87a50f3e136c2ac85850862382c26183850a1528fe117805b1dbd1f064ad81110cef08043ec462b815e055c2d288ab11420e1431582bf114918ae14c84c50a1719cc34c8c68857f10dc24c8450815f055c67a8299015e156c70680af02ae06a467a82990cee0afc19380af0ab6057c0ab81a91dfa33d414c8a3f1c8a33a41b6836106c6368c2a585750a16087c04885a519fe095c27285950d22177c31582bb1cde1f141c287c09cdf016c0588411131533fe4eb8385138133a6722895704ae1394750855b1a0528fe15f8327015e055c0d48efd19ea0a64674836d06c215d42bc85a519fe39bc52c8385147d39be2ad8585132133fe4e68385137933a64a989930ab6136c67486910a7e18d419a805b1d0d0afe057855b02ae33d414c8e0d015e055c0d48cf505320afc33bca83045e1e743c98caf0ce6196c6f142bf8b420afa2c2c4db1cdd0afe057855b02ae06a467a8299057e39142c283890f8a275c513805b04ae139418d8e788b0b39142ad89750f42255c18d805b09ca332a15fc0af035233d414c85a51326156c0ab8e8700b625c44c389531a42136c67f40af8b42169414c81a919ea055c45585850ab2226445188a10efe229c6638257195e0e1471386730cee18c4315833b015e0afa77fc3e91b113bf617182ac9df72ea45d1826b17393be61e48551043d3bde12a879c9bcb3bdc06b80db1bca088a77bc21d0442) (ReplayFast.packedGroup 6 0xafc43d89b11e763bb477cc22d10853bb62ad868b180a080c39a897f18aa3b7c645c3e912d926c61f389b1045a20f4424829b1e2d26c61f383cf0ab63cb4345829b180a3b7c4aa487b822e341a435c57b1915008e4bd898b1f1e3be47ac82c70046164c116887b10fa214c62f829b10d5008e7c8855b1dda13bc79e86890d1619d460286431832271462f89b107de008a60cc4ef053630647b984bd02ae08cc29f8221012230327c9c577074a162a776c9c3149e0a6c1e98c5f0d1628643218eec9b47368c2284f7785c20c52659c29b07a632cc344868b02ae19d46028f7704393e4626b84dd10f53e3e77c8ece9f1b0fbc6ea4ef992f63d64163898b108a3be414d89509f17263c0fb88f89f1311b42348f8785d6098277cc4dd045a156c15f8f3d1df13d667ac82e51bf6100c7c2c02f01be31227acc1cb1eb13e0e1198f5e9eb33d647c0cdef08a216241a14f2d879e1a2c32186890cea0f9c6588d9f012214fc29e84c3190a055c7964f7f87d20de4603486b90d60c841f78ccf07753df61f785989ef7246c1e989089ef302441e04eed86423bb27bbc2331ee501860e480609eeb0e941a14f7389de12f429d859a9ee30e7c7b7c4a318453db6239858a9ed70e0c7634f698952162a5f6cbed13013d9e1f484129ecb267c271884a9ec708b46404f6194c2138c4454f5f839215dc03049ed93da3d7c5014c6d87ae0f3c4f649d587d231b2444c25b1bcd215e42b89d509d22222694c68b0ace13c41f48d2890af138427188569ebf0f9c7354ea986463aa27aec63d0c8d3d6e249848d14ad22067ad84e309be22020c2c18503493d6e52b84e711113d6678d85a6979f2f045e7827115b926de1ec83cf136d3d5e116884a816303a40584f55874a0cf27a9c22d10913d4611688449dc70f9c7714ea9872e3aa27a7cf4f07a60f3c4e24f4f945e0f644dd4f4d845a1dea030c06104393d2e116884e948728c41e78a429e930fbc1f38a1a9e8f3d1451783d50f853d161e783db0f793d0e0fb82030e4d3d0625384509e7f0be42094f3d9e7625441e9897a9e770f3c79cc3d9129d3cde2158f35891a0e3c2248c17982e160a799c97d079e261a798c799079e1e6a797c0911e5b08cc1104f1b9e363abc1574a1787de285a795c54f04393ca61ea83db12f53c8e791898e9e4f080c39c4e5989b23962792c1fd111d3c8e1ed87a49e433c843d683d90f853c861f083db13891e4e3c9895107c21e6a3c9c3d907b61e4a78fc36d19f53c76339866108b13c6e67980ac9d0b3a14633467189ee31a43388d4a9e3307242bb85528f6321741e7885e8f5f1ebc1e783d50f611ebe4f383db0f5d30f661e8d749e2f31a43388ede9e2b139c3124f1384aa3c466c08db29a5709546958d819b021992787c31d06362852786c9c90efd3a761178e9c8f730f7c3dc41d783ae0d3a785c1f711f9110e2218c1a9e13139c4254f0784ae30ba782c55f1bfd3c0e27282571a153c061c1825506651ee61e883d70f713bf61e883d712f53be6344867518d2262273cc5590972210c11684dd0d1219d473c4ef78d22306c31a81cd06693b7e27b85670b3139e6634897e815b02b473c82ae9d8f0c746854e79815a3aba666c1f7105d15160fb882c89730c741e8855f0ab238e41f38ccd1cf2192c0e686bd097215122d6c1310b593a961168ef49d43073460d4e7987a2156471c8ea5183939167228646936b0f441ee83d7136939be04882209cb313744234e338cb6348a657c157195d16162c286649c1b0fa42cc4b5983ee209a474c1bf0ade16aa2c0c12704b62d62056c0ad11d2160461b87948b0316842c088e912d6226c4fac201022e1f6a2c0c5a50b4202b447489f5045e16041ed896093fb07dc48a4581907e27f44b589670ab638342c08ef49c1b0e3c4f849fd8ab638cc4fe8a0b09ce3832719c96b0ab613746bc8dad891a258a4fac89b11d316946d680ad11d230dc4fa855905321e6c3d0877307ae137411686890cea31a415f879e9c4f196432086350ad20c6c1f48e329b5b27d40568c370efd368e2a78c3893eb16944fa4d57839233b62bd81ec93eb355c4fa85a1131d27d60568d5713ea368c02d83df19da16842ac89a109ba0e0c72c4ced815a33b26d1cd571d95357e69983609aaf02b447483df1b4608bc02d8e271aae262c26e83891cdd355e2bf838503ee080473784dd11fe1f9c0e484a71aae357c6158dad12e939be2ac8e589c4f15fc422838503ee080441387c90392129c6ab8d5f185621046d6c3e91a422f4c5f7862f04ea33526d1c0ad11d20f7c2ac82991036229c45089c909ba0e143448d790cea11cc6348de9114936661938da29abf0c9c6d1857d1abe34ca6abc3af07520c9c6d8857d1abd23a62d288e89a1715646ab40258ab2009434848e991d2342c0568eb51c62156414c8d99186616840ab898f109e22ac1eb822d1c4d366671884d90ab236646d6822d0f360f5c34486631dee35026ddc233190923a668580ad11d239bc2d289930f4202746a183c90aa2212c4ba898b043e08b42738dba9cdf16944748d0b015a39bc61bc09d18660f242a88c37043d39be7378e791d3b08b43b94e798ab239e4743c3d70f3539e62468ef49cdf1e7404e8d4307921544423898712e2087c11684dd1b770f5c1f48233190523a668582990b4a15fc3bf88a11866)) (q (ReplayFast.packedGroup 6 0x368c48b85a1122612a472e832d123e2112196c5a10936142425481b512120cb45c4491f83461f8248bc5a11cf6391a489c1c91871243e04e80910ab6008c7a8890f10f210d431286910d161adc325866f1316244c7a8897b0ab61a44325831d181a254248ac18d0439244e4f389a70536306463489f7057e27ca487c09d14212426254849b0b1206d42848b94920b008c4b048d38cfe19f42fa8c050b32167c29d8d2e916313bc2b58598915b189435b85988e1337e404a8707813a30dc61c85510bc70f3417282ac8b63158c2d88c3a8b53094461d454587c6350a25dc84312fe12e66a884f7086234ba21ac9b51349025604a8df9004622847cc8435113e22c44d88899018f0c7412882f9018e37cc14d862f11a6335221ac0950046226a219ced51b3d025625c8df901290ed618e829b0706031e12882f906660aec3148632812b008c45689b5012a031c11683b510ee222c42d831d05360e0c1288e2e876b08b42a283b5063a0e141f38e890cae3cfa1dac22d19fd031e2ad80c7136e0ed44dd838305f23acc69e43b58ab61a2c60286910c9627041da838304a23b1a1dac55b13ae2444796856b07ce06fc1da84bb0b31031e06381f7086613a426d88328867243c26e8828818f07dc47b855b0d2219641c28ec71af20f9c74f4095804622b40528879012a08b4666887c812b26d42ad82090d2218d43258905123e271438487071f3a28bc5268e79037e09442b58c2118363e6c06384350866014c04a85e30b51241648a89b50ab61a4431a81f71212246c1288df2915b22b4482891303ee27ba482c943120a08b46f18866920b156c4828a0b17b626ba482c55b120a07dc5ed89169287250c27484db10c9250e4d584dd10a122b64fe89f88973008c25c8f99039237e445688a1113e250c32388a711320a6c71c49438c6237cc1288898915b008c45688b7117e22e414d83e705f237b44a144b99bf212e46ad4fa7863a302273cc9c51f3a28bc6068a4c9ab7008c6ad8f4f136e156c0e48f4b1cf230e4348864b012227044c24e799e9e26dc2ad86910c96008c4e28f9d145e29346f68c0c9ab726dc2ad89ef13f2282c43389af045a2f6a659c251129d269665983d9079e2692659c9a707a6279a4fac53d1a1512e60e48df913ea26d425c82011cf2215c6598fa708e6114421b81171a0e356c3ef4fa79cf212e442b8cb3070a26d42ad8d789cf308044da82bf022e341c3ef87e11ab739e43ec44b9845a3d447ab883d10860a6c25c49c1863a356a43cc87909b613744294879938213a443c49f5804627d2659c55b131626344a88cb312f539e614d8e789f4b3d2c4554fa3871637ea262c4c5111d28260d18d0093db27b4504491583ee0e1448a4df99bf2169a7d0c3d707a228ba7cfc38f12c13e76517831d13f13e6e51789f907a20ce27cccf9911b60e0c4614f99871e0e2445c4915871224527cbcf8f1f2b240c0f987ea9f1f08040fb87d29f03080438a4dfb8ec20e0c3a84df99bf232d46d14df98046027404c8df9080637ec16f82c28d671acc6ba4f6184021f6a77cc2e508093ad618d8d0a9d5f3ad41c1838f1d5d3ad677c83891d693d661e789ee9e7302e469b80889df327741be89f895070f3c5414eb586e2286a757c37713c939be03481e69bf302b416348d387ce234a6f6c0911871352e2aa8624950732641f28ed4912315942b1889092870f3c2098943077d008e67980228e3f0e441bb871e80473e0401148c587d20f9c46240239bd6008a4d8ca8313612f6e14d8f2c8047008c2d34bab89de301a011c3ff17560afc011834306820db418c854d0aa2114461c826508e6149c0488c531a9623ac46b88cd1bf22f6c4734d4b9aea1a5c32288a71132303444f48b187b20f3c4584bab858e047c78d4b4d87260df43aa44119a962eac2088b4c9a9710342058b48975f2d2c5d4840f175d31ee63d81f503fe1f4a63dc72703e61c525efc5650ac623d2509cf431426240a1e0c68b0c8632641e0894d053625d2483c3d9079e241a51acded0685284e0fa874094233abc16349d191f207d439b402399e6008a301c3d90c05008e0118deb07fd215e42b84db09ba135c42c49b9800e31ea347c69107d20ddc347487b886213dc6978d4a80473d6443d802313723e044e7cf6109ba135c44649b98b420b1c4dbc9b709b6137442d49b7911613a44eb4023939e3be44e7887b0046156c75b89d1137226dc2778a1107d215a42cc86b71e721892508c98518be25b24dbca3b136e317c3458a11180a0fa47358e7b146526e62ad89b9147228f41ec8c5f0d16284c60283e91dbe39ec51a49d19eb20b1a4e7c87b00463d6475a89cf045a3d5c1638bdf1b520a6c41e49cf9d6a0f9c1e7855b0d121a2c33a8c050c860b1c4e78f2d1dbe0a6c4e884ef0b32167c29d853d046612fc6048a2582ae39ba4e8c9d91cf627424e7c3cf0ab61a4432c868b0c8630142f7863d07ce289473589cf05fa104c79ec36d06853cee24d858a939f275c73d89ce944b0f9c5308c5f144a0c8464c8c89012208cc7af821f124e154402f833d074a1d9275ac3e7079e156c15f85a1058e3d2c3458c051d6a3cb476f829b13a53c5e26e84d710693bb61f483791dd237525efc3e710b20a6c18782f917bd21ee7ac80231d9e0b1c43d89b109b6137441e49b1909613a44ab487b858e) (ReplayFast.packedGroup 6 0x314c4c9897d114613bc1e78c210376317c4b141bb87ce156431284bf0d6e06ea0b9c0230b4203b467a80951306314c2ab85a11152267c426822d1e5a056614c82c6812b008c2d080ed01ce15d467a809518a60e7c62a815913ae0f3c1cf8c530aae15d42d080ed0b8205cc453822d0d16190c72689c082e70f9c2ab842b09de12fc1168f6d02e619f44698c05039222c444741598aae210c4c0889f12be08b41eb8f6d1de902562ab80230b4203b40738cf518a6056438c88431096206c1e7842b18be20fc02c86e11ad6209c31681c90c8602520accc530aae008c2d080ed01ce33d417b83cf0b820564453873d045a01646c34159804633d42d080ed01ce314c17b83cf02b2170225fc3e7079e189434586b70c8619bc2cf89c1097e08cc51246e1863a0f9c1e7856b11621adc3228129138206f46f645c18b82317c4b345c198be12244da42f7930213bc62f8b9112bd05ce215852102e61c8c61b415989de2e42076c88109ae137426c888281cf168401180e7132a039c0118cf50b4202f40488c531dc6211c4be88a305ee156c65940e7817a02442d08cf501ce314c2ab80ed115225dc4268983045a3072076cc6d01da21044218159109503b62ab80ed07ae0f3c7ba895e81db31b407682f70d16190c64c8c0913820c647aa895c85ef08b444e88a702b315a464c84ef1d5903b617b8f63113d039e05e80910b4233d4073860f10822134076884281cf02f40488cf50b4231b40ac80e7079e260417b824b8d6e197c2448d7081cf16840ac8c6d0aae039c312868b0d6e190c17b80ed181225d429e824a85ef25b44c08569049713bc2cc40e78b420564636822d01ce314c076889c82b331b44bb89830e7e0c8464c86470c9618f435e805f19123e0c48040ed8ad20c8464c86470c9618f435e8c890b3208cc2778f5f11fe017c39e40e798da1b844b689810e6a1b8c2b4837b085613bc2cc86b70d7a197c2fa8659186e12f420a841302b2039c07682f71a8217042f3824a983b0f3c60e8c9899673b8c4c98971132a25f42b484ef079e22b2645c3d70f61183e1f3860e8ea70f9c1f4875298db0f9c6454c5b9a3230de21584be984308b44234c19813a33441e68f851df130366168db293d30f5c1e789e893af212c4eb883e97db366c2924b9585fe37224ebc3d71086211c18e848913ad2e4617f848917130cac7384a39813a30e2519c1f90e3928b67ae834e93fb21447d349ed88f2348a48eccf105750ed61eb83b5114e09547ab8f6a876b0f5c48e83b507ae20f41c18255045a3b1a4f3c615052d275e1c18f12938715c460d49b592c6226c41f858d8aae3a921e2c3c50b1926c62ab8ef493573a9c22749a786ca0d9c1748402934b0674099491d876a2262384c571069d1c1e01684048047008c04e89a50e12168448e8707004526960118909813a24224a7c1fb0e4d250e2918412848b0a64122492783461f7a219c3cf0865248e0d18520923f0a6416140959bda2702011c023023e0252489c67d0a3d24260e38c3880472844011432d8c860ef2011c023065a047c44c490586e20e2c3aa48c186ee0e443a240c787ce215a011c023065a047c06348bf8706217666b8c3a818f228444f82b3086a031c45f829b0b422302063c2b313620e0c063432d83960cb242bc25105f20e0c62d8df290a3191c3188df28d0f0fa473545238cb21a1a25cc37712b90cb625c832d013a368a196c32d0e12148c1168f571086284441e829b1b5220162d0884c8a4712e41968023100a241450884350ab6215c428895f130613bc345866f0c4a19fc421894f19660e0c17f82c11a16148c29f8175097d21462ad88570d22192c428885c90c70f5c4af485d9e5a270414d894a900b12e41968709004616845088857100a21460488da2900b156c63686910c96259c4e0898089730cb43848473094a126c25c8591045a3d5c426884909de0bfc2b38c4107c60f9c61b88428973247c3838709094a247c40284a908e60cb401184350972156c42b86250cfe39742778e6c8973008c48f8435100a1c2424d84a5065a156c0e484b90122244a25cc857121212e443188510536217248fc709094a284404e891d986e0b2420e80ba921f088c684821e92130f5c345866f0d22192c4e084ba89731a2c33784b912c9201638484a509360cb42ad8023121e215c4028c3707c6245c484862507b20f5c4d549098d6e242248bc09d1225201638484a5121e0c3c42b849b09520cb42ad8023086a189435b89ed100a024448986b70a1224241f183e717da28e2487c709094a0cb42ad802312ce284404e8c3707c63d941eb849b094a189435b8913121324242b58e630b3124264938e6b124520161eb86250d2219fc32583d7138228e4519880509e23b02341c6670cf90cb61968f51121e156c384898b0b421a0c6d148798b422632429c3dd13851a0e43c870908e612a424d86830c4a1a44345867f0d6e192c3378853186e0f8c76f898890a7391c4848521123e214c60c8872921328b44e18a47053631a2341c0230e1212a424d85091c8e24242398879086a30dc1f183dd10a6270c4df891f0d063b7a484c30f036a217c4d389f7123e0bec5c849058b421c22196cf510e12156c487832d131616847c886250d6e284461b83e312263b7c6d18917093616642b5891c865b1c24487898b120a)))) (q (q (q (ReplayFast.packedGroup 6 0x335401185a51a12092c0e481c7037a270c67a88050aae1c8c1e8831d0dda3a942438e928ddb10ac2ab88a9111e121c2b286ec9a13270c12581c7039202ba66bc1910491335671188a68497092c327c5a50045092e4e180ed03a628e43278557115225a4125899f109a08b41e8831d0abe10ac77b464f9472270c0e9864e93af34b461b464f890e03b42ab824b13ae0f443278cd493af03b44eb4cd5914e3d5c6bc424b9302260c277848718de35d4119869704960872666ce2d1ae9275e4b389690c9f121c2af864e9387008c2d28cd7172a008c4e18cf111a6071c4b5898507a20c7466a8ccc9387234c0e481c7037a25ac67a88eb08562682475cfa50aae26144eb83d11906306a449c55711ae230c47588cd1126275c1e8842b138533fe2768e3499e30fd46a14cd7972a335a674c65f1ce1335e4d080230b4a28e44b588d319ab26144d183d1063a2892666c255114e3d5c685432d865a1a2a659c3d10071320e2b4856b12312e562d180228c7f19b431f4b9188f2266a512c25509123c422dac56907de0c842da8598937726ec1e883d3135d26ee4f783dd1375275e18e832113c902b61858305006900e61f78b948047008c0568987007202b40118992807300e40568023144a02b40118b9113ad28b679388a293af28b401c80ad004628e4629886f1cb215f42aa8847114625f4116855f07ce275c6424a2d815a008c5168b91879e28e44be4a2d807202b40118a391cb2155462988a3184225c44be8c6d172928960e481c710df38ec4514039815a00e40118996815b289443780ad039200e47c54a2590de02b40e388a090df28b45c880ad039221bc5128e22972302b451281c7114d2896512886f145b02b44dac551068122462448a4e815b02b44c58b91145a31544da8891015a3bba516ca2d136930462a68f88945b2ff451649b5815a26d25cac3210d223bac32582331d060ef25c8c0ad131613644378891015a28e40e583c512c225ec1e88e189123074c05688a08d330fbc34c484b991a0d3a0ebc543077902b60eb80ad172a00e45c88c1107ce0f3c4258f5709ce07dc4488c8311fe08cc6714c118aae3d5c78483e7079e320c34889750466192c7418c9897232e54512c4d90abe3cda448cc83142608cc5124863863a1a6634b86950c8a301474283bc8497055c2fa8c3683af2e541c781d3114e075c12580ad172a074c1f388630afa1a644eb8c668d331ae434c8ee690c731541dacf250e39092e5ca81d304961a5c773424b9136197c6f241d7815a2e540e981d7079e0ec4462855f113a0c841da8233043a087c6228091049612ee02e81e6876b0f3c6f6859e83af10ac05683b1172a074c2ab8891118a223c1e7889d0642075c6448233043e02440ed824a83af1adc35c81290c7a075a056cb95015a0ed425d8c39013a210c2af84e71b72109c79a44bb876a02b45ca81d31472227c421822d09ce155c431857d0d1219d41008203130212ec3ef8c110e690ed65c883b51086139c5c883b5172a157c79b898097232e542af8b911472210c43184e7045a155c2f785fb0d2218d44af898112da33a4215831b1d4131ae6ca86949723074c51c889e815b2e540e98b91172a074c63580ac97231c8c04e8b911a8502b65ca81d30e4600e404e890f1f0a0f2c05685a698d70ed43914c1d942622aa5cacb95079e21bc01c88d303a6155c4558f4b18331a2c32183e7017a024417b8c08972b00e45ca8c3897b7155c35b82f702512e5604e898497230ff44874b5989b2193a516c55f09b212343274a258afa01824ebc23300c121be0118039132e21bc4dac039131d22060df856b0cd521be01c89a1007221bc46988811f4a155c1eb8e48921315f463548818072263c0e2888091a7139c26c888a910300e44378903134224244408e1301220f5c4c28e451381220648481c7046630e4048898507ae0f9c4e08c8f18b921be01c896a900b2d6440d47239d86227a376cddd0b05193e2c186970c93197c6b845f78c721a521f9c63d069d092e51683bc807300e4011824b130d0f066c2867c8497092c01c898a804f009c32783f2849700e44228c53049633d401c8c5f12f616844b083d1078117ce0fc87e08b8310ac2ab831b0b5619742fb8d41066207422cfc56906420fbc2da859c849700e467a85a109b225ec4b7898d0ad20fbc277824b0b310f167a888a08783155c4c688a109123a921dac32518310bde18c834085ab0f8c64242b787062e520b9cd170b39041e2cc8c7f1ae10256307822d118900e60118039012a039e2d08994812b00e4073405f873e162a01cc02302e60254629859f00720f3c2ab83c507ce017c31286550b822f6c1da82f912ce104c62a83910e79017e04a8c5300be08b44024039878a00e202fc5a1115100e61e0880507ce0f3c2ab80a50c922f6c31285950d161bbc4ba86ed0c76195435b85f30c8615a41908c890b32300417b823303160b540ab8f5f02ee05ec47f8039056e017c07781068c93155c11688a7113a10ac14d85690642300432386490c9619ac33a86bd037a130c6968c8887830f9c1e7855712ae20f44a68899085615a4190822d190a0f0460d8233012239d2370c5a110dd17062d089588b3f33d404a84bf8b42260a17bcc991e5e32220ddc377082505ce01185a102e626540b980e78046168407680e719ea) (ReplayFast.packedGroup 6 0x214471c42ad917a03c44b583d71f4a34141568023134226dc3448675133a213c49b84f7086235b2156c0f112d622f47d28d050d72213c4ad8f2d19ea13a433d82991c9103c645e8d05098a397407882ad10ae3a843e583fb1a0e123c1f183e91b6239c2683cde31d051f2e45e83d70abe0c741f3848f0f963a0c74282290402341c0e087e509ba364242bce5d117a10e42948299054e0fec74a8c4e87f73b3444f42ad81e2008c21c8cc081e322f472e83d71a0a03c467a88571d420ab41fd87cb1d063a141148f25040218946b987e487f739742478e7507d23ab2156c4c51b620f8c1fd848f055a1f2c7418e850bd63c94683809102b638a242bc4c5117a39741eb80f119ea10e46fc8e4908a234cc15484731aea1a7c32c80bf01c61a3420a83e307d2366473688569d5b09444a64df98872131407883a9075e36dc0328db107c60fec76a8473010e3ab407b8d551bf13cbe0ad8176867b0e2419e45298a522fda796c96b04a2256a793c4fd099d3c9627484dd12ad3c4e4d0896b133a24dc76f855904523202788ce1d1ab53bde77b89f907b226ba77bc3d707ba271233dc2f907ae19ea5e2cbc517393bd606f821e9dd720fc1eb88448a53337429482c497930f5c1ec894a978b2f142cb8bc89ab711ac6ad8c2a9b6f0c9c6db4ee7831a059a06ac0d500d116f601785bc9dab153c2284ec381aa019a5a8c64319611036206859708162d420b7c19702dd3aee60583409d6307b40f480db00d11d562ce8c5d0ea93ab6603848f09d6133a682c55b1a0934262b48d089d4b01944848c7119d53a866b88917922e1c7410287ce9d273be41e64e8985d2098a42bc85711413a1624089309c9310e47248cdc971708a464341ef83de079a457c8f707ce23e2449cab3170a09c45c5426f84de2b421fec3fd01360f22247cd75180e1a542478c051a0e080476f87e490af0fa445a8893115d03c645e8435018e1ae472e82010fbe1f64742885681c3026412080f100c60382742c7e107ce1f7a741c4970f9d39e671d87d2969b0e3c5a64e759aea1a5c3178e5d07ae0ccc18d8e71913a39b610087dc9cbb3d8444d47cd805600a412347cb8f9a125c24087ca8f9b221c24287cc9c93134c280816686bf21f41c1886686af0d7c1ab85529c8b183c1e24e3b846a1f5271ac19d026938be49b82351205388e17c841a942b0fa450a4dfb9f4637ec1c889f89bf302146d581e6891f123c45348bd917a2282597c09b01e202e23a2c745165d37b619083ef18c51ae621a86b9131d378e1008ddd89021f926e4c0bf017a03c40514da380ca098c1b14d9580ca079a6c3c55103d124962ad8e2892331d744b58383131d1d761c48f9e884b03e421247558ace249235cc6b912311d4e3a9875d07de1d52460c383118136164fb8371143135c645587eb03fe1d02697c9030fd607e43a04d2d925608d44794ab781360f3235cc98507ce263a2ffc5ff0d712a7e55b814b0292051454f4d1798f61f3a641c55f190533c60168031020932ce069840497b703dc7584b9581a6036405d49d791e223cc42b88f69233256c4c2885712d5245e1018f80921f08043f448bd917a263a449c2f91125031e450889f1132031c44d48eb8222046c26248d7911e08d444a44c5820e1312461c163099e134c17382aa912709441c18bbe898b3e5445541079f1e1312079c4ef188101861168c2e8073008c2d2824b0072224c03080f306fa25d2079c061172a2682030c24b01e600e444980ed020e0182449c3950045041e0e4848d0abe35c432e8c050cde041c1be8976820f13bc4eb8d0c80c301845ca89a280c300e4011839501e613bc0768917172a26144bc84890ad20fbc0834039849600e4030838912cd01860118ebb007303cc01c80ed0496224c1c4857d12d2121c2af8d710cba018460282331a19224e46180f301da224c48b85570046168c7d2898507a21a243318e431345230e01184238b4625aa01cc0ed049603cc48b81c90aae224c01c8d17172a108c4614039849603cc076891700720e244af842b12d225742af848709de0fbc2248c7f0b3100e607980ed1126245c0e4855700722e547d2898510ce32cc438403981da03cc5ca889303923e944b58917130a22ac1e880389187282c51d8cb3144d224e0e481d281e7008c2d2824b01e6224c629802306da34bc1b68d2d0769224e62980f3049602be1c480ae91030e241c987308e8b0df41c483930e89108e1c4837d13c50cf61be895c81e703b41258c53172a26841b680f3067a28e44558985120615ac6f5842b037e2f6c4bc89a307de22c201cc5571d4a00e42448a2881e726842158fa50aae008c0798cf112d622ac4c2831d07a217bc440890281e70db4011889301e6108c6e54893934210ac7d28557112625ac4c288eb07a206f40df80391231224e2ab88cd11ae224c46181bd196503ce011809d01e6243c2a88cd1083e372a079c0231f0a03cc2124c0d84aa30326b5c31d07a20cb26adc57908d12cbe6ad838b165d356e4f2837f0ea12cbe1b8875a951b2cc45468277165d354634b8d438cbe113a697cf431a5b315407c8f389a333d0c1da4421813a0f32125c24b08420d0a19ec5510679345e7ab88a69a13159c51149c3805600a412444218046108405f481d885612f2402c47914bd1bb60fb881c8497270c12581c70392)) (q (ReplayFast.packedGroup 6 0xddc1f2869a88c71364606413988c604e26a9c56d1aa6116a0ebcc670d6e181c32281d70421340e3b982290f1d1fee2ac8d028fe33f7c3f882510ff53f7e12a87fa939313bc4e44e2385b60aaa406c47f09122032704ce091c4612342408a529c4738244028a5a923b0f6417c891d1c45201621f8e091009305e7ef848d182d3f9e19189d69ccf018c0e48e669fcb13f479646b18a021ac27f1c065073a022a07fc0ff08093c762a4855103d5366e12d845c98d331a42188f1c999f0f846494ad19bf60a0c56843bf8536333c1df408189be11d4214851f1b36111a03cc08100f11a6619086989fc334dc10f4ef982b6070c11a8229041d33462a581d30af615cc35c442199a2108477a8ef89fbf12342274fdd81be10127edc16309a53e8615384d28f871f0c1ef83db13f13d667d08f5913f135ae2ac8d6a9fb3153c2a381e88e571c9c11a872a85cf142428782e709a53f5e152860c9fab0de41c2895c9fa7021403441b3831a06ca0f1c1e302750b4e06182d28b7300c40148314830703040c185b89fa303740344dfb9bf62b2413b8bbe9bf709ac1388ada964f37ec54ec38907260e3c3a4481f8e5e2264101895a8eeb383c114889486b723ec11a892e86ab0d6c1aa85528107209c11a883880f301e454e8077164d01e604180788edf38bc38dcd2d070a1c5e47c823512591c3e4b587a500b622aa02cc70f0e2e1dd402c876e8e2f015402b881e8e1f1c6c387805b0e2d383e116822710711796707872a809b01342f24f4b89fa3d2a7e7c22301ae08727e5cfcb0e293f361eb83db0ed13f2e3f080e90ecd3f2613b826b15993f1e18d837306692bb62ab8aec9f8b152c2a784669f8704c40aa4fc19f6e1ada5dcc47304fa2ee27dfc5770b153ef6098846d0a9e07a27c2c3cd1f0a0f1a703c7a31c0e1d9a7ddcc171b653ee62468f9e8f871ed41eb87c29e630f6c1eb87b29e533ca479842a385460fdc1e34f5789123d5a7dbc23107b618927dac471185613327d9c19f099d3ec61f18cda9f5f11c42564e6d9cda25e263ccc79088d3eb62148d62835706ac096815498ff343463f8dd89f5710ec2674db983d207b406d8db900d13cbe1148f2e9ca333dc7284b8785062e1a5f6c4df028e2fb42274e17854e385a315c25107ba1394246862a9deb036477a4cff88fe33fa7d4c57d00ca0d9a61fc56307ca30fa425c569109616727d3c31b0ad232241f4836f10953e8e1d1834299a70c8c6694f9f9bca0e2460b4c4b994e0c6c6254f9d846a070c1074f9b80ca022a793c43b1e4d3dce23a8d8789e2159c620430986120b0a640c4fd0c1924c62a48d868d7724c411a88fc8a67135c2998675097a3dcc29a8c808a671aec34485330b353e6616e82669f2b094c6fb4f918ab20f7c31246ad8a1a1ab428748179f22204424488169f2312542488a5a9527067c286408180ea01fc0408a929f1f0a641e34f8b838608427c2c0d901412b9600a801315c93e0e16d82c6975f07cc450441188222eba0cac195026509a617182689f031ccc074879685b30b64167841287d713cc1f585988273067409c4f6d91e207dc44c4f6b80ca02327b1c3db1b113d862ab8c930a7607c22f1c54d0bc60f227afc5510a960d927aec4ef19d237627abc2fb04a6147c6cd8df69ea330dc0ec82cc8bc3178422b4f4b887611a27a4c233024607a27a1c66d0d753516065823900850b366a28790834b0f5411586248087010c16681a49e7310ac33184489ce739cc25e4f378caa1adc20985190b3134f6074822b1a79316662c833298eb061c16e836082bf05940af8022808f03340238c749e6b10e42674b8985fe137c5c44f2d887632f2792c4cf02ae232a78ac29909993c4e0498c989e1b070411382109dab0c6c1a64ecd84e22f0a763cc2d1bed218e1f388629d5b0f8c359433b87be0cea74ec4eb18dd3a162a7854703d916ae0e085aa9d0718bc6534d458d6e197c6a24d1f997a058c7954c378ace347a40ec4d91039272626c8c368f7308bc4e447af8f721eba73ace9d1e19394e2648e529b6713646d942cb87b20b2a2f2c0070bc939262ab8f149c53104c68a859c9bf3155c31243818ac60e042c145a987ba16a2349c0470d25378e1d1833e9b330f9c62e4d91805e00c42864d73899e3874238426f9b6a2b241378ae09ae3080c45248bf87ae22fa60ec0651cae15446754a138356140429849d78af604c47c44433886625aa35ccf8b11410ed660e8a130769031e35c8435018e3e2c0fb88af13ad35b61e88ec681e3045c0784d098a9e151c0f5424780c6091a683c55f1a1128be06f8246942b33c405f49b78af611b24a7c3250145245e66480d181a2035c05d40f1823a03c2392c02b0e49215e06680a290a33d2450a8a2e8cef072448440f1857e047c07886770682153466046778b4a03c433b8d7118aa22f47d288ab109e256c4bc844d0ab613a41ec87cb85f219ee1f4869a8cef19dc2d288bc8cef245c62a838f1a0e0ab46ba83d905f21a7c32c841307d239c2078c2bf01e1123e24787d30a5307f438a448f840a253a078c11f01e2169448c443386e225e2078c5a501e10ab633b889881e3131445e80f11ae225ac1eb82ad0866008c4d08529130a123c1f183e91b6225e2294c9a112d60f5c1f3848f909e137478944338a520a641538985063a0f9c499843287f7) (ReplayFast.packedGroup 6 0x41b66868992a0d7124c4ca4eed87d205ca28ec51d0a263bb231bc31b00b618dc19a50699e620f7c3df4d99846635ea604c22b046a36641f3809318121ada14fc663053d075e11581d687eb08c4724436587ea0d92833c2291c9137361f38dcca0c3024c1ea9060a0cb056c4e44d5b832a356a831c3df191541863458605190d417e2828507006936fe2828dbf05c618326b1c5571ac541761d68cfa80db033c036485790ae02f261fc3cf187d416e06d836a9fcf15347f34e5181aa07aa6fbc36f1a15111605083ca888702fc16482c7008e02f2220c4430882111465f4d8187ba095c728853b0a7a36046fb4f79858e02f414c8f789ae710ec6b94f3989be3ce25e5c2331b292ef626f8924967b2f2c5de83b71679416621c8dd30a4e2fda82bcce5013e0a9c621830d1ed21ac40b284d08d5f339466d82a704321344357830d05893cae0b18f2b1fb507960f2821919c91886176862083cb0a9c7d084d1087607926a6ccdb1c2e15341538fa11a9a0f2a82acd33078d36be6878ec31b5d414e1dc82a090af215c05f505184e22da267fc43119fd34fe2928d3f0b05413e18d8cca9d5b08cc7565011828e4042753c255085238dc753800ea09b0c6c65f4d618c66137c23a8d609ca313947284e7d87be39f2221c4431a153b1e27284291d8d35862148d60a08310a412d800f1a3a379a808c13f154d192626c86489f5f135c276851e9de3374c2a68cda9cfb0dcc6534a55885211d422348158aae39f22a9c5530436059a2b8c57120212046408848509222952408c81108f22052766cad515be3b345e849a58a9e152c23689a51f89134e0a88fae83331334269819902cd37861298c1695ab37847788ad49ed30c1c18680349eb730ac66e4bdd84b62f72701c39f0aea3da26c6c4e11b19233e2448948918b3d6c52c848914c1205e4629041119d203e40b848d1c06125c407504b8b2e2ea21f2c983131a0f944bb4433867a10ca574c011002e2ba24dcc013137114ce2778532a093076c5d34935846a24d2823c8f512f207ec3ee461d845623bc30e87d4a08b23ec4cb81fb0fc540f63b3878903f61e922ffc373070a1ffa0efc5ff03bd39a60fd8900962739a4019903c81fb389c35e8686809703f40254a418e7e080c4544a1f94820fa450f407780ee01cc5404a8b962601f454550439c8e292a10bc0d7042e02824e3c9a904aa271a820c3ef118d375e6eb8c2486cb0c9c1b249bd98a6071412147ad937a0f7c1ee87aca07f0fdc1e5503d80920c5281dc54b0a9e11a281cd039139a13a4442503989ce139442d48d391a6221426e8a58a06f139c272883ca06b194c2094f9588f210a47ca5033854e1832352c37706420f9435250318ace0f9c2ce502f83e623ca604c6070c8a08442a18c08971312245c442c185821a5a816c3851ad1075e1f381d69d8b3b1444f502b89de135c6b2416182c21342814c48d0fc5375e7448dd6a04f141c30641d781260f540eb478f8f1e08d43c4502589121f1a160c62f1ad102ae7c886550ab2094417c83830ff6106c05582c08f0b0f5c3c24e878ab2156c44d47d18ab2156c3e8443d887a0f7c74350238efe1c4410187a4a043407c26f8ffea03f1fa445481ff0e7d40765248edf1499406e4ca84d9133d40067b6895a834f069c0d680348c6f18dc0e84fff91461ce40ff87e29fa708d46444fc9846a31722fbc56306420f942c185f706993dce2b390009e5f11d47ff4e2786e2389a519c1f314653c061eb8f009c1b15a47064ef184ea3f2270ac4dd1e5d37ee26f8f729b070e7c7cd4039887e00e2125c43f049505ee116817a96c70f7c5b1477582e21dd26bcc0cf1fa52b960088ae48b83164c2e04cbf8ab2360a3aacc670ea9316e26c8c5a944b13645124c8b8aaa35e20bdc4e702f52d8e1178cbe857b0f6415e4b2d8812322a4e0c3d113812c6e2468ef08b8b2c6c596800916c516ce26684d305d616ca064c7231309001e00380c90b8930a61e18c28976b066426481689767152470a4ad195a237ec13d827304da2b1a568cad117660a1c13f8ace97672ecc1468ac295a32b445da4e5187b2095c1c28e50856b0f5c4fa82b4848b104c12283baa0330c3c53c501787d238a280ac68b0c0a3e2a809c21b030140461f482351909403e2b0847709ce324a806c3e71c51402e27883c09a270c646898f1c81ff034c07f4e2787ae389a804c5750b150ade1eb82b6999715646654c6b98d6160a803c3d501260cb2616cc2b05852f562ab8479085213946168f948ca309945ea44fb8ca213ea7dec57b1f794016214847908ad18ae1c4862a95a32b445e6433b80b60cea801c8a9120207dc4d14a5d94ba297c27b8a6094bb13bc2788a5c9e1313647845001886213dc22c4c1581860304359417d8462006c1f08c1502f93ffe2148e6b1e86379a674c4df09de33a46d9490589a613340cc850e87830f0428f408189e20202460c8c1120a1d241bf89dc877f0f4c1df4ffd808a041202fc57500bd3fee0e0822703a13fe60f58c7103d904ee0cd813a91c3238432e4c1d84660f8c60e4ff7846a20ea7fac32719b53fce1c1883e9fe319846f346e18dc221c2748c4e70cbe17e474884489fdf0f5c1c182551d7135ee213853b1af6133a7f6cfa10a9a33927f5cfd908d13fa60ad88ca9fbf095412989ac9e7f0f6479f4c0d879e))) (q (q (ReplayFast.packedGroup 6 0x41a47078de5210d3fa62bf90451bca1f6a7ead06d0c493d762bf810d16b2411272cc5290aca07f42bf855517fa07dc35c84c50efe160c34b8f5d103639640888dac9cb307f45ac4529840a3af42b281fd0afe35fc7ea81fb03ee3fa42c186970cbe14a472c90951bfe137484c811502361f2284cd097103542560d481150fb514a62b28d7f03f615fc29488eb2129425e08884c49fd315fc35c81130fc139662b2857f212e37fc26c8fe91cb1425e6ec8962a12b16440fe8023032604543ea45299afe15947ea85289aff2ff42bf8d7f1d761ae26bfc1fd0aca160c6bf86969eef045c2624d7f8c8a35fc508ccf3142135fe0fb857f19e63aec44f90011afe2272294c1fd16b215fc7f48dd0840b14a439385291eee08143e945299eee14a23eac7e10fb61f243ea82291bfd22ce17c88b2a12715543b387e11eba1f22848c0cf00cd14a60fd8528a11f137426b884ca0df13746ff4faf85fe3eba101c7190406206a494ce0f165a3e443ce483d907a08a44944f77822634627aec4dd1f6d222621488889c9f393c4c34c75806631d20c9cf771ce9063e0c781928b57156c2d54e91874641ba6c0c3851b01204658d88108bef0de42fb4e73845a3a4261fc379187d295626f8a5495d3004c5744245879e0912661c3d719850ad61c282b49a7b0f6c69e4c6989ee31a25f6c14b17d9060e26b8e72807f00fc0c14f5789ca3d5a474c55b11d137a66ed899c90bf137c7ae435f90be0d7a67fc56d19fd127624e8de8998f08b4413485f998e0e3c42f4f9f8b263e7c29e8d2aa11b1c441188718a1171e241188826a00f23bc115878887270e4c8035087907e08c43ca4fbb84a63eea842ce8b08e11d0e12a82530e8541b66798f28a0d70d6c2738082a0d32ff4649500786fa1cca7e6c98d1f8f0f5c4b447bb879e0f6c3dd4de39816378a3cbc3df0f2d3f061ad906c9f1f1f3c11687c886270c4c2864f539ea622923d4c7a911353dde011877490c7164c4314edb9db622a279bc92f044e228a6e8c0231ba11fbe2778e0c8fdb1fbc3fc83d90fd93cc619083ef200d39a673487e89e17016c7e348c7870a0dcc4634497892e1dc277acf370f391436170850c81af035c3504a179dc6285a04fc09f1e160f2c2a88ef49e17027c1e64ef9930e0f5c4b14e0fa10e1e72705d0830ecd376e47e81f71149363e1f18caa977323bc11488268eeb383c3ba881a90671e241ef88f290632ee441884d910652ee626e84e712412cb67848e5913252b3e0fd87d493e33cc483489f08edb1db47e687f8892f08b4118877c890319bc43d41fd959e2cb408a8481092e07f43f24b2d891a07f47054acf890207f445281fd090232347854493909a08b445441fd959e07f4845849303fa15fc6469002959f123483581fd83fa32348428f7703f921ce5dc8ddb15860a0456741fd857e1694439848d191a07f40118b2d091a32341ad8c551f1e211c4c9898712e224bc6448c951df121ce2d288731f8212346c741fd83fa23ea7e0cb2d18aa3f02843c231108d3f06646848d0aaa314c1ad8fc0a0f3157c2cd4b2da10e41e4596908b892e124c08a87e8a1130f8c1788424a10f41e4646857f0926400a665c3df19954216088811b020d1db61ef83d70ed9420e11887c8a0ff07dc3bf5079857e2cb231bc22f0c6d07f60fe87389fd337746d64f8f991a23ea610cc2111452cb65968f7790e61234646857f1bbb04348224dad83ee228a6c7cc8d11f607f483c4b2d90e6314c249848d132a123459688471b5a12344c9848d0b4a24bc6c78986965b323424688fa90e71234646886e8f632cb43d883d110e536f611387d493ef2f6c05f47858f0a1e041ed88b8937f153c7fc451d87b61472260c15b1fd236f426049ad92620f1a4d4c9a9137e0f744f9485390a627dc1ec89ac90a70f5c4294c8d9bba045c6464ec987c63e3a6eec4971bba124c3f447f590160f5c3fe4313805600cc18945ff8bfe1fd269ccd391eed392e764889a9c6b355471a84ce82d305a40c68e4a9fab3f544b7837312c13776646811720fe3772840cc6d1311377624b8ddca0ff0afc6464103805a00c40814d719ae21cea705c481132137464238229125d27ae1e783d713d526a61eb83d91351332e117805b199505ce18d83e907ae212c0b9805d1ba13236240848d191a2642681c1631c1520e6681822b046220e283ecc8520fa285e50b8a2aa0fb3b8c64243fd864e0ff283dc16709a141de68484668ea71d4c10188168fdf0f5c1ee87ee8e0f00a43834e839d061ada83ac08503d91fd63fa83790ff1090611f8241006940a620280d907993fae2a6833e9ca30724728821e991b32347f540f581ea02327f5c497205132367f58c8d20ee41d283cc48d0e7141de098847300ca140e4848d951aae40ec2818c9d010d32367f585a519192ffe5ff808ca0eb044c2468a2c991b1234646847312c641ce7f383409f83261c4b889930f3a211c6448e591f813236246813108e632323c2c3df0f0932364c38c8d12e141c606f8034a0df03e4047444187be11027f5c48d20d5323618d83e906f215ec646854f1fb207b4119805d1f4d32362af857b136e11a412c84eb069a32346ea4441863611020bec4e902f907a61f7832103d207b4119805d1095064e2bd819103263faa28ec3e90aaa147279bc22f1145147679b851d0c49) (ReplayFast.packedGroup 6 0xbc01481b695472afc1388ba294b72d0c5a7851b169129162788a449397059c17340df8a96154406f905a9107159c80548599d260f2242ac85909c6138426f885490b3216444184e91395216627284e710b120c627184e714b50a46442848911190a36146813f15450a361488831050e0a345c24831956609fc5574291954a2ad2145cba905062e72142c3b715b109e65668aa905220a141458ac684df09bc6da827910612ac656f8ab104e20a0c5d04adf97362ae413b8b9884bf0a0c13b8b828343097c0d04acd95522b34143827f15bd2b36566828d178506860d08034970f2ad45c7827717192dae6618d7495b7095445f4aa995522b6c140828315c12b6e56d828917cd2d9e27e8c811ab63c9a5a6c26110e52ac655d826b15792a4682985be951f30ac6a48cdc951b077445bca8d116e2a44547491b91d604fc48d8ab1112609ac557437f969a0dfa553cc2b1f0e1352551caa3154e0a1c5b44aa3851a09fc55142e785ce133a564cacb1bea2b4a554cbc7177e0a3c5644aa5970e2e3a48fc91f027e050c55a491f9552051c5ad48eb91d6247a515c22b1e6126ae5e38ae104de0a0c7cc8be692870c3c7c18e8e923f2a9c551826b1549246e0a188eb91d60a0c13b8b6691d741445b548c7955e09ac558487390e63b3245bc28304e22cca419c2ff0fa920c66da8dde8eb713bc1e0437f86fe0e441bb875a86ff1d841bf8a1a8f7b0f7c1e887bc903b36441768404901b0be44ec47d592861492231c55708c51f3e12a89ab1c6d111e2ac86890cc60954223853f1a151e5e17f8d3c8b0b161452a4783891620321b2c57d073a01941b24781813a40fc07dc0fb01751dae3b5878307a21e023b5c3df07aa22da3b4c76b07a21da23cac79507aa257a2b2c79712b915862fa891f10390ad62b0856312e508166de87ce83fb158c1bc8c92821b043447f810d0aca07f4102883283fb043415a87d503fa20c4102811b21163c5c6458565021a0e244794831821a0ad42b281fd0afe20c44588f1703520e2464542b58b4a0ad2102c2b51d7a0812458ccc7111d20c646387d5856a1f54102810d1f463af441947d5821a23ec0fe89b1056a08143ea810d1d7a22c23eac5650afe06a4437878d8abe3ee22b2c2051f460ad62bf82b5023e3dda24ec78d07aa246a15ac2b5021a12742b284db87ae23e224ecebb09b50ad615a811f0939159608688f2893b043424e81fd0aca26c447d456591e623e41c28f9f11f5127615a810d040a07f42aa8c5519aa2fec2c18f5d0d2e20c431287d521150ad608681fd056a15945158d11118e127426e8826893b15fc2628c930ac212746ed4565856a07f42bf855510de06a4231857f056a06a4515886f03fa3e7a15aca110569136e2bf86b9071e04340fe8d770cbe376447d42b58aca0ad408f857f0d720f647b642b5821a23e45ef88eb021a07f447888f304a223c447984db05693446463819297bf07f44758ebb17bd33562b1857f21292f7e2bf86b91eda136c1c78c8a91d71594086857f17be23ac3ea4bdfa116046c494c88f045e1e22483c9071ef522c662990068fab008c5dc4565821a08140fe88f111f623e46c088f318aa23d45ef83791f75045611a8790821b045408681131a2114a61f18424822b3354086c529040a15fc2aa88b118aa043408a8dad03f6421c2b287c9207a2b3c1ef8d4e8acb044c4584115840a3af4086857f040a22c4494811501e2423c2948c5318aa15940fe87d4925304341028529116231542b28d4b1ba236b42d281fb210e3ee44ca89290d6e3f026e8cd4b021a2cb4102852918aa07f46d68565107210f42bf8919192536b662988b09a97081475e820503fa15942948c55021a2cb42bf89190b062d6477c86971ba2352a086c8b1023622c42bf8ddd040a22c42948c5502191e661ef8798821b04342b28fb8821b07ec0864d7f9e721a22458c5290aca08140fe857f1afe36b484788b11cea31540fb81a90efe0f7c1c48c92916335fc2948565040a07f42bf8c55116208142948c551afe36b4847856503fa15fc0c986b91bfe06a2458c39d200606a44588eaa9b5b231c2948565040a15fc62a8fe89163135c4584d7f8a5208140fe8dad18aa35fc2d28e750aca15fc0fb86b9035241bc40d4d7f9afe15fc0784dad8afe425c6bfc1fd040a14a462a85a50aca28ac5ac8dac8fb307ec3ec48b18d2a301434e85af09de22c4844851e821b04343ed4a2b8afe1ae41c281a88fab07ec3ea48b9992622e44a583d912c1231e0888106917315543128dff07ba25423dfca2b07aa1efa324c8c7116a0de445c45298aca07f42bf85291afe19248368e0f1cb207ec83487e9208e40f43ed84d707be0dcc649811b210541a632481151c1d1e661e887989cb33e8c1024e0fa0da192429481fd1c1e041c2b2857f03ee06a4801877f113a135c1ef83731926044473a4e0f840a3e8c6bf46498a5215940fe857f1cb241a43248971208a1e744b1837307be41b44ca84d7192604347074649a0d239642b281fd0afe424c32486970b060dcc84ac113208d424e0fd908782261f6a836c5a51afd41a672c8d7f1bc608127f4cdad1f7206a272ccdad03ee22742b281fd06fa2d626f2c42b18f135fe294856503fa39640fd8d7f1bca2ff42c18697023604548494de5887a2ff40fe85830d2e197c7f4810d165a)) (q (ReplayFast.packedGroup 6 0x191431787af014e39241fa84968e371dac100876887c3155c417871a86e7024c4e0402180420f84679837287c3314c0834373821a00842af83e10afe044c0d4878f2006137c1b986b90d5e39d46ff4373822615fc3c7900309be06a408680210abe0f8467c8ea70d5e0dcc73a8d7519261a5c1ef907f1072209a3c7c57f022606a41f0810d054e008464086af1bd239d42d286b913660e141eb81f7201e206a3bec13f186d1c6e089855f1aea324c34b8ddf0f361df47db8818804333cc08680210abe0f842bf878f022640f47348d5b0c3a0f7c26f8c9306e6411c67c83270e3635f466d478f821a00842af83e10afe400c71281a909be37fc35c8cf91d4e0dcc415878f191520e632f83df0efa373c41ac3311ce520be26f8834804300844178119020d20be1f0810d0b4a15fc08986b9105e07dc44a823510560db41c28cfb035120be2bf83e1022600842d286b9105a06a408682a70b4a0c943c581b119ca2ff438380d9012235d4358869709a2181c0ab888f119623ba416c3851aea1a5c2fc8e25111e23bc3c4805b03820742010c10d07c20a9c640857f107220bc089903d0b4a00840fd8acf1c761f943f0882d0f9100862bf882f0226169481e802107b623e2010c82f0226209c27383e1021a20e41538c810aae1a243318020905f20e408683e1054e32042bf8de90b4a1ae44d981f7112a1dfc417881a9367157c2bf882709ce37fc0d489b307b61e224d9cf1f201d20be11a882d87b6139c58a482b98de26cc35941a58aae23dc48088ef0f12137c0d2402191fa209c01087d28fb322544508c09113d1efe47b87bf0f1116ae21485aa8a5b058c68f8cb9044214b4809478b854e0c9c2f58cdb01b20586162852b02c23da23b8c299195d1abe1538fdb1e561534357449d893a0f6c1e7878a814f1dc4417882b105a0e1481689c1014e33f23dcc1c71972058c6cc43e187c21ee408987d911e132ee12a8dac87c312343dc81190afe1ee42728113207a0f8465d8f61185e0db412b83431ab532ee2bf903d211607ec84147b99eda123465d810707c23afc08787b89d7f13941298c2e9d570bc442f4cbb99761dfa160c2c11ae9327677788a08c5718ac72e408980ca2424671808903363272753c89d03ee23d2749c02f032e2e9a72fd05f099d20a612a85b0869339ac1a48de68ddb139c27286ed105111062ac844082e715a40b9451d8ad21472260c4dd0981134e26984b48c0713843014c798aae31e2055c3dd015518de1ef86369373122475346af8d5e07960f28d4c818b03144dc4e5b855a256a634c569202d208e2b38c688f37208c3cd4d8d82ae05ea095c4e51f2a04aa3e0c4f11b1904ae1ec838f1e7e0be412987c107ce0fa415d812b052539661c78f3e8b630e242d84e4787ba0e2412885549c833afc45348b98abe160c45c86969c4313ac78a49f58fca0804452490f921e22a22aac5550c4a1a5c4fa858281bf38d47528d950f9a037c6648ba69c1f080440d4e019cba0dcc73849a7864a0282191c323073215f403289a6995332a47fc4df581ba38026efc22f045a1dc2411c231045e208a050c0a110b137760478287011537461538dd3120a36f617082c49043016c4104db58712356a2e9c5d3017d0b9e6aa82e69b5b0e246f9482989ca139c41449d586f627526adc7db03f623ca69ecd3d0fd531ae2b18c6a9a9f10ec7da4d2f891e34ba69ecd3d13452fbe152803485a70b4c5f74d4b823612d2504c2ff141134f60d1884e9a3b044c09b4d118a9a13323fbc2571d8d1efe47a8f1311dd1da63b483d507be1fda3ddc7bb0f7d33be244844699bb3c4c4c248c785fe3032449c1511f7d097e449825f118d335671084d91cb51f1650583df0f89331e78783388f2f0e443cb4cc39dae327405d4ca1833e28ba608c55912c52fee1e480dd10b128762b485671439173e2ab85ce97cf0fbc456412d825a272a5efca23140e0dbc5244bad88f229225d3c6b1099d28be76b8a2f07912e661668f49186d2e3e29d81f0971b10a422c4b8585da241249fcc8d191515861788560906b139c41a493b927e0f5c49d492b925a0f5c4954b439686138c27389949687213426f8846962b070c2b585570b2a32146c5860b07c60c646778f8a9547055c0488fec95370c9c7d84a818aae3eb24d9c3e309d63bc248ac3dd1e05092610e8fcf049122364d983dd13c922160248ca1122a06da418c831111a137c4424445867e327c2a48c1080ff2d0c427407d80fa2a0403f8b1480fb01f403d8a9a850f033c037427b8e0e1112136c27b04da2a8a13dcb99157209ec5ce426d850e09b455d4ad995b2113a5c1c6ab0589040e0818e8e969f3bcc16342739df62d3c5cd827317312d3e136827f17412d2603780869517122423c876280ef01dc5454b43845224da56fca0d07a228f222bc0331dc9112621484571a3a1122522cac707ae410c7238a44958f390472f4a8d9e861e42500c38312c51fee2518e64853f1a243fd829f1a1527be2d085b891d72a3447549cd95822eb413b8ba68f7b137c27289d88f6b2b1c4e68a008f1f1e3c1ef8d2c8f331ef44f783d50f691e563cc879495b335044624acd942e1a6a4e6c25104aa2732563c25304aa26ba559c42903e10a2e1458abe83e3155c0f84aaf84c6309c699803320f52aa62508f270876320427e8f10954b) (ReplayFast.packedGroup 6 0x6b40f087fd041e397415a83650eba39d43ca862b09ce38623aec2b503ae078215ac1ad03c21ff41078e5d191a15fc45e838507ae0ad473a88190c550ad60d681e10ffa083c72e857f117a0f5c1c282b5191a18ac2738f610eea08b40e487af1aea218c44f462b9c1e1f22107c1e11fc6083c0f087fd087a06b4646875d076718ac1d9420f83c206b43fe8c8d03ae1d74107858f0c57139c41f856184aa35dc199c65f0c5e1efc19941d7873a075a107c1e1035a1ff4646875d041e0ece6458ccd0f51084677e8560841f06b4775859300ca32346ba86970d2a197c3038c050f3604c46ca867712123a141198c47125606f435990790422083c1f184eb01220ecc0ad8d0f099e260215ac1e10ffa15fc15a862b1cb50ad60f08fe3035a40dc0f087fd0eba20b40d69037191a157c64587750cee04c415a482d991a164c45c47fd87323e6a2fbc7db1c163e443b341e1838a17dc0d68c8d03c239c47008e5d0ac620bc4168c8d1cba158c2c186970cbe1ff2417c5830d2e197c1008f8f0f92139c6e78e730662324a416c4e7103520662738f608fb335442c142b58b061a5c32f8d231ea625946ff898883c317dc0d68c8d067a078415a85830d2e197c31787d90f371e6c3fec255089d07862fb81e1026206b4646833d1aea1a5c31787d90cbe113c12a855f191a0cf46ba8695180a15ec4ae8b5912ce353c2758f8d1baa41e44af83e304660a9c4d647d98b1e139c41f8e3710811ebe05780388f3727b44b2476b87ae111a2fbc5f7035a1e122fbc79b0b4a1ebc0d68c8d0bee1ebc15a8c8d17fa160c34b81ad0ed639d42ab8fd48f5f1e6c0d6876b1cea32342ab857b026212847a583431f4633cc1b68d750d2e3c24416479b9f462ff40d6876b1cea323421f8cf316863ca47b0476b835a10fc090876b0b4a2ff40d68c8d07f20ad42c186970cbe1e6c2fbc4e7109221042fb88448f37348c7a989891ec233cc1e7897e8bef096c2fb8cf310851e1621f81208ed73a4476744d389423d2a0f0c1e1191a06b481b876a83c33e8c0e281ad03c232345fe84d3056a40dc41744d3835a10fc09083f9894241ca0f0c785191a06b41fc8bfd0af615fc21f812119e604c405e8857004616b46ab843b046608640f08fe7154e3a7426943f99cea0fe23c2c1ad087e215464682b517fa20ba3b6c253138d06b60e281ac8ca331d474745b184aa1ff225dc3530647048c25d41ad835a15fc0878ea084b30e3c64e41ad9032323408781ad0f5e0e741ca8e5d071209545e341ad86461694087857f035a20647388563191a22f41bc83e90b06301c359869509d608cc31c8d1304b20d0472e4259991a158c2c186950c7215ec18d8ed518d6096402e90768647043c7388563191a3b3c1be8fa31cba09542d8858f182d075e07c8f6a835b075c7f181d70b4a075c75e82b503ae2064646810f1ce20df42c186970cbe18bc4fa842904b6381c0d68e5d04aa39f20d6c3a30ca1012e18581ad0095075e0eb8c8d0afe043c45e8c551cba0e143ec40d399a60e6419180d31ed5075e646810f0eda1e140eb879a8edb043c3c28c8d0afe22f47388379056a160c34b862f0eda38dc72e4785991a043c2bf88bd1ce20de415a8784905f160c34b865f1a4637844aa482d9e52189240cc10f103210fc2d2857f096920660e2810f0afe3a843d7c10f191a1ebc62a857f117a39743ae87d984aa35d434b865f0c5e3c043dfc53f08951ebe0878c8d0f5e15fc73888bd1cba0f5c41447af821e32342bf8e71117a2ff42b187858b060fa434a86b30c7208cc689834083af075c2bf88bd16d639723b6c76d04021e123cdc57f1cb622f46c08e5c8f27367414b478f996a169a3b5c33d1aea1a5c32f844f034f0954129894a81a3018c06881e6806b353c2838505015a00d40d3804a833f00cc0cf88de8ed310fc26f901a87f30fe43c98bfd1ec119261ee8960869319a435b83488c430a8c01a461d8f4625dc785896887f3137c27289588137026c1fc905e8bff2e14266456192be0f3c4b040af99ce1534057452d89d6310224ec5ef1dba07c2247c4ef1a1a1d6c2b086b687eb0a946de43e185b63a3a0ebc5ff040219220d2c4cf099a057c5f740af854e374c70b809d013e188204dc2a71ba6026c82f890481370a9c04d83ca814f36940514021891a15fc2ab8021014e044c81e8c53015e18740fd8acf1c761f7c83081d709be1f842d28e68815f00840538c530226123c2bf903d0abe401c057849d034a31545fc8c9309ce046441341a59ab606941c288f8834b35d434b864511ee23bc1b988f8815f029c089848f1bc600840578db51ae902be34b85a518a60692053c10d004215fc39180af0d720f9c1e780a703ee1dfc3ec838f1aea301c359869709d608cc1fa8d1f1035029e01087230afe02bc35c83cf07ce041c08680a70ed20e3c60386b30a5a13ac1198d1f07c114b6010857f015e1ae405387690e460f3c1f3810d1aea1acc34b82330a5a1e241fa88268ed334641c78d750d2e191462a87be814f0084391857f015e1ae41f3810d03520e146278d750d660a6405382331e5620b2057c769015e0df475340af872a02bc3b4c0210e46041c6ba86970ed207dc3bf83d507ea043c40d476980421da43b5892919151dae39183d50f111da62bf84df0b4a400a24bc4e703e1029e34f86590d2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac0ea8555007e226c41f848900c100fe09e84df0a821974332865f180a196433f82070db6257436c860109120bfc1f4856907d63224292803f0831155625181c91f86221416445418aaa15043d845558912373c6d9800f10ca109c15381988a8312246e744cf8aae2f7c14f449d87523abc5e3448188d61a9c7de43bd87c636c21d9c557053d0e4e3418cfe8703044c1ba81859dc2226a061c13d0dd6262401dc4890b260bfc15b832b17120e0c30a86550cfe0b6414b841b0a4a001401d80c303090dd61cf88930ced0a4617c88be842f164c3e741a78262044c73083931db504261c1831b07d2318a07bc10f025600e4084843f034e0a4409182170226048c1ba82b501ed083e2398fbf1c1103de21f80f70226224c107437590a630dc4d44291887e069c148806512122ecc7af8e891f510cbe17f83e91bf50a46187826515a1069e1878f9b1ede1ed475780e1177d042601c8109026210fc09580f70226069c1cf8ef71f4a083a0d3c131024610fc09580f70226069c10bcfdf186e0cba0d3c36d056a0e0423c84891352288475a8a04821310fc0958039034e04241d482910aee085c187826510e5085e0aa818f036e00b41308a8482130c3c038813d03aa01946ca8909073e19dc62382170f6a03845988b69167604245bd429180720ea42518473034e1e9c0898e75087e04ac07b8c2f15660cba0d3c039034e05545528291075215dc1ba8393839241d405f4375992e079c04280be834f10fc09580f70072044c2398375073e128c0d38380871b07245cc4381856a113c32f867f0cba199c6178853135222243e0894c86eb10fc3da8ef71f4a30ba197c43f0ed90a466ca8677192d03d603180f480733e8c01c424b85fe217a0d5cc05090103865fa880d149d00e6087812b0522168401c824b18aa33cc4288f47022639d42ab843f01c2234c3458c05203a39d42ab8f47087e234c34886590d12198c42889a1109e22ac2c68d4106860db474f40e1852203840d583410a9215347338e2b174e1ac40b28bef099906ae14881ab01c10c5e273884e83570d042a682c90a5e14ac0d58167099d0bde66d8dd31f42339438380d90b6d0a4609580390522092c0898f291eea39d42ab843f1062382434486631a462672148ccfb074a169a125c3f90b4e08f61d28f6e841f10fc704820e81c33dd4070420f848e2acc10740e1887e04ac07b8039022608f46798c551e4239d42ab80e108f22aca070c0e1149108f6790843f01ee044c73a87fd19e621442ab83411fce11cc5c7823c848f155c1848fad110d091619288588073043c01c8f75087e04ac62a84df09ce1b8408985571062209443e83f907d20994443842904b633cc1ff8877163a073435240f790aa168481c40e1946e274c51182f9181900e601c84731f2604ac21f80f7048a0a4423c80e0848b092c2398f9302263e9462a8cf310a20914123424b88e63e4c44883f9175909162ab83cf1c921a2c32a864305ee0d0c1b68244848f11cc7c9848908f228f41fc8a3681ef00e42398f930256044c7d2855719e63d3c34582f70c8604ac2398f9319e63d3c62a8851017a02441de898481c30fe444340398496315467983ff048e00e407083410a9a3dd42d380bf059203dc29581a4848f33cc42b419f8aa215342a48131182621ac0cf82468613155c0308fad11cd092e095824a856b0f142498f5304b30bfc040424b98aa044c2ab8f751f4a33cc4288f4f03e230bc29d84290682083c11ec5511b7621aa107c25313a5080e2ab8c7c83c3155c24e41ad99e61f7a095c1c503c206b4646812b049639d411e8259072a392c10184e71102083a12cc57f20460f7c1ca8e4a847b07841258259072606b410184e7047909660f0857f0496408c1ef83d51c9633cc762424b83c206b464685570406139c12c8e4b04960ad41c6871d045a17bc0f88c2f0bf6150419781d0856b092c12c81ad191a0eca125c1e104b2392c125812b0afe0f741e8881f1d8a33e43c68e4084b3092c1ca812a80c3139c030424b835a078410184e7191a15fc12582b51c961d1412c871d113a38b41c042b5849607841c981ad0406323412c871d113a0e0434b9067112a072434c82b51d89092e09581e1062e392c1e88ec50afe0f7440f8745035a080c646855f1aea1a5c1ba824b0bea06b410184e7112a1554720842b02b6130c4e48299061229022aac65f035a080c2738c8d054e1e6c21d819886eb139c41a87d8862f07841c981e1035a080c6468d750d2e197c273857f1d4232341a08d230a9215446b881311d610ad66e18ead06e9092e1258dc3046620aa095c1e1025632741c781ad0406139c2bf902307b608f673a893e8257078464e857f035a32340ea812b1c962a746c083d7103e0ad43ba820309ce32743d7823d1d890ad60d681e10406139c646820e84b3139c1168f60847b157c6ba8c8b07ce1a7c114822d180e1acc61e83170cb21b3436582d90316010460a823c825737ac0f08c9d035a32342bf8259025639d481183db1032080a107c2550aa904ae0f08259193a06b4646857f1aea157c10184e70256392c6c08dff103e1dd411681c910c61ebc44f412b83c2327464682591aea1a5c34f86590d3a186415a820f0ea630f44998c8d193a184432f857f0256207a15ac1e1193a0f3c762820f83c215fc82e41e1838a) (ReplayFast.packedGroup 6 0x79451c87b681f3017406883df01f23af43db83df0466091c1b88569109631fc1f18d4d0f89091e3e383710a52212a07cc0851b961e92068c9bb0f5a022607c8dca800700042d2800280c710fc70487bd185d000e0018063025600042d1843f1c12044c12a80d1073a0d941038c2f19aa15042a88088840f0f444c240d184aa25e418d856906e2034461d83170c5a23b44a485ab14bd03464bc858f04aa0c6c2b480d11156350c103866911122512103c1c118f210a44ce40d191da25241038a5e80c700042d1803900c5000e00085a500023f8c2d18039022604ac2118003119e168c24488ed145207041b8856908823af43e34003825600042d18113115604ac01c8001084609542d18fe3087e000c66a8c2f01a228a44468061144d034621f8cd504aa0c6c2b489370aae07046f289a0800704ac01c80010006108c12a85a301a230bc26f89a281a304c40008fe30af6168c01c812b07be091c44687b701a200d2123c3dd07a2163c0008fe30af604c46a784eb04aa168c0958d430d6e15a42cd859904660f8c498898519b6256a001c0010b4a000a103c429038231e20cfc31b06e234aa001c0010b46044c09580031155014e0898ed0800704ac00085a3087e20c401c8071022604f40ea80531c1225ac001819f03af0954123419f86ca168c0eb8798800724dc68389790636070412a837118f210b421784290006221a029c12b0002168c7f18979025600e40008fe3053e168c4b5843f106201c409e81d5126e014c0e0856906360954244837118f2332c216842f00061dea029c1c1025600042d18fe3063615a4038813d0aae075412a848906e2379463c89151ada10b421780031086222c0cf885a80070c6c6e7865d0cca181431a85d1066e014c10386f500050a7e2d1896b087e20c42ab80c3145225242b4831b06e20a7c0e0891519962b7c2e089d90f8e29840cfc2a71886067c8138ab70616188201dc2550075112612a85fe87e311e4223431789be33ba184c2ff18d100fe26f82ff0826148c28f40018256044c01f85a100020a4e0878fa484073a0c7064001821e00020e6c47904aa2a02000c03f0b42000401e8203025606bc12a812b022616840e68479052621f42738308852711e42d0811302560c5c1a441cd8aae292444382550706139c14f41af87ae263a01ec065026212842814001800209541014001825600e401f85a1039a251c75781af089212744ce8429099e2eb450d8333063615a412d86150c7619a4625829505260d44802845b07e200f427c8000899f04ac01c803f0b4207344a381af0892267424e85ff12f1127677b83d70f1e2eb424e444989423f0a0e6c039007e0734101434987ae091a0e6c5a11d5e1444089812b06920e0422488db175a292450d887d063615b427381cc88933abc1eb84cf0891134e27383b2899f0f5c26784e70bfe1b82267c3d70765112644384e7099d0e062bd813109a50d26757843f11a60ecc3e183d70046236c50d8a4d0b1a2502101c039007e1684031c12b12d500fe01c812b007e018c101834904aa0e021c6c2550f510d2612a896a81ef07246d28dc880c700fc01c806301ee080c1a48255073e10fc10784df0aaa27cc2b384f1071a09ac224455592ca0bfc1c6c4f10ace137c6fd8c1d07810d2601f82550691069e4b0838d034e259220cc2ff072713c46b2438d871a10a41e7848905fe0cbc4ed82c71b4a0a644f18ac703050e3624489eb05fe0b1c6d2829914062b1c2158182869300e44b44203807e095401c803f00c6080c26f8489069227cc4ee825b0ada13c422443498692080a1bac4df0aae34a21a4c965065e257212cc3931f5d085e1f48f2e840709544b440f780c600fc01c80f6834f11d421484df03e103de09580c301ee095421f8e09025627e450382ff09be155c2788dfb1aca0f8c6d88f5881ef10fc70484ad1d5e0ea44d5406381ee15ec09885a71ee2128c08785551f123a147ec8063192e3f0a061c255141900fe01c81130b4e00fc0d3839f1ee23efc15a81710702080c0618a550cba30140a88bcb0f21080e08983751db5069e01f85930072169c07b8113034e080c15a8171042e030c214847514aa199432f863504b225bc1a48ca68187164406142178aee06141c689648407043c08985550ee9069e2c8896912ee069c5c88216834f15dc0d38f6e807f169c6c1803e80c324cc674403f807203dc2d3803f08320184101446fa08225ba007c4df0aae0f5c34885ef0c6a196c780853f0912003a101c03901ee169c01f84190226080c2378a19148e30ec2148479089511be01c85a7007e03dc20c8b91022600e42d3803f01ee1064101846f133517fe1c1856704b60fa4625446f87060ccc31d810912ed080e2c7820280c330c424480610cba199c1eb846f0852379c12d896e88df0f5c4c4444b8c66198c225420387ae286452388d91b0a11e418d856d039b11bc1018665039a18d419b4419821e10622dbcc2b058d10662518f6f06da3dc409885770226155c21f8555083203b414f83d70b6e122420c844f0cba19bc775892b20ca262a2dbc3d71276286452588d90b1b07042b485c0883310ec7c4403f807200fc20c454180ca375c72b8fa91a6617fa20cc96912c209644b2403f8072258401c80f70b4e043c01f406189be113a01fc9691ede0db47b880710226)) (q (ReplayFast.packedGroup 6 0x260c19382a719b60f8c66282c2848f25944b484f108523d5c4b0894b05fe06bc6fd8a9b0421090604081e585fe25820aac0250b4202b42bb8154835700942d080ad0b4600040d58c5f03ae079439f820784aa20540f4c3d70e6d07963a4874f05fe06bc0408dfb079e1d0c1f18ff50e8d075e4c487631516137c3a683830ed506ae2bb85a102ab04c47b784a3087626dc234835506ba141c0e481e70f9a055408781b6815b00942d180ad004a168401c800282b7112c6f940038652000421f83ab041e06ac0eb800302b5075e4c683d7039b11244bb41ab9312000c4cd415b84aa11ba056c0250b46009401c85a101f202b4044c5a102b602242ab81ab0ace25ec4c6896f09be13c45f341ab8b42056c23c808908520ffc2ab81af07ca260c0d58976835f11e42ab84df083106ae2bb825b06ee1a940de826503d205445ec4089835625ec4c6808912dd06ae1e7896d065e260a0adc98912fe155c4b9899b09be231a07cc96512d225741978960815b000401280390b42018c05680f9015a2f544a8895906ea253207cc5571312255427286890c4a18a432a84e505f2094c15d829903620f8c209837707221d62056c0ad08f203e41ec8f950cbe19fc3e0898c81f325444ac832f129902b64c483d912a9018e1928cdb0e0e10046214039894610ec4eb40258256009401c896b00c6169409589a3015a2684277812b1342268c26f855702b626141e880f90bdd056e21584df19460a6425e867301f3196c72140ad8256044c00080ad134503462ab83dd0fed02b626f855704aa1224056898507a230ba056cca319f20a6440f83dd0d09018e01285a50256018c40289a30072267426f896b12f209544448d430cd1018e09589a3007204c405689a1025600044b5897906361d147218a250cba0f4460289850ad2018c68640ad825602b44d14063846624c403140ad89be04ac0898001007225ac4bc831b0e8a095448a8d6d103e36944c24039804a0e5401285a5007203e4095897901a204ac4d180ad133903e600081c90af604c46f78db8807304ac4bc80250072267407c85a501a304ac4d0899d12f2268c28480d10256044c00088051346267427b8979004a10fc192815b103e0a8c256826717b9056e27b84291ead03e609580ad0b4a268a056c12b015a03464c2808987de0222056c001022613c421480ad1eae207a061c8e114a902b61928cdb07c6022612d8f2e80731694095800100722684215857b026225e42b48557134613bc044898507de0c842cc86b7068604a41b681bd03d10226000812b1342268c277813112f215a449b832500c608cc0b78a2f18b606440ad8181109d018e0f380d51fa20f2201cc57b026210ec4da8db8804b04ac000802500c600e40e4804b133a155c04489a109b206ac3454089822625ac025899d131e022427384e5109e207c6708cb90d5e024411989852062323c4e04089839a25aa01cc12b126e018c4b5804b004a26744c785570ace022401c89a109b213dc0568aed115a261414c8d8e807304ac000802500c6022401c899c815b0c741f385670aae37346b5820d1b1500e60898567126e25ac0258429164e00e45ea81cd04aa207c273884f0f16261418e8cbf038222aa044c99d12d6012c4c7844912f1018e6f5812b000200944c7897907d226741bf83ad04b609945e9905d07fd014e6798984804b04ac4c78557004a012c0298381134213642f7865b0c6204ac1c089a109b23fbc4b54053804a000409580399346012c5938052804b37ac01c8063070204ac08980011342136402585570bde196c31888ab004a1d847f7875080c7000401c83ad094204c4222402592d600944bc4039800204ac4d1837f0072012c029c31712d5012e0d7896a807300041d6857b026200d619f800f8aa23ac2001c255001d000600085a5025600042d1800300723f8c4b589a3091204ac2c985910f9e25e2001c0010b4a00042d18035087e382400180c3007204ac4b5805300c6012c0f281c902c632e47e7823f048202b46d0405392d6014c1ef80890f49030e00085a5006a000401c81130b4610fc704812b106225ac06181d680c710fc3da8062818704ac2d1896b07be3af43d24053840e25aa01ac0010b4a000c0e480530b5a08fc119857b0262399c0008fe30b4600e4089812b0aae10fc06880f9048e012c01a80ad19aa3af42f78631018638dc46640c3887e33542ab85ef0c620794462902500b60a7c06182c3053214ca14fc339198e0c6431041e5887e33540f242478002168c09587bd087e00e43da81c90af604c473385ad046608fc06880f90aae30bc23986890cc62b6421d8fdb185626da07cc58f07be03e401a8ebd0f8e1f1481287b70ad2123a07cc9bb0f5a02743c08ce10bc630ac84240d18aae28344f2856909be03446ae84eb09de3cb450540d18912137c4f2856901a200d42478a0a81a326bc4dd87ad05f602743ad8ce11415014e00085a5000616b411f82330af6399c00085a3007204ac21f883112d6034402981e501f202b412a843f1062155c2f786310bf6142c1d9805b06da173c812853b05aa109207cc43f1062155c2f786310bf61ed4285805b01f1079612a8c2e81a304ac01c80010b4615ec7f18131000616b44b58d57047e399c0e483df01a203e675e902481a3034405683d107be261407c83190636) (ReplayFast.packedGroup 6 0xc6c2b483e900e5001e2d1800680c3226c0ff8730800f07142d08089000e060c030821112c20f744a8898d1b4a122c0ac898a80c300043fa87f90fda0f4440187f91b4a122412a80611011060e7ba8089000209120acceab059102262d0808881a306143ef4089800e0f5c1ec857701a2162c239808912d2084417f894b12d236944b3842b09de05640c140899eea0222068c007000202241d2839f06720f5c4b482ff12ba122c2c7857707d215a40798c4109d603444b38fab0c1a16246158dc481a3001c0008089074a0e7c19c83d712d200ec2c981a71351022600383d70aee0004044858b203e11cc068834306a9061644f81ff0e6903461a187da8113001c1eb800101a21f6c44d81ff01110346000901f06da001c1e783d90b1e164c1cb81850922092c44e889f1132018c06888a6830b000400383cf035900fe11f8766800f0714003403b89be0c0a003c5a1000e360c01f400786fe0bd400081cd040e114c01d8491030a0e0c129897704aa0c6c71b819f1c4e2b6c101856907d218b435e830105e618e4644834f0de6062c27d800684a70e0c1294185807612444ae896906ee155c26f82ff0ad20fa462080f30d3613ac4b38f2d030900ee0b8800106660e0c01d87e8866700043ed403b89be095417f8317117e1b1c01d41cd86fe00040e68207931a137c19941cd887e0004257837f040e12442bb858b06da0cdc12981cd13350cde1bf896900020dfc10384df06062592103c2070ff2201c3ff89b91015081e3ed838d040e0cda1c6c5b1100217fc409433789be0cda1bfcf75007f071401f407380e601ec03a8d971a4101ce18d841518c2195c03983f286eb3bfc03d904e8607122c2788e330d021df4290403f8b4200fc0008245203e0c0c248835585460d54129889a86ab07fc129873086070c0c122424184aa0cac12042979a1614fc6b1425384aa0cac17f82418c2a2fb414b403f807e046417a420b8c4a1adc3ee86870fc900fe2d0803e8333269c0178a2f033100fe17a8001203e10fc810824506ea00fc62f81558e3e07fc120403f85ea0d540008245087e408480f837518be1244000901f087e4084122837f007e07240aa889d05fe15a41f48c6901e608cc65c88a682ab07fc0aa873319720bfc1198c68807f17940ff82ff113a2254634856907d2082c0798413007e2a0c453865509d6227c21d865f1ba6113c129889886ff000480f843f204209142ab824b113a0bfc33d424b83fe092a1bac001048e00041ba81c918be1f740ad82ff0fce340c63443758002155c62f835d840a1a4432c87dd05fe3d9a1aac577000210fc257858b072e000480f8207087e4084122835506ba0d9639d81ff11490d7669184f10cbe19fc7604355840e0cda19cc7db07ae1f8219bc7dd0fc21fa43f28d1b0d0d0cce199849112c21f3c4b743338ff21ffc40584890f9d0cbe12a87da86530ddc4204323874a33ea09aceb118e204d40f5802f00d10c0e38a87db0fd20a7e12a832b0912185432a829e85eb071414942d58e7e1c64388908d092a0bfc0d183db1a010b367e587e10fd2091c3b383db1ced0aee72a881a856b08cc19142a387220e0c398429380021e12125c2ff0aae1ccc0aa83e9181a180c39a80630e5d091e1c88714848b1f8445081ff0e6d09061bb8732847f1c440ff877e840f10fc3c141e9969e0c3a0f2c5670ad227820ebc4eb2065066609a81e680072a347b940018256044c00180010b420a4a000c003022604ac00082928313089c45540018b4600020adc489049504b62bb81311ede128c0f38fd91f7a11a41ae8d9100d10006087800081ab317c44e40438b2211d469184f1059a30dc32e865f0312301433f8e6b0a3e14841f680428003000c00081130eea064c24981c901aa08cc0968113078a164423a82ff110503560898775039215dc2d6821f03d6035415a8c5f071904b67a981311ede00e46ab843b06ad02b621d819906d235ca013c2a5060a0b12007c5a10a9a04b40074025949e0f3c51e4003804a02b4001815b03ca168c1a285a103ae1da40f482070912155c013896504820e4c2f7842904d63fc2103c769131a25a44cd838707e107a60128c5f0005075e01280030b461684056815b03ca000462f81d703d2081c0d7874883d31d3c3b28a8b08c507962d185a11ede0db41cb876903ca0c5c24485571afe259a0f2c7690aae17bc32d86910c6a25a47f7898c82b70094056800302b6168c1a285a103d2317c5228211064e3f342448211004e25944b381e5085237ec764818283d3168c62f80010111056e2d185a102623dbc251839703d2084421e815b07fa0d7424041e9826216b46ab823f06ba11ac69c8a931d1632b41618434811307a43984003804a168c0128245000602242519072848b0094679800281f304c40ad80d517f6003e2bb800e8007168400083ab1ede000c07c41ab81aa37d412240d18b1e03420adc1311aae33b40f38bb3194240ea0aac73d0e6e1ccc24480d187d20bfc2b480f281970bfc3c940ad804a168405685a3068a06ac0aa8c5f048e0344013c4df04aa12241c58d6d02b610a452a865d0cca3014333861b0cb20a7c2b384f101021e44735845905ea0c0c37386e501960624013429f87160bfc1eb879282b726241eb831681a326344cd842908f209541c580d107ae0ccc0ad89590caa))) (q (q (ReplayFast.packedGroup 6 0xb8c2d94049800201844c385a10002018c2c783d713be27fc2b483e900920bfc4fd80a189e2170a031c5a1000201244ca800100c6138c430887f01fa21b2031c0011842018a024c5a109463f0c0c781b7005a01245a6406380c6022417f869b07d225c2031c3831c7d01867ba800e807f3084566403587fe156c40b8a7c801f000401a8fff001e317c73d824500c20f5c0aa82a302a6168480f803f0326018c049c49508fe1f92031c2ff09c6018a01fc06107ae05542d0901f05fe054c27180011ffe15dc21c80931b6e00fc068858b07ce11cc3ea869b03463e3a049c0011ffe01841eb815303921dd421c8155203e0bfc271845108e6018e504805987261f9201fc57701ee0d5c0f6819b05cd003e01a815300023ffc2d0901f048a003c2bb803f075605542c5847300b2064c011806307ae018603087da80b315dc1d5858b093610e454780590392272c015803300d30c5456840638256138c504835c80b315dc09a403f800200d47ff8e7b006a15dc4da8134806b045c01a4039a11e3d9201ac5a1001e00046108b43130e00d47b7836d00720e5c0448ef91d66024a01cc4a30002168401c80f912e204b450b8f330ad208cc642855b114500d600085a1132a261c5a18c21006a022477c8059114600fc207899108fe0e4a02ccef900d2261a01acc5f006900fe2ad86250d6e39ac4c84035800216845a18c21006a3be44ca898700b2228a01ac0010b4226544c38b431842228c01f803500b3156c4c88d2912e100fe01f847f132100fe4c8897104b2264a01ac001130e0f64799806312a5003e0078e7b001e040401f8245131212a44c684f108fe00d42848b55164a01ec39b403f9cea028401f901f07b6054c271805918be05541518e77059a03a416a41558ab201843e8415385761f2202cc0a1007e0f6c80f8e7502a601647c08e8701d234a439d40598142407c0a981b5007e0f6c73a810111820eac58b8a6d168a01640d1820a82a715dc0a981ab064a05544df8f1882a704ac01f83db1cea0404068815307ce3f2c15d8365090a068c419415583560c940cc415381a20ffc1f38a6f1ec504ae0aa82468143045c007403589522fda007ce7500022d0c7ff8987001e00047ff8f6f06da261c0c18e4f006a0e5c0448092806b00047ff8f6f06da128c4c381831c9e040407c83ff142e29bc6c4400f8002060c5a18e4f1cea003c01a8c5f00d302245008092806b000472780690002060c727810104ca02842bb800102c20db401a8e508143156c53488dd04b62322007c0011686393c73a800f18be27c4044809307061ecc49c89ff0f2e1d2a049ce771329003e0008e4f1cea003c5a18069800227c404488c102c1003e5a180011c9e39d4451855b030605841b6800f006b08cc67d8092801f000473a8e4f1146156c0c1816106da3efc0078153154a39ba007c577000239d472788a30ab6060c0b0836d006a000473a8e4f1146156c0c1816106da083c31286690202048c00780690b7202845298f7314ad02862848a5b081a0bfc62b4069800201a403c8f1d014204aa007c00f067d060e1ed879c82c3362473b8a1e82571c8438987570e5a1d7c2ad8a2a81ef15dc1ab81ea8127287483e40898ab2156c45d4053926e38544d04001838a0002003c50914ba2e5a000c12b000e22ac04480011d7a014a000c001000e014c21f80930b4a203a049c0530b4a04ac00387a51d46268c26f809312d6016c1ef81e08127014c7d1808880a7014c0038001025612443f54053800e04ac4558001000e22f410180890256024c07b848300a607240c18c050c8619bc0b08e6d0afa19dc6718e67033608cc0cf898507ce167429e8d9f05320a6c72d8f690589067e04e82230ee217aa0c1c65d1bb105860e48007025630143218c890466087c6e1809119322612029c001000e22f40958ed3090626c41e78053009503de049800700020a4c45e8203011204ac07b81c91fca338465c8091013a08cc4c283cf0b3e070473640f7812600040038203011204ac769816118aa03dc72d8ef7030625aa07bc06501ee1f34661819b1d0a3a4a07bc06501ee33aa0b0c007000239b40958ed3012622f40b084e51cb6067c4b582c905e22b6a0cfc0bd039a0d020b0c007025605844b5804b0f9d05860008007117a0fa41498203011204ac0cf83d9079e396c4c282a7165e05820cfc5690aae321431282330c760d042268d12812700040038203052622f40958ea30f4a0f6c049819f039204ac00080070f4a3a8c0448fe5197206b40e0cc710ced06b665c823319c202441ed85571cda341c1f4859f190a139472d86af1309024e0008007117a04ac3d283db1d46024c0cfc9b10905024e0958001000e1e947518293117a080c04981ad09ca396c0cf8e6d0f1624dc4b5870f130a3fec3eb8372833f24dc0cf896a812704ac00080070112080c14987a51d4622f412584e51cb6024c3c580d2812704ac00080070f4a155c736893701262614192823e812707042b483db01260c842da8f1309d6191c326866b0c16109c792424b87b6155c3488c550c9639b46798cdd126d067e0e0819e847f0a9c17b8ce51902153c2a38ca8840f137c6fc4203800e169a0e6cc0f129d06b63e1870f03c1069e5888f4c833f0dbc31b41858af63c9c70e8f4a8307139478340898002001c750407387ae) (ReplayFast.packedGroup 6 0x13ac28f82f1188625f2029c56306fa3a5c34a86390d3a19b4646825b08fa13c41a882b508b900fe000800712e20df400080070f3a211c4ca84e31842323401e906312c500f600d8fa3001d006e0038001145a15fc08b8ea0800f00fc00780070b463f8c7504007803600f401f800f00c6168c0788fa5109e25e44d184e3000e3a4472d8d0512d60f7434886350b51001e01f800f0b4600f400d80f1000e10dc228803f001e018c2d1803d003603c400382c9060a0c2c7d28d3d1346213c2718fa31a0a25ac21b897905e201944c2809b090615a423985250cfe17b43ad82331b86014a04dc437013600d2032c3d11d2a3402003c9a31a7a06d42598bf7000e12543f54063807e0194007401b807e003c0328fe301a600f415f803f001e168c3d2884f036a34f400d803f001e00f403285a3109e268c2718d3d036a034c21b87a51cea114423980df05e20c1418585250cfe17b47c8817712d6055c1d18cfb058e03d403140df985a097a069c00f007e01947f1803f001e00f42d185a501a5006e72d801b14c605f2069c84f1346138c4bc87a5096637c44b5831b06e2332c45540658b463a82031ce5f0561016e3bc83ef0eed01261348f99058500fe08b803d8002003c2d18996804b10e46e8400f804a00f400788bc807b00040128117130d009601f803d00920094646800f0002157c750809301e239d402d848318aa39746ff84dd0c55016e0078001004a024c750805b039219dc671819b17ee1264309405b8872016c55780de80b712640c2403f807a009401f890e807b045c0248025071e32340008c21145a018c032855f1aea37fc34a869f165a301432c8b43007a016c0698db107c639643598dd512a608cc2758d091ba5034e0008a2d007a2644646838f1aea1a5460288570392338c119903112f9016e0248025000228b46468c210abe018c6ff8b43007a0e3c6ba8695180a016c06981c919c608cc1de8c6681a701240008025191a0e3c031805b064e30842af8dff1aea1a7c32c8b2d145a1ff40078aaf015628fc4a983e31cb102ae1538f8480b71e74451805b058225f2024c025071e3234073804901560afc2af85830d3a1a543368c050c7239c44fa8c8904b60fa411984bb1aa502ae02480250002024e3f182011145012608b80e7004a323400080490702024c6108963165a3c12049c0e707f20126012838f191a00042af85830d3e01244b18e2712e101266798025191a0e3c2af85830d2a18e4000899112e237b44be40258126003c45580ef027a003c08480fd01e2069c750884f0f4a00942be806518aa25ac0558e5b057e26fc6604025801e03bc08480fd01e23c8c09e81ff004a012415f899c809339b437b86f5009233cc4b54025801e22ac084800f01fa03c4077813d004a034c0958ea1130a1e944b5812d057e24dc0e48ea482570db47cd8b2681a7003c078885107fe0ea4757870f16450096077800f027a00940698ea0804b042400780fd01e2069c077855b000200fc012813d10a20ffc4278e6d0256396c15f899d04ca096c5088ad3087238d40a18b6e825b016c1b98c511ad100960128f4501e2290a055c4e9015504ae1bb84e90f95042601f800f134504061338bd281df003c07787ea81fb003c07cc001132d03be000800f022e265a076cd750d2e17d43038bab09de0f8c26040e7801e169a04acf35114d024e007898e80c7000451687fd12c501866108c8a807f003c28885a6806b10e46e9400f806a21e401a803f0b423f1c0078035007e01842d08e7b00e2266c4b488a90de61bc40248d8312ed01261c1804880c30004073404987d2389c0848dc70d7a18ec31e830105e63834644862f0cae13e4690841500b603ba01fc035001e00041d285a1132a39ec67d8c5507ca0ffc4cd897706ee096c1328bd2806b01240078001006a261c73d8061007e163c4b083c5067222844c48eeb087a08440d184950ace13c4491867f0d0219f42f685f90c2e198460281771cd6055c1f18c331b6224b44b78ffb04b60dc46cd833102860a5201fc9610ab20f143f08989108a125427884e31ab2248a01ac035007e003c03083d70b1e360c73d80ec806b003c6c18035007e0bfc0248e7b0126018c27180f881270e0c25c40639d0e018c04982ff012a1dd473a8f531b8608cc44140f9907e210442483e91b8d00d601f8049001e15dc1d2858b08e6126c62a8cfb006903de1f480d0806b0bfc01a84e30652212430780d0806b0bfc01a837706521f7444e81a30ab608b46804035806a018a01fc00f000200fc1e7897d06463be201fc001009203dc610800f0aee00fc1cf858b08e6315404480f9108d00fe000804901ee308417f897106ee211c01f80890fc6125407cca090fc500fe00080f7001e0e941918035007d03de2888b4281db07944b282ff08fe13c462083e912b9012608b804881a3104c68a8e6a812b0bfc1c9869b07d225ca031c2ff012a11fc7a98062812b03447a980951b0d03461c98063a1021a6a024c001130e003c024839f1ee231542d0820f0002018c2c789e907ae36c44ff89fb07c60bfc6c340638002003c024839f1ee2315404485a1184231541078001132a000403282ff00c603b4271854110fe3fcc1938f1d0ace21d4119900c80c70bfc0008d6509de280417f806500021a6c1f18da306c630944c9802d0062)) (q (ReplayFast.packedGroup 6 0xcc2d084650b460c545c34149956a05245708133026e00ac019849f00d311942d1806882df08640b74187a0520ffa0b5c4c902d5060e1d882b082af155c26f868a809706340ab818903aa04342d0804a82af061c0c78171087a055c057821082af08440c4818712560a9c2c98235030613ac77884d107c6055c62e8c951f3906260008188831f06440c7804a832306441eb818f000206a40898d5a8323063c775800102321ae2057c0af0045063e2d0818d887a061c1648943017d062626d88f2830f2f243248950830b11a423682eb1c3d060e2b58593046a166c35b86071f3a2a8c643417d8ad608d46e6417787ce38e471088ac82d300147934161800241120aac56909de3df2079c4d701e500f6089803c80a7071c0294153800206a20a7c00110dd05361f48ee91c1905160008ea712f1050616f90708113155c044413581d20f6c20d413187620ffa095c1a716221e1a092c4f10ad63014333879103b22e32091cc0b1ea904265ab81431559041e2b98f3a820b0e7c7b540fda0aa0d8207cc001048503d67d581951a9d03b67ad8e8081cf168406340df8002041a063c001098902b60a2814b1541011e7fb8836807b00046974037891613bc5d8400f891a00dc000803d001e043c554400f807a044c21d800f1e7a320414c84fd0afe16940538c55185635d42338fc50d2e1524668864508421c8c6008ea6807b10ec5b3800f89423aec0834009980a40c2002c0051a6202f2002c0050a4e1684078803d008e169400f800508e616846798cf502ce351c70e802b005e00cc00780bf020a002408984a11c3600043ba8ab120d61c5c1ad8d2d2002095472383488013038c23984b10242114c64081c5053202b41b680850012031c835871706b634b41eb8255123a20f414b40c7818e037c556813f1541037e14185c4818f2d840a18ab880131fc473c8b1916c22ae40048b2a815b2464145891f1cf100f62d085a5003e011c0788005007a12c40908c5303a6152c056403d808e169400f80050b42044c2508151007a34cc07384cc807b00142538151008e169423985a101f202fc05e8857019a086c01e81ef03ce338c6bc80f4807b044c0638343146a0e6403783ff007a23ac06f88510d7203b448381fd1d4d031e08980c681f314bc00240478b4a007c1648da5058e02fc05e885702be011a07ac0011bb903be2d080f0814f00041da403780020432002c5a5003e001401b8167005600bc0198a130622029c05e40eda0721bb443740d3800237a201bc01f19ea16840af8037017e02f406680d301da13f4613887281db34c400f800502261684298814f01ce13341b4887281cf15347ec8341018d034e711868d0d26061c26682dd0a9a151c1a0826f075237041b5403785923da404c80bc803f008c0b64005800a0b2418680bf058e369405e852b0996215c06681a4800b007c0b480050a0206342984005803e05a42d080bf014a059c6268cf50a6213fc5da8bdb146a001200fc5a101e202fc090868d0066034a002c3af164e2fdc64088111aaa2c345e38ae117c62dcc3f88005006e050415c8b93003e271c0d985bd10d216ec0928c3505a62d4a06fc817045a3912069cc5302cd026e670854f1fb5024e2ad822f0d1101962308d4880c70e947aa85490b1500a601780290371018601985c680b70a3c13a8aba80a709240c88cb6807f3ff4017803e808b0cbc3f1403f808a06e201cccf11d1d003e01586b4800f14f462c4001838a000400385a3001e00fc0498996804b0b942014007800e0474012800f00710096012800f0002024c4c38fff12e2265c2d08f7512c6014c4a982510521014e7ff82c918ca07a201ec03d179d0096012803f823a001a01ecac904ee0a0c5db4025801e000401280931c61009600780250073000404989971b063ffa012c00f0002024c012402783fa3dfc1bc85151879009607c8001001e261c4ca82ff12e20ddc7ff8ef5004a0c8c4f8808912c60fa42b4802718d20c6c71388bf082608cc35e85e90cae383431e85130a2e0d3c1a6805d04e2079c091814d0fc500960008987132a0bfc4b883771dea1eec012808912c62b34771856918d2283c71388bf09c2135c20986bd049e195432b83eb0c5e191431e8d21069e32942e585e704ba38e44be402792c6389c34840258002003c7ba8ffe803706247698896801f043c003c00f000e3f8c00d4007801e169400380270c56243c2718e710ac6006c646800f06fa3a5c34b869d0c5e16bc01282ad05f616a42928e5d03463a447c78ccf0ecd009600d800f1d7a39d40038027121e39c42b1857f06fa3a5c31584e30002024c00d8c8d001e322c7d18e5d0e36009421b803909d613bc6e9848280731a742d7869709c6248c2fb4027801e169408b803c804b0cf46ba86950c721a5c317803f0b1e009c4bb861d007223940128ded11a9009e2c78d750d2e191427180390872009c012890510860a6418e82c10776016c1f78820807f0cf46ba869d0cda1a5c73a8c8b1f221e5401287a30f3e159467f87a0807b006c0038c8d001e00044ca88471842138c01f803d12a63a447238962807b001c01e800112e2258c18d837d108e138c646806107a2014c4c8857b026225f403181c90b5a08cc4158a3880c725f44b8856306fa3a5c34e85af108e018c451892f01da264a031c4e31a9e) (ReplayFast.packedGroup 6 0x12a400081ef0f12240447d82ff09be050447a85670142151445741bb8b4601d20d0c0750b46000447c8071008601d40cd84ab095206b400088ef120223ec1138141035e23d462f804a83370004038819a8287053c0f688e2827f15ac058413583d20b2207fc42908f6125a075ccd5023a273a074c22d048903960158c9a81c30e4417f813481b31184232845f034211c2028cbcd17d211545b84035822607fa013c73f03f2240200cc019027e050c5444019950e051c594400b84560fa4013800b06ee180a005c22b004e0acc27082fd01c213d42798409068a15a41f483db006a14440dd83ff05a20ec400c80e901d603940058fdd080a29c406c80dd046a299c0628a6480170b941748a7514e6005c005824d152100661a2840903760ffc1d880270566144416885370456138417e80e109ea13cc2b483e907b600d4052841714d6195432b8653196603fc2eb86110c7a301417282e900e20b2c2ce8fc914ea29cc11b800b049a0a8430f83b90b9a16fc00c837700a20d3a0ddc02705660bf420483e90a224062070c3db06ee053201ac511096e13bc456803505a2207453d403594fe0c4c53c402784560f6c1f48569006a009c125824909ae13bc12385571159009e0dd80e1006a08ac013851119aa073435b87ef14b2081c51d424b837600d411583db07d215a412484d709de1fbc45686b70d7a155c2ad86450cb23c4c4ea875f02462342124c1bb01c200d473f89931302081e2ab8a2a837733cc1ed822b01c206ec26f85570ae20fa42b488ad09de081c32a89d50dde01344b3424787b60fa42b484d709de304445641bb81c200d41ed82ff06ee0664634823500022482070c1bb048e09242b980e103ca10ec1a283db05fe0ddc0a684eb04c21fec00080f48493050401a89910aae137c515897e848f038428880a504120d1420482a7048e37442a68cdb0e0e10041624247854e079416183150b7209ea0ddc0e1028200d4115802707b60d14204899d087606ec153903305ee13ac19282c31d5e0bc40a641bb87b60fa40e6865503750736115802707b619141038f13146100d6070822b004e14441ed83e9068a0bfc0a083770332053420986550c8a3c4c27581cd130a00d44d041cd89d6073473d8e62839b00d4076897e834f0ddc18440e181c208ac1ed83e905fe0ddc6348413046a195410380011215038607083db014a0d1412382ff06ee06640a681a712ad0386115802707b6144420480e106ee31a411a80011221009e1ed83e9039a009a123c24707b60bfc0a0837718d208d4000890c848f05043d541bb85fe06ea0a0c377028109162148496847f159c17f80a10b1e034210dc2ff09be0cac6d342178082031200cc01901d602ca108c001205d083e1c8838b12c1050617f856907d20502105c0011a2d04e60008138840700046ad42018002376a0ffc001208d07f60008f6c83df00044e841ed800238f20f5c00118f5079e0008f9683cb14147eb41e182261f72064c0010191075e1b6828c839b0de428e40b189ae1d6a02ac055045e0f6c05840ad815a2b040a18b64829319140a441c9890a003455541c180021ae20dcc7e100022ebc47c41b78ab608b42718690836731ac0ed86b28357295432f867f0cba301426f84f10f2202047358d450a41069e27580ec833731ec68b81f9111d0666277814c8323064462088a709d610ec6df82610ff5050607b858f014104be24480cb89be13c444486830a3d02be0009000813f032c629809f015e072461c82c707863c6a04fc5a5054e066c82b809f064e2e0a057c2c70b4a168408680cb19e6314c0578f1b185206942d088d318720f8c6828e750b4a0484164852f061a14ac0cc903b025e050462441a5822e031a0cdc2a71de214ac162419980961a2c602899d1dbe2682065c5a10183043c08c80c680f70004481407580e200f2039c18d000227440c688a1031a1cdc0898043031a17ca021c18d000223e40c78001034a069c0cd855700860304413837b0ad20fa4273807311e63aec000882709ce0dec2ab888f116239246c485950c7601d403d85fd1d360d3a021c043018300f40d2818f000223d480480c106da23cc12a85a112020cac24486150caa032a021c03d0b4205c40d28043007a0fa42b4818f06f60d140d2800112020bfc0c8814d033223fa021c557000206ac36786d1120223f426f80431a5106b6000888e83570004480803b11f906a600088f2834f000408f888f022e31ea039c07306e906960c6804b1be200f40cd818d009603041e783d90b1e000447888f711ea0fa42b481a50b42240417f8489032231040eb88fe834b23d447e825b042e067e2d089008337000447d419989d610ec7328c2b0c19064617f848901e503061cb9008809b15a41f4831b06de156477f904f0cf61a444568c850182010432082cf031601341a7418f80021c9a0c6c5a3007b00f4053405b939a016c5d0827d15790626000900282eb155c2738c1e82930c747bc41398afe063201fc5a3007d01a609c8133026e00ac01985a100d2308a09cc4c5023204e40ca84c518e632dc73c8c9117022ddc3e4817515f904e66488137027206540a484c518e632dc099819d03122afa0c6c021208904e60ca8149098a31cc65b814702962e4c5c08139031338bc7d5810c829332440a4814702962e4c09981370056)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c1c383350a86084c3698c5300e9007e00580250d81002e005801f0d89002e04186cd001607cc368401f8106022400f80a30dee004c2d0823d0de61bac27880930dc60f542da8c5f0dbd024e0418089003e0c8c37b408981061b342ad800b0da2028c00b86c904621bdc0098011002a176c2ea85df0bba057433a864303e605ec36286e91c06168c36f86e719320f6c3718691011206dc27486ef0de6416436b408380161b4400b86c90026020c2ea86051716314c3694083813e1bdc00586d10146005c36482310026004400a83db0166038c62986d301063e7430586bf19121b7c02ac39f011d002e05180170d9208c437b80130022168c37383db00aa02cc07181050dbe024c00f8c530da6002c04d40938dee028c00b86c90462004c00885a30dce0f6c02a80b301c60e94047405581461bdc2d186e707b601540e286cc80ab177400b86c901421bda012c11300e9007e00f801300221b0c3668b630db5005e04f801f0d86024c01286f70026005c00886cd0dc632c432685df16c6015436d8f750d81024e01286e3038a314c3688c090da5009600f8025013e1b0c05b86f301261abc369800b0dbe0c9c0554093816e1bcc04f801f0d860f6c01286d70596138431386230c52196c602860501261b3408986c5018a1b4c08e87b91ade1ba2062c3db0026005411582130a721a2205bc5a10ded028e00f86c2813f1bdc2d186e6804b1bdc00f8017002a16842d186e70d861bbc37983db09ae337c27786750bea19fc04986cd02263b04362401f8dee168c00f802519ea1b8a012c6e7004a1b2400f8c53013e1b32050c5a1036e1bca04fc3cf0026005c2d086f3036e192c658401f8002007c0128013002e1b2436986e70da208a411a8c870c12182c32586bf196231747e986e307c632ac36f401f804a004c00f83e300021b2436986d10452321c64a8fc88113005c00a84dd098614d42ca401f803e004400a808901f22bc2044c08300021b42041c2350da5007e0418025003d020e04180a10b421b9c0088b0905fe1bca041c025010602242d085b9099605ac1878dd3014502262d0809f004a020c77386e71db2004405b80890de6146c28c858915ed022600880b70816022457a40b78022165c57d409f8106027c2ba80250dce132c0b5801101422c2c205840f161e2bbc1cf80cd0e4a37f42a940a1804a0b6c2d083150056059a041c02515ca05ac0128ae5010605b204fc6e707d21b7a041c0130022020c57540898a361bca041c083016e16841f040838106004c00082430da21b4c11a8b3881072b9426585a10dce1bcc17e86d707ce374c3714025813e0b1c0418089004a2b940c080a30b42043c01440258106022472980a11992028c012801300222b9a050c0250106394c0098011122e2b9c06680be813f0224373809f013716843794025972a0224041802501462ba2041c0830b42026c01581348137110c041c011002e034c00a8af302c62ba404c808901060f8c2d0840301360b7c36b8b0105fa1bca041c0d3002e0044582801515e6058c574816f15f202640628c53011216840508083073e2c0c2cb8b0705c214245808f71081606e2041c08907ca020c37340d3811200040698457055503160628089142a0aaa069c2af1a3e131c46140c5942a004400b8ae9002a2bcc10c8af90132058c04485a10143004400b801515e6387c2018b070b2e2c12044ccf519e6046402580a1023a02246d285a1014204740628013002a1c2c38686d5177a229a062c5a1023a005c00a86f309ae337c33a86891e6e0564245810f040902862d086f3018a1b9a04fc0170022027c31180a08107005c04186f91b521bf2062c013002a1b5c36983d90596138449286230d9a18140e282150da1028615e86d6813f1b8c3218013002e32c2041c013002e004415e80830c462d44380409b80261bec3818705077e1bfa041c0170022005415e8cd919bd003e0b18f2b0136035c26840058afe003c02580c502a61234050814500020314086857f0abe003c025815303820e140698189000a36046ba81fd0d2e18bc65d80c910561e2c04f808281a7121c26f8190818b003c08982030712003c0898203009612342b040a1891a20a2007cebb0afe00f462a807103820514007834106f235d434f86590d2a18e434b86451efe0fa4359818b0abe15fc18c8325036631ac1a680c905ae326461f821719f901060af8f68800b157c002857f007a01c462a8ebb038205141f48379001e35d47bf86b30d2e1a5434f818b0c8a18e432c8cf301920f3c67e8c3f0642326416c8041069e06cc062400f800200842bf8477090e034c0078188800b00040b88021021a3b3c0508169000902862bf804b09ce05c448c80a10f52157c24681919c5a160a050c22902e2044c6298acf17710016010804b09ce05c421f8e490d6e02840898c5316360014086804b0afe3d840f8876f1af50286025857f0382054c1008385201d01d603a85a1034202840fa88a9033601d408b88a3053e226c24484df05fe15ac0d688a51ede15cc2518397113a0fa40c841af951e2f420d6c4df09e2049448941a1814207d46928074814301c40508075035a010c00081eb094623f2050c0750b4606b4050822f00ea01c4021800103d607bc25584a907b624040d788fa814306b403a81a10376066c03880430956) (ReplayFast.packedGroup 6 0x39ec39e80370e7100a600f81d3003e019400080031a3a15cc2d1803300560c54017813d18e600a40ca803f00de017c1cf80d915a100fe2a8802f00560004001801f1a3a15cc09e8c730052065401f805f073e03641b3403f8066098403280010006168c019802b062a04f463980131562076c45b403b934638bc49b884f16f22682014c0030002324200fc13d018e007c00981f900ae1c741d28003000204f4034802911420ddc06a40298b46020a00fc01300ae07ec455801f0b4639ec03f401f827a000409b800280330bfc4594003800626f400c401598a6090a001c057002607ec45581f90e3a0064119800306da0e7c1d283a7113a226c0b988a08007004c02b801f114a049c03288a903f21c7400c823300a611cc000845713860054354803b00060254451401f80ae004c03288a903f622ac0fc871d003208cc0298473027a000424d85a31146228426f82ff00fe0e94121856b078204fc7f584eb114e32f409040198052015c00c801303f622ac0fc871d00a6161c1d283a700fe126c00f40298026015c00c81f90e3a00a4045401980ba04f40328061011200fc00c40898052022c029858900c304f40298065096a019409e806080ff019402b88a91136228c04488a080c3006408d81b480bb04f4009806500ba28cc00c811903690176029802900ba1624046405d802607ec0fc80870e8100660148013003207740ed80928053018402e813d00ca004c0fc800100fe009c76180671c2600a42d1872b0e6e01942dc82ff20222dfa03fc05d023201fa049caa1028e2d5a03fc13d00ba018403281b5000201fc1cf83a700de00c42dc8261123501fe09e8065036a00046ee8c0b011e247c2ba85a30ca2075a030c05d00a604f40328d4b00ba314c030405d8126152c02e80650026015c00080830aea3f8403f409f975207645b8409380ca04f402b801303f21c7404f88a100a607ec00088ab11520bfc00f849b1146022444d83a5012601bc44e80dd0b720fa46934093802607ec02b8c5f1155007e009813d00ae07e438e809f1142019445482ff03f622ac4528141113a0e7c049801f079e0f9c0688383193e226a049c8a5028222741938093047e0e0c67d889a813f168c063407f8aba15cc45488a5112a049c08a81c3046a077a030c13d00ca06d400981fb000238bc69e810880a7004c02981dd03b2049c0fc8057027a018438e80c7114a017c2d18c23113a22841d28fa7113501864de801300a607640564053953e019409e80010052335c54f813d00ca06d40bf801303f607e402b8001015a014c08c80610e39014e45580531c5d018603f814b027a2a7c0328061005206d402b805f0b46046444e840511420fa45ba407f80fe2aaa04dc4571fb901fe54f806500ae04f40da8119092a22a2032c09b1d76019408c809a80cb026c2d08065002607ec4cb896b0922213c27385a51232012c2238c5300fd026e009805703f63b2a032c01303f6015c08f8eca8027004c2d18065010704f40634065802604f4032803d00f63af408f813880cb168c009c065002600040cf4065827a01ec0028161023e031a009c0650026125409e8001018e01ec08d855f11f2209c17f838f09c6068c69f40658002015c032809f00ca004c00080430142126c0c7839111fa08fc0a083e3115e23d47548d330361019603280010142020c17f80130086126c02588fd01a205041f188af11ea15d46d74083841e026a032c0010146015c0324013827a004c0b0800500f5004e00088f90106004c00080a1031e01d447d80891d7606a204dc3830e51004e009809a814702841c188f28143000447c409b8002027a032c0650002026c04fc123111d026e00088f90107000447d8001011223ca032c511027a0004032839f00d2223c08d81b5123d019673d800111ea019400088fc80cb00040a088f880af015c009c065081207cc09e800103d6026c457808311f612442d0890105fe00ec26f808902b623f410888ff0ae60e9464f88f5002603d2041c1f300ca1024000809b115e067c00081f3027a07ac04188fd020e126c1cf809e810704f40f581f3000208fc04183830421026e03281f3000204f40f5809b11f6168448080890646084204dc00103e604f40f5809b00be067c04fc8f50ad20fa424a82ff01e62fdc47f409b800207cc09e81eb094a126c48088fd028223d41cf83270aea020c1088383047e024e1f180fc8107050462a88f480cb072c09e85a30371015e09e81e6803f000447b80570e6a07ec4c285a303e6227c091804b12be25ec09e83830106260c24a808912fa046c421801f09c601944198107073e31b2032c083130604f40f9889f00ae1cd40fd89850b4625ec091895f011225f408d801f036a0e0c000813712fe049c032839f16b5022617f849507060902041c1fb1d6d0196242812712da04f44c181b509e2007c2c08b5f00ca2d7202bc00103f223da00fc9271085005e09381d5026e072200ac1971b562ffa009c5690a5900460a482c90caa3312005c00b0002004436886cd03f6044c3624011801600040fb86d08017002c05b86f28017004c36d800b0d82028c37b80110be2196407086e707420d0a008c01f0d8a028c00b86c90462004400a84e3034605e2009c0a3002e1b2411880130022002c360805707be02d42ea8605002a176431886f70b46)) (q (ReplayFast.packedGroup 6 0x2fac1db8be0806b2b5c1db8adc805f02b4057402b8082008c01a8439005e000401e802b024e0f442ac814b01c2034c271856b0d16190c0bb80e70092018408980d703ea3af409740498002034c01181f3023e035a01ac03d0056049c1e885590182045402086890b5e1a2c3378c0501aa00bc000831d004600d407080d309de15ac6868233009204ac21b8579011a08746228185022e11cc0868520811b008c00080d3038e035c0f9811700c1012643d81bd1b2500d60708155006901060608c5301f900be07880228057008c07781390b4d008e0a580c100c6023401580d9007a314c07e80230382139c2ab8c188047030462980fd007a023401580d90046052c03184e7024e00bc02485cf09ce155c0204049824e00ac031825701bd0106348864b01f500be04680e6805702342d380c1004605a40958c53011a00ac05d804b00c6052c06080fd01fe0182015cdeb011a169c01e80c1004604c401780490132030404680230b4e0d0c1a083ad0a9a1544020802b13ed00be04680c100460794017834313ee0eb206cc0d90095057e0488a830139036606c807e811b314c04641158182062408a414f800202d20a5c0c1018903ee213853b02ed02ee05e8113012207040a980c10b4e03c4031811301fa00f406284e707ce35aa01ec09d007a052c05d8551043e088c0cb80fa8177003420f80ba829703040a5800d02fe15440a78c38807b0304011815f007a053c0bf815b05da34420afc15f044608842a78fb2807b02ec5ed803c8323027405e418f8b4a03820c5c3cf07060042088c11103cd0626075804d0c9d05fe04e816082f70dc4827417984aa018a04ac149012905ce5718285153105be4cd8479132905b64e18457062903661e783d301b105ae00185a100c1059e053809482cb0ec4203400d879200320b0c3cb0019056e1e6800c82b30a9c006414f855200320a5c3f70019027604e800c82930c9c0064069800201a2015c02b1d25009e1eb8026828f01d439f412588ea04920a1c0ef00c5050635180d282733e8c01e4137826e02cc1ea807e815b044c056413780520f7c059413589ce0312002c003000901fe679800c800b001403f412f800a1d02075c00501d501ee002807a808f0014023412b800a267200dc0050035049e002896a823b00140954115800a234a086c0051a7904260028e2e820b001438740fd800a3e9207cc0051d1903d60028ea281db001449b40e7800a263a070c0051345037e002895a81b300144e240d7800a22aa06ac0051341034e0028902819b001443340c9800a21f2062c005109d02de002883a816b001441b40b3800a1e92056c0050fe502ae002887080c300143f5405d80ba0182053c325001900be21d802b005e059472f40a39fea0032002c0010009028633881d91045026615284ff060e0bba04ac3c70019024e0e5808d814e16942e94089992a3e2a041cc1f0b9222b2031c1610226050a012ca95076e2b12009c0350b4600d4009808312ee00944b984891cf625c2012c013010611fc4bb4013810625dc4b780030fba044c44e855b006a004c4b884a9004a012c0318bf712ea0bfc815406380061f74089889d045a04444204025804a1ccc01a80030fba12a40314013810625dc00187dd004a1ccc00088f5006a004c014823d1ea225ca009c08312ee137c00187dd0226227400088f5006a1b741eb8f5112e63dbc1b682ff1712086c19582b7088e13d4279865507da08b4009841a8107168401ac0350289009600181e100e900866d2800c800b008408b80048043037c08f8005804a0014010857f1d7a00f2012c57f029e044c0b04017800639e2006c08d01261cd40068589004a02544bf80930e6a000447b80170fbd0036046800d0b42260c04a897f011225ec0a0896d0aea162c2548082812b023473d800c8127023404985a312f5024e0468093005200342d0898305fe0e0c1eb809512da0fa46e38e7b12fd0256006808d1c06020a049cf7501190036046800d0b4625ec17f84be801b00340498982801b003439a8025010500364be800d12da02544bf8083011a08f42d1802915b625ea006c97d013200a40508735001a01d2050c97d012a25fc0468f71010500361c5808d0912095408985a30fbe25ec006832b13cd026662f808c812b0234097808112da317c014408184aa0202049c5a10119022604485a30191023606480898226020e00187de80ff044c3f5406583b61c2202ec4f700b9018652884ef14a501762788a5680230f9c0084041843e087416480990081015e6b08ca680a7000c105404d823600ee08880e680530004014403787ce37ea014c0030fb6044c03a873102a600a44b4803712c6380c2d1895d009625841bb814105fe25940a6819909d603b44b340378052000c3ed811300ea1cc40a98e8712d2137c01b89651ede3dc41b683a712ba012c4b081a705fe34b433d814d03321ea42758f2d12cd00de01489691ea223ca014c0290226000c3ed40298b42054a005c00b0355009e005804c803f002c2df4013801631da001c01303f600a4013856b027a00040018195003e31cc032819d1a3a3eac65b8e2f134600ec4d0811b132e122c63f4029800604f40008132804f0004001801f1a3a04f40ca8c73196e019400981f9033a00a4013872b03a600dc4d2803f8b1209b201bc4651f56) (ReplayFast.packedGroup 6 0x1e002806d00ba00bc02a8001005200cc2d1805f1c06012c239806100822ea422b86a9009e266c47e8989132204fc2b58e2909be001c4cc80af12a9013e13180508083001402e8055005200cc02f806116e201b4701802f0002005402781d9120223ec020888e80c30544036404f800a0154014803300da380c02e899104aa2efa019c05d005e000400a801300e22f3412d88a511fa06fc019804f17d2143c354819d013d013e002800111fa00cc4cd8013063613d4277804f175204ec5b881dd1f4e0182027c03f14ee00042cb823b03b6076411a806517ca2cdc5b8863b1a6e03746018129167e059458f8b7d0216013c04b4033800200cc22b8ba90d76076c0ec8b3716e234dc0f18c03044901c66a48d3504ce2fa45f28457209501060028deb0052168c12a84df08fe012c02081cf052d01b602e802f000600043f287d30fd201a42788b7117d207740ec8b371752036c350405d800a005402e8f6f0b4606e41bb838301190176002802f00aa000400a805d1bd6168c02f8029070606e44c688f9131212a4031cf51130d0176002802f002a004c1bb837100520124031805d001206e44c68989095211fc5e84063800a004c1bb825b00c3168c4c4405d800a004c1b88029009200bc000801514e6168c1bb88a1131a261c47c898909123cbc2b584f1037e10a41a385e080b70014000836d074a0e9c014804b0636016c47d8987008f011c1f4903480b70c6c12a8ca70c6618b430c805b08f22fca02dc0011312011c47e4055800a1684002801500a6016c2518147002e015439c873b00ba0204014405d800a005c00a805300b6128c39d80550e72051c0008deb0026096c02e804900d62f34599834b1bf50176002858900b7005400b871d00aa1ce40a3800d039e1224590400d800a06340398015008615ac00684df0e3a156c0298157024a1cec7b7836d0cf6004c6f58021005100361ec83cf00961cbc6f5801309120fa40798dfb0e7a003439d4055802a045c029404d80ba095456340499bd60992023c639180a0fa406f40458ade13b4218825b0bc1010612a8584807f159c2b48972807b0054029403b85fe03da01ac2db0305009656a828f050209d4561401b803600ec012803d051200d454b403d97760edc59d4025851e0a04012403b80760a3c1408aca80772b741448bc0803705cc59e82830079005e03a80158002002408980030fc2001400b80e3002a044c001801b00aa1c5200bc0151bd6005c018c3830051005e00280030226005400d8715073e16843f48c530486002400b8b4b181600142ba82ff0ca22ea200dc07118a6090c00b807d212201da00ac015000a002401d89ef000a006c00b803b0062099c01f805a805f1684002401b800a006c00485a10076037406785b9005e000c00b800902262d1c5cd8b9f081e1f82017c005005e048c73d81130006011201dc06f003500be0018017022600bc38a401b8082004c0028113002e00ec001871502460024025801b0226000c00487e08083038c08980030076021c38a403b802e01da017c07700da01f2015c5b902062d2200bcc530002044c00b40278b120012011cc23000900262d18005800a0694004401b8ad20ddc77640098082002400d8023000204246f581cb0126051407681c119121adc3038e4d1e19006e004800501ae01fc0048deb000a05141f783210182031407a8001190604dc03180b301a606fc27385570d1217bc0ba88ad065a020c60d815d0bf60a6427580d5084e074426a80a91b1900360f28deb014e05640c3815902cd001e12b800707c600341f382990129003612b86790c4e196c3188eb8800f104c0038e28801300340708001003604dc004804101f200a40e5810501820314069817b00c2004a010c38319dd006e02080930b4e00362d2807b0012001468280290042006c076804b01ce01d401380130c4a1adc11a817d202a00347e44021800a00a40108009018203f40158013063616940258df701cd008600280290042031401d81788043001406b822d02e200a46828009004204dc08285950bfa3fec076802b002610cc8274021804200a2013c571004d008612a8142801b02441f1800c80130124004800300420384026806309ca00ba010c003018a13a401740098012035c05b82090002042406380bb00c6136406a81c102a62464010825501660cec0968e050c5a034c0a28c051ace028a004c119018e02dc06c80bb00c6136406a84e70b1e03341af80c904aa03ac640812b0852159c00480ef209a32fc05583190146056c1f18091000208242c88047016a02243aa40ef8386053a004c5670b1e0c741f38df3197e27f4316820d001103ae14c83fb02b102de06c85a50176018c273858f018203341af80b70192095401580ab0636329c1f4862d0002301431c80b501bf019464440218316008205dc0bb01aa137406f80eb00760312075c11b0189037e05d80ea81b3012407040c78092063a05dc04901c210e47a0816a815f0f8c1f380a28093138c06284df00c6012426f811100c502b61c18df2813316dc187408d802637ac01440498236035a006c149001900ae0158041039637ac08280410396031c02080010396047409b811700c604d4024406189c6156c0e5811d026e17bc2fd8deb037e04140e840498ab617bc2fd81408083001406b403d9682))) (q (q (ReplayFast.packedGroup 6 0x24017800300a2002c007800d00320054027804b000a008c0308b430d1e004a006c005002a011400f800d004701d439c400d802a01d4006401f800a0114045401d800a005417f8995003a0114043401d85fe00a4025884d04aa00141b684d28033012c002836d062e00a2008c005002a01840a3400f80060054007810f1ce9003e0018051005e0024005802d05fe001c02d8015003e02940018051005e0024005802d05fe001c0b680230b2604f400a8171001e3cdc46b848915fe01d400e8ac0801f00140178019000e02f41b68015013a057c007806f00c2004445a400f805e003a016c02f004600544544019802a0c3c00c80068047000c01780150046043c2494023800608b41178023021e1dca011c02f0012016c001805100160bfc00380150042007e00f81928043043c001401f9b7e3a3c05f400f807202fa005c00300120054005810f0789002e0048003005e00141b6800b00de012c4b0898d062e261a005c00300a201ca001c009002a06e4001800b005e016c00480050fd20bfc00380e5007a01840078099026611ac35685050a19003e013800480170024002836d002a000c02981b9005a0114030804b002600bc01d87e8800b008400780050002002c00a8009002600b412d80031f3206e41bb83e900d201dc5d1801f16d9003e007802280430084003402d80061f9200fc1d90fa5003e0058015005e0024007802c800b007c0028473005e00246f5804b00160054010802d006a01c400187c90fd21f447c784e300b100d6005807c805b00840038009005e002c00a802d05ba3a3c0478052805b00240178021000e0c3c00580150002000c029816d04da39e40168181058e06440b18034805b00bc0048103011d0086004802f0016020a00fc009005e002c00a800f962601ec003400b8002002c023806d002a003c00f8deb001200a402580211bd6012c014802d0102261a016c05d070603441f183e70292357c04a40219312264426f8021021e3d4a00fc00b000e00b4036802f002a00242dc801f00ea24f439d401f8016001c01780090b72003c23f801f005e002c00380090b7200b4708401f8026003c005802d008e01b449e80790e76032c39c400f805e011c4ca806d0016001c007800902da263400f8deb00520e0c12a8b9c803f26342dc816d13363e6400986ab04b60fa45d2400f801200bc48081d9126a01b44cd800b000e16e44c6800f1f32004c35583770111003e017898d0016001c187806d1336011c4ca8429120215ac00a88a9037e05bc6f5804b005203a41c18255109a32fc18e800f2036267c67b86691ee5002e023806d005e04f400a8001009a0d146f58009000a012c23980410062002c17982f906020bfc4ac80630ace24044ca88a90de200a449a81bf047208ec214825501d232fc00f884d063a0c7c1dc829d001e406c050899e801f0564007400b809622844b0898d0dca261c47c825501d2002a020c00900da00bc0188041005e0024000804700da012417f899480830bc40168041011a104404982e904e5024e178808d00da098c139408d80020bc40368457011901060268deb00120104017898c80830bfc0208960812301d439d408b802a051a026c001005a011c036802f001200c4026898d130e3d4447c404d806200fc17882ff0026096c1bb83e900ee0134480899502de07640ed842908b618fc1a9407788ae026c080404d84e634d4208403193360bfc4c4402d80020244004802f006200b40f4403180620244045804700da00bc0038077058634cc152804c80ef022c018804700ed00c60488009005e024c036804700920be417f895905e200c422b809707ea142204bcbc505ca0b12049c03101220024045802f01c6011c0368007083a0b8416d82dd0096012420d86550c5e024c0098ca70051024e04a8e9907ce02b42668ac717e100c6004808b005e011c03680308117000404880930012022c67840939bd60a1a048c06d005e0024747808d84c62b42044c25b07d22f4a031c0131bd60024018c0310093263447c80631311011e02480470a8e114203dc00300f50136284826b04fe01345eb40838006020a043c075028e1c7417f81ee809f156401440238046013c028807c81071fa417f87e080fb0054090407b8fd20bfc0dc4077805209541288952800b40240024071820e0012037c23d000901b67b7800480cb0e9c0024061873e001202fc39b000901762ba800480b715cc002405589560012028c4a30009013e24d8004809312a400240478b160012022c3a50009010612a80c2800f00140208055000e0e94014839f00260c6c1d3804b06da00bc02280490002011c48040498002011c07b88fc808b001402a8041000e0e7c009805b074a00a418d80151d0e0e9c0178001037222844c688f9131212a40df847f008a096c0d7898a8083001402a8007074a00a41cf83a700960db40178015006606e42518e7b131a00a44c3825509122f0a019c0130002000c019831b008d00ce002801312021f4c47c814d033213ac47f843b0c1a30ac3fd4007800a00bc001800100ba001c7b78c23020e1f4c3f4806908e61f8c2b58b7109be07640ee83c1175202c459b84eb1386115c3f380db1a763eaa003c05d0002001c6f5804900262f3412d88fd00662dc40308278806737ac00081d903ba2ea459b80db00dd) (ReplayFast.packedGroup 3 0xc08b8005002e01840098009005e00640058005002e018401f8011009600141b6800f003a00c44c8825510b900761f4803b04b600744ca400f9312261c00788f8803b09546254019802200a200bc0110052005c017800b00121cec39b87390e7e0bfc0404011802a001402280170e3a37ac0058003001207bc39c801100aa0244021847900260fa412d826517b22cd404d9048802300140228017002a00240058087028e01fc38e873903de00dc39d400f863600141b680150852095402b8ca7115223a4316400d810e001a005c00f0016000c028802f0012008400e800d00960064014802f002200141b680328033)) (q (ReplayFast.packedGroup 1 0xc002800700c2017c0044007800a009c0028003001602140328d3701720d640158007004a30ac00d8160801701ac0014009802a019c2dc800c8007) (ReplayFast.packedGroup 0 0x1005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27387 : (runProg 6 (evenMask 217) (s27387,get4 s27387 0) p27387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h66 h82 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27387 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z5162,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z1409 28),Z5777,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2450 u127 127),Z3581⟩,⟨⟨(R u28 Z565 28),Z5299,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u36 Z1830 36),(R (R Z6739 u68 68) u74 74),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u36 Z2674 36),Z3828⟩,⟨⟨(R Z807 u96 96),(R (R Z5440 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z2048 36),(R Z7022 u70 70),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z2855,Z4635⟩,⟨⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R Z5628 u32 32) u96 96),(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,⟨Z2252,Z7701,Z2252,Z2252⟩,(R u28 Z3091 28),Z4942⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5199,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5808,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u128 Z2499 128),Z3670⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5345 u32 32) u96 96),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1897,(R Z6809 u68 68),Z1897,Z1897⟩,Z2699,Z3866⟩,⟨⟨(R u82 (R Z912 u81 81) 82),Z5495,(R u82 (R Z912 u81 81) 82),(R u82 (R Z912 u81 81) 82)⟩,⟨(R u57 Z2095 57),(R Z7165 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2900 u64 64),Z4793⟩,⟨⟨Z1177,(R (R Z5648 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2280,Z7777,Z2280,Z2280⟩,(R u128 (R u126 Z3301 126) 128),(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5238 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1591,Z5840,Z1591,Z1591⟩,Z2561,Z3722⟩,⟨⟨(R u7 Z713 7),Z5379,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1950,(R Z6854 u68 68),Z1950,Z1950⟩,(R Z2743 u61 61),(R (R Z3999 u32 32) u96 96)⟩,⟨⟨Z976,Z5570,Z976,Z976⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z7390,(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122)⟩,(R u57 Z2946 57),(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u57 Z1242 57),Z5734,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u61 61),(R Z7809 u98 98),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3384,Z5038⟩⟩,⟨⟨⟨Z514,Z5271,Z514,Z514⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z5869,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,Z2645,Z3778⟩,⟨⟨Z754,Z5405,Z754,Z754⟩,⟨(R u71 Z2013 71),(R Z6879 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z2786 62),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z1053,(R (R Z5610 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2236,(R Z7597 u98 98),Z2236,Z2236⟩,(R u57 Z3020 57),Z4887⟩,⟨⟨Z1379,Z5756,Z1379,Z1379⟩,⟨(R u62 Z2368 62),Z7835,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3469,(R (R Z5120 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5174,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1447,Z5783,Z1447,Z1447⟩,Z2454,Z3595⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z5307,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R u36 Z1834 36),(R Z6753 u68 68),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u36 Z2678 36),Z3833⟩,⟨⟨(R u1 Z823 1),Z5457,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2070,(R Z7028 u70 70),Z2070,Z2070⟩,(R Z2872 u127 127),Z4667⟩,⟨⟨(R u7 Z1146 7),(R (R Z5633 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2256 36),(R Z7711 u98 98),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u128 Z3114 128),(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5211,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1509 62),Z5814,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2509 57),Z3675⟩,⟨⟨Z657,(R (R Z5349 u32 32) u96 96),Z657,Z657⟩,⟨Z1911,(R Z6814 u68 68),Z1911,Z1911⟩,Z2707,Z3875⟩,⟨⟨Z938,(R (R Z5510 u32 32) u96 96),Z938,Z938⟩,⟨Z2136,Z7216,Z2136,Z2136⟩,Z2910,Z4803⟩,⟨⟨Z1212,Z5712,Z1212,Z1212⟩,⟨(R Z2289 u100 100),Z7787,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3323,Z5005⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z5242 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5845,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2582 u18 18),Z3738⟩,⟨⟨(R u7 Z722 7),Z5384,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u110 110) u118 118),(R (R Z6859 u68 68) u98 98),(R (R (R (R Z1976 u70 70) u98 98) u110 110) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u110 110) u118 118)⟩,Z2761,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u28 Z988 28),Z5584,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2194,Z7456,Z2194,Z2194⟩,(R u121 Z2956 121),Z4861⟩,⟨⟨(R u121 Z1274 121),Z5739,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7814 u98 98),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3422,(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z541 u67 67) u73 73),Z5277,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6321,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2661,Z3786⟩,⟨⟨Z771,Z5412,Z771,Z771⟩,⟨(R u71 Z2021 71),(R Z6926 u70 70),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z2792 62),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R (R Z5614 u32 32) u96 96),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2240,(R Z7607 u98 98),Z2240,Z2240⟩,(R u63 (R u57 Z3030 57) 63),Z4911⟩,⟨⟨(R Z1389 u92 92),Z5762,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2407 63),Z7845,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3514,(R (R Z5124 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5181,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1470 u61 61),Z5792,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2472,Z3620⟩,⟨⟨Z599,Z5318,Z599,Z599⟩,⟨(R u36 Z1838 36),(R Z6759 u68 68),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u36 Z2682 36),Z3840⟩,⟨⟨(R u82 Z903 82),Z5462,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z2078 u100 100),(R Z7038 u74 74),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2878,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5638 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2260 36),Z7726,(R u36 Z2260 36),(R u36 Z2260 36)⟩,(R u62 Z3192 62),Z4972⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5216,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1520 62),Z5826,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2518 57),Z3710⟩,⟨⟨Z675,Z5365,Z675,Z675⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6832 u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z2716 u100 100),Z3879⟩,⟨⟨Z952,(R (R Z5516 u32 32) u96 96),Z952,Z952⟩,⟨Z2154,(R Z7267 u98 98),Z2154,Z2154⟩,(R Z2927 u118 118),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨Z1224,Z5718,Z1224,Z1224⟩,⟨Z2295,Z7796,Z2295,Z2295⟩,Z3337,Z5014⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5258,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u36 Z1723 36),Z5853,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3756⟩,⟨⟨(R u71 Z739 71),Z5391,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1990 7),(R Z6865 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u82 Z1000 82),(R (R Z5601 u32 32) u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2213,Z7482,Z2213,Z2213⟩,(R u121 Z2963 121),Z4866⟩,⟨⟨(R Z1313 u18 18),Z5744,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u62 Z2354 62),Z7825,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3428,Z5078⟩⟩,⟨⟨⟨Z546,Z5283,Z546,Z546⟩,⟨(R u36 Z1822 36),Z6581,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2665,Z3803⟩,⟨⟨Z785,(R (R Z5432 u32 32) u96 96),Z785,Z785⟩,⟨Z2030,(R Z6973 u70 70),Z2030,Z2030⟩,(R u63 Z2830 63),(R (R Z4457 u32 32) u96 96)⟩,⟨⟨Z1076,(R (R Z5619 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u36 Z2244 36),Z7623,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u57 Z3034 57),Z4922⟩,⟨⟨Z1393,Z5768,Z1393,Z1393⟩,⟨(R u63 Z2420 63),Z7850,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3533,Z5142⟩⟩⟩,⟨⟨⟨⟨Z262,Z5193,Z262,Z262⟩,⟨Z1487,Z5799,Z1487,Z1487⟩,(R Z2479 u64 64),Z3656⟩,⟨⟨Z628,(R (R Z5341 u32 32) u96 96),Z628,Z628⟩,⟨Z1871,(R Z6777 u68 68),Z1871,Z1871⟩,Z2693,Z3860⟩,⟨⟨(R u82 (R u66 Z907 66) 82),Z5479,(R u82 (R u66 Z907 66) 82),(R u82 (R u66 Z907 66) 82)⟩,⟨Z2083,(R (R Z7137 u74 74) u98 98),Z2083,Z2083⟩,Z2884,(R (R Z4771 u32 32) u96 96)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5643 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2272,(R Z7769 u98 98),Z2272,Z2272⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5222 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1571 63),Z5832,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u121 Z2538 121),Z3716⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5375,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1931,(R (R Z6848 u68 68) u98 98),Z1931,Z1931⟩,Z2720,Z3883⟩,⟨⟨(R Z968 u67 67),Z5545,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z2161,Z7365,Z2161,Z2161⟩,(R u57 Z2937 57),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R Z1233 u96 96),Z5729,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2313,(R Z7801 u98 98),Z2313,Z2313⟩,Z3357,Z5029⟩⟩,⟨⟨⟨Z456,Z5265,Z456,Z456⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,Z2635,Z3762⟩,⟨⟨(R u71 Z746 71),Z5400,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1997 7),(R Z6872 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z2777 62),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z1027,(R (R Z5605 u32 32) u96 96),Z1027,Z1027⟩,⟨Z2222,Z7581,Z2222,Z2222⟩,(R u62 (R u57 Z2971 57) 62),Z4871⟩,⟨⟨(R u28 Z1346 28),Z5750,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2362 62),Z7830,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3454,(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u28 Z556 28),Z5294,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u36 Z1826 36),Z6677,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u36 Z2669 36),Z3823⟩,⟨⟨Z797,(R (R Z5436 u32 32) u96 96),Z797,Z797⟩,⟨(R u36 Z2041 36),(R Z7003 u70 70),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u63 Z2843 63),Z4523⟩,⟨⟨Z1100,(R (R Z5623 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2248,Z7659,Z2248,Z2248⟩,(R u121 Z3058 121),Z4929⟩,⟨⟨(R u28 Z1402 28),Z5772,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2431,Z3564,Z5150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z5165,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u28 Z1410 28),Z5779,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2451 u127 127),Z3586⟩,⟨⟨(R u28 Z566 28),Z5300,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u36 Z1831 36),(R (R Z6744 u68 68) u74 74),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2675,Z3829⟩,⟨⟨(R Z808 u96 96),(R (R Z5441 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z2049 36),(R Z7023 u70 70),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z2858,Z4659⟩,⟨⟨(R u7 Z1137 7),(R (R Z5629 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2253 36),(R Z7705 u98 98),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R Z3092 u64 64),Z4944⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5201,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5809,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u128 Z2500 128),Z3671⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z5346 u32 32) u96 96),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1899,(R (R Z6810 u68 68) u98 98),Z1899,Z1899⟩,Z2701,Z3868⟩,⟨⟨Z917,Z5499,Z917,Z917⟩,⟨(R u121 Z2112 121),(R Z7167 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2902 u64 64),Z4794⟩,⟨⟨Z1195,(R (R Z5650 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2281,Z7778,Z2281,Z2281⟩,(R u128 (R u126 Z3302 126) 128),(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5239 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5841,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2563,Z3733⟩,⟨⟨(R u7 Z714 7),Z5380,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R Z6856 u68 68) u98 98),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R Z2744 u61 61),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u28 Z978 28),Z5573,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),Z7435,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122)⟩,(R u57 Z2947 57),Z4849⟩,⟨⟨(R u57 Z1248 57),Z5735,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R Z7810 u98 98),Z2336,Z2336⟩,Z3386,Z5040⟩⟩,⟨⟨⟨Z525,Z5272,Z525,Z525⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z6057 u70 70),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,Z2646,Z3780⟩,⟨⟨Z758,Z5406,Z758,Z758⟩,⟨(R u71 Z2016 71),(R Z6881 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z2787 62),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z1058,(R (R Z5611 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2237,Z7600,Z2237,Z2237⟩,(R u57 Z3021 57),Z4895⟩,⟨⟨Z1381,Z5757,Z1381,Z1381⟩,⟨Z2401,Z7838,Z2401,Z2401⟩,Z3498,(R (R Z5121 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5175,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1450,Z5784,Z1450,Z1450⟩,Z2459,Z3596⟩,⟨⟨(R (R (R Z596 u68 68) u74 74) u92 92),Z5308,(R (R (R Z596 u68 68) u74 74) u92 92),(R (R (R Z596 u68 68) u74 74) u92 92)⟩,⟨(R u36 Z1835 36),(R Z6755 u68 68),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2679,Z3835⟩,⟨⟨(R u1 Z830 1),Z5458,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2071,(R Z7030 u70 70),Z2071,Z2071⟩,(R Z2873 u127 127),Z4679⟩,⟨⟨(R u7 Z1149 7),(R (R Z5634 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2257 36),Z7713,(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R (R Z3121 u92 92) u122 122),Z4958⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5212,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1510 62),Z5817,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u57 Z2512 57),Z3677⟩,⟨⟨Z663,(R (R Z5350 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6816 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2710,Z3876⟩,⟨⟨Z942,(R (R Z5511 u32 32) u96 96),Z942,Z942⟩,⟨Z2145,(R Z7257 u98 98),Z2145,Z2145⟩,(R u128 Z2912 128),(R (R Z4813 u32 32) u96 96)⟩,⟨⟨Z1215,Z5713,Z1215,Z1215⟩,⟨(R Z2290 u100 100),Z7788,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3325,Z5007⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u70 70),(R (R Z5243 u32 32) u96 96),(R (R Z386 u68 68) u70 70),(R (R Z386 u68 68) u70 70)⟩,⟨(R u1 Z1666 1),Z5847,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2584 u18 18),Z3739⟩,⟨⟨(R u7 Z725 7),Z5386,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1981 7),(R (R Z6860 u68 68) u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2764,(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u28 Z990 28),(R (R Z5598 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2196,Z7457,Z2196,Z2196⟩,(R u121 Z2957 121),Z4862⟩,⟨⟨Z1288,Z5740,Z1288,Z1288⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7815 u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3424,Z5068⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),Z5278,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u36 Z1819 36),Z6329,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2662,Z3787⟩,⟨⟨Z773,Z5413,Z773,Z773⟩,⟨(R u71 Z2022 71),(R Z6929 u70 70),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2825,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R Z1073 u69 69),(R (R Z5615 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2241,Z7613,Z2241,Z2241⟩,(R u63 (R u57 Z3031 57) 63),Z4913⟩,⟨⟨(R Z1390 u92 92),Z5763,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2409 63),Z7846,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3522,(R (R Z5125 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5184,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1472 u61 61),Z5793,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2475 u64 64),Z3644⟩,⟨⟨Z609,Z5325,Z609,Z609⟩,⟨(R u36 Z1839 36),(R Z6760 u68 68),(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u36 Z2683 36),Z3854⟩,⟨⟨(R u82 (R u66 Z904 66) 82),Z5465,(R u82 (R u66 Z904 66) 82),(R u82 (R u66 Z904 66) 82)⟩,⟨Z2080,(R Z7044 u74 74),Z2080,Z2080⟩,Z2879,Z4745⟩,⟨⟨(R u71 Z1165 71),(R (R Z5639 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2262 36),Z7728,(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u62 Z3193 62),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5218,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,Z5828,Z1553,Z1553⟩,(R u57 Z2524 57),Z3712⟩,⟨⟨Z676,Z5370,Z676,Z676⟩,⟨Z1924,(R Z6834 u68 68),Z1924,Z1924⟩,(R Z2717 u100 100),Z3880⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R (R Z5517 u32 32) u96 96),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z2157,Z7273,Z2157,Z2157⟩,(R u57 Z2933 57),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R Z1229 u96 96),Z5723,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2299,(R Z7798 u98 98),Z2299,Z2299⟩,Z3351,Z5015⟩⟩,⟨⟨⟨Z450,Z5261,Z450,Z450⟩,⟨(R u36 Z1724 36),Z5854,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2613,Z3758⟩,⟨⟨(R u71 Z740 71),Z5393,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1992 7),(R Z6866 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z1003,(R (R Z5602 u32 32) u96 96),Z1003,Z1003⟩,⟨Z2214,Z7484,Z2214,Z2214⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4868⟩,⟨⟨(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),Z5745,(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122)⟩,⟨(R u62 Z2356 62),Z7827,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3446,(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u28 Z549 28),Z5285,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u36 Z1823 36),Z6633,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2666,Z3805⟩,⟨⟨Z788,(R (R Z5433 u32 32) u96 96),Z788,Z788⟩,⟨(R u36 Z2035 36),(R Z6976 u70 70),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u63 Z2833 63),(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z1078,(R (R Z5620 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2245,Z7628,Z2245,Z2245⟩,(R u121 Z3046 121),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u28 Z1396 28),Z5769,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2423,Z3534,Z5146⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R Z5195 u32 32) u96 96),Z267,Z267⟩,⟨Z1490,Z5800,Z1490,Z1490⟩,(R Z2480 u64 64),Z3658⟩,⟨⟨Z629,(R (R Z5342 u32 32) u96 96),Z629,Z629⟩,⟨Z1879,(R Z6784 u68 68),Z1879,Z1879⟩,Z2694,Z3861⟩,⟨⟨(R u82 Z908 82),Z5481,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u57 Z2086 57),(R Z7140 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2888,Z4774⟩,⟨⟨(R u71 Z1172 71),(R (R Z5644 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2274,(R Z7771 u98 98),Z2274,Z2274⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5233,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1572 63),Z5833,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u121 Z2544 121),Z3718⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),Z5376,(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,⟨Z1945,(R Z6849 u68 68),Z1945,Z1945⟩,Z2731,Z3884⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5548,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z2162,(R Z7372 u98 98),Z2162,Z2162⟩,(R u57 Z2939 57),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R Z1234 u96 96),Z5730,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2316 u61 61),(R Z7803 u98 98),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3372,Z5030⟩⟩,⟨⟨⟨Z459,Z5266,Z459,Z459⟩,⟨(R u36 Z1773 36),Z5860,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2637,Z3763⟩,⟨⟨(R u71 Z748 71),Z5401,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2007 71),(R Z6874 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z2780 62),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z1032,(R (R Z5606 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2223,Z7584,Z2223,Z2223⟩,(R u62 (R u57 Z2972 57) 62),Z4874⟩,⟨⟨(R u28 Z1347 28),Z5753,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2364 62),Z7831,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3455,(R (R Z5117 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u28 Z558 28),Z5295,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u36 Z1827 36),Z6685,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2670,Z3824⟩,⟨⟨Z799,(R (R Z5437 u32 32) u96 96),Z799,Z799⟩,⟨(R u36 Z2042 36),(R Z7004 u70 70),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2848,Z4527⟩,⟨⟨(R Z1101 u18 18),(R (R Z5625 u32 32) u96 96),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2249,(R Z7662 u98 98),Z2249,Z2249⟩,(R u121 Z3059 121),Z4935⟩,⟨⟨(R u28 Z1403 28),Z5774,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2438,Z3566,Z5151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5168,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1414 28),Z5780,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2452 u127 127),Z3589⟩,⟨⟨Z579,Z5301,Z579,Z579⟩,⟨(R u36 Z1832 36),(R Z6749 u68 68),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u36 Z2676 36),Z3830⟩,⟨⟨(R Z809 u96 96),Z5454,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2058,(R Z7024 u70 70),Z2058,Z2058⟩,Z2863,Z4663⟩,⟨⟨(R u7 Z1139 7),(R (R Z5630 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R Z7707 u98 98),Z2254,Z2254⟩,(R u128 Z3103 128),Z4945⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5206,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1499 u125 125),Z5811,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2502 u110 110),Z3672⟩,⟨⟨Z652,(R (R Z5347 u32 32) u96 96),Z652,Z652⟩,⟨Z1900,(R Z6811 u68 68),Z1900,Z1900⟩,Z2703,Z3873⟩,⟨⟨Z924,Z5501,Z924,Z924⟩,⟨(R u121 Z2115 121),(R Z7172 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2904 u64 64),Z4795⟩,⟨⟨(R Z1203 u32 32),Z5709,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2284,Z7779,Z2284,Z2284⟩,(R u128 (R u126 Z3304 126) 128),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z5240 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5843,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2572,Z3735⟩,⟨⟨(R u7 Z716 7),Z5382,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R Z6857 u68 68) u98 98),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,(R Z2745 u61 61),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u28 Z979 28),Z5579,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2189,Z7440,Z2189,Z2189⟩,(R (R u57 Z2948 57) u61 61),Z4859⟩,⟨⟨(R u121 Z1265 121),Z5736,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2339,(R Z7812 u98 98),Z2339,Z2339⟩,Z3388,Z5052⟩⟩,⟨⟨⟨Z529,Z5273,Z529,Z529⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z6213,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,Z2649,Z3782⟩,⟨⟨Z762,Z5409,Z762,Z762⟩,⟨(R u71 Z2018 71),(R Z6920 u70 70),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z2789 62),(R (R Z4441 u32 32) u96 96)⟩,⟨⟨Z1064,(R (R Z5612 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2238,Z7603,Z2238,Z2238⟩,(R u57 Z3022 57),Z4898⟩,⟨⟨Z1386,Z5759,Z1386,Z1386⟩,⟨Z2402,Z7843,Z2402,Z2402⟩,Z3503,(R (R Z5122 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z5178,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1459,Z5786,Z1459,Z1459⟩,Z2461,Z3611⟩,⟨⟨(R (R Z597 u68 68) u92 92),Z5310,(R (R Z597 u68 68) u92 92),(R (R Z597 u68 68) u92 92)⟩,⟨(R u36 Z1836 36),(R (R Z6756 u68 68) u98 98),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u36 Z2680 36),Z3837⟩,⟨⟨(R u82 Z901 82),Z5459,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z2072,(R Z7032 u70 70),Z2072,Z2072⟩,(R Z2875 u127 127),Z4711⟩,⟨⟨(R u71 Z1158 71),(R (R Z5635 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2258,Z7714,Z2258,Z2258⟩,(R u62 Z3189 62),Z4959⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5214,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1518 62),Z5820,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u57 Z2515 57),Z3707⟩,⟨⟨Z664,Z5363,Z664,Z664⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6830 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z2713 u100 100),Z3877⟩,⟨⟨Z948,(R (R Z5514 u32 32) u96 96),Z948,Z948⟩,⟨Z2147,Z7260,Z2147,Z2147⟩,(R u128 Z2913 128),Z4820⟩,⟨⟨Z1220,Z5714,Z1220,Z1220⟩,⟨(R Z2293 u100 100),Z7789,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3326,Z5010⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5244 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1672 1),Z5848,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2585 u18 18),Z3741⟩,⟨⟨(R u71 Z733 71),Z5388,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1986 7),(R (R Z6861 u68 68) u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R Z993 u18 18),(R (R Z5599 u32 32) u96 96),(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z2210,Z7458,Z2210,Z2210⟩,(R u121 Z2961 121),Z4863⟩,⟨⟨(R u28 Z1291 28),Z5741,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7823,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3425,Z5071⟩⟩,⟨⟨⟨(R Z544 u67 67),Z5279,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u36 Z1820 36),Z6333,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2663,Z3789⟩,⟨⟨Z776,Z5415,Z776,Z776⟩,⟨(R u71 Z2023 71),(R Z6931 u70 70),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2826,(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R (R Z5617 u32 32) u96 96),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2242,Z7614,Z2242,Z2242⟩,(R u57 Z3032 57),Z4914⟩,⟨⟨(R Z1391 u92 92),Z5764,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2411 63),Z7847,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3528,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5185,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1473 u61 61),Z5794,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2477 u64 64),Z3653⟩,⟨⟨Z620,(R (R Z5327 u32 32) u96 96),Z620,Z620⟩,⟨(R u36 Z1842 36),(R (R Z6771 u68 68) u98 98),(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R u36 Z2685 36),Z3858⟩,⟨⟨(R u82 Z905 82),Z5466,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R Z2081 u100 100),(R Z7073 u74 74),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2881,(R (R Z4755 u32 32) u96 96)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5640 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2269,Z7729,Z2269,Z2269⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5219,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u63 Z1566 63),Z5829,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z2525 57),Z3713⟩,⟨⟨Z677,Z5373,Z677,Z677⟩,⟨Z1925,(R Z6835 u68 68),Z1925,Z1925⟩,(R Z2718 u100 100),Z3881⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R (R Z5518 u32 32) u96 96),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z2159,Z7276,Z2159,Z2159⟩,(R u57 Z2935 57),(R (R Z4830 u32 32) u96 96)⟩,⟨⟨(R Z1230 u96 96),Z5725,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2304,(R Z7799 u98 98),Z2304,Z2304⟩,Z3353,Z5019⟩⟩,⟨⟨⟨Z452,Z5262,Z452,Z452⟩,⟨(R u36 Z1726 36),Z5855,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2632,Z3759⟩,⟨⟨(R u71 Z742 71),Z5394,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1993 7),(R Z6867 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2771 u125 125),Z4407⟩,⟨⟨(R (R Z1021 u68 68) u92 92),(R (R Z5603 u32 32) u96 96),(R (R Z1021 u68 68) u92 92),(R (R Z1021 u68 68) u92 92)⟩,⟨Z2217,Z7488,Z2217,Z2217⟩,(R u62 (R u57 Z2966 57) 62),Z4869⟩,⟨⟨Z1341,Z5747,Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z7828,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3451,(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u28 Z552 28),Z5286,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u36 Z1824 36),Z6653,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2667,Z3806⟩,⟨⟨Z791,(R (R Z5434 u32 32) u96 96),Z791,Z791⟩,⟨(R u36 Z2036 36),(R Z6988 u70 70),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u63 Z2834 63),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z1079,(R (R Z5621 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2246,Z7630,Z2246,Z2246⟩,(R u121 Z3047 121),Z4927⟩,⟨⟨(R u28 Z1397 28),Z5770,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2428,Z3545,Z5148⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),Z5197,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5802,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2489,Z3663⟩,⟨⟨Z635,(R (R Z5343 u32 32) u96 96),Z635,Z635⟩,⟨Z1893,(R Z6789 u68 68),Z1893,Z1893⟩,Z2696,Z3862⟩,⟨⟨(R u82 (R u66 Z909 66) 82),Z5489,(R u82 (R u66 Z909 66) 82),(R u82 (R u66 Z909 66) 82)⟩,⟨(R u57 Z2089 57),(R Z7155 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2890,(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u71 Z1174 71),(R (R Z5645 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2275,(R Z7772 u98 98),Z2275,Z2275⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5236 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1574 u32 32),Z5835,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R Z2556 u81 81) u97 97),Z3719⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),Z5377,(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,⟨Z1948,(R Z6851 u68 68),Z1948,Z1948⟩,(R Z2740 u61 61),Z3885⟩,⟨⟨Z970,Z5568,Z970,Z970⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7375 u98 98),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,(R u57 Z2940 57),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨Z1235,Z5732,Z1235,Z1235⟩,⟨(R Z2318 u61 61),(R Z7806 u98 98),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3375,Z5034⟩⟩,⟨⟨⟨Z493,Z5269,Z493,Z493⟩,⟨Z1791,Z5864,Z1791,Z1791⟩,Z2638,Z3775⟩,⟨⟨(R u71 Z749 71),Z5403,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2010 71),(R Z6875 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z2781 62),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z1049,(R (R Z5608 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2224,Z7586,Z2224,Z2224⟩,Z3018,Z4876⟩,⟨⟨(R u28 Z1349 28),Z5754,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2365 62),Z7832,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3456,(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u28 Z560 28),Z5296,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u36 Z1828 36),Z6689,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2671,Z3826⟩,⟨⟨Z802,(R (R Z5438 u32 32) u96 96),Z802,Z802⟩,⟨Z2044,(R Z7005 u70 70),Z2044,Z2044⟩,Z2852,Z4539⟩,⟨⟨(R Z1102 u18 18),(R (R Z5626 u32 32) u96 96),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u36 Z2250 36),Z7678,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u121 Z3060 121),Z4937⟩,⟨⟨(R u28 Z1404 28),Z5775,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2440,Z3570,Z5154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5173,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5781,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R Z2453 u127 127),Z3591⟩,⟨⟨(R (R (R Z593 u68 68) u74 74) u92 92),Z5305,(R (R (R Z593 u68 68) u74 74) u92 92),(R (R (R Z593 u68 68) u74 74) u92 92)⟩,⟨(R u36 Z1833 36),(R Z6751 u68 68),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2677,Z3831⟩,⟨⟨(R Z810 u96 96),Z5456,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2059,(R Z7026 u70 70),Z2059,Z2059⟩,Z2864,Z4665⟩,⟨⟨(R u7 Z1141 7),(R (R Z5632 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,(R Z7708 u98 98),Z2255,Z2255⟩,Z3105,Z4950⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5209 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 Z1507 62),Z5812,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2507,Z3674⟩,⟨⟨Z653,(R (R Z5348 u32 32) u96 96),Z653,Z653⟩,⟨Z1905,(R Z6813 u68 68),Z1905,Z1905⟩,Z2705,Z3874⟩,⟨⟨Z926,Z5503,Z926,Z926⟩,⟨(R u121 Z2121 121),Z7198,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z2909 128),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨Z1209,Z5710,Z1209,Z1209⟩,⟨Z2287,Z7780,Z2287,Z2287⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128),Z5002⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R Z5241 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5844,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2581,Z3737⟩,⟨⟨(R u7 Z720 7),Z5383,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1975 u70 70) u98 98) u110 110) u118 118),(R (R Z6858 u68 68) u98 98),(R (R (R (R Z1975 u70 70) u98 98) u110 110) u118 118),(R (R (R (R Z1975 u70 70) u98 98) u110 110) u118 118)⟩,Z2757,Z4155⟩,⟨⟨(R u28 Z987 28),Z5582,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2190,(R Z7453 u98 98),Z2190,Z2190⟩,(R u121 Z2955 121),Z4860⟩,⟨⟨(R u121 Z1268 121),Z5738,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7813 u98 98),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3390,Z5054⟩⟩,⟨⟨⟨(R (R Z540 u67 67) u73 73),Z5275,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6273,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2660,Z3784⟩,⟨⟨Z765,Z5410,Z765,Z765⟩,⟨(R u71 Z2019 71),(R Z6923 u70 70),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z2790 62),(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R (R Z5613 u32 32) u96 96),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2239,(R Z7605 u98 98),Z2239,Z2239⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R Z1388 u92 92),Z5761,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2404 63),Z7844,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3505,(R (R Z5123 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z5180,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1469 u61 61),Z5790,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2463,Z3613⟩,⟨⟨(R (R (R Z598 u68 68) u74 74) u92 92),(R (R Z5314 u32 32) u96 96),(R (R (R Z598 u68 68) u74 74) u92 92),(R (R (R Z598 u68 68) u74 74) u92 92)⟩,⟨(R u36 Z1837 36),(R Z6757 u68 68),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2681,Z3839⟩,⟨⟨(R u82 (R u66 Z902 66) 82),Z5460,(R u82 (R u66 Z902 66) 82),(R u82 (R u66 Z902 66) 82)⟩,⟨(R Z2077 u100 100),(R Z7033 u70 70),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z2876 u127 127),Z4734⟩,⟨⟨(R u71 Z1161 71),(R (R Z5636 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2259 36),Z7723,(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u62 Z3191 62),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5215,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1519 62),Z5821,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u57 Z2516 57),Z3708⟩,⟨⟨Z669,Z5364,Z669,Z669⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6831 u68 68) u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2715 u100 100),Z3878⟩,⟨⟨Z950,(R (R Z5515 u32 32) u96 96),Z950,Z950⟩,⟨Z2151,(R Z7265 u98 98),Z2151,Z2151⟩,(R u128 Z2921 128),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨Z1221,Z5715,Z1221,Z1221⟩,⟨(R Z2294 u100 100),Z7791,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3335,Z5013⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5245 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u36 Z1714 36),Z5850,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R Z2586 u18 18),Z3754⟩,⟨⟨(R u71 Z736 71),Z5390,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1987 7),(R Z6864 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u82 Z997 82),(R (R Z5600 u32 32) u96 96),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2212,Z7460,Z2212,Z2212⟩,(R u121 Z2962 121),Z4865⟩,⟨⟨(R u28 Z1300 28),Z5743,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2351 62),Z7824,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3427,(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z545 u67 67) u73 73),Z5282,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u36 Z1821 36),Z6337,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2664,Z3801⟩,⟨⟨(R Z779 u32 32),(R (R Z5418 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2024,(R Z6945 u70 70),Z2024,Z2024⟩,(R u63 Z2827 63),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R (R Z5618 u32 32) u96 96),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2243,Z7615,Z2243,Z2243⟩,(R u57 Z3033 57),Z4921⟩,⟨⟨(R Z1392 u92 92),Z5766,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2413 63),Z7849,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3531,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5190,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1485,Z5796,Z1485,Z1485⟩,(R Z2478 u64 64),Z3654⟩,⟨⟨Z625,Z5338,Z625,Z625⟩,⟨(R u36 Z1844 36),(R Z6774 u68 68),(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R u36 Z2686 36),Z3859⟩,⟨⟨(R u82 (R u66 Z906 66) 82),Z5469,(R u82 (R u66 Z906 66) 82),(R u82 (R u66 Z906 66) 82)⟩,⟨(R Z2082 u100 100),(R Z7078 u74 74),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2882,Z4768⟩,⟨⟨(R u71 Z1169 71),(R (R Z5641 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2271,Z7732,Z2271,Z2271⟩,(R u63 Z3231 63),(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5220,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u63 Z1569 63),Z5830,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 Z2535 121),Z3715⟩,⟨⟨(R (R (R Z699 u70 70) u74 74) u94 94),Z5374,(R (R (R Z699 u70 70) u74 74) u94 94),(R (R (R Z699 u70 70) u74 74) u94 94)⟩,⟨Z1928,(R Z6837 u68 68),Z1928,Z1928⟩,Z2719,Z3882⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R (R Z5519 u32 32) u96 96),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z2160,Z7283,Z2160,Z2160⟩,(R u57 Z2936 57),(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R Z1232 u96 96),Z5728,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2310,(R Z7800 u98 98),Z2310,Z2310⟩,Z3355,Z5027⟩⟩,⟨⟨⟨Z453,Z5264,Z453,Z453⟩,⟨Z1729,Z5857,Z1729,Z1729⟩,Z2634,Z3760⟩,⟨⟨(R u71 Z745 71),Z5395,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1996 7),(R Z6869 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z2774 62),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z1023,(R (R Z5604 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2219,Z7579,Z2219,Z2219⟩,(R u62 (R u57 Z2970 57) 62),Z4870⟩,⟨⟨(R u28 Z1344 28),Z5748,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u62 Z2360 62),Z7829,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3452,Z5111⟩⟩,⟨⟨⟨(R u28 Z554 28),Z5290,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u36 Z1825 36),Z6673,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2668,Z3808⟩,⟨⟨Z795,(R (R Z5435 u32 32) u96 96),Z795,Z795⟩,⟨Z2038,(R Z6990 u70 70),Z2038,Z2038⟩,(R u63 Z2836 63),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R Z1098 u18 18),(R (R Z5622 u32 32) u96 96),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u36 Z2247 36),Z7656,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u121 Z3048 121),Z4928⟩,⟨⟨(R u28 Z1398 28),Z5771,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2429,Z3563,Z5149⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),Z5198,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5804,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u128 Z2490 128),Z3665⟩,⟨⟨Z641,(R (R Z5344 u32 32) u96 96),Z641,Z641⟩,⟨Z1894,(R Z6807 u68 68),Z1894,Z1894⟩,Z2697,Z3863⟩,⟨⟨(R u82 (R u66 Z910 66) 82),Z5492,(R u82 (R u66 Z910 66) 82),(R u82 (R u66 Z910 66) 82)⟩,⟨(R u57 Z2091 57),(R Z7163 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z2899 u64 64),Z4790⟩,⟨⟨(R u71 Z1175 71),(R (R Z5647 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2278,(R Z7773 u98 98),Z2278,Z2278⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5237 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1590,Z5839,Z1590,Z1590⟩,Z2560,Z3721⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),Z5378,(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,⟨Z1949,(R Z6852 u68 68),Z1949,Z1949⟩,(R Z2741 u61 61),Z3886⟩,⟨⟨(R u28 Z975 28),Z5569,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z7388,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,(R u57 Z2945 57),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u57 Z1239 57),Z5733,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2319 u61 61),(R Z7808 u98 98),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3382,Z5036⟩⟩,⟨⟨⟨Z503,Z5270,Z503,Z503⟩,⟨Z1808,Z5866,Z1808,Z1808⟩,Z2642,Z3776⟩,⟨⟨(R u71 Z751 71),Z5404,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2012 71),(R Z6876 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 Z2783 62),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z1051,(R (R Z5609 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2225,Z7587,Z2225,Z2225⟩,(R u63 (R u57 Z3019 57) 63),Z4877⟩,⟨⟨Z1367,Z5755,Z1367,Z1367⟩,⟨(R u62 Z2367 62),Z7834,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3458,(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u28 Z563 28),Z5298,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u36 Z1829 36),Z6705,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u36 Z2672 36),Z3827⟩,⟨⟨Z806,(R (R Z5439 u32 32) u96 96),Z806,Z806⟩,⟨(R u36 Z2047 36),(R Z7007 u70 70),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2854,Z4623⟩,⟨⟨(R u82 Z1103 82),(R (R Z5627 u32 32) u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u36 Z2251 36),Z7700,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3071,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u28 Z1408 28),Z5776,(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R Z2448 u127 127),Z3575,Z5158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27387 ok27387)
