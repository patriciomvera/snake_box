import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1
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
private def s29849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 810733699665920028) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9150593983432754987092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023639) (lf 6272631656766815633428) (lf 2023639) (lf 2023639))) (node (node (lf 684626317392527492) (lf 1026920779659116598) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102266058326154) (lf 837764093523214380) (lf 102266058326154) (lf 102266058326154)) (node (lf 12396576851988690042896) (lf 1103496267847827476) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3440925) (lf 8191183113528157863958) (lf 3440925) (lf 3440925))) (node (node (lf 46732801155093) (lf 981901276059746388) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 963869283149594676) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 8559955857719852957704) (lf 1794139) (lf 1794139)) (node (lf 3244369) (lf 855777391849898026) (lf 3244369) (lf 3244369))) (node (node (lf 50031738724379) (lf 702645111867277336) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9150566947541339553850) (lf 12685058221) (lf 12685058221)) (node (lf 13134550210374361710628) (lf 6789068428839538032652) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 123154362793995))) (node (node (node (lf 1204359) (lf 1008900883591462956) (lf 1204359) (lf 1204359)) (node (lf 55528357404677) (lf 9150404801462079504412) (lf 55528357404677) (lf 55528357404677)) (node (lf 12101532530700077023300) (lf 1008926170144309338) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 25770786912) (lf 936830091722620948) (lf 25770786912) (lf 25770786912))) (node (node (lf 95118293082253) (lf 981886979388424203) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 954857686116761644) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1103496269055787046) (lf 14295916739) (lf 14295916739)) (node (lf 3522861) (lf 6789149501329412243482) (lf 3522861) (lf 3522861))) (node (node (lf 6641530511650192507012) (lf 1008923973335646294) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 8264979114614571089974) (lf 1515577) (lf 1515577)) (node (lf 999920078253801626) (lf 738665108900970504) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490139) (lf 936856480001851440) (lf 3490139) (lf 3490139))) (node (node (lf 15944730714125) (lf 9150395792063801491480) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 963886874261880904) (lf 1564861) (lf 1564861)) (node (lf 66527500755045) (lf 6051225687487578062860) (lf 66527500755045) (lf 66527500755045)) (lf 837753102903230488))) (node (node (node (lf 2483134469) (lf 954862086377865268) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 8265060165114212745244) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104516) (lf 136347495776358) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3326217) (lf 7674737328758622568468) (lf 3326217) (lf 3326217))) (node (node (lf 1302663) (lf 116557292929096) (lf 1302663) (lf 1302663)) (node (lf 12550840499) (lf 819754093060210740) (lf 12550840499) (lf 12550840499)) (node (lf 14832803989) (lf 1103509465208782916) (lf 14832803989) (lf 14832803989)) (node (lf 3309881) (lf 6789167521225479897124) (lf 3309881) (lf 3309881))) (node (node (lf 118209782161559) (lf 1117012563684425818) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 9150539923744552026166) (lf 16711622837) (lf 16711622837)) (node (lf 12913148743045081579550) (lf 828737101985349640) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309929) (lf 8560199078488010473528) (lf 3309929) (lf 3309929))) (node (node (lf 8117414155484147122316) (lf 1026904284635660312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 119853881704520) (lf 15235375299) (lf 15235375299)) (node (lf 974947) (lf 7010528436916257636364) (lf 974947) (lf 974947)) (lf 1026904284635267083))) (node (node (node (lf 188423) (lf 837769590141796363) (lf 188423) (lf 188423)) (node (lf 15637880969) (lf 1026906483793362972) (lf 15637880969) (lf 15637880969)) (node (lf 936861435992506508) (lf 1103463281961631756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3277077) (lf 7305658333195195957270) (lf 3277077) (lf 3277077))) (node (node (lf 1543675923) (lf 136348502523976) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 963869282075738164) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15101255893) (lf 7453115184498247565320) (lf 15101255893) (lf 15101255893)) (node (lf 3162439) (lf 7231952430489609371686) (lf 3162439) (lf 3162439))) (node (node (lf 10268893333) (lf 1117018059967332363) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 954865381221662778) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843421) (lf 7453367386077380771848) (lf 1843421) (lf 1843421)) (lf 3375481)) (node (node (lf 14966579351) (lf 8412724187497681911832) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 9150566957436944203852) (lf 125907840311491) (lf 125907840311491)) (node (lf 1728691) (lf 8191237151226128269324) (lf 1728691) (lf 1728691)) (lf 837755301926486044)))) (node (node (node (node (lf 155659) (lf 810742500255236140) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 8412526031313100505116) (lf 12013838499) (lf 12013838499)) (node (lf 13356253318) (lf 1117009263874359380) (lf 13356253318) (lf 13356253318)) (node (lf 8121032761) (lf 7674584206371291693076) (lf 8121032761) (lf 8121032761))) (node (node (lf 352267) (lf 100064887128118) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 918828887084433452) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 1103490770423824406) (lf 14027432081) (lf 14027432081)) (node (lf 3227941) (lf 7453367393773962166294) (lf 3227941) (lf 3227941))) (node (node (lf 83418980840614172431630340) (lf 1008922874092453972) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 981883681659109428) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275482) (lf 7010438362724686807048) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424597) (lf 7453313361573549899818) (lf 3424597) (lf 3424597))) (node (node (lf 120407194837147) (lf 8264916047727113371672) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 9150593969139103825978) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474179749) (lf 7453151215494289850380) (lf 128108474179749) (lf 128108474179749)) (lf 702645106632753163))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 8412553052910864777244) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 119853881802842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3252619) (lf 7305739396888977145876) (lf 3252619) (lf 3252619))) (node (node (lf 7526974222789667537028) (lf 1026922976333217803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 134704133701680) (lf 14698569923) (lf 14698569923)) (node (lf 3260721) (lf 7453250302382673575962) (lf 3260721) (lf 3260721))) (node (node (lf 7822230220957683957892) (lf 117657073172566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119897) (lf 954863182198407222) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853205) (lf 6789149491433807593480) (lf 14832853205) (lf 14832853205)) (node (lf 3440993) (lf 7305766438277950718008) (lf 3440993) (lf 3440993))) (node (node (lf 156132597465100) (lf 8264961083723387158552) (lf 156132597465100) (lf 156132597465100)) (node (lf 1597507) (lf 116555078336584) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760200) (lf 7231817308207136849932) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 918817896196046872))) (node (node (node (lf 9463472261) (lf 981883684142137396) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 8412670146501176623132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920055308) (lf 1103472077786349576) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3260685) (lf 8560199058696801173524) (lf 3260685) (lf 3260685))) (node (node (lf 3288473613) (lf 117657073008712) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 8264961099116549947444) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1103496271471706186) (lf 52232641372183) (lf 52232641372183)) (node (lf 3473723) (lf 1044925280483147812) (lf 3473723) (lf 3473723))) (node (node (lf 7895918115861830975622) (lf 123154362843232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515673) (lf 9150548930943806783542) (lf 1515673) (lf 1515673)) (node (lf 15101321375) (lf 7010591485112017682440) (lf 15101321375) (lf 15101321375)) (node (lf 3457387) (lf 7674737351848366751806) (lf 3457387) (lf 3457387))) (node (node (lf 6375596059) (lf 7896125281440327368728) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 123152416637000) (lf 55530505150531) (lf 55530505150531)) (node (lf 811059) (lf 7674611223571009454092) (lf 811059) (lf 811059)) (lf 1116976279532273688))) (node (node (node (lf 1237127) (lf 100064886849590) (lf 1237127) (lf 1237127)) (node (lf 1044936279761125512) (lf 1116978477548781596) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436465227) (lf 134699570036748) (lf 5436465227) (lf 5436465227)) (node (lf 3277079) (lf 7305676347593705472022) (lf 3277079) (lf 3277079))) (node (node (lf 5570224147) (lf 954875280517398604) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 98962892193844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255833) (lf 5682263782215928414216) (lf 15101255833) (lf 15101255833)) (node (lf 3293511) (lf 8191183122324250886182) (lf 3293511) (lf 3293511))) (node (node (lf 10268893321) (lf 136347495743499) (lf 10268893321) (lf 10268893321)) (node (lf 855787295844221098) (lf 1026922976333332538) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913040483) (lf 7674737322161552801800) (lf 6913040483) (lf 6913040483)) (lf 3473785)) (node (node (lf 1302681) (lf 1026904284770107416) (lf 1302681) (lf 1302681)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007253) (lf 6272568606372032331796) (lf 2007253) (lf 2007253)) (lf 954848891969896476)))) (node (node (node (node (lf 548883) (lf 837764098019508268) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 6863008536317934354460) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1008923971389489238) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007261) (lf 7674593213570546450452) (lf 2007261) (lf 2007261))) (node (node (lf 1400971) (lf 102263641669690) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1008900880974020652) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1103492969715548186) (lf 5839167571) (lf 5839167571)) (node (lf 3260711) (lf 7453376400973216923670) (lf 3260711) (lf 3260711))) (node (node (lf 117110136283283) (lf 116555346771979) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 1008905279691817012) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350219) (lf 7674521149379438624776) (lf 122610379350219) (lf 122610379350219)) (node (lf 3359063) (lf 7674728333653995716650) (lf 3359063) (lf 3359063))) (node (node (lf 120409073901723) (lf 6715425574329711493144) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 1116994970223198266) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867796758692) (lf 5682272791614206427148) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 774702708119928856))) (node (node (node (lf 1597603) (lf 837768490630152203) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 963856087936204828) (lf 11611185285) (lf 11611185285)) (node (lf 119860459298954) (lf 1026943867457142880) (lf 119860459298954) (lf 119860459298954)) (node (lf 3350935) (lf 8560117993903508357140) (lf 3350935) (lf 3350935))) (node (node (lf 253969) (lf 102261695397899) (lf 253969) (lf 253969)) (node (lf 1369121227842879504) (lf 1008900881376870444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 46734814781461) (lf 1103496270263746616) (lf 46734814781461) (lf 46734814781461)) (node (lf 3391797) (lf 7674674281662374150170) (lf 3391797) (lf 3391797))) (node (node (lf 30238650343447) (lf 1008926172358901850) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 1026920777310076982) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037)) (node (lf 3391845) (lf 7453367412465659838520) (lf 3391845) (lf 3391845))) (node (node (lf 14832345243) (lf 7822257240352062128152) (lf 14832345243) (lf 14832345243)) (node (lf 13356277955) (lf 1008923970718318664) (lf 13356277955) (lf 13356277955)) (node (lf 2040041) (lf 7231862344203410636812) (lf 2040041) (lf 2040041)) (lf 963853892201398296))) (node (node (node (lf 10000375941) (lf 1026919680415924276) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 8043744272225569259548) (lf 11208532105) (lf 11208532105)) (node (lf 121509793849541) (lf 1103483072902791176) (lf 121509793849541) (lf 121509793849541)) (node (lf 3211535) (lf 6272586621870053474326) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 123154362794056) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 837768491569725492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134423) (lf 5534653800828964536328) (lf 14430134423) (lf 14430134423)) (node (lf 3244351) (lf 7674737337554715590692) (lf 3244351) (lf 3244351))) (node (node (lf 1253401) (lf 123152416636939) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1008906378935009334) (lf 1531963) (lf 1531963)) (node (lf 14967038111) (lf 7674674271766769500168) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 8560181070686570725444) (lf 3482023) (lf 3482023))) (node (node (lf 1302683) (lf 8412670144302153367576) (lf 1302683) (lf 1302683)) (node (lf 55531042054213) (lf 1117018059967332424) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007267) (lf 1044912086343614476) (lf 2007267) (lf 2007267)) (lf 774704907143184412))) (node (node (node (lf 40133852209157) (lf 954863182198259723) (lf 40133852209157) (lf 40133852209157)) (node (lf 58827831877675) (lf 8412526040109193527340) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1103466581033435156) (lf 6375989323) (lf 6375989323)) (node (lf 3424537) (lf 828744798566744086) (lf 3424537) (lf 3424537))) (node (node (lf 12013723795) (lf 1008918476045942860) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 918833286875807796) (lf 1499191) (lf 1499191)) (node (lf 16711852185) (lf 666607514862911496) (lf 16711852185) (lf 16711852185)) (node (lf 3162443) (lf 7674728331454972461094) (lf 3162443) (lf 3162443))) (node (node (lf 1253525) (lf 136348770959466) (lf 1253525) (lf 1253525)) (node (lf 855786745484361882) (lf 8265060181606887161914) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789635) (lf 8191291192222633558024) (lf 15369789635) (lf 15369789635)) (lf 3219847)) (node (node (lf 15100780689) (lf 1116976278525493272) (lf 15100780689) (lf 15100780689)) (node (lf 1026932878448541828) (lf 1117004865827848268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121147479) (lf 7453160227091591118868) (lf 8121147479) (lf 8121147479)) (lf 963856091493089308)))) (node (node (node (node (lf 1138821) (lf 954857684640038923) (lf 1138821) (lf 1138821)) (node (lf 29140078338083) (lf 8264961085922410414108) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874309) (lf 117654858547286) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023647) (lf 7010528441314304147476) (lf 2023647) (lf 2023647))) (node (node (lf 80999653353768227677749252) (lf 954865381221548043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103365704237196) (lf 1116987273641525292) (lf 103365704237196) (lf 103365704237196)) (node (lf 5839151123) (lf 1103496268921569316) (lf 5839151123) (lf 5839151123)) (node (lf 3309867) (lf 7674755344256643710998) (lf 3309867) (lf 3309867))) (node (node (lf 99516339626117) (lf 1117009265149542484) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 98963160875060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 6272586614173472079880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359067) (lf 936849882931986480) (lf 3359067) (lf 3359067))) (node (node (lf 8043618172539944263818) (lf 8264952076524132401176) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911309471) (lf 1026932871938015304) (lf 105015911309471) (lf 105015911309471)) (node (lf 13208400238713586335814) (lf 7231799293808627335180) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 819738698689216523))) (node (node (node (lf 1409359877) (lf 918833285130780683) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 85768752660508) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 1117015860944126048) (lf 44535388921925) (lf 44535388921925)) (node (lf 3211529) (lf 7453367392674450538516) (lf 3211529) (lf 3211529))) (node (node (lf 1187979) (lf 1116994971498381370) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 186922681532436) (lf 1103509464806129726) (lf 186922681532436) (lf 186922681532436)) (node (lf 3522869) (lf 7674728324857902694426) (lf 3522869) (lf 3522869))) (node (node (lf 84022336846697872777953286) (lf 119853613269003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 8265060179407863906358) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 7010528434717234380808) (lf 14832738461) (lf 14832738461)) (node (lf 3539301) (lf 7674737348549831868472) (lf 3539301) (lf 3539301))) (node (node (lf 12684861589) (lf 918817891968155672) (lf 12684861589) (lf 12684861589)) (node (lf 13624729795) (lf 1117010363385823304) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 7231871351402665394188) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008889888475185176))) (node (node (node (lf 13221666949) (lf 1116991671687872519) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 9150566931048665137180) (lf 15637733513) (lf 15637733513)) (node (lf 114912724033677) (lf 1103492968507588616) (lf 114912724033677) (lf 114912724033677)) (node (lf 3326223) (lf 6272631657866327261206) (lf 3326223) (lf 3326223))) (node (node (lf 1187977) (lf 9060532296) (lf 1187977) (lf 1187977)) (node (lf 1387139475112869924) (lf 837768493582991412) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430036119) (lf 630578717843881992) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 7453250308979743342630) (lf 3547567) (lf 3547567))) (node (node (lf 31337759285257) (lf 1117015862219309152) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414164371814563866) (lf 9150611981338590085174) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321425) (lf 7305766411889671651336) (lf 15101321425) (lf 15101321425)) (node (lf 3473779) (lf 8560226107782356140102) (lf 3473779) (lf 3473779))) (node (node (lf 10671579287) (lf 9150548914451132366872) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 8265096220299510841420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023635) (lf 7674674273965792755724) (lf 2023635) (lf 2023635)) (lf 819740903148535836))) (node (node (node (lf 9740205138888510980100) (lf 981884783653765174) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 7896026213243641315372) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412361) (lf 134700106907668) (lf 53331750412361) (lf 53331750412361)) (node (lf 3277083) (lf 7010591492808599076886) (lf 3277083) (lf 3277083))) (node (node (lf 7748434236364146507923) (lf 1117004866834595916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 954862083894837300) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867253227672) (lf 7305577260705321746440) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 3440973) (lf 8191246172719034187814) (lf 3440973) (lf 3440973))) (node (node (lf 1253513) (lf 702645109585575960) (lf 1253513) (lf 1253513)) (node (lf 12685107357) (lf 8265105217603160948794) (lf 12685107357) (lf 12685107357)) (node (lf 57731139264581) (lf 6051198665889813790732) (lf 57731139264581) (lf 57731139264581)) (lf 83571943604235)) (node (node (lf 1843353) (lf 8412490002516081475612) (lf 1843353) (lf 1843353)) (node (lf 56629748359235) (lf 9150566961834990714964) (lf 56629748359235) (lf 56629748359235)) (node (lf 7986667575) (lf 693635709696950292) (lf 7986667575) (lf 7986667575)) (lf 1008892087766876188))))) (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 7822230220953321111580) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1026937270118940756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023607) (lf 738671705970737172) (lf 2023607) (lf 2023607))) (node (node (lf 1138699) (lf 1026920777309929483) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 8264979109117012951084) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 1103509461987557396) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3473693) (lf 8560117995003019984918) (lf 3473693) (lf 3473693))) (node (node (lf 46732801187861) (lf 981901273039798283) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 9150548929844295155764) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 5682272789415183171592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342673) (lf 891806189405732906) (lf 3342673) (lf 3342673))) (node (node (lf 85231410240267290920763402) (lf 9150287705672744402968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058205) (lf 8412724206189379584058) (lf 12685058205) (lf 12685058205)) (node (lf 1603336999258325028) (lf 7010429357724455305228) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 9060532235))) (node (node (node (lf 1335431) (lf 1008900883859898412) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 837755297430192156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101532530700077006856) (lf 9150593986731289870426) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3162371) (lf 1044916484390125588) (lf 3162371) (lf 3162371))) (node (node (lf 112711552868493) (lf 981886982677020730) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 134701583302698) (lf 14295916691) (lf 14295916691)) (node (lf 3178801) (lf 765696602269892634) (lf 3178801) (lf 3178801))) (node (node (lf 7822122132367603810436) (lf 1008923970718318603) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 8412553067204515938358) (lf 31339772813337) (lf 31339772813337)) (node (lf 990912328639266970) (lf 6789140484234552836104) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3539291) (lf 936857579513495600) (lf 3539291) (lf 3539291))) (node (node (lf 156132597514260) (lf 819738699897421848) (lf 156132597514260) (lf 156132597514260)) (node (lf 1564857) (lf 981901273039798344) (lf 1564857) (lf 1564857)) (node (lf 57731273498697) (lf 6125012663782550487052) (lf 57731273498697) (lf 57731273498697)) (lf 83571943997464))) (node (node (node (lf 4630618117) (lf 963869282075574283) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 7896161312436369653788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12248998395249496195084) (lf 1103458883646619656) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3178765) (lf 8191246162823429537812) (lf 3178765) (lf 3178765))) (node (node (lf 86871083401350) (lf 116553870278667) (lf 86871083401350) (lf 86871083401350)) (node (lf 12148170915) (lf 7527091336166825705524) (lf 12148170915) (lf 12148170915)) (node (lf 14295802005) (lf 1103496271203270726) (lf 14295802005) (lf 14295802005)) (node (lf 3359035) (lf 7010528450110397169700) (lf 3359035) (lf 3359035))) (node (node (lf 118209782145171) (lf 1026943869403299936) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 8265105215404137693238) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 882780298319101960) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359083) (lf 8560226100085774745656) (lf 3359083) (lf 3359083))) (node (node (lf 1302559) (lf 83569997840408) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1117012562409111624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974931) (lf 7231889365801174908940) (lf 974931) (lf 974931)) (lf 1026904287253135384))) (node (node (node (lf 319495) (lf 837769595577647158) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 1026906484061798428) (lf 101166211170440) (lf 101166211170440)) (node (lf 990906280989769868) (lf 1103466580496564236) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3162391) (lf 765694403246637078) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 136348770959432) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 981883680853655604) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711868629) (lf 7674476113383164837896) (lf 16711868629) (lf 16711868629)) (node (lf 3211591) (lf 7305739406784581795878) (lf 3211591) (lf 3211591))) (node (node (lf 10268893321) (lf 1117018061242564708) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276699) (lf 963872580610621498) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305041) (lf 7674728314962298044424) (lf 15101305041) (lf 15101305041)) (lf 3408249)) (node (node (lf 14966841503) (lf 1008889886260592664) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 8412724216084984234060) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108019663920054450) (lf 8560172032700990390284) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 85770967253020)))) (node (node (node (node (lf 286731) (lf 819749699241558060) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 810733701679185948) (lf 15235063971) (lf 15235063971)) (node (lf 14362927238) (lf 8265123247394833252438) (lf 14362927238) (lf 14362927238)) (node (lf 1693419988264484920) (lf 6272640663966070390804) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 614411) (lf 1116992772206690358) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 954857684640268332) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 1103496267982045206) (lf 15101206673) (lf 15101206673)) (node (lf 3162407) (lf 7674728322658879438870) (lf 3162407) (lf 3162407))) (node (node (lf 117108257235091) (lf 1026937272333533268) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 9150566944242804670516) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224209946) (lf 7231799291609604079624) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473749) (lf 7674674290458467172394) (lf 3473749) (lf 3473749))) (node (node (lf 102814874558611) (lf 8412490000317058220056) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179320012783646) (lf 1026922976467779642) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1099005867797004484) (lf 7674512144379207122956) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 702645114081869848))) (node (node (node (lf 1597579) (lf 819754097288069172) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 9150422815860589019164) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 1117012562409209946) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3260675) (lf 7453313349478921994260) (lf 3260675) (lf 3260675))) (node (node (lf 7527046280383705464964) (lf 1026922978950807610) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842879504) (lf 8265123224305089069100) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569875) (lf 134705744511024) (lf 14698569875) (lf 14698569875)) (node (lf 3309873) (lf 7231952423892539605018) (lf 3309873) (lf 3309873))) (node (node (lf 7822230220957885309060) (lf 1117010364392734806) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405154423445291032) (lf 963870381587365942) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14832853197) (lf 7231871349203642138632) (lf 14832853197) (lf 14832853197)) (node (lf 3490145) (lf 7674701319752812838968) (lf 3490145) (lf 3490145))) (node (node (lf 10537361557) (lf 8412535036313332006936) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 116555346772040) (lf 4765294659) (lf 4765294659)) (node (lf 16712016101) (lf 7305604284502109274124) (lf 16712016101) (lf 16712016101)) (lf 954846692946640920))) (node (node (node (lf 10000343173) (lf 1008905281637974068) (lf 10000343173) (lf 10000343173)) (node (lf 12282290339) (lf 954848889755303964) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082885) (lf 1103473177297993736) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293453) (lf 8191291198819703324692) (lf 3293453) (lf 3293453))) (node (node (lf 5435957261) (lf 119855827861576) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 8412535051706494795828) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672326) (lf 1103509465611436106) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3506491) (lf 7674674287159932289060) (lf 3506491) (lf 3506491))) (node (node (lf 7896026202252887867526) (lf 123152148201483) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2039993) (lf 8265123229802647207990) (lf 2039993) (lf 2039993)) (node (lf 14967070935) (lf 7231952413996934955016) (lf 14967070935) (lf 14967070935)) (node (lf 3506539) (lf 8560181067388035842110) (lf 3506539) (lf 3506539))) (node (node (lf 4228112407) (lf 8265060162915189489688) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 1117015860944044104) (lf 55531042021443) (lf 55531042021443)) (node (lf 679987) (lf 8560054939110678544396) (lf 679987) (lf 679987)) (lf 1116976278524854283))) (node (node (node (lf 1368199) (lf 918834388602028086) (lf 1368199) (lf 1368199)) (node (lf 127555698213000) (lf 6715425585324827770924) (lf 127555698213000) (lf 127555698213000)) (node (lf 5436465223) (lf 1103490769752735756) (lf 5436465223) (lf 5436465223)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463))) (node (node (lf 10134659219) (lf 963882479772155980) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1116991671688036404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711868569) (lf 6051198663690790535176) (lf 16711868569) (lf 16711868569)) (node (lf 3342663) (lf 8560118003799113007142) (lf 3342663) (lf 3342663))) (node (node (lf 12416393367) (lf 136348770959462) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844221082) (lf 102261427077178) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181475939) (lf 8191246156226359771144) (lf 7181475939) (lf 7181475939)) (lf 3506553)) (node (node (lf 1843359) (lf 1026904285038542872) (lf 1843359) (lf 1843359)) (node (lf 125908377182341) (lf 1026932872072429644) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007221) (lf 6789077440436839301140) (lf 2007221) (lf 2007221)) (lf 954848888546885643)))) (node (node (node (node (lf 548899) (lf 94567060275244) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 819740898920677404) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 9150593984532266614870) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007229) (lf 8560036929110215540756) (lf 2007229) (lf 2007229))) (node (node (lf 1663115) (lf 102259413696523) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 1026915279751938092) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1103475378200330276) (lf 6107603027) (lf 6107603027)) (node (lf 3309863) (lf 7674737329858134196246) (lf 3309863) (lf 3309863))) (node (node (lf 99516339658901) (lf 116557561544788) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 9150593965840568942644) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350171) (lf 8191029983444245594120) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408215) (lf 8560199070791429079082) (lf 3408215) (lf 3408215))) (node (node (lf 120409073868947) (lf 6862999526919656341528) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564859) (lf 954875276826345544) (lf 1564859) (lf 1564859)) (node (lf 57731273252903) (lf 6051207673089068548108) (lf 57731273252903) (lf 57731273252903)) (lf 810731504870522904))) (node (node (node (lf 7158066364012550996100) (lf 837768496066019380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 981870486714122268) (lf 15369347237) (lf 15369347237)) (node (lf 981896882577490058) (lf 9150612004428334268512) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3416479) (lf 7305766418486741418004) (lf 3416479) (lf 3416479))) (node (node (lf 385055) (lf 102263910383674) (lf 385055) (lf 385055)) (node (lf 167129056133136) (lf 1008900881645305900) (lf 167129056133136) (lf 167129056133136)) (node (lf 186922681647172) (lf 1103509464403476536) (lf 186922681647172) (lf 186922681647172)) (node (lf 3424565) (lf 8191183115727181119514) (lf 3424565) (lf 3424565))) (node (node (lf 47830836387863) (lf 1008926169741606923) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974297) (lf 100062403821622) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 8191102041038283653128) (lf 15101304989) (lf 15101304989)) (node (lf 3424613) (lf 7674728341350577111096) (lf 3424613) (lf 3424613))) (node (node (lf 86322065875085) (lf 8264979098121896673304) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1026938369496236104) (lf 13624713411) (lf 13624713411)) (node (lf 199018786078794) (lf 8560027917512914272268) (lf 199018786078794) (lf 199018786078794)) (lf 963853888912556043))) (node (node (node (lf 11074117765) (lf 98962892029963) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 8265105201110486532124) (lf 15637733541) (lf 15637733541)) (node (lf 112713566560397) (lf 1103486371437723656) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244303) (lf 6789095455934860443670) (lf 3244303) (lf 3244303))) (node (node (lf 9731940489) (lf 123154631229512) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 7822257255745224917044) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 6051162634893771505672) (lf 14967038151) (lf 14967038151)) (node (lf 3277119) (lf 765703199339659302) (lf 3277119) (lf 3277119))) (node (node (lf 13745439023113) (lf 123154631311456) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 1008906379203444790) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708973726) (lf 8191183105831576469512) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359091) (lf 8191291225207982391364) (lf 3359091) (lf 3359091))) (node (node (lf 1302679) (lf 954846690732048408) (lf 1302679) (lf 1302679)) (node (lf 55531042086981) (lf 7114375240) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007251) (lf 7231952416195958210572) (lf 2007251) (lf 2007251)) (lf 810733703893778460))) (node (node (node (lf 40133852274697) (lf 963870384875814966) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831861283) (lf 810742497772208172) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 1103472078591655956) (lf 6375989319) (lf 6375989319)) (node (lf 3162395) (lf 882787994900496406) (lf 3162395) (lf 3162395))) (node (node (lf 14161207443) (lf 1026932874287022156) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 9150503893848021368884) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711950489) (lf 6789068426640514777096) (lf 16711950489) (lf 16711950489)) (node (lf 3195211) (lf 8191237165519779430438) (lf 3195211) (lf 3195211))) (node (node (lf 10268876937) (lf 6641530511643681980440) (lf 10268876937) (lf 10268876937)) (node (lf 1548475) (lf 9150503897146556252218) (lf 1548475) (lf 1548475)) (node (lf 15369789603) (lf 8560226073697495678984) (lf 15369789603) (lf 15369789603)) (lf 3416479)) (node (node (lf 1843357) (lf 1116976278525526040) (lf 1843357) (lf 1843357)) (node (lf 1026937276495052932) (lf 8265105231896812109908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147447) (lf 7674521155976508391444) (lf 8121147447) (lf 8121147447)) (lf 981870486713761803)))) (node (node (node (node (lf 1204357) (lf 954857688331354156) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 8412535038512355262492) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120437257) (lf 1117010363385954390) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827007) (lf 828743699055116308) (lf 1827007) (lf 1827007))) (node (node (lf 81000833945388945089052676) (lf 954865384912748602) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 8265060173910305767468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586579) (lf 1103483074916057126) (lf 6107586579) (lf 6107586579)) (node (lf 3375405) (lf 6272631660065350516762) (lf 3375405) (lf 3375405))) (node (node (lf 117108525670533) (lf 981902375571374166) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 1116991671688282164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 6789095448238279049224) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391835) (lf 1044936275599491120) (lf 3391835) (lf 3391835))) (node (node (lf 8043618171440365453450) (lf 8412526029114077249560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325111) (lf 112157031759944) (lf 12819325111) (lf 12819325111)) (node (lf 13208400238713586335782) (lf 7305586270103599759372) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 819738704393715736))) (node (node (node (lf 2483101701) (lf 918833289358835764) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 85769021095964) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 125351439941732) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227913) (lf 7674728321559367811092) (lf 3227913) (lf 3227913))) (node (node (lf 1187975) (lf 112159246352456) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 94565114363948) (lf 3959873587) (lf 3959873587)) (node (lf 14295916741) (lf 1103490773510832196) (lf 14295916741) (lf 14295916741)) (node (lf 3359031) (lf 6272640672762163413028) (lf 3359031) (lf 3359031))) (node (node (lf 84023517438318590189256710) (lf 119856096428122) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 918834386387435574) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 7305676339897124077576) (lf 1826911) (lf 1826911)) (node (lf 3359079) (lf 8191246182614638837816) (lf 3359079) (lf 3359079))) (node (node (lf 14832345237) (lf 954846689523990552) (lf 14832345237) (lf 14832345237)) (node (lf 14161600707) (lf 1008926169741606984) (lf 14161600707) (lf 14161600707)) (node (lf 1630361895557480490) (lf 7305658327697637818380) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008889885857349643))) (node (node (node (lf 13221798021) (lf 1116991672695062580) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 8412724189696705167388) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301325) (lf 1103496267042521096) (lf 121510062301325) (lf 121510062301325)) (node (lf 3178773) (lf 738672805482364950) (lf 3178773) (lf 3178773))) (node (node (lf 14026940553) (lf 9328967752) (lf 14026940553) (lf 14026940553)) (node (lf 1387139475112869908) (lf 9150422829054728552500) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16577650839) (lf 6789032397843495747592) (lf 16577650839) (lf 16577650839)) (node (lf 3195205) (lf 828753594659766310) (lf 3195205) (lf 3195205))) (node (node (lf 1261038683667218452) (lf 125353654534244) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1414162721943142426) (lf 1116992771199909942) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843423) (lf 7674701293364533772296) (lf 1843423) (lf 1843423)) (lf 3506547)) (node (node (lf 12819095707) (lf 8265123213309972791320) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 954875278034370636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2023603) (lf 8560117989505461846028) (lf 2023603) (lf 2023603)) (lf 819740897712504843))) (node (node (node (lf 9740205143286557491204) (lf 1008906381149601846) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 94569476931722) (lf 8264961094718503436332) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395977) (lf 1103483073708097556) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293467) (lf 7231952421693516349462) (lf 3293467) (lf 3293467))) (node (node (lf 1220629) (lf 1117004865827602443) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 954862084163272756) (lf 34638307581975) (lf 34638307581975)) (node (lf 136353804877976) (lf 7453151213295266594824) (lf 136353804877976) (lf 136353804877976)) (node (lf 3457357) (lf 8560181054193896308774) (lf 3457357) (lf 3457357))) (node (node (lf 1515673) (lf 8264843990133075312664) (lf 1515673) (lf 1515673)) (node (lf 1548469) (lf 963872581684478010) (lf 1548469) (lf 1548469)) (node (lf 57731139018789) (lf 6124985642184786214924) (lf 57731139018789) (lf 57731139018789)) (lf 9060286475)) (node (node (lf 1843345) (lf 774704904928591900) (lf 1843345) (lf 1843345)) (node (lf 56630151028807) (lf 8412724220483030745172) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040055) (lf 6789095454835348815892) (lf 2040055) (lf 2040055)) (lf 1026906483658555403))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 7896017197248293535772) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 9150611997831264501844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577650871) (lf 6789140490831622602772) (lf 16577650871) (lf 16577650871))) (node (node (lf 106507) (lf 100064618659894) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 837764095536480300) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1103483073842315286) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3490077) (lf 7305766419586253045782) (lf 3490077) (lf 3490077))) (node (node (lf 83417800140907063963435012) (lf 981901276328181844) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091735) (lf 8265123228703135580212) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 6272568599774962565128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375445) (lf 1044928579018031146) (lf 3375445) (lf 3375445))) (node (node (lf 85232590831888008332066826) (lf 774702703623634968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 1008908577958264890) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727093284) (lf 7231790286609372577804) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 136348770959367))) (node (node (node (lf 1597575) (lf 1116987274648551468) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 7822257242551085383708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 1026940568653824090) (lf 1663051) (lf 1663051)) (node (lf 3187075) (lf 7010591491709087449108) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 1008908580441292858) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 8265105209906579554348) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 134703328297008) (lf 14698602707) (lf 14698602707)) (node (lf 3211569) (lf 6789167515727921758234) (lf 3211569) (lf 3211569))) (node (node (lf 7822230220957885309074) (lf 1008923973604081750) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 66524279136309) (lf 9150422830154240180278) (lf 66524279136309) (lf 66524279136309)) (node (lf 999919527894007962) (lf 7305649318299359805448) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 1044943972181000240) (lf 3318163) (lf 3318163))) (node (node (lf 156132597514252) (lf 7527091320773662916632) (lf 156132597514252) (lf 156132597514252)) (node (lf 1548473) (lf 1008922871206674504) (lf 1548473) (lf 1548473)) (node (lf 66527500755017) (lf 6272586616372495335436) (lf 66527500755017) (lf 66527500755017)) (lf 918817895927611416))) (node (node (node (lf 4630683653) (lf 981883683873701940) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8043735265026314502172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104460) (lf 1103463281693196296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3195149) (lf 8560181044298291658772) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 116557561364552) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 7822239241346715402292) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1103503967784779846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3391803) (lf 7305676355290286866468) (lf 3391803) (lf 3391803))) (node (node (lf 118209782210711) (lf 1026943867054456843) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 8412679167994082541622) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 891787497708060680) (lf 15101321435) (lf 15101321435)) (node (lf 3391851) (lf 7305793463174249873470) (lf 3391851) (lf 3391851))) (node (node (lf 2080595991) (lf 1116976278525247512) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1026943867054456904) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 7305676342096147333132) (lf 974899) (lf 974899)) (lf 83571944243224))) (node (node (node (lf 581639) (lf 100064618414134) (lf 581639) (lf 581639)) (node (lf 127555698213028) (lf 9150611967044938924060) (lf 127555698213028) (lf 127555698213028)) (node (lf 990904631520952460) (lf 1103472078054785036) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3211543) (lf 6789167513528898502678) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 954875280248963148) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 1008905279020531764) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150809) (lf 8559919828922833928200) (lf 14430150809) (lf 14430150809)) (node (lf 3227975) (lf 7453313359374526644262) (lf 3227975) (lf 3227975))) (node (node (lf 12416393367) (lf 7114375179) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 981886979388538938) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843409) (lf 8191237149027105013768) (lf 1843409) (lf 1843409)) (lf 3424633)) (node (node (lf 1302685) (lf 1008889886529028120) (lf 1302685) (lf 1302685)) (node (lf 125908377247941) (lf 1008918473562914892) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040053) (lf 8560199054298754662412) (lf 2040053) (lf 2040053)) (lf 85771235688476)))) (node (node (node (node (lf 548875) (lf 819749699509993516) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 810733701947621404) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 9150566962934502342742) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016057) (lf 6789149498030877360148) (lf 16712016057) (lf 16712016057))) (node (node (lf 1155211) (lf 1116992771199516683) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 963864884029227052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123159329734800) (lf 1103509462121775126) (lf 123159329734800) (lf 123159329734800)) (node (lf 3211559) (lf 8191237156723686408214) (lf 3211559) (lf 3211559))) (node (node (lf 99516339626131) (lf 1026937269984591883) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 8412724202890844700724) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 7305586267904576503816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490133) (lf 8560118005998136262698) (lf 3490133) (lf 3490133))) (node (node (lf 120407060603027) (lf 774702705905336344) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179319744348190) (lf 9150611983537613340730) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1099005867797004452) (lf 8191020978444014092300) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 774702707851493400))) (node (node (node (lf 1335443) (lf 819754091852234763) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 918820090991411228) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 1117012562409242714) (lf 120410282221763) (lf 120410282221763)) (node (lf 3318163) (lf 7674674278363839266836) (lf 3318163) (lf 3318163))) (node (node (lf 7527046286980976582794) (lf 102261426962443) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 167129056133164) (lf 9150566939844758159404) (lf 167129056133164) (lf 167129056133164)) (node (lf 8043744303020015894674) (lf 1103489673193881656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326257) (lf 7305739400187512029210) (lf 3326257) (lf 3326257))) (node (node (lf 1237015) (lf 1117010363385823243) (lf 1237015) (lf 1237015)) (node (lf 1405189058262908952) (lf 981884780365283382) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 14832853149) (lf 7305658325498614562824) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 8560145035292481929272) (lf 3514795) (lf 3514795))) (node (node (lf 10537361549) (lf 9150404799263056248856) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 1117009263874179144) (lf 5033730115) (lf 5033730115)) (node (lf 1908965) (lf 7453178237092054122508) (lf 1908965) (lf 1908965)) (lf 954846689523597323))) (node (node (node (lf 11074084997) (lf 1008905281906409524) (lf 11074084997) (lf 11074084997)) (node (lf 100066766635142) (lf 954848890023739420) (lf 100066766635142) (lf 100066766635142)) (node (lf 121510062301387) (lf 1103475376321282056) (lf 121510062301387) (lf 121510062301387)) (node (lf 3326221) (lf 8560226080294565445652) (lf 3326221) (lf 3326221))) (node (node (lf 3288473609) (lf 119852807815179) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 819754095073476660) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672278) (lf 1103503968455868496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522875) (lf 8560118002699601379364) (lf 3522875) (lf 3522875))) (node (node (lf 7896026205551489900678) (lf 123154631278688) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622809) (lf 9150566945342316298294) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 7305739390291907379208) (lf 122610245099679) (lf 122610245099679)) (node (lf 3539307) (lf 7674737355146901635140) (lf 3539307) (lf 3539307))) (node (node (lf 6375596055) (lf 9150503878454858579992) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 125351171489864) (lf 46734412161093) (lf 46734412161093)) (node (lf 1666396739890462770) (lf 828739301008605196) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116976279800709144))) (node (node (node (lf 1630343) (lf 918834388870463542) (lf 1630343) (lf 1630343)) (node (lf 127555698196616) (lf 810742495758942252) (lf 127555698196616) (lf 127555698196616)) (node (lf 6376005711) (lf 1103496267310956556) (lf 6376005711) (lf 6376005711)) (node (lf 3326231) (lf 7674611229068567592982) (lf 3326231) (lf 3326231))) (node (node (lf 10403094675) (lf 981896874993221643) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 7822338320538517733428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711950549) (lf 6124985639985762959368) (lf 16711950549) (lf 16711950549)) (node (lf 3457353) (lf 7305766428382346068006) (lf 3457353) (lf 3457353))) (node (node (lf 10268876937) (lf 136348502524010) (lf 10268876937) (lf 10268876937)) (node (lf 855787295844155546) (lf 102261695512634) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6778806339) (lf 8560181037701221892104) (lf 6778806339) (lf 6778806339)) (lf 3539321)) (node (node (lf 1286297) (lf 9150611964845915668504) (lf 1286297) (lf 1286297)) (node (lf 1026937276964839618) (lf 9150611993433217990732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023543) (lf 7010438369321756573716) (lf 2023543) (lf 2023543)) (lf 954848892238331932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328710700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 7822239228152575868956) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1026938369630568534) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810621) (lf 765693303735009300) (lf 1810621) (lf 1810621))) (node (node (lf 1155085) (lf 102263910105146) (lf 1155085) (lf 1155085)) (node (lf 103365704237220) (lf 94564845682732) (lf 103365704237220) (lf 103365704237220)) (node (lf 6107619411) (lf 134701180649508) (lf 6107619411) (lf 6107619411)) (node (lf 3326247) (lf 8191246163922941165590) (lf 3326247) (lf 3326247))) (node (node (lf 117108257235077) (lf 1117009264881107028) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 1026919677932896308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 8559964864919107715080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424599) (lf 882806686598234160) (lf 3424599) (lf 3424599))) (node (node (lf 6862900449933387776138) (lf 810731500642664472) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564855) (lf 981896874993221704) (lf 1564855) (lf 1564855)) (node (lf 56631493189671) (lf 6272568601973985820684) (lf 56631493189671) (lf 56631493189671)) (lf 810731505138958360))) (node (node (node (lf 1089541) (lf 98965106786356) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 1008892084880998428) (lf 12148056197) (lf 12148056197)) (node (lf 119860392116362) (lf 123152416686176) (lf 119860392116362) (lf 119860392116362)) (node (lf 3514795) (lf 7674701299961603538964) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 1116994971229945914) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 9150593961442522431532) (lf 1466419) (lf 1466419)) (node (lf 186922681647124) (lf 1103490773108179006) (lf 186922681647124) (lf 186922681647124)) (node (lf 3473717) (lf 8560117997202043240474) (lf 3473717) (lf 3473717))) (node (node (lf 47832447000599) (lf 1008926172627337306) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515703) (lf 100062672257078) (lf 1515703) (lf 1515703)) (node (lf 14832804045) (lf 765686706665242632) (lf 14832804045) (lf 14832804045)) (node (lf 3457381) (lf 8560172056890246201400) (lf 3457381) (lf 3457381))) (node (node (lf 103914386186389) (lf 8412553050711841521688) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 117654589980744) (lf 14161584323) (lf 14161584323)) (node (lf 199018786078762) (lf 6272640659568023879692) (lf 199018786078762) (lf 199018786078762)) (lf 981868287690473483))) (node (node (node (lf 13221601413) (lf 98965107064884) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 9150548916650155622428) (lf 12416508041) (lf 12416508041)) (node (lf 121509793849485) (lf 1103489669972656136) (lf 121509793849485) (lf 121509793849485)) (node (lf 3260687) (lf 7231817313704694988822) (lf 3260687) (lf 3260687))) (node (node (lf 1187981) (lf 125353386082376) (lf 1187981) (lf 1187981)) (node (lf 29140480991253) (lf 8264979113515059462196) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577716439) (lf 6124949611188743929864) (lf 16577716439) (lf 16577716439)) (node (lf 3309887) (lf 6789167522324991524902) (lf 3309887) (lf 3309887))) (node (node (lf 31337759301653) (lf 1117015861950873696) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414164371814629418) (lf 9150593966940080570422) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (node (lf 3391859) (lf 8560226106682844512324) (lf 3391859) (lf 3391859))) (node (node (lf 1564831) (lf 954846691000483864) (lf 1564831) (lf 1564831)) (node (lf 55530505150469) (lf 136347495743560) (lf 55530505150469) (lf 55530505150469)) (node (lf 2007219) (lf 7305739392490930634764) (lf 2007219) (lf 2007219)) (lf 810733698323546123))) (node (node (node (lf 9739988966106397196292) (lf 963870381587218443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 9150395803058917769260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 1103473178103300116) (lf 1712209) (lf 1712209)) (node (lf 3195163) (lf 891795194289455126) (lf 3195163) (lf 3195163))) (node (node (lf 12013756563) (lf 1026932871938015243) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 8265096207105371308084) (lf 34638441930775) (lf 34638441930775)) (node (lf 136354475983060) (lf 7010429355525432049672) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244363) (lf 7453376409769309945894) (lf 3244363) (lf 3244363))) (node (node (lf 12416393365) (lf 6715317487938654404632) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 8265096210403906191418) (lf 12685107381) (lf 12685107381)) (node (lf 125359560868002) (lf 5534689831825006821388) (lf 125359560868002) (lf 125359560868002)) (lf 3383707)) (node (node (lf 1253521) (lf 774704902646890524) (lf 1253521) (lf 1253521)) (node (lf 8412670172895966150788) (lf 9150548947436481200212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798679) (lf 8559964871516177481748) (lf 7986798679) (lf 7986798679)) (lf 981870490002604060)))) (node (node (node (node (lf 1335429) (lf 963864887586111532) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 819740900933943324) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259970569) (lf 1117010363385987158) (lf 57729259970569) (lf 57729259970569)) (node (lf 16510599358) (lf 855765297221992468) (lf 16510599358) (lf 16510599358))) (node (node (lf 81000834017446539126980612) (lf 963872580610506763) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103365704188044) (lf 9150503889449974857772) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430150867) (lf 1103489671985922086) (lf 14430150867) (lf 14430150867)) (node (lf 3391789) (lf 738675004505620506) (lf 3391789) (lf 3391789))) (node (node (lf 117110136348821) (lf 981902372551442443) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 1116991671688314932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867210) (lf 7231817306008113594376) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440987) (lf 891817184522125360) (lf 3440987) (lf 3440987))) (node (node (lf 8043618172539877081226) (lf 810731502655930392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 112157300195400) (lf 12819292319) (lf 12819292319)) (node (lf 108203214755541699262988326) (lf 7453160222693544607756) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 837753102634795032))) (node (node (node (lf 4630585349) (lf 954862086109429812) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1116978477548503068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 1117018059967348836) (lf 42336231399437) (lf 42336231399437)) (node (lf 3260681) (lf 8560172037099036901396) (lf 3260681) (lf 3260681))) (node (node (lf 1302673) (lf 112159514787912) (lf 1302673) (lf 1302673)) (node (lf 3691405347) (lf 1116987273641771052) (lf 3691405347) (lf 3691405347)) (node (lf 14295916693) (lf 1103496271069052996) (lf 14295916693) (lf 14295916693)) (node (lf 3178809) (lf 6789149506826970382372) (lf 3178809) (lf 3178809))) (node (node (lf 84023517546408279848181766) (lf 1117012563415990362) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515701) (lf 9150503894947532996662) (lf 1515701) (lf 1515701)) (node (lf 53332690034775) (lf 7453250292487068925960) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408231) (lf 8560181064089500958776) (lf 3408231) (lf 3408231))) (node (node (lf 12684861581) (lf 981868287690866712) (lf 12684861581) (lf 12684861581)) (node (lf 15235342531) (lf 1026940568519524424) (lf 15235342531) (lf 15235342531)) (node (lf 1908945) (lf 765688905688498188) (lf 1908945) (lf 1908945)) (lf 1008889888743620632))) (node (node (node (lf 1105927) (lf 1116991671687872523) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 1008892085283848220) (lf 15637880997) (lf 15637880997)) (node (lf 121509793800333) (lf 1103503963624030216) (lf 121509793800333) (lf 121509793800333)) (node (lf 3195157) (lf 7305649325995941199894) (lf 3195157) (lf 3195157))) (node (node (lf 1712273) (lf 9060565064) (lf 1712273) (lf 1712273)) (node (lf 11363446580124630417428) (lf 918833285130944564) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631447) (lf 7231754255613330292744) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227973) (lf 891803990382477350) (lf 3227973) (lf 3227973))) (node (node (lf 1261038683667202056) (lf 125351439925259) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 105016045559963) (lf 1116992771199942710) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321425) (lf 8191210127429340741640) (lf 15101321425) (lf 15101321425)) (lf 3539315)) (node (node (lf 14966579355) (lf 8412697165899917639704) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 9150539935839179931724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859795) (lf 7305793435686459179020) (lf 1859795) (lf 1859795)) (lf 819740903416971292))) (node (node (node (lf 9740205143287027277830) (lf 1008906378532012043) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102266125508746) (lf 819749697026965548) (lf 102266125508746) (lf 102266125508746)) (node (lf 53331750363153) (lf 1103489670777962516) (lf 53331750363153) (lf 53331750363153)) (node (lf 3375389) (lf 7305739397988488773654) (lf 3375389) (lf 3375389))) (node (node (lf 29139004497941) (lf 1117004867103031372) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 9150539922645040398388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983000) (lf 7674512142180183867400) (lf 136354475983000) (lf 136354475983000)) (node (lf 3490125) (lf 8191291208715307974694) (lf 3490125) (lf 3490125))) (node (node (lf 1269787) (lf 8412417942723020161048) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 9150548933142830039098) (lf 1548461) (lf 1548461)) (node (lf 1603338648727339076) (lf 6272559594774731063308) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 112159246352395)) (node (node (lf 1008893188419813520) (lf 9150359765465805717532) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 56630687899719) (lf 1008922871609426004) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712130775) (lf 7305604288900155785236) (lf 16712130775) (lf 16712130775)) (lf 85768752300043))))) (node (node (node (node (node (lf 548869) (lf 810742494416699403) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 8264952078723155656732) (lf 11476967587) (lf 11476967587)) (node (lf 117661100425350) (lf 1117009263874326612) (lf 117661100425350) (lf 117661100425350)) (node (lf 2039929) (lf 7305649324896429572116) (lf 2039929) (lf 2039929))) (node (node (lf 221195) (lf 100064618692662) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 9150422824656682041388) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 1103489670912180246) (lf 15101206733) (lf 15101206733)) (node (lf 3522845) (lf 7305793441184017317910) (lf 3522845) (lf 3522845))) (node (node (lf 83418980732527781374738436) (lf 1008922873824018516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 8412697181293080428596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 6789077433839769534472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391829) (lf 7305739408983605051434) (lf 3391829) (lf 3391829))) (node (node (lf 102815008792731) (lf 7527046284777389129752) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 1008908578226700346) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 7305577262904345001996) (lf 125909316706469) (lf 125909316706469)) (lf 702645113813434392))) (node (node (node (lf 1204363) (lf 1116987273641295883) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 8264979100320919928860) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 9150612001129799385178) (lf 58829979623499) (lf 58829979623499)) (node (lf 3195139) (lf 7231952420594004721684) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 1026922978682372154) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 963864885103083564) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 134703462531120) (lf 14430134419) (lf 14430134419)) (node (lf 3244337) (lf 7010528444612839030810) (lf 3244337) (lf 3244337))) (node (node (lf 7822230218758660702340) (lf 117654589980683) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 66524279136281) (lf 918834384642572342) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 6272640657369000624136) (lf 15101305051) (lf 15101305051)) (node (lf 3342687) (lf 1044946171204288560) (lf 3342687) (lf 3342687))) (node (node (lf 1279038238836817932) (lf 7822239225953552613400) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12752224440) (lf 1026937269984591944) (lf 12752224440) (lf 12752224440)) (node (lf 66527500738633) (lf 6789095450437302304780) (lf 66527500738633) (lf 66527500738633)) (lf 918817891967762443))) (node (node (node (lf 4630814725) (lf 981883680853491723) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 8265096193911231774748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495237412451287052) (lf 1103464381204840456) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3244301) (lf 7674755343157132083220) (lf 3244301) (lf 3244301))) (node (node (lf 1140957193) (lf 117656804573256) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 7896026217641687826484) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1103509465343000646) (lf 1761367) (lf 1761367)) (node (lf 3440955) (lf 8560054952304818077732) (lf 3440955) (lf 3440955))) (node (node (lf 6715326495144419672198) (lf 1026943869671735392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614280857) (lf 963870382661222454) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321431) (lf 936823494652854280) (lf 15101321431) (lf 15101321431)) (node (lf 3441003) (lf 7674728344649111994430) (lf 3441003) (lf 3441003))) (node (node (lf 4228112411) (lf 7822338305145354944536) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 123152148201544) (lf 55530236715075) (lf 55530236715075)) (node (lf 811091) (lf 7453250294686092181516) (lf 811091) (lf 811091)) (lf 83572212711448))) (node (node (node (lf 1122439) (lf 100060390408203) (lf 1122439) (lf 1122439)) (node (lf 127554490237064) (lf 1116978477548748828) (lf 127554490237064) (lf 127554490237064)) (node (lf 990906280989720716) (lf 1103475376589717516) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3227927) (lf 7231889371298733047830) (lf 3227927) (lf 3227927))) (node (node (lf 3422740499) (lf 954875276826345483) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 1026919677798449204) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950551) (lf 5534689829625983565832) (lf 16711950551) (lf 16711950551)) (node (lf 3260743) (lf 7674674288259443916838) (lf 3260743) (lf 3260743))) (node (node (lf 1253527) (lf 136348502524006) (lf 1253527) (lf 1253527)) (node (lf 102816351084699) (lf 1008908577555415098) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 8560172030501967134728) (lf 1859683) (lf 1859683)) (lf 3449251)) (node (node (lf 15100797085) (lf 9150593950447406153752) (lf 15100797085) (lf 15100797085)) (node (lf 117111747289221) (lf 1008918473831350348) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007269) (lf 5682272796012252938260) (lf 2007269) (lf 2007269)) (lf 918820095219302428)))) (node (node (node (node (lf 286739) (lf 837764092583575563) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 9150395794262824747036) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 1008923971121053782) (lf 57729259987013) (lf 57729259987013)) (node (lf 1121531563521933496) (lf 7305658332095684329492) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269899) (lf 1116992772475125814) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 981879282807144492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 1103475377529241626) (lf 1728595) (lf 1728595)) (node (lf 3227943) (lf 8560172038198548529174) (lf 3227943) (lf 3227943))) (node (node (lf 117108525670547) (lf 116555078336523) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 1008905279423381556) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 7453160220494521352200) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3539285) (lf 7453340383171314171946) (lf 3539285) (lf 3539285))) (node (node (lf 120409073885339) (lf 9150359763266782461976) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 1116994970223165498) (lf 12819325111) (lf 12819325111)) (node (lf 1099004218327990436) (lf 8559955859918876213260) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 774702701744422923))) (node (node (node (lf 1597587) (lf 819754097556504628) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 954848888547246108) (lf 12148121765) (lf 12148121765)) (node (lf 112163810721930) (lf 1026943867188707424) (lf 112163810721930) (lf 112163810721930)) (node (lf 3326211) (lf 8191183112428646236180) (lf 3326211) (lf 3326211))) (node (node (lf 7527046286980775231620) (lf 102263910350906) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842879504) (lf 8412724198492798189612) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 1103490772705525816) (lf 1744981) (lf 1744981)) (node (lf 3375413) (lf 7453313352777456877594) (lf 3375413) (lf 3375413))) (node (node (lf 30238247673875) (lf 1117010364661170262) (lf 30238247673875) (lf 30238247673875)) (node (lf 1405189058262892568) (lf 1008906378532159542) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 15101305045) (lf 7453232278088559411208) (lf 15101305045) (lf 15101305045)) (node (lf 3375461) (lf 7305793459875714990136) (lf 3375461) (lf 3375461))) (node (node (lf 12684861595) (lf 837753098406936600) (lf 12684861595) (lf 12684861595)) (node (lf 5033746499) (lf 981902372551442504) (lf 5033746499) (lf 5033746499)) (node (lf 16712016101) (lf 8191048000041778364428) (lf 16712016101) (lf 16712016101)) (lf 954846693215076376))) (node (node (node (lf 13221568645) (lf 1026919677798285323) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 9150539909450900865052) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082829) (lf 134699301601288) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162383) (lf 8560289130689348747284) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 119856096297032) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 9150404814656219037748) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 5460866824533992112136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162431) (lf 7674728330355460833316) (lf 3162431) (lf 3162431))) (node (node (lf 7896026205551422750854) (lf 123154362876000) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622809) (lf 8412724203990356328502) (lf 16711622809) (lf 16711622809)) (node (lf 14967070879) (lf 7453313342881852227592) (lf 14967070879) (lf 14967070879)) (node (lf 3285391) (lf 8191246189211708604484) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 8265096191712208519192) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 125351439925320) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023669) (lf 936825693676109836) (lf 2023669) (lf 2023669)) (lf 774704900767711243))) (node (node (node (lf 1122313) (lf 954863185621057590) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8264952087519248678956) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1103509461450686476) (lf 5302214727) (lf 5302214727)) (node (lf 3408153) (lf 8191120063133374562326) (lf 3408153) (lf 3408153))) (node (node (lf 10403111059) (lf 981896878281670732) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 8265060178308352278580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101239449) (lf 6272559592575707807752) (lf 15101239449) (lf 15101239449)) (node (lf 3490121) (lf 7305793449980110340134) (lf 3490121) (lf 3490121))) (node (node (lf 12416393365) (lf 136347495776267) (lf 12416393365) (lf 12416393365)) (node (lf 846779546229620890) (lf 1116994970222919738) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7181492323) (lf 7674755336560062316552) (lf 7181492323) (lf 7181492323)) (lf 3187075)) (node (node (lf 1286289) (lf 83569998086168) (lf 1286289) (lf 1286289)) (node (lf 954875284410613892) (lf 1117004865827815500) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121147495) (lf 7305586274501646270484) (lf 8121147495) (lf 8121147495)) (lf 963856087935844363)))) (node (node (node (node (lf 1106053) (lf 918828891312324652) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7896026204447548293148) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 9150611998930776129622) (lf 57729259986953) (lf 57729259986953)) (node (lf 16376365244) (lf 6789167512429386874900) (lf 16376365244) (lf 16376365244))) (node (node (lf 42334217805837) (lf 918836587893719098) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119165653132) (lf 94565114118188) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839151171) (lf 1103490771363348516) (lf 5839151171) (lf 5839151171)) (node (lf 3195179) (lf 8560181045397803286550) (lf 3195179) (lf 3195179))) (node (node (lf 117110136316053) (lf 1117009263874179083) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 9150611980239078457396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 6125012661583527231496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490135) (lf 891813885987192880) (lf 3490135) (lf 3490135))) (node (node (lf 8043492070650799079562) (lf 7527082313574408159256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564831) (lf 1008918473160097864) (lf 1564831) (lf 1564831)) (node (lf 65427854647335) (lf 675616913140924428) (lf 65427854647335) (lf 65427854647335)) (lf 819738704125280280))) (node (node (node (lf 872488965) (lf 98960878764043) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 1026906483658915868) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 1117015860944093280) (lf 1679437) (lf 1679437)) (node (lf 3178761) (lf 7305793440084505690132) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 1026915279886385196) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 1103496270666399806) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3506485) (lf 7305793443383040573466) (lf 3506485) (lf 3506485))) (node (node (lf 47832446984211) (lf 1026940568519524363) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639129) (lf 1116992771199664182) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 6789167505832317108232) (lf 14832803997) (lf 14832803997)) (node (lf 3506533) (lf 7453376419664914595896) (lf 3506533) (lf 3506533))) (node (node (lf 10537312397) (lf 9150422813661565763608) (lf 10537312397) (lf 10537312397)) (node (lf 15235326147) (lf 117654858416200) (lf 15235326147) (lf 15235326147)) (node (lf 199018785882154) (lf 6789149493632830849036) (lf 199018785882154) (lf 199018785882154)) (lf 981868290979348504))) (node (node (node (lf 11074183301) (lf 98965375500340) (lf 11074183301) (lf 11074183301)) (node (lf 15637880999) (lf 8412697168098940895260) (lf 15637880999) (lf 15637880999)) (node (lf 121510062301381) (lf 1103490769484300296) (lf 121510062301381) (lf 121510062301381)) (node (lf 3293455) (lf 7305604289999667413014) (lf 3293455) (lf 3293455))) (node (node (lf 14026940557) (lf 125353654517832) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 8412553066105004310580) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038103) (lf 6272523563778688778248) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 7305676356389798494246) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301641) (lf 1117015860944044043) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414164371814629402) (lf 1026920777444524086) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818512) (lf 7231979435594699227144) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424627) (lf 8191291226307494019142) (lf 3424627) (lf 3424627))) (node (node (lf 1826975) (lf 9150539907251877609496) (lf 1826975) (lf 1826975)) (node (lf 55531042021381) (lf 136347495776328) (lf 55531042021381) (lf 55531042021381)) (node (lf 2023651) (lf 7453313345080875483148) (lf 2023651) (lf 2023651)) (lf 810733704162213916))) (node (node (node (lf 79791760533807327459983364) (lf 981884780365135883) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 819749695013699628) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535523156041) (lf 1103475377126588436) (lf 44535523156041) (lf 44535523156041)) (node (lf 3244315) (lf 936831191234248726) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 112159515033676) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 8412670159695316156468) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159665344664) (lf 7231790284410349322248) (lf 123159665344664) (lf 123159665344664)) (node (lf 3375437) (lf 7674737338654227218470) (lf 3375437) (lf 3375437))) (node (node (lf 12416393353) (lf 6862891440528599253016) (lf 12416393353) (lf 12416393353)) (node (lf 12685107373) (lf 9150539925943575281722) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 5682263784414951669772) (lf 1876069) (lf 1876069)) (lf 3342721)) (node (node (lf 15100747921) (lf 8264916049926136627228) (lf 15100747921) (lf 15100747921)) (node (lf 1026937276964839556) (lf 8265123246295321624660) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798647) (lf 6272586620770541846548) (lf 7986798647) (lf 7986798647)) (lf 1008892087498440732)))) (node (node (node (node (lf 1597573) (lf 981879286095626284) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 819740901202378780) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 8412724223781565628506) (lf 57729796874249) (lf 57729796874249)) (node (lf 991329) (lf 891794094777827348) (lf 991329) (lf 991329))) (node (node (lf 95117487743109) (lf 963872584167505978) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 1103490771497566246) (lf 14698586323) (lf 14698586323)) (node (lf 3457325) (lf 6272640667264605274138) (lf 3457325) (lf 3457325))) (node (node (lf 117110136283269) (lf 981902375839809622) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 837769591081353270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867162) (lf 6272631650169745866760) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473755) (lf 891820483057057840) (lf 3473755) (lf 3473755))) (node (node (lf 1286173) (lf 810731502924365848) (lf 1286173) (lf 1286173)) (node (lf 12819341497) (lf 1117004865827602504) (lf 12819341497) (lf 12819341497)) (node (lf 1908841) (lf 7674521151578461880332) (lf 1908841) (lf 1908841)) (lf 837753097467133963))) (node (node (node (lf 1409392645) (lf 954862082686615563) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 7822338307344378200092) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1117018059967381604) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293449) (lf 7453376399873705295892) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 116553870278663) (lf 1302667) (lf 1302667)) (node (lf 12282405043) (lf 1116987273641803820) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 1103503967650562116) (lf 14832804037) (lf 14832804037)) (node (lf 3277113) (lf 7305658340891777351716) (lf 3277113) (lf 3277113))) (node (node (lf 84023517546408279781031942) (lf 1117012562409111563) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622745) (lf 8265096208204882935862) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 8191120055436793167880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424615) (lf 7674755362948341383224) (lf 3424615) (lf 3424615))) (node (node (lf 14832345229) (lf 1008889885857742872) (lf 14832345229) (lf 14832345229)) (node (lf 14161633475) (lf 119853613269064) (lf 14161633475) (lf 14161633475)) (node (lf 1900752) (lf 6789167508031340363788) (lf 1900752) (lf 1900752)) (lf 1026904286984699928))) (node (node (node (lf 73735) (lf 1116991672963498036) (lf 73735) (lf 73735)) (node (lf 15637717129) (lf 1008892085552283676) (lf 15637717129) (lf 15637717129)) (node (lf 990906280989769924) (lf 1103509461182251016) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3227925) (lf 6789149499130388987926) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 9329000520) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 954862082686779444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 7305541231908302716936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3342661) (lf 7010591501604692099110) (lf 3342661) (lf 3342661))) (node (node (lf 10268893333) (lf 1117018060974129252) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648939) (lf 918836583665827898) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305041) (lf 7305793433487435923464) (lf 15101305041) (lf 15101305041)) (lf 3252619)) (node (node (lf 12819095703) (lf 9150566928849641881624) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 981896875798642764) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859763) (lf 7674728317161321299980) (lf 1859763) (lf 1859763)) (lf 837755296490422283))) (node (node (node (lf 10268844169) (lf 1008906381418037302) (lf 10268844169) (lf 10268844169)) (node (lf 837764100167843978) (lf 9150404810258172526636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553310987325458780586000) (lf 1103490770289606676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3391773) (lf 7674674279463350894614) (lf 3391773) (lf 3391773))) (node (node (lf 46731190542357) (lf 963886874261880843) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 8265105214304626065460) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354475966616) (lf 8191020976244990836744) (lf 136354475966616) (lf 136354475966616)) (node (lf 3178833) (lf 828755793683021866) (lf 3178833) (lf 3178833))) (node (node (lf 32437673631771) (lf 702645111598841880) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548445) (lf 8265123232001670463546) (lf 1548445) (lf 1548445)) (node (lf 1603338648727339044) (lf 666609713886167052) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 117656804573195)) (node (node (lf 1335331) (lf 6715425576528734748700) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1008922871877861460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130743) (lf 7453178241490100633620) (lf 16712130743) (lf 16712130743)) (lf 85771235967004))))))
set_option maxRecDepth 524288 in
private def p29849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a604680a8814f023405340ad811a02b20a5c0690295052603481488b17179c2c545918bce16422c7c5e70b1d13162f484c485d717ac17542ef8bd60bba174c5eb05d1183e2f2860e81ef023c07b4197811e065a0cac08f0329066e047819a881701b42054f918bd63e42840c3b9080d41fe0278f829ebf01ac7af42938526185a83ec04901a60202803c06903a605940a3415f83a601a40af90068d3f1d4434f503b8c7640ea83dc37d052941e603481d302c6051a83bc55d1f0d41d637f8482881300840178408a09b075c2ad81fc8dab1c9436a4693819a055c349468f8552018c0e3868f209941ce30a83a6a0e30bdc349506f8c8619ce3b78672a0db0214064828b00820262040c06701010c1e03581d3060e051a835c1d301853dce0278f72848b018c12246558aca07f205bc655016d41a681b809c8d1f1a3c36846618e9e1982833c05f1fe9419637086368c4b017c3125039854640e2830c25d074d406e3aa873c8ca302dc37986508493092405b4ff9854a3fe2379c7710de510c604984308dcb10dc2404653816e406c09d464f816e193c329876f0ebe18dc372906107fd418e20d847ea0b7071c043905aa0c3001c03c505f898e40f282ec2fb0d25416e07282fb2079416601b809c8c5303342378628a033033423985930c511aae80c87250d560aca32cc659016d415e05b864f0ede18dc03c5055a07e1c02314c41700be18a2829c2850555414632780b68c7718ec3af86a705650e2e1a9838a9ff73fec12247558ee61d542e6504f840e0a72802c05f200941361a98388a04b11a47fb407d80be01f2802c03b00e91a4e02f90190e4a1a4c121800f000a401280cc05f0c7e19ac8124249a0320922369c74f0da519de80e8676a013005405b90090c4d1a663928698a0170244805504b80d2078426b81488dbb1d7c36e46eb8dae1baa7f5cfeb0d1540de81b80b695f7194405b4a4da07e191a13ac35304e9283624a853d0a11275604482748d8b1dcc362499f8e061b5c326464b8d321c9432549819302267c57d80ff141926064c080fd020229324c0c9d50206260231ac6350e191c6e3b9871a8ecb1d9c3b246578cae02da383c7730e0d412615c82daa08f0ae41ab468f8ebe1a3c7fc468b85720b62312cff90c4a1a2a822c335074d410e19a8318a053012406980672051404606a90108cbb19743b88638a063034c8184ff3817a02fc7f9430580d2077c1828146a0831d7c347503f8ebe18ea81dc063207540f603080b7203604fa361c7750d8505b6025816ca07700e403a46458ee219127ffc5cd1ffe1cba81cc0b70c9e189631286a305651a5e3b88696a0334064347502b80c640aa81bc64f0ede190a81ac565091940ce064828b055d40c60468049014d404e024804b038118c637580b70c621962316c68b0d26189431686370dd2404a817c653016d18a605b864f0ca6189431486370dca404e8098078a05b1d7c372502b84060912814c1510101409e1d784c90809199e03080cd02ae02dc32786530c4a18a431b8667204b01d40018138a047026415590218c8a1dc4352501f8126030a80bd017016d40763af8666a037199c80cc75f0ca5405e32a866902710ac615890158c5a1aaa809c0070801404604681b71fe5198e3b786629feb01d405b8ff50c6d19e63a78678a007400c345500f838a04e2806c76f0d1519d63b88674a017081c14046e18ede1b82804c7710ca106660478198a00f03ac0a35005827201d433190038ede18da800c7710cb93ffe3ba875284fb024413e4435812610d27fec62d0d251d163b987449ff71a4c05b862d0cad3fe610182429fef0aac05b86a31feb1dbc3274ff380a2029a7f8c2371f350676047819c9fc73f8c3614fef841e08442f146358c6a1daa7f6c18103453fae3b186b18ee61ac27f3c5eb1fcd3fa62fa83fd09953f9e15f82ea9fcb3e3c01946bb8eea1aea7f1c7750d5d3f862f482c1022e0baa7efc49309693f7629586169fb704d417e47578eae17327ecc1ef01853f5e25a8fd58d021c263b387088e331c643ba867c8e2704d4319c5090e3618cc38984cc9fa70d2c7e8c5fb1f9f17942d8860e9f9b1c8439686ca9f971c147e4c7750e313f1e2848fc58b9a1c743b387569f871c14388c7750e213f061b5836d059a09ea7dfc2db1f7b1adc31a870d09693eee7d885e29f730b6c7dbc6810d671d9c3594fb583f6030a7d9c4950a113ec6016802f0ae93ebe10a827a9f5b17e409a84cc9f570dfc30b4fa98a6a0f9422f4fa7892212ca7d2c01b005e0fba7d1c36f1f430244103827a9f3f0e4c1b54f9d8c2a14c40fe81d5074d3e6e2f5833d06f60ba27ccc37706dd3e5e35186cf8ede1b3a7cac37d0c2d3e4e036840882db019c06c816d010119a63a786689f230dd416082e89f1f082410585e2880f01b42034f8d8c1a3e2e0bd84fe9f03019c06e8f809f1314c42314f8783ae154a7c2c0d903a6058c0fe4f8381b2019c7c0c17901013dfe0b884fe9efb057c7bdc0eb02453de629884669eef11fc370876f0dfd158e2b186169eeb01b41d884089ee7019c06d80809ee3174c29c8f6f870a185a7b6c5d31ed70dfc7b4c5390c2d09e610682789ecf1d8c398c7730e613d9629886169ec7109c28640f781ee065a7b0c4a1094600ca7afc20d04993d7629e84950a0d3d6e23d83fd0841) (ReplayFast.packedGroup 6 0x10ec21c8d84a2a3037406a8d8a877b0ef47c9514f806e10ec04d514d8a0610a2325c2870132192c4ea514ba0aa120282dd05b0c8d452604880c2a28f033403a51458c4e18e2329c0610ca519de07081a1038a060c33b813aa287016c019514186fa028c14c513f89a6102a89ec2bf07060baa89dc36504fd44e61c782c706d144de2b4857ea26b124425a51338dae1cba898c11305d544be08b833f05d544b62978616a257129428f412b81da0652092c12b00360492894c3b91f25449e2be83f78e5a1d1a1f6c3ed003e0fda892c0d70155448e35c82d8a2430b041b7511f8e0e1cc42be85c70965447624f84c4a2370cfc17751198c0a137a88bc37b046e0bba1dac5dd0b1a162c02d83b507dd44561bd86169b5f0dec1754dab87ca163a4b2cfe32091252e3028141063124e638486c6924f14b4487c18f0a3d22b62b980328ffb021c045910109261c7438484b48237046c26247838ae615c4019450f893e14720f3c1e70e3e1d044b241f786ee185a0f3c087011622b424781e70a1a24e20f3c7fd1296143c45685d90c3a1e0c04180870116021404484a9094a12ac203892703ce07543b980c31b5e36ac0fb84c9029236420f3c4ab0bb2187428d81db03ce06541b287731b8d22b63fe894b115a143c48789390a3e1e0c04181d11f6907c61d0861683cf07c40f380c2a22717a47d551118d3e1b22287c087011614ec2a285471272249c24a850ea21f040c0d3510d8d420a324b4c35d0c2d243e3fe894b010e022c880850d121e12542708926915b021c04585270a5e24e4880890e90a71b0c33e47fd8c3e25a42f28087011225943a686cd0ffa185c1b9837b115a214c885c2b906b51ff64b2874b0e42021c045910d121e440449c852d22161ff2886c5370ffa2594885c087010a1d3434381a4a213022c04491068ecb1d943a34965811602244b251078ad616e2882c5ab22070d2c30749658b6e2592880c4930a1943fe03186e9205a3ff4817800b048943f62958522a037406c2cd50fb80aa02a287cc6450dc5373e06780c7019a373a87bc40121eb419403c4d5d9aba34240e78d129abb072c0e68d5ca1e7075c878c0dd018543be3318642a1db00f4066841d00f143ae02480a8a1d3023c2a280c30042065a873c4a50a3943960ec80ef0329438e28b80f682730bd409c50e183960bec09c50df894a149c2a1851ca1bb032c021843f0139436e0a8904aa1b314dc30b50d7877a0eec2f150d58dd60ffa869c38305d14346298845ea19f116c0df80a89ff30bec7fc50cd84024014801d0030485432e15f82e8a1930ec418e50c78c02151c30e50c5806e106c21f80772187293404d4ff981c204e43358ffd1ff141ae034906aa183031c01b8074a17f0d4c0e3818285370e1414d50bd8722030a85dc1e3018542e61d583fea16f0edc1f950b580360202859c23d216316b413550af80d242b60ea80c2a1570264082865f0c8d42a606c8067018540ee150903aa14f0ec42698406a11b42347fc50a585720d52851c43f0135428621b83eea13f0ec41f7509d80620fc284dc5e50c2d4266264813e8c57198431550978762101a84ac5350c2d424e7c7823ca12340fc03c508f8c5e1aba83ac6f120e9423634886bf0655422e01380c2a11306f405350878b120fca38bc7170eb141a681f807ca0c718ec03a505ba07e01d282cc0d708b202aa828c58907620fca813c0510256048405380af005a035c7d4823c85630ac431f43b7876e0ed42f15023853e0aca80cc2a101920104145876e9ff703742464f9d837206ec30b4777809a02023bac4d908151dce06a808d01851dc63028316863b13642034315862a176c18e476f810a408a3b3c08520d11d7e0318ffa8493018c124475d80960202314c08b0c511d6e15090188c4b0a84312462d80ca18b213ac08904e91d5e06790628ea30aa482d474f88e2409a3a4c5391f391d0e042905880f3017c03c407580be01d203dc05f00f501de02f80768307021c0c1424380c6090a04ec085013906160438184880301942004099810a0262215c08b08550ffe03283fe880b0194202440380ca100a123c063048d04fe030813e8277018409d413d80c204f209cc061027110a604584288137021404d430782ca0c1a39fc7670ead1cce3b3873e8e2b1d9c38a46718ece19c2396c7670e651a763b9869c8cff1dcc33f46898ebe1a2232fc75f0cbd1bc63b790508c471dbc31146d98ede1bc2366c6d90d991ae636c86b88d431b6435046878db21a1a395c72d0e551c8639687208e2f1cb438b470d8e5a1c3237ec72d0df91bbe39686ee8d0b1cb434247418ea21d2237dc7510df51bb63a886ec8e6b1d4439a462f8eea18ba39dc7750e851b5e3ba873a8c431b5c31047278dae1c9a381c6d70e051b7e36b86de8e4b1c943a046c18e4a1b0235fc74f0d7d189e3b886268db71dc436d46218eee18822e6c75d0b991d663ad85cc8ea71d642e6462f8ea6173200ac62f002918ae31580148c4f189c00a46238c460052842c353038e0a9c1c4508387260a027fcc0631ff1403e0728061201d3f861ba8fe09f5f02447d740af811a02ba055c08d015516362f3858c85db17ac176442f812610ba219c09308650936035824c85030244140427b812209ea13cc09104f109fe048827e828f01a40a3414d80d205320a7c069029d)) (q (ReplayFast.packedGroup 6 0x23a60468029011e24248d6918111d2241404b81811b8138661268d908feb0bf48b887f90fcf46b48c087e70fea1ffc0498091005209c42138f091cd60bdc1268ed89b4745c417e84cd0c3e31dc04980911c32149c2988da304e239bc3fa87e7084e3c2419381f90f1539be13880910052023c70e88ef1cdd387604680910052025c70e8dbe9b47133430f82fd18ee386429885271d4536466d38d9105ee368a751c7ff1e1e0bf48b8808d0052023c47b8e9f812e37066e08d9105ee09346d14e1985fa45c43fc8e190a5624d40c089531d3b0244014808f04e239be7528e5105ee093474f4e198ff20bf48b8808d012200a447880971c32254c1388e1d9b2a0bdc1268db49c331fe44788097011a02440478dbf1b4e09c48d84c77902e07b40f9887f012602443de832718ee14e429688f1126a254c13884271e11382e3ac8df98e1a12ca63bc37f011a009c00c808f0382049c2f5861691371c343ac481786fe20362f490d8899b45dc40682fd099a205c19381f90f21205e63b87d10c3e226c30f8823102e37040c0881f1bef149c8c04dc1812602340158019011e369c757843d07de3aaa44dc823101314c48d644cd901a0bf48b884cd231e207c0478791064e31dc3e881811ca604d440e84e10f3702fc05c81fc899b13bc8bb42fda2e20c841a58e9d099a226c8c5880d06920cf46fb82fd0a6e1e6a17ec8090f220aec01380190122023c40d812702020b6c35786b70d761c3417e8dc1096937de19e880906921e4415d83211bf2206c6fb91969bf331dc3cdd18f103e0cf440483490f22023c3e8879b01fa06046f38135103a187c27088229bef024c047848f0926148c40f4dc18926207430f917a98ef07cc8bb48a38afe227e39a86b4913713348c58810909308cc14b47ed856e03f416d47d7856e0b6a3cdc02700320d2419e8120899b0d2c74e91710f36218c2f983210126009c00c809106920cf43d08833056e1f5c09087e101fa0b6c35786b70e221c3430f88a50fda226c8c788a309c2227c09a8495099a37a46f885031bf11fb604984b5226a124c44f90df11451f5e0f9916a8f370d2c74e91710f3607cc8b783a303e61f5c046809100521fb4424824d18ee0a2c6ca82fb1b6931de73182fb1da5212604680911e020a2c6e047ed867a0e8c0f987d7012200a43f6824d1d751fb630f8283003200a411e85e7049e0dfc0f983a30c2e14e42968ec311e11f5e13891788f370cf41a4832122e202fc05c8027003204841d183a503fa1f5c3cd87ed1bf21ebc417c5e922591fb60138019024202340c083531092360c1438e1c8f3702fc05c81fd074a0e8c01380190242024404787ed105e1e6c07e8c771bee060443c8dbd8a4e185a3f6c027003204840468091011e39bc0c08dbd109235f414587ec90931ebc8c787b701fa21223f6c7ed1c32380417d824f1c1539be6d28e511d463a9c17d828b1d3e093c74d47d7811a024404787dd0fae0aec73791b306b6369475186c705161acc3454e6f8f1602fc05c81fd218e1fc409a8e6f236709c43ff4e6f817e02e40fe80930122023c735904d0ac2148473785030fe937e6046808f1aee0a1c6fc51b19e1e149c8bc51af8a4e07f26dec08d012236f40d08e1491df1f9c0c088eea35b024c046848708c546ae2b5857ea303024c04785450a413c3e8c087fe9d87024c048887f126a3c3c4a94ebb9d86396417d8ebaa33b15ac8cac2710b690bf615d82fca31f024c04788418a5246523f6d18f074637b23d7c7ed10821e5408187ae908303fc07e88408fdb1e2c3eb81010fd90bf62fc813505fa463e6f483531bcd3f6e2fc8fda9d3b0c8445c888f1d3a46744028181128246ac2948919231e0aec08182db0d6e1c3489a917f125d46ae45c8e9d233a20140c08941111e0aec1908093011e45cc2908523125e14ec247849f123246943e6833f10be040c16d91a98d6e469e3869134a34b17e409a80ff099a3f0c25a519d911e0aec8ce4f0f84e2109c7878e6b05f63b628cec37f064202340138019011e0d2419e87cd10be46740e08127234717a430b51a18ad609c48cfc4270b71467629b852d123225048cdc493232f04047df519385b6464635c870e9d3b46444029197232620a40468091011e36844b882711b4a0a2c7514da1811a02440478da11d360a1c74e5197867a217c44782bb0642085c34586af0d860d6c8cb8829233309c44b8519786fe460a8cac49f0a45464e0468091052d3aa613884271d5146468c8819f011a009c00c8091011e0d2419e87cd0242217c07e8d771bf20a1c6fb5191a31620a28c7c33d10bd463629d861ca3170df48c1518984e20d6c2da91878e821b228c2c7350af9460e0468091053146060c0893aa2ff024c047917d894a152c292517b8126207c86f8822a2f3187c4a951778c3e208a360c6c10c7d44562f59114a2eb187c49a51738126023c2528522a2e3009c05f8167028d45be30f887ea2db187c426516b8c3e22928b4c6010c39459e2e085c70995459636183548427084c10a85e2a2c744941c280a8a2c3018c1008622a2bf10bc21a852b2255457604584710de1456e15481cf205d088e1008222a2b3076c1b28194a2af075c06151559c5a106c7134f1d840e09fa487c3a31e3923ce252890e91ab15ac2c148bb91aa22ec1e888f291ab0f4c1e688d4a2a7) (ReplayFast.packedGroup 6 0x65c8dfcdc1033940de0128017206e46f62d683f2a373187c4b35037897e46e481b51bb904a216c10f895ea37317a48dbc3a50c2d46ce10f8584a06f103420a85e908f211ec23e80c1017601ac034806700ba008400b8d291a0e352c26184bf19e61df48d988f70c2e0df41bf80a7032a336c68d803f0342026c0e290368efb019c042808b0efa336c2298d4ea36b194c3bf84e50ef146ce1508d40a36345ec6a651ad80da019c6a684131aa9466603680671a02104c67c50f78026001487b4d1580da01a40338d15082634328cbc5690af946062488fe8a2f7105420d8f2ea2f301a40338d4b02aa342a3dbc41b02a61eda8bbc06d22ee105420d8e36a2ef01b40338cf9081a33da804c131025e40228b8c5ff22df0ce4307516b8bf6183a89cc5fb2205423e84782d899df1ea489b4ce98042005c0918383024d1a3e034806719ce01ac67680c10042008c1be837306fe0e7c13f819519ea33bc67482fb0d1d3f7605d8fdd0919449e0ac81531cfd448e172909186fe0482845c53520e3185c837c0c101760dfc0fe4fc3818202ec0fe837f091a1d2430b4f898bfa3c461a58fce9e1f354c74081531c5d3be6036806b00d23cec74a82f71df13c262ff860e8cbb197403a4f0188ae185a76cc3750c2d1fa61c18f688fa71f4c3f44ed38a5a185a761d1a920913aee0808e6f1d5746448244ea780d601a41cd82c7063d3a8e1a78fd08e2f17d438b8fe89d3f01ac0348e9d872a0c5274dc4911cde3f0c7d64e6f820244d2735c63d0dce10541ff800700ed3996150875e9ca3055c838462d8c5a091270ec37706d505a60ec84d902d2052270cc0cb0392068428190a320de192a6f8c47f1bd342443804de788a61a661d984328c97038c0d081848c930d4c14386490306000c007864a8c9319ec33c86990c9209d400280989b830de47b4464b853e192a6d2c1c501ca04fa6d1c3c10bc536460d9812a98ef072c09f4a49836a04aa4e8c3c1085d24ee3a0871e92531cec357491f86e644e22bcc6af0d7218bc3b685790c1520f641e891f12fa0404524491f81fa040c4e8483d9336282407f8af68fd31e1c3d581030f251f4e41e87d302021fa241ec0ff01fa20f2489c06921160522482c2bb03023f1a47ec5090e331c640d248f786e6185a475c49d0c0a178a16ec3d109721c2c38787350d72160c2e482dc91670f44457c56b0af9170e2e185c51f7d22ae199913c912f180c1ca861c90ff129428e912909bd21b61e785a70af9218e0ea914890670f4488f44b18b8e12c42c1481f8b4615a42be84410dfb1bf439b481b8df611223ffc56b224e16ca3fac56b0e5e1cec2d947f1870a029414c47e780aa02ba3f0cd291dc2104477147dd8ad615fc3d4d1230e711e4611782968f17462c266c029049a1e4417e84cd0fce22e44318811011a099410b878b046e22cc41982b7064a0b6435a8741115e15bc2da87a90b4a22523c5c2fd099a1f9c45c8863102245c43c547d18aba12323e3cf0d0f53376c1438f1a8f230bf426687e71172218c4089171005216b4126878ba2d62254455808d005600640f988090fc2225c1f88097079e21b2266d1710fba21fc0f984cd09ce1e2c40e87d10126009c00c808f09da13cc091881b0f22124407f8135234a379c6f8853b0a061584290881e8f170bf427381f322e21ea43f887ff04e202e40138019012213b427981230f16020409a8de91cca056468247b782b239ea3d4c2fd0fea139c8b887b70302023c0468d91012e024427985650f8e23dc47587a904e204d472847c7812602347c447b791fa1edc13884e70126023c49d8929231e149c2908523122614ec24791a509e61f1a3dbc5610f6d23f61c385fb0ab618723dbc4e705760d5436387092302247c27684f3120a1edc474c0ff2269133643f81f3099a20a4402880911fa025c8cc808d0122023c6d281811bee250243fc4cd0126023404887e7105221fc2f4918f128223a447e897104e2109c6e38097100a23be1bf90d891d325c441482710a6a463c4a085e91052024c0468019012200a4047861708ca0dfc1bd83e5100a217c11e89630302087c74d487f899a1f9c43f82fd123220a447188ef0e161d044b8827111d123be4778093011a12cc25a83c507a203ec2328963222e14e449ac85f02062012477c093011e123c24990fd128121fe26687e710fe20a2474c5b50ade25aa43fc8fd1232256405c808d0056006404888e307de123423d83cd1e22377c1438f2090f317f47e7486d9b32374c17b8db8907720ec6cf84391b3120ee21d843d1d151fd6014824c8fcf0bf47e847dd899a0bf47e8888e899b0bf4266861f18ee1f9c3ee887f0fea37dc43c47f583020234048808f111209c46d28097101221b23f3d17105fa133430f87f518ee20ec3fc852f0fcd20ee8c785e918ee20ec29a8e6f11d120ee63b883b0c2d23a60468029011e23a241dc37b1076254c0468029011e46b4474c8f7012e3c3c70c483b8122023c1388e1d11d220ec1928ea5235a23ba41dd1ad107523a649a81811d391fd68b882fd099a187c63b8093004e0064048808f1b461fd44748dc112a609c474e8181126a148c2e9861706f604a44268103064a385a6e0c2fd22e246048d68e6b1b823c3c1388e1c9cd7024404788ef1cd623dc1388ea49cd70c9c0fc87a89b830234014808f1d3d))) (q (q (ReplayFast.packedGroup 6 0x12fc1f7821d0a564704228853908ae18540ae853b00da01a40108415082e38b473f8f3f1d623d0c09484c90a0611f4174891b0bc2176c26f46358c6a12ca0b7c0c1017606ec0b781fc9e9f11cc02e81cd09921dfc79dc0cd05421bc43298637000601d275fccc3083632ea753c89f0b09392e152902a9b770334036806b1d7e36ec01d828b20b61d0a71ac1cb20b935c60b78021002e448a67fc025002e33fa3b3c53107dd0fee150820105161d9c04e83fb0c8e41041224d6586fa0a72674c06700460a0c13f8ce919a60a1466b4ce9850e0a2c68f421d804a005c2f485e707e5057610e815d00ce33a46b285590abe354c033817518ba2bea6b5c4c30b293596674815d00ce009400b8d6b1c9635c46a9840d02ea38d46b24e4b8ab608726b7c021002e17ac2f48126921735bc21e8ce291cb22ec47283cf1215390e3018ea69ad733a4033806d043a156c6b54ce9843a01b4674841b082215942ad8f5699d308740ae855b004a005c674841519e205c471ac4c319ff16541f74cf18aca3d4a674c06d004a005c7a78f3b09860fbc0ba85948f0333a430b45819aaa103c6a544cb84ba3b3a10ec15d043a3f4c7bf421d82ba13042f4817120e108660ba8afa82bb01b40338025002e086467c821d1c8245dc20f8e4508b6132c10c806d00ce33e410e8e41083e3914714860d22ee31fc0ae84ff092f12fc838415d82ba0864036806719f20874720841f1c8a38a430684cb12aa1e0420d80cf22ee01ac707805d02a2160427283e51242125c4a1458180da019c67c841f1c8a45dc01280172379132e10c806d0ab6390a24bc5f10c161d8c3b087310e22459c2658581092e126401d8201228a4012675c06d00ce33e420f8e4522ee009400b845b8b5a0fc210ec06d0432390c2ac815d043208742cf8475017612342d6894312923f4c4aa85ef0c161da43b086ed0e2210841e283d1120e14d4262848f093a3fa4490421d80da390c72285591fa625542d28948843302ec10c84150822105c8ea821d1c9a38f47188e4f0ab246e210ec21902ba08742de841500d601a46f98e2d1c220e8c19a8e3505f621ea10ec219082a156c2b28e4a84333f4c22d806700d633b467f815d043213a410e8d010b26252210ec15d00ce33fc22d821909d233cc2728f8c8433156c033806919ce33cc02e87810f723e2c67e919908d642448d191d90cae40544a483f919e20974675878100ba0cd419e82ab10f6212c10c821d2011476603391d781a233c28d1c06900ce339c0e583a319e9116e0338cff08b6156c8e7509180ce01ac67682a119e111e6305862f0ec1116e033817b19e50576033855508f2116c7e9815d19fa33cc0bd8f8b817612340338c451f1505762aa815ca06f130457dc021002e185c88a90908e53103c6b146718176008400b848d0b2a17a429a91d682bb116c23c8fd30aae1ca4338815d02e2471a3f4c06b00ce34a481b8d2a8b2f085c035806704c516560108017024e048c074c5eb0fd1039e150805d15f6195c73286271ffa165c2ca80e701d2090c31790090ec2182c3e4513b82ea030405d806b1de207f40db8f21033e40646ef445b88b63f4c8d1913aa3af448c30b51d1855241728d1c175234546ee8378f00a1173f4c0ba84ff098241c27c5d08b09fd116e89d84790176116c7c58411082e47547268e3d2373474c2464f8b88b644ec23c8fd3017601b47208e45091a107471b91b90b4616944af83e51f15116e89d84791fa602ec03691d71c8212340368e411c3e474410b861f2376185422d8d87053a0a2c41251bb80da187c63f86170b5a0df488a91baa3a301b48e851d7a27611e420891d50b7a38ec7c684bf23ae4764704c25d1c1147667e98f950c3e0cf48dd51d780d638447e9857707ca1624704803b0402475c14182250d121a9c71080cd05420aaa8ebc0bb002e02ac6c591d7051638828ebc61f1049475601280170bd2179c1f98c7ca3a7115c30b91c982f641ba89dc47900da44ec7168e29082e16f4718513b88f205c47e9806d09fe130c2f48fc31e51421e843841d08223cf2843cf2f082e3cd2794cf3914931044799447d804a005c84341b58182008400b81b514920dd409444799fa601b403382e5239235348bd84791c52130c7bf4479a39201b417280671a9a45ec0348e7d00d63b8c23c847b08fa054c07091d30c6e18e431f86630c8a40548708f2922763754034806d1cfa01ac77180bb00ba005c78b82a1055e0a0c05580a708a63cdc04586f1038a06b4756513b80ce01b46a680390046026c3a181a105063ab489d8f07050e3c5a8e9c06700da353401c80691cfa054c03a51d184ba381a8e7cfd309f9468e06080bb03fa41bc0dd91a309fd3ade7a287511d6d47362f38616a39347240a88fd3239713fc2f480c1017607f483790d8a39305ec7e991c78c3e1f228e2c0a508cd0b9620a841300ce0b946aa8413082a019c7e98c5f018202ec0bd81fd20de436427f503782ea130c27f4d1d82f613f2172c40d082a11e423e80c100ce008481b8d4b1aca31547c682e50aa6131c8e28d1d032e067429b83790c2d471603380691a1601ac69587510c36355a172c06718aa01a4685806b1a563f4c24f8529098a05d427e84c705ca34743a88d57073e185a172c06718aa008400b861705ca06d409051c3875e10a28e0c0c10042) (ReplayFast.packedGroup 6 0x97425d84730abe19c426587e9081a34c2338cce3081a33722afcd43081a351a265c08500ba0a840648ce91fed12ee036806b00ce34b46a28cdf2032349210cc0e7036a132c2b284bb02de086413444cb81ce06d403680671a9a352c20685651aa112ee01080170abe14bc299826902ea048a22dc06900ce342c1fdc40d1a210b9e209872884d3019c8bb8cfc82df019c01080170bd617a46228175024d039e134856504d205bc20e80e7036a01b417383f9198e422c72243f981761234060817b03fa3e343388f6d0a721312173c0e700da38a465781711f8509a60b7841d0836039c0da806d1e72390475f8f5902ea183457d8021002e1304091853309fd0906145809c82df039c0da815d00da3cbc71b8cbb02de09046b885610c2d09060368f4d083e3d44306846d019e05d427e84c700da01ac77780691d0e030405d81fd074606ac75b416f80da06d40738f2f1c6e05d465d856502dd039e0da806d082a0fe407385651e51039e1fc826900e6054420b84150822057423981b500d601a41208e8b1de238ec7aa81cd09921834173877f04ba039a120c3f9090e09021fcc26902a2105c20a8411036a0fec1fc8d6f02df05bc83843fb82a201b47948cad1f8509a620a81b500da09a479485bd210d09a60da8411082a105c134817507f109a60ae81b50822105420b824104d213240e684730f620fec2438e3b05ce3d521fdc77900d601741fc86711de23cec79043f99c7616f471e43a58e4e19b2134c0691d1616f47474241836a104420a8241074a0fe413483fb0c1a13ec2608d6f15f5039e7678f210402039a1fdc415036a02ec03690351e510fe60da8411082a09041d2815102ea09a420881b502ba01ac0348e7b1dc23d3c78a42698482105420881b5017601b41d2826902ea13a42468f28874b16f471d42698482105420881b504d23ccc173913b09950b9e20a8411036a01ac7788f33098e008400b84e10246049c1738ecf0402057420a8411036a01a474581cd1e6618340358ef108e606ac0db8eb91b9e3c8404380e781ce0fe473242699ade02ec246855f09c21e02120c417082a10440da80bb206a3d520dac0bb004a005c0da83a504820fbc261826907f6105420b90351c990fee012801707de130c25f821d0d1e185a134c025002e116c120c1b504d20e9425d874f04820fec20b84871c990fee03383fa848312ec3a7806704820fee2438cfc848306d4306815d074a12ec3a7890109920734239806b07f6246c22c84530482384248dc5651b150fee21b8901039a15941fd490180d215946f9474f8976019c1d2815d00d21d3c2648ce71be6105c2de8df48e9f12ec0ae83a508e606d403580690e9e105c480860d0b7a37cc70881cd1236362c22982419c8e0ebc710808b01cf0a84066841700ba3cec817815100e240b40738405001e090481e491b8b7a10dc1fdce21018e00dc0358e1100ba0fec70449018e9e11cc10e806b00d201747268e131bea115c22581cd1c92022c7118f3b108b0544838474f80ce08748e98cfc897705741d28473036a019c20a84131a0212ec1f2874f0aaa3e323a7c0670e9e42440348ce7039a10dc02e91d720e91d3e042808b199e114c67d44bb836a009400b83f3097e125e10e91b6874b06d410e815d00da019c25d874f1c8233e420f8e45074a15540bd84971f19196625f8616874b01b40338cf9083e391448080691bde073423680cf00d6383c02e8025002e0e94422902f0cb24104381891b07e210dc241491b8b12381c100824305f60e8c71943a58a0201b40338cf9083e3914480860d00d237bc0e6846d019e087402e817b12361964393853f098e13f467583a51ec933fe1008242923702ec0368017010a022c0438d871c7e37f40d6845301512406035806d1c1e0a8470f484580da02140458d871bce38fa3a7c74f036912ee2b284ba8e9f130c0ba8cfe897701b40da821d02ba14ec05d8069091a115c22582691bde38fc0e684710e9e12ec28e8845120224c2422c15d0a7606d40368069017612341348def039a112c71f84710e9e087422b84bb0a3a211448d861f1279246e03689018a0647046fe484589e241c23a7c06d0176123413484591b0e115c10e86170e9e0d3c837474f80ce01b467c808500d237bc0358e0f00ba13fc27a8151098e3cec70f426982ea35aa0dac21d078a05740368025002e246c7a98f8b07de0fcc225874f1c5209a40da861684d3019c0368f370a7601ac75685210a0624042d68269042e08dc25c88450e1e1ae4170474f9ea63e2c033815d1c0a33cc0338025002e0fbc2258d4f086e1d3c6aa847d0b2e348a3a7c3af00ce01a4683806b1a5211cc060805d0042164c3a786e30de610a428085031a3606ac0cb4e0582ba11cc7a98025002e3e2c1f7844b00d601a402e84171c0a40247a08e831dd6022c0e684c91e363cec0a88d6aa013009400b8f8b2379381620b8f53004a005c7c583ef08b210dc0ae806b00d201746f58e0d1b0238c40e68037018e11f470283fb1c353e2e7a98067043a0574036806b00d2130c6798e291bd638342b28fc302a213947a78e1a9ea701b40338f5309863d5e6798e29082a38b27a9cf571ea638b27abcf8b00ce10547ab4f8b80da402248dc06d097e3e2c48d90099ea638a27c5c067097e3d5e6798f5382e233fa48dc025002e)) (q (ReplayFast.packedGroup 6 0x1ec40c1866d09ce1eac39387c90a7e027421044578ba6173c26f426981ce01cc02e80ab05ca115c13484e103e61e02134c26909f6125e2f4852f236d11f60d680a888af09a422b84fc84d3019c2f2860d0efe09a222bc45708ef3f4c27f445781f6030405d849d098a14dc0fe44218c1617cc86383950f2d107e24984b287f3471c3dc435d890e16fa172c0ab0446087406080bb004a005c0fe906f05ca0b9e32c83ee85cb08747b4422380ba0fe424b413f8a32065a055c34900b90276249863480bb039c02e815100ce01cc034809d1a0e321420884151cf604fc893409d81ce01740a9809d00ce3144073805d02a201cc8bc840d1aa215947e1409d804a005c055822307de12fc04e40ab80ce0174073815302a2314409f8d51015601cc235806b1a520fe42ad81f31aa611dc0e68cdb11ee132c6a0422380ba054406080bb03fa14e404e413f817615948dd848c815701740738153235a162423e84bf00ce0174073815318a2005c0118f95222a08f204ec06700ba039c0a98c511089017603980e700d2019c09f8d0701c201746a8840d08d6352c04e81cd099202ac6a0418389c213bc3d840ab80ce01a4683806b1a52009400b82a101a2194c8da90a10ef9027609f806700e601746a8806b00d2354c2ad82e5013a21ec30d8314813b019c6a980691a0e01ac69482fb0c36352202ec13f05ce039c0338069027e341c070806b1a52314403980ab19b600fc0c184370896115c6a783af00ba199487082231a92071468d81af0c2d017603580671a52017401186450b2a34dc13d8283013a03246a04223827e019c073806b1a5201a46838c51030601cc225856501c2438409d8d49098e13246a98fd320ee13d424f90fd035e3f720c1c0bb206904fe09f80cd018e01cc20a84111e323c540c18dcc827f039c01c807500e6105c20a80e7007202ec036806b00d2017401186390c8a04fc8438eeb1d063d0c2b280e1091a10dc22584591e82376c1d7809d0b2a0a0c13d8f0c827f18e409f85bd083e039c039841500d239fc070821d2002191401c80c1004a008400b862707de088c25784bf1bb2041c1ae819f0841189e0608021086e11442298dd90136067c0d0842188423ac220fc0e700e610540348e7f01c201ac7738639200218dc01c805d004a005c79f808b075e45842ca8ecb1e1611f42c484af097e0fc4083819f0c4e118a157c1cd099204ea09fc073082210542de8f3280e701b409f8073055e45ec84385bd1e710abe09f80e700d201b40398e7d02a632bc01c80c1017600841578f3d083e3ce42b2848d086e115c22c8dd5018e01d431c86450136067c0d08ead084323dc0ca42af80e60abc0368f16855f04fc073806900da01cc73e81530b7a3ce4067806b20763b8a111c0bb004a005c05483ef033e19c20c1c21d015702ec00b90cf0c2e11648b140738e9e0874073813f00da01a40bd877f0ece0974210815300e63a4c73a8e5d07463a140c18d9b08ee02ac0d680e31cad060e034806d00d6054c730817b007202ec02e8085051640640cf80fd209a088c74a868908da456a055c06900da01ac73082a1043a1dfc749817b0176017400b8477035a060c72b867b0cf2021c0e39015016e11a41578e910506114c0554477818202ec00b81fd014e15847ca418380d201b40358e6105420174011819f035a395c04381c7217e06140c18e690a020d446f3827f1d220a0c8124421827e039c036874f007201a421080cf00ea18dc33184770dda39d407090e1121d11de036821d0efe1d9c12e803900d63b74034806d00d63984067817b0ef2017403a863707463bb415181cb0de211dc23487a51b76114c77a46ed819e40ea210c0e7027e01b43a7821d0efe1d9c306817b0f92167c1e2806b1dee3c8c21082a1019a1bb43b4825d0c163b442f990cc8ecf1d9c0a983a30ece01b403587d31df63d647928f4b0542033c71a47d380da01ac20f8ef71e463d2415080cd1c691d9e03680691d26107c74b474f827e01b43e9874f0efe1d9a3e9c0e701f6030405d860d02f61f4c7c681fd097b13f429b84bc8fa7039c2ad85610c1a05ec07d83a30fa61fa686384fa8fa713142ec861c8f030cf43e9477f818202ec0bd856503fa123429c90708ecf1d9c20d841d1eb11d9e7a6841f1ea11d3e036821d198e1ca620e8cba8d1f072c8e84671895e041a0aec52b08c504fe036806701ce35340ae813e8c4f02ec00b8291014d165604482030c4d04fe036806700d23434070806700da01a468683a31ab2072c0358d2d1a8a0a8417d813f0cd612ee36a838c86bb00fc0d08106835f030401081af06ba06521fcc025002e14bc3b3415d82ba158403680671a9a315c8db4219808a38620dac58b02df1774262415d80ce01b46a6815d00da019c1a48d4c82bb131c1a584fc81cf02ec0368067036a039c10c815d091a12ec0b783f919f205d481b859487f305bc03383f9211633da1fcc3f902de019c207908b1a01160627f84fd0abf14d425ec49d098912ee0ae80e7036a0b9e03680671a9a16f42c0415d81ce06d4036806702ba35346a5840d1aa105760da80e702ba01b403382691abe35a420c8d6c84d30b9c6b3840d1ae505760ae853b00d2039c03381b504d205d4060821901760e8c6ae81fd036e06ac0cf906f00da01ac3068f8d09fa12f426f85db06d6) (ReplayFast.packedGroup 6 0x428630f885aa123141c0be9090958f17cc2f88ac6a12314ec70c508b811e02441b64e5d893a381a0c5c3791cba062c1bc8e5d20e2061c0a442cd859a0b3c01941c1811e02340e0508986da02447e04e199c324182843c43508c93f061c98fc0a0eb17c42f98b42a0e30b1c1cd860320120c7a837c3691f5e178a830c3930c394176470888b0f920c8c02e505b87ca413e1d9842ea0770c9419489a8a06f14dc81ac379239940ae2f38dc09d7f0e3c48f8605066a3afa812c71d0e2a3eb280cc7150e391ea62e287a89c3f051c26f42939c3e10c47e68292a0130c4c1b44ff984f60dba7eec325065226aa7e6c5e90a6a23da7cfc6b30e5a0b7c7cf85829f970f3c5ea4fb9856e03f41918fb9034d3d9e7b3860a9f8715cc115858c92d325a430e4f9f878a03ec2624f998a52127c02d8f8b80ae13127b8c5b106960992692cd2504f53dbe1e084329ed31d843054653858e0dc2149ce1f0ca60a4c2184df99bf222ba7acc49107a222cc6fccdf90e6d3d562498f4b89223032329c3730726194c7a584349ea709341314f5187463602692c5731a493d3e1e884b29e9b016c1f9439187a6447a149c29307221fc27a5c03104f53d06016827a9e6f03540534f2f89923632794c1031c7a235271bce370e6d3bee2b78efa9e4b0adc77dc5f70c5d3bd62f78acc915b16442c683e911593bb602e88c09dbb0adc16c4ed18bce23da767c5ad0b7d3b2e08089789d7f0c4c3134eb9812a06a275bd1931cdd3a5e304857e8bff17fc2d8916e888f111c37e85829c3f0dcc70f4e9580a602ba6d1c2b7064a0b621dfc3bf1b453a3e1e88b969d0b1adc741c685035139d673a82da9cf7179447b4e759c6e1ada735c097088d39a62e986169ccb23dc2e9851e9cc30dcc72ec2c7071e0daa1e0c3c1076639362d6858a9c93014c0544e23856e388a720c89f05bd38f639b87390d721c3471e82de9c7f08cc14a4e3d8b9612da71bc70d097138d657e8e338c3e2bd2711c21705b1388623d881e9c3f0e4c691861d0a2a38662ed877895f7040c57d4e1387363846301861c9c1f0f4c7d343b9877210ba149c39105260ddc1c8852b03ee17541c983688ca7194c30e429386ee0a5414c8455052610d42ea802f1f320da40ed819690a7214c3384e099faa44d2703c6010bc538160878032823714d41f3811a9b9b0cd418a451b86fa426a226c7470e5a22ba1c8c51b089a0e446e64dfd9f9a0d6a226c44d1b991eae017801f024d12c625c84b305ae12c21c8c3850a72024c21a802507661eac24480c30c2e061c1c84df1896e379e3868736842b0854103858c9b9b0a0401884349b771d8c358870705b6172c25a4d7380660b3c25385e29ae3124c8808fcb096535be2b48c349ad3173c30b444d84ee0ddc0498435004a00bc1d98d691ade0a746b8844d210616fc1bb90609ae33e5423385d5091242f470e4d6f8126028c22a80c31f2a0e461c885d51c3935a60e881968a37146c6b480a5070a35b682782809ad7442c7f1868a9ad314ac0c78f710a3d359e2b7862e9abb1cfc3a385b89a4b081c2c74cdf87a23e9a28dc51b0a56147c2e9852b1f29321619287d695f71ae43eb451b95f6321429583770c2e173c2f2851b012607ec66f806900da137c678c1f909f532160e88cf095f734940498cf7190a2bea6aac5a5185d3496295837706ca348e30b85cf0c393456080810312f5341e366835a9a030f4446a4cfb8b5a164267cc20d05012bee1be8afa99ef02f4678c281005a0652675c5fb0c3933a62d6858c99c7187c4d04cdf8322030a642d15903b600840614afb874e07440bd491b80ba187c470490f819e37c2324c2a30c911dbe064876e9203033c735481f879e207a479c06322b523ae0ee90e89157072c7fc469385421a4a312c0db0eb90b9e066862484d300e4173424183a209a2020c041048122a62f488ea908b032c85147d38922469209cc1cb02710a9e06590c484eb0a9c13a434788d20d1a09fc1dd027d1ec61c191308f5714e48e2416981de05a23c0c37b225d1dfe29688f28efb0cf488b4743818e1d0a3bcc3731f3d1836160860c8227044c455476783ba438a3a7c1d101851c9e218842f093e0ecc26246ed8ce222a233dc01d04f505d60ba82628ce3021c044910a8cb309ec018842e8ca7176c1b44635843e0a32316d109043e44343a64627858e0c5a306c37506d1165606a90888a7f035c05644cba1ee18b222dc54b225510865738ba7020628da20ccc0707a62fba1fcc2010552090a069c0d321d50f6e24f851e868f0eb421c84288627083413d42e782b201d2023c047083215ec1ed42e5868e183a134c1b1235e065a111c5331edd087601c914681cf024c0348313061a3fbc2f183c1006502ae102824c813b01540534073809e020202ec06900ce027402e807301ce088c10e8c470efe02ac6888d150cb23e3210ec0bb004a005c208821d04d2123417380aa84d3104413480c1017614e40bdc17b03f909a610e86168447039c8e4805c843b01a410e8c8681cf1594039809d044602ae034845b08221054745409d80e60b941348411082a02ac2ad8cf1039a0272055c05d00e609a42088415082e0b942108f550c1a039c0a980ab07f11086055805d0efe15942f485e509fd060e29a84c4813b1554073826902a601cc20b84110156038423984c9055e)))) (q (q (q (ReplayFast.packedGroup 6 0xf2e24e83930c0241ba0c5c229046a00ca09bc44106f204dc1e5862718622fec3068b0d1ace05f40c78c1f0a12062c5a7450989260e4c1bc85f3056e30bc2b7873f1ede1c745f185090a7214ec691460d888230c41bc85eb0582359c1c9817d031e183460f90350926081c17680fb096a1c147e48e131b822f8a313c61f0795062e75f818a879704dc7e9844106f230cc60283cb162e359c0be818f184e189c38e8709169607b44f64627941a3ebc3b58c16879711047e98c3306f20b046b38393205605f40c7860d13da309c81a8493040e3e44176833101f62d647ef90250e0a305c7e4860120e23eba09bc379026e18043bf86330796304c6b39061011e05f40c3853b0c4e3afc7e38ab314de2aac53d856b092617cc6b74fc79f8e253c7ec4fc78ad63f64425893110f6252410f84930be60adc793c5a11ffe44da6b7c2b71f8d304e3198379120e24241eb43cb826e1dfc31986011fa60de461c8ab5184643341c98d6720c20f2c0be853b16263afc284821f16aa1c7415b86b305b20c841d346338c3e04dc31986271fa60e4c6098a750efe2ab430083791ace41840be853b1f5e1c743848b4b131e30861a483a6982718cc09b83931826124c7e986270c020de46b390611d7e023c0be81870a76142438e86b31842087c1d3832105b20adc4458fd89843216c7ec4c139fa61dfc4a0893d17ef0de41eb4b438b8215fa319c61f0c65113622691268c673f4c1bc8919122a0f5e6b381871fb10f2e16085eb1ace0e4c830817d0c1a14ec837826f091e449c49d8508826f0de46b3818f031604dc1e583d720ea189c3198c11154a2bfc5a18c0b0ad6087c15b83250926423a319c627031604dc1eb9075079612443198bf716a635bc2bc4bf7826e0f2c1eb86270c6612440c590750ad615e45a885a11bf20f445974579856e0c943178e0b0af21d8416c857b0c1518ce2488b11161e16846fc83d115c90f5e1e583791ace063c09b818b1fa630e460990cd16aa15ac2fc862716260adc3ac870d1cde07b44f343cb86f2359c0c7813703163f4c5ff8c01153e2fcc5fb8b3f0ad641d424a862715ea087c15ec2b7064a423a09bc18b06f2359c0c7817d1fa6067c30f82bd0c4e04dc1e58c0d169244340f689d887970de46b3818f02fa0f2c6168b5d221a30821e5c4910ad60f2c29e8a0d1e4e1c741e89131166d0f2e2488b4d0bf20adc70583d117850af630f8b4103da43a209bcb031616217442c8b1d159e124429e8a0d0ad617e48128f270c661c741e583d7026e1c2439f82bd2269189e1c982c10c1a40d41038f9a83170e4c1bc860303160cdc3135167830e154a389c5f90e2543a65fa8bf921d2275a8b1d191096d3f067e086aea2c3438c224515b913e2352747c3d31d1d44be2fc8495225d3f461908fd0a2b30de40c78d66a013226c25b42dd82020b72313c2c72012189a8a3c62f0e5e46aa89dc2b70646040416d5131856e17e439f46ef8dde1cda897cfc51eb9426e29c909aa24f15ac2da51238d421ce288fc21f0fb919be358866ea22f24ec2d94de7896e379c457510d856e0c8c8cd4f279e4e3eba885c5a3226d108e39b86ef084543a624a90258a7a409450650e1a1ae101a848cde70b092fa61e98df888832fa422082c11fe13efe15b84931f7d2fa62f3837911ee06c45f45089856e17d481bc4911c1540d61c9827b0c19406680c8f5ca0570cfc3d84ff9884a0f1422f4fc19f92142211dc11904760bb27d6c60f0bfa13da793c71d1df71c2420f4eb7892a14f47d648dd80ba237271ac1011d6d2fa62d590e10bb6440a220cbe90881359e1c9908897d314b481a4be7879a3e9a315c7050bde359a15ec2bd0c5604125a5c1011fbd11068159037088238d45f3861f15e62d2c5754be795de2b945828b11079a124c213909096972c2c8758b1c8ed714ec26ec60120c1110626e902b06f23c9c3b5861f088225047e091cc8883187c2498b4b17ce0adc249861f17d2109c2208bd50bee15bc7b74be9856e2f5c1e684b318821c1438785f70c5e1ae42b38be905b20c8c610c1ed13e52fa610b8ce897cf124c5ae90e9166d2d2e30f8bf1167a0adc5f785f70ade18bc38284b5020207b44e6476b9e4e40ac26e90370ed62d545f48bcb219a308c61c82b7079a107c3828efb186d1dae3b58bbb16960adc2f983251842169430587630d620b6c08081ed13b51dae2498be722160adc2f9832509264434213876b079a3dbc2b78bc68ed70de420f8d710e1e1c340be86b90ed63fe416c860b042e167c2c6510d97920f3420f8c350e1a16943b5860aa217124c5a98b2f084e0f34848c4b31ae21c140be8fc91c3214ec2834be797ce2e5c59c82b70be60c945f285a50ade11e2793d03706f24734793861f12323f060d88fc09edf109c39f871d21213c9e81584dd206e2f646008b3f174a2fdc5ff82b70be60c942138f6f17fa16942b78f2721ef1d8c3054f27953e1ac43a282d90b720a142d68f26a1d7124c8744441879a11ec2205091a1223d8a874c3cd08f6109c220c4b30882438e37d870aa0e314ec8304faf8926142226ec3791cc2061c26e4e1389263d8a26ec91f0bce41c430182c71c263ebc2a984dd0bc543867fc8fa30b19433e2d682390b211dfe2a5877e9ff3177c2b98ff8a19b308c2498c00a18b01743d1483580ba20d2851c2cd06d1) (ReplayFast.packedGroup 6 0x25c4c751e9803647a21abc2bb06ad47b60f0814ca3d7161c7be51e9805e0fc28b7c0ef22dd43fe0a6814b017a42d23afd0ff08020034009875ea3cf0df41d351e5a0fa098a8f0c37d1841477629385450a3d473e0ef814ca31b040c3eb445b8a52116a8a2c11705dd18362e0860ca1970adc1928e34a0af11a42404f7d80b608f23d8c2370b1a177c7f843338666180c15f87b106f6415c84c83950f02015c7be8318823b047489e50b386f608dc82b50a186e60db40e890f0a1330cc47f350578662432a7cdc0d108da3fda784c56b0e6a1d048f0857e9df3016c8124e9d8a9640d24aac1d1011e43c24a4c1d10329250e02f905690f711bc1d783fe827f03bc09f484b839a42623fbc0db0fa1165e425832112863f4443d85970bd21fdc74f888b056e17e44a4806b00ce005c01190b304c525264b68e9f00d6019c012802100460df41d3826304d60e4c10b82330b3e0b444af91ab0ad61cbc317848f0aea178a1edc52907b521ee190892b064a3a7c43945979fa2250c8e783450c3e0c8474f891510f6222c89a82b70e1e1ae42cb82de92873f4c850834492630e1c8c64921819a01e2483c18f06f20daa425c3450c3e212a468c32506521e5a43dc10303da2002425c60110963f4c27a484b9fa637e43008321068a17ec301892b11c2259c44583fd1096186477c484b8bf6173c2ec853b0a7a24f4294851f0182008447b861706fe06523fbc61f06891ee6300806d00d2107e252841e868b0d1443d83351d3d107e2a584de868b47744a4834512aa01ac0338321064a0c9c42587b906f6098c1358217046e167c4a188d10ad215fc39b870d0fee2484036806909ca05c448382eb07a217842ed841f09be152c49847f78fee252272bc2b90c5d37be15f8f9a8fef1fdc1a289550be201ac0338f0904d63a7c131859f0b5a21ec10b88d1128601741fe85690afe0bdc899859c8fef47741a2895500d601a419087f70f720c9c74e47f78fee25241fe88d08fef0c841a28955228a0c94425837b018202ec03680690042005c0b881ed1bde0b0417787f7032a08bc72b80a70342366a8a2c069064201ac74ece9d10f53c261a48345098e13f21a7d14500f10d161a287b90b6201ac033834f04d50d162d8806b00ce3c24425834504d53c268ee832106463c2443d51e38e621d1489b91e1a24e085c1378294a3bf02a414e51dd80ba2342480c46b12011a4e17b86929f2314b47c8423b870608ea020c0c90081150e2938542831b14b40c642c186ea0b0280bc061202d476e17983f8a1eb0014009846f082e43d41ff51d9883600f403b51d7809a3f927d2c0591f4a048a8eac10320910fbe02c83ee9fdb0b141754fb79fda3edc824488983f642b2443c1eb03f6222444380c2a3a7124c07f84b51faa3fb28e4d0ad074d0286050829ca38f02340498464a38b023c0498522a3830c64127831ea19f11c428191c287d30fa486751afa35e46f629c8fab8bce3eaa8ddc57107c6162a324c0c90c9146e62c8858d0ae20fba8dbc3eb219d46d62ef85d70631468e29691a2a35f07cc2d681ef1e7546b62b9822d0b19085610a8280a34b016409351a3a2e64564019515b8ade46522a1c54322551db635c876d0c153bfe1f184a109893b0677f8ec1051636fa812c09322b5078e0f1836a831b06348125199878210d28c9c3c1085d45e61388354a2ef02f4246516f83b20522422c04310890b0616082eaa2cf076407781469ad709c46b5515b876600ca2c7c4330ae20ecc2c74f2381c204ea790cb1d14e90f0e2f085df0785351e6a38f2108223c8a8acc52d095606347a5c42f0a4506ae0d58f4b17f1451e0c4851ea24700e403b50e98762433258ecadb04e22c72176c58d0bbe15c42b982ed021b043401950cd85860b1401942c98592433282cc05520b10c0618085e2a06b129481a50cd859600ca79dc48d0b7d302e0318f3a89671d8c38384b3083e1244605508f8c0a129c16585e2a0e3050418a5045828a446218bc2cb062d40d6296851ca0570ae415b8b20a04b12ac28f4fdd8a5a23da7e3c38501420a625fbc02717ed3a9e75382d89d173a2c68584151d0d21b67b3886c9f5f0f144574f91831e148a7b7cabd043e2c6a1e1c3c305993afe2b585b29c8309ac3bb82649bf301744704d6f8ad615e23b5c3d30ed52fde00c81270381253e1c990c6851f448c147493b8ad6087c15b91468e2712543894633892218ca410c1f3026d1dae1e88b9e88830f4c220463387a2168c6fc444187a22e520d5c493092a2fd209bc137088206ac4a1894717ed0f5e49d8f6287973f745658327133506ae30f81371fa611044b1895f17ed061e15b912e826f1dac09b894f12a62fda09bcd6f026e14dc3b583cb058e176c15a85e106f245641eb8d670c66023c0c384e5035640ec26283c51c26087c4108fd89c27456c16c43d78ed60f2c1608379109a212c1eb4d6f86f23f4c3b5895512b20f5a3b5c61f0ed63f4c4b6897117ed1ea630f8b1c8eff087c72088d483570de40d58d668ed7187c2b583cb0bb63f4c1bc81370ed6359c830808f02fa061c29d877f0f52348e2d98c139276142a3d4c4271f9a23e47ec477f927a3f623b5c77f079645642ed863386f2359c8b39060879704dc2f4837907963f4c313c1ed09f918363d4857e8af317cc2bc43df87be1312284c38f2089)) (q (ReplayFast.packedGroup 6 0x5346bb81c91c53135c6c64e0392ca411a6f4c55b09bd34fe2df80db04d90e7669f8f9300620e74126412385d23f9c02b81229b2f02ac1364d939b260a241428d969b27364c1438e5a9b4f14b48a34d3f9632102a69ed1531c7534e669c8e47087a362a69cc43f0872362266cc0cf1bd2267a1fac0550bce17a41fa412980b204a21fac3b307e9267e21c90568903267c2404a4b80220ffa4bfc97f149604045054953959229ec10f8b4e929b03d40ca4925a22a0dfc09248d380620fca424c24d04cd03968c580e50edf336492e40e58ede42cc492859f0b7e212446980e50c3e024448f88970ab207b442688a5129a254c3fc8d35857215bc4adc18123112496424918b01ca187c0fc8822857b15ac2f982bc91b73ef416f41c18a6e0702469c8d310920ccc1a7476f81ca1dbc46b85a512b5234e69e917f01ca463c4698d392316236c30f884d1212249447887f9104612440818fd71a69236e0f6884891a7039440488db0b4a187c4694d3d81ca45d469cc1f9109134d604b81030351349e24980ff0969348629a83e5238d212605f80b9109207f4690918b026d348605f80b91092462c26681fd1a3f0dfc68cc3352435341630f894691b7187c4a6429b811a024414d484991b6212405c80190052167c8c5823d1a0a496c1d18d189a0b462c68284cc9a3302041364d058032212446d8029231608f405c859f01020cd413648db8b3e179c8c5856311b613322b1c3730ac5236e44b855d0b7d21261bd834f0f230cc490d476f81ca169c2d088da8e9b0e8c92b4507884e445c28343a585120a1c70140e581ca00ac7c940e581ca0e9493090b3249225aa1d2c0e5069f0dd404680910f221332072c3a52262462c414885f0122039448f88b905720cd4037859f12d609b410b89710ade09c41ca91890b6a0e9c3a3874d06fe1acc350880505be0684146412f812e1122072c0e5074a01bc014859f0692093413540e5874a44c442f888f00be02fc049808d0106009c00c87cd028e0c8c3b78805024203f492e83a3025e37ac7148d811c5603941a7476f833e0e94898885f111e1f34191808d012249741d188491e0e3c5c6ea829f050e1dba424c3a52262105c471412f80be024c0468083011e394c7578da71d5a04bc1a7c135075e031c01b841721ea0d3a3c2c4951e49158e2b185be874b21242cf917122723414414896b12e21e144248093011a020c048808f1cc222e41388d211a3e346466b8d3d1a7634d4064846f074a071c81c4d21a27221242cf8d2104a20cd42c685910b7e180c1ca85df1ee6058c18c4d2190920cd42cf85bf112e0e541d3831506fe15747c24d1f9a76164c6934849909244e46828cd987261332669cd1f1a42334c1428cd89a430a1c1448d20909344e4046809124b621242664d05811a024442446539af215ec6c245418122023c1cd8652874b0bc404980911a7a34e4237830f0c36341469f80e5038a13242818541074a212a930c59f22e1497e2ff8962a4bb1e2c92dc091011e494a92bc091011e0cd417e925386e60db2890c6c3208d0dd6048808f06ea448268fccd71a3e0a2c69a5139a27244c4924c9630b46238a916c4a50a4944e64b591318b3e44e2168c031005e0b427d5c495084e44c43a385b29b5714dc7d5416f8a6a0f940b78daa845b15cc1168daa926b0e0411782948f9329343a147af8f5e24d42f285eb0f92216c90985e90bca17ac57e89a101fe283c2f285e924b11f263d785e50bd21f249249259245949263d785e90bca1f2448a893524251f2619087af126a040408186130bca49243e48983074e07bc85652498bca07b44009212934f03643bb47afa4a6495c3d785e50bd2269c3098321074e17ac0ea85e50bd20c9c19287931f6a13fa4d3d2590bd217ac4d3832924922b124d3c5e90bd626464c889a7020625d292cc1f309fd495e30992558642486a929c61306420e9c1ca92510c260c841d381f503aa0e4c0b3878b0186173c2e9806d0c36137a928c5e50bd2493e27d924d83f213d2925c61f159104ee07081cd0275492607f89fea48f14647c35245819e0334654524388921bf42c252418b920b6291fc07b20cb419443d4fff9ffe15f291ecba5020628d27bbc46b1eee21ea1fac45307e948ee22c90faa47315a4792523783963c8a91ac0cf23b148ce0818a3ca2e718442f385e9003200ac04680b922e60fcc843848ca46312241f6522f9342087c4f6522d8bca17a42f58afd13ae03f4527522b949e040450747af81f6184430985e90bd607043d7493581f6184430985e50bd217ac0e08935123148a64f881011635348e2138d22a44f0ae4912c27106b5488e0eb81d11c3148861c98373074d0d9e1b3876720dd43662f4838521b1487e2699080a43b0df490dc395074d48661c38354a13b007484e52178466359290ac0d903f92c6630085510c39078e0ee81e294e729cc56c827116310ac61589004a42707a40fa80c2a42317a429486168a67149c2998196a24b014c892520f8a6e1312906c48721a1482e04890f0a4130dfc1d35207818e01e2902d0ad0c39480e1e7857c899f172c267520192c620a410f885e8edf00dc3b751ff805a04828fec02b07e147ee01b8098a3f3039409d4e4f9c9e132472242ab850e0a7c15551f7842609fa8fac2a90de147ce01b8076a3e317cc2f88b2aa3df) (ReplayFast.packedGroup 6 0x91c235868c903b11ac82b475f85f60e8c6c14725827a3d7c6be808912851b4e17d82f71ea2360a1b8c37100f11a264908371800a090a079c2fb048503c60138021048e030c06280f11b060dc46bd806301de35dc079813d005e186c6c681c90d5236248ae881c8717011c3928cce81e303bc6bb813d038e03c434486d3070e00b43af838b1af91aa621a842f0a56147a344c13d07121aa434443898042009c12383888ebf0a0470e827a86e30084013824706e20e2606280c286e31d7c6c3806501de35dc1b8830f1b06071c1788087027a417c6c5846b0cae1b540e3813d005a42141c48d7d06a20a0282fc021004e091c8785057a2a2030a3afc371028600bc2034371805a093209ec02d06e20a0409e4371a0be00b4126839b20ae35fa154ce1d06260dc2123d26505521d7c6c582471b0e106c7ba8d8485531d7c6c582a908d236242368d8d048e487c6c350a98e0611fa154c75f1b160aa40679264855349941238d8703860aa47c99129076236246c2808b23b50aa685482a91af5476e01e8942848f091c9305117881a42e2123c75f1b1611ac8548d7b048e07440eb81d5199e35dc6c68d83019e13243a8475f8ebe499282fd1171af51d7e715872523b642a46bd81c320be361c2c984170ebe0aa6154926aa0bf42a46bd81d71b1a476c0e191291b12022c0ea8d8311e6410493082a905f6090c007905f0815084e1098280a3b7075c6c6847323b6361a935c1d51b05476e8ed81d71b19476e238926aa153070c854804703a607440eb81d5199e35d46bb8d8d1b06055c0438d8104ae093c6c78d7f1af20334151803b23b6250c23984711b0e49ae8948d88a3b710748ed50a99afe42a4934c0cd24c949860e98d74a15342a4353903f24c142a685480ab1af23d7c8298d7ca4cf3d7c6be5261a4c249960238ccea4c7033480252619afe42a40669005216b02ac6bc50a9808e333c85482531afe363c06690b50c6e43b403e91db9b0a105c8a150b585e2198c85a50a99af242a46bf51439eea361a85ac1d303a235d48078d76a153011c667803b05e2070c06680750c6e1b3c0ea8d83019a0a8c158838905060a146be835104f141ae30384fc9cb7077430e49d58816361a40ec6a30d111c960668d7e8d130acc6bf4653819e250a318c4c903ef186c6c6413d9afa0a7c6bf404783ee363c12386891b0604f46c3825504a236046bc80471b1618c483f8d850ca6103c7c0801b0b2241e459882f51ae918c683f8247027a361c0fb8d8f04a235e40238d8b01ca019c3188d7503a643c2318c24704a235e46c2813d1b0e0eac0fb8d8f081e019c0238d8b01ca43cc6c684730d12360c0e782f11afe0a8c26483ff0dce1b4c1c6413d81b207dc6c780e520d635d412386891b0609546c08d7f05ea04f2123c2470da2361a200c01f1f25091e0fb8d8f01ca0364123906b1ae9091e6bd81f71b1e164c83f8d85081e0eac3188d8d08e610043748ffd1c9635f43738669048e0bec6c181d50e49091e123800f10950a960bc89a683ef1b446c382a503ee360a368cf93003e3e0a0fbc25903ee35ea152c689054a35ea355c2251b1d011e0238e5a8d1309643448d8e8d1b43c46c5468980ce03640ea822581ca030a09ec1cb054604f466780cd02ae1aaa09ec1cb01b205e4040801f027a1b44346413da03a04f42638406827b01b40e58da5027a31dc6bb815102ae000c0078ccf20fe074406c87771af22074368868920820fe46bd82591b1e35fc3298225050a45246be481d839635fc346c2a3071907de12f8d7904c236048ed90410d4e1a443348d7f05e60aa43468d7d01221c940e881d303ee450c6bb4725812242a2346c25f1af20a1415642a581b2097c6bc8201047e019c0ea88631afa0a941308d7f052e42d414282430d1a1a4434b866913aa0d449308d8701861c940478019099a20746bb80810282450a930c06701b20754924cf930056030a85ac2f101b235ec6c082f71aea41e40b190b4a37f134c6c651759aea0c3c6c15053853e414a8a9c29f050a0ac28a3c6631ebe0bc418783031aea36040ab813ca28736946ba51399b02093c6bc513188d611a46c390811b11445e1508d7e9227059c82547f7876e450a01ac06b18c2401403a8d79006a081401e8033076e3612318d07f1b0a05e42ad913f1b0e0364826837f0fee362c206846b075601940338f830eee006400d8d792096011c6ba8d8f04c209646bf8d811af642ec39280d112260bdc6c18dcd07fe219c0e586308fef1fdc84d8580a1eb07840a449138542244a797c0d922a2333c7de803b2165244e12c8d7a8e4b131c4898d7503a61c92489c4c701b213246c6817920fe156c8268f8709ee14dc88e472581b2058c48945a980363e0a023c3ab1f7a11ac072804707fe07de06c806720d6030c6ba81d71e5d011e2bd83ab0dc61b6c02384370dd21c947de8d7f03ee16a2859c0cf00f107de2c98d7b00d61bac320902d01ca11ac03280d121da07dc66780d90186070c0ea902f20af0a8c6c1504f81a212127ebc59304893ef620a840d1cb6333a0fbc0871aee022c6c480891afa31842c98d7b19f210c4189851503ed3c5e8408d869cb741fc6c24e4784be333a71dc44b209d38ae2de8d8e827f070c6308e2b1b06071c0e58d771aea146409f80ef237d38ae63081f082cb070c803816501de))) (q (q (ReplayFast.packedGroup 6 0x4034334863718ee3cbc2638f168267004c04492668027360c0098d7b026606c46c2800d011235f4106808b1b1202d405d8ef91af2021c6bb800905e2001c6ba813d0c6e198c63b84c7212e361c4258d8d03ef156c923413d827a02d20d8cd7f016a454405a80c50c76011c0b28cce8267001c6ba81cb016a03140238ccf00be1bc431b81af026605946c241afa2a202d2099c0071aea072c0238ccf00be02d406286f10c6e0bc405d80b9001a31846bf86671b020bfc18481331af204f67979142826708143fb401385e2001c6ba8d83039602d40628047199e45446bf80130266361484b8d87082a06c4000800b20062482099c03d02ca106c4a18637001640341214013816a001c6ba823f1b06072c062800d048e131c3028751063e35dc2f082c7032a0674296801309a621fa009c047199e02d48a880071aea03146c39119082a06c428c8132800f08940d78249000e18dc80686e11afe07dc6bd82a1044a131c006824709ae363423983ff0026090c0b3813c8493001c31b81f71af608942638047199e10546c5838b09ae09546c64007808e333c11280b5018a00341238007028e0544802807500fa35e401e8415082e36146c58d8f0b12139491840079afe07dc6bd8225098e0bc471482a1008e333c05a847322a23ef41b88689000e435434a41f79afe089426380b5018a02e40238ccf00be003412381f7028e1814187830d1b060a8c1c48d87080618dc01a90db1b1a11cc12491511f7a193c0008370880735fc0fb86cf048e00340a3830f1b060a8c178904b1b1a09241c6438989b208920fbc16b044a05040a88047199e35fc05a80c51b2e094c7af81f71af1095623986e1016a011c6678403082a4542112c00d048e02da05ac0b50712361a0d7c4d91b0d059601e841b216502d60b280b5035d05961128d7b02ca362c1c58047199e35fc150926904aa38aa1c5c5931c5506be0b28d8b1afe08946bd82a1008e333c1238e2b0b26105c0f386290eb636246c6855d035e35f4725900d0c6e43b46c2844b091906be46c920a82cb35fc1128d7b0542011c6679269048e105423581651afa024406180691aea06bc3bd81b180be1bc481789430c9e18dc820800500fa04d412141af839606bc6c14165801a05946c1838b035e35d4857808f1aee07244898d8c835f00341238c61038a07346bb8d8d011e030c0d786170362144c0cb438b844a35ec101808908d6011c66784151afe0a84934805f001a091c378902f0c9e18dc82084c700fa090c0a88135071505961128d7b040602242358047199e10546bf82a124d2017c006824702ca1bc4817864f0c6e4104263807d0486054417d838b829235d20b2c46b008e333c20a8d7f044a35ec1509269001a091c0e58d7502ca090c34a900d0c6e248403e800702a2052426390d482cb072c6ba82251af60bc41798164844b0e2c6c5806b1c56091c112438b80d6091c35583891b0e35fc1298d79008e333c01d83710c7e405493490531afa01ac12391488713091c17a4301807a0c020b2c1651b010dc620a90b28603106c66c42f580da492212ac417099509260e681cf22e907de8a98d7c827f083c186824c827b0bc40a3413381163622098c16b0292051c26884db060102de0b38148801b00bc2048d87016e35dc006847308de36346c480f18a3210d2006c021004e091c06191510d1a0e240fb81331af610246c380f11aea018409e80471f7a333c6bf864f001a1ba43758ffd0c821a24098807c801b10246c38fbd001a36340238ccf01e235d409e806103ee0e24346864f016e35dc017887b07fe36241d5851908663614228813e83ef0e2c0788d75001a363439282491b0600340fb42498812361c0788d75026635ec030813d05f61a34817903f208209242c983fd1b1e0fe41b88e471af1092609e8133049235ea099c00d1b1a03c46ba813d01be00b41c481330d1a09341788725207904ce0788d7504aa04cc0068d8d071202dc6bb80f50812361c030813d0042009c01682470d1a093437880c30c6e186c30191c11e5e35e212ad26501e235d42638255001a36341c4813d01be00b436982f50e4b072c30d8d828da710246c38415001a363405b8d77005e091c04580011b1201dc28c84330c82154c21b87030977155423f42f5a02e0bc41264255801a3634010802721e6362a006c00d05e200b425d824d1af5003625d8d7b001a03c46ba81cd0812361c26480b71aee04f406f838b207a02246be836519f100366c1800d01e212ec6bd80b71aee03d4016824d0c060c62006c2550812361c06f80f11aea212c33686eb097635ec0e684c9027a1b4c6bf83ff24d2003481e4255897635ec0788d75039a10246c382f105ea35fc6c0926904aa093c3698ccf1af200ec39246d384ae09546c78417199d12ee25d8d7e8d1b02dc6bb802f005a1a3225dd26524d202dc6bb802f005a12ec346c089011635f46c48281032610d225dc0f11aea04f40e68e511b0210246c384c901be1d7c81e40b781e235d405b8d7b0da610246c38021004e091c40e8d7f0976360c93480f11aea071404384091b0e04f406f8631207912ee93480f11aea07140438061027a1a3425d8656816f0e2c04380f11aea071409e80610d1a02dc33486570daa10246c380df005a0934178884b1b1a186c1c68d828d1b10246c38021004e) (ReplayFast.packedGroup 6 0x2340d6806101c20a840c5828f1d620ea478580870406188c7eb804509a108760cf8e2d05a6354401c8d831cfe02d407081050cc218f410e8f189b0744f46c1816722cd360e1c182eb058a44f46c681511b0536366c680cd1e31363671682d30072067c75880e30cba04126c2cdd907060bac16285db0bc20bbc89e819f058238b41698d849b170e046c4c22f05dd36166c290791cfd361678c8d851b0f05444d34d8581c2032401f8cb1020a197c3238099050e47dc78544d19e7213447994d8383a6051a6c0c089053e40ba6bfc21f09b535f61e98e3704490276231809d08bd35ee081849107a640226bcc1330e4d199e24a81810ccd35de2d18569240535d624a853d0e2d359e1fe85f50e5e1b5c3784d63a3223f7a09ec61502790a5e11985ad052d35860ee819899fb1db48244cef808240848194cd983aa2c62667c01923f92b4e11982978b2246b47678855052d050e013812081f3050c07c499380b641424bbcad312ee264a569c0fd01fe2b4a63bceab1fbd3186382838722412c46588922b01fe03f457e4b1193ae260c08189a0944b25347dd819493630f4401d49779362289408089769363040c07e89b095f347a426249d5a3220b7a4e9c87f09ae4394895499d8a96116c30090e510fd25fe2ed85d50bc2084a08ac19b0a45042e08581150065090e165824285570324155494386fe0282324c1c70c911d9623791c28ba317443b242fb8a620bea490c46b222d244e0b9875c816f074c05b43df8a6a0f7a469c3352439082e10591ea913f031c8f94857806e481a287c5290a1d0c3e0db830e90ab035c91d484b80ce475a176c38305d920761b98d6687770ec41dd84c4901b035487d447d81aa11f23fbc0571fc91eae0e291f88f530a1c8fd465780c2072c32b477ba3623ce23b2c5d70bbe4382392c5690b421c92377c6ef1eb5046e1f291bb0b1617742b9920f0236381228bc5e10bb2418428b87788d231a442df442388f6108a3adcfd30eb51d7e8058fc68eb71d443d48b108847480c1e784228e4b1c947d3431b82fa148a125c24b06351d4642b885503f607ac0614725a30a1c2a378c5690b461662374c5491f691b4e1be8e3e8d9f040c25c46ab80b6234c11e46958afe227c337454d8a9a369a14bc29d052e0ddc140469186fa0e9c06e90ac8813130c204468d8aca3fea201c4031b263652344c13502b519be15c82de8ccf109c1eb85b28c9f0e540b2463f8c3e2a4231dc2bb0ea918c610f87310d6249042bf44b187a212c2314c4d723d9155e09985751f620074090453385723a9a28ad0ad1632030a26dc5a119dd134603690e8833706540cd81dd0a39132e6b1843b1ac1114641d8e88881301643d583f2880702546c98e590516398a1fccae715ba0f4c56f43e792fe0f9c07f810313390f9e4e980fd15f10e2e06a80ac8713015485b437188e2453218cc5b5230e0d52188c37d24210c3e06a830d80a202a20adc0fd0646056c33787d6861316ac8b8430388f6155a17fc7650c150bee2e78f94851f00c413f42559a823c6420d8f14849f05cc3124249851e15fa123c5330c2d090e1c78e6101de410a112c3d30af908361f38182840b0dec88d41b186f637bc02b9098835f3cb478683531d6905961bd8331074d04f62338463076610d209cc547112d04ce017801f024103ce04991568017002c6e88db3050a372a05ac0b51be639fc0ac8d10816b02d467e81571c5902d60aa81531aa102ce0e8921480fb17642f0831880eb09c47604071810a0a7c1438ff6808f0ae410f922704e218d40d082de8077040c75584b8806b169c2c2401381ae029a007c3791019003623681cf0de1002e0058f0505123b22005c28b050e3b1a004c37b2131001e26884db1fdd001602a90248007113c0564001800235fc1518d83053e35f41508d7b0166001c6ba8047199e000c6c380050c6e18c48a34005816a45440238ccf1afe000c6c3841500020a846bd80071aea031403e8f2f02ae44e2001c0010546360c14f8d7d054235ec05980071aea02d406280b9008e333c0068c611ebe0c0c18583111b0243840ab84c7006a451c31b4001816a00040018d8722a244c423691be800702d42359150800300240038d75008e333c0028001000e35d40e68d8d0c360022000c009000235ec00580071aea02d40628047199e017c7fa80030076405c6bc82f10155002e006824718c2022404580871afa36246bb8365033a14540f840018012011c66780071aea0004002c1571ea1000605a80c51afe18ec05a80c5008e333c03a800b00020012005c0b5000e35d48a881cd1b1a03140238ccf23b201f46c28fbd214e361a002cd7f000e35d405a80c5008e333c02f86f1205e3fd4605863720820014263807d048a0ff44ea40099afe02d40628047199e017c0038d751b06072c004902f20824074378863702ca36140058d7b05f6474434480f3035e01c4007837118ee361c26390968017004c0238ccf001600ec85a400b800e35d46c181cb008e333c02f80b5018a0024378863702ca36147fa81571b02093c09e8d788013360c0038d75016a02ec0238ccf001a02240458009001635f46c481331af2081c77c8d8502ca18dc331900d01e635ec1278d8102ae04e20b2c0b5008e333c0b291508267022c6c48009000e35d46c180b5026635ec17d83f90d22)) (q (ReplayFast.packedGroup 6 0xaec2f9873e802b165c00a8ba3178611045df85690b421c9430f8baf177607cc51984e9004226f200ac5970d5a2eb45d485a10bde005c5d5856b084e22fc46288c309963afc1e483d50e8e1cb439991370b32166c1008497092a126c5d080150a2a1bac1ff84731a4606040f78a2e892f125c28346ad89261ab45eb8bd50ad6109c2838ebf0a761d1c44b8b37057617dc39f46ad8d5a16845e9842707a63afc77d87468d5b124c5f483d317a615a42f787251ffe187c5db82bb179204e459a46938c3e2e92310c5a10c16187c1938ba503f226ea2cbcbbd174e2f3c5e6849317a215bc2f784270a0e16cc29d8747112e1cfc15d8b308997109c3ff43f996d22d845b28b6f16da2dac2d083f8892f1cfc29d82bb112e2ca21fcc42707a61ffa1a2cbbb0c3e2f0a173cbd10493187c5e242478c3e2d9a102caeb15be2ba41fc8ae70e4a2b820cec0af0fce0144262417f975a1dac5e8410d932a087c4e040c19402087c51b40bba4662eb2054d0610b9e0dcc70c81930322091a036c4fb0c0244ac8b3887e80d70d940cc4069802e046408640678996337202ec4111de100961d583d8804733cc68d8cdb1a96353c10c8d52804303fc6be401780ba0c840358067002e16c4135401780ba0c8403580672162005c1a2861f12be008402e83211d3e222c0ce806b00ce098c9108217116a259c15d85f70ad2442c397862f00461ee449e849309ca2452011c5971256124448a8117040900868e58017833a017419080c1017601ac0348067004a008400b81f900da008c3048327064a1e4c2f5837b03e61e8c72082631eca48843c3819501521e342d682170f4a1e7404b87c507e21efc2b483cf049236a46cc8db919ba05fc349402380da0bc40fc8555033a017419080bb00d6019c01280170046188435682e7092e17ac1bd83a71eca07cc3d18e4104c60e4c47c80a9100209fc412859f0b5a085c04b896712be0fc42b483cf0492370c92180d120450b9e19086d280db07e40ce805d06420b9c74f888b0f2e139c8b588730b5613b403647d984e21132173c05d0c1207e40ce8321017601ac0338025002e008c74f88d1105617ac1bd81f30f463d943ec880b014e3904910826310d616b413f8217012e221444083f10ad20f3c1248cdd1b720b9c6e1406d80da22123d1c06b00ce21ba24bd05d10b5067602e8321092e067474f8865064e07e43d146d3817601ac2d884f31c81125e1a2861f033b3f4c470405d80ba3f4c6fc861f068a067446386d3106a1f8c40990c51122125c776489180ba432c75d88651c862242409c3490fc71b4c7e98df900ba0674463861f068a204c02e8e9f10ca20d409a81f302b61f8a369cfd31bf2187c1a2819d0da6204e0fc90c48da70dec0a8882f09f506767e98df90c3e0d1402e80c1004a008401187b9129e431c2a384e111b2232c0ce8891070e0e548418eed0bde124c43288dd22be0aec2b78e0b06320f14138920d10261b4c45348e581f61a52460c529223922ee1c280a5053902c6058807690df08bc131406d87fa2194440806d00d2019c012801707e621bc1e88d5f02ae3a1a453c8bb11ca2302425c5691af91e060be91dc8efb0f4481b42c38e5e1ce436186a10d72011a07bc49f01ed08160c584ef09e213941a285971235062e1a485e906f61e0410282c30efa362c2f082b50bb60b1410b84ef09e2229c0c5884b00d60d146c1861f12be20941d3838712da46ac13891650e5d360e2cf826a914f0d24012837b1b061df61bd8117067e3f9c1a742c389de1e0427885e1022e081419f8fe11b0a0b0c262920f030613942948d8b046e08d4057877d171a2dbc5b98a2b16fa2e0454383cf08f614f404b8ddf20ee3782161c33f022e362c161477d8c3e3612161c117040a016c6c2833f1fc20dec7f3878b0f020b141618d871b1200cc3be88a69b1313c419f8fe107c6187c5c64d87822e081402d83c51b0a0cfc7f0837b1fce1e2c3c084f1042e0b142f082c30c3e2a1c45a803316de0f7c0f68b73145611ec04b92430b462e3a6c2c33f1fc20dec08b8fe70f160d146c1c3a9074d0b0e16187809a930aec15c8ac8836b0f9429a81b49a1310ec3a14cf5986209c45c14bdba1a2034a3a7c08f0e9d275604b800090771b3c08189d486d30ddc1b446619ec21312255c5e3095612a40194451907611446ce843f1d3105563308d4902aa33d2330c15302ae389232fcded1cf20564684465b924243e486e436383b60d8c4a6464997362f6c1e88bea89a341cc1d4c1f521590e967f5860a843b17a484a420387260dcc1b441df8526143a082c3a50001026653f8a750646263a030c37b1e320bbc1178fe705d60b1404c81051e56077c0a381510bb617841778e2d00c20b048728eb101c60b4c658820323ee3764785803f0342032414390aa820b0bbc7168061058202648728eb11b12080c6ec81a10c923c74785409981320dec177822f0405026604c837b05dd02661178f1905823c746ec8e2d00c20b041698f0b01320684758894901ea36ba04cc287019238b401f8e7f01c20264323865f020a05444d380b4840701840298f3680c30e0c17582c505de44f40cf8e2d05a6018432d821d20f239fc070907f1e6601146c3810480c340341c182ef046a08bc17582c5227a0b04716821d00ce41e4128825f1b0a39fc7738f431e32) (ReplayFast.packedGroup 6 0x21ae124886b15ce2da400a81f3146e13bc00a85e90a5e3e5454989c1065203f482486b50e822f348ad8bce90d70924432c37b105e0052431c427092a06046fe850c90b7187c5e347198e3214321ebc3d72341173668385cc906b18042a5861c872317a429b8390905709c43ad48258a8a233a3f8c1811f81062e0be81810fe22f0a08bc1170315204e56083291345202e4d7832915a11dce0fa87729003159c2da47f7892a48e23f8c49f23b91fa60e9814c8fcf084c14c47e383de07947c382e7031e494a3e2c45100ce055c3dfc7bf0f8a10ec21c8dd28f8b3cc421f8dd680cf019c4858439087e33823dfcdd91e7e10f479947b9872a13342cb47a5898a127427e479795d6087c54c4015802a1e5c3d1c34b24411e760368eca8f2f00541c9925b249e253c28a81f509fd1e4e1c9925b0f2307bc0f280ba8f1b154c83047878c3e2b923b3c767032e0b3c837478383f602ea054c5450151198619e9220802f005c330474f802e1d3a3b9c017239112ae00b84aa8ed7005c3fb410b802e042a374c0170dd1046e00b811a8d23005c34840f3802e03ca28ac0170a291d6600b901e800b005c0024733802e3be2392c0170f051b4e00b8d728d27005c9094621802e482a2e4c0172145165e00b90ac8b2b005c4444579802e43c2292c01712a9134600b90a08997005c8d143c3802e0f0a176c01705d9126e00b90bc8883005c86642c9802e0b22210c0171fb10b3600b82cc8793005c45643a9802e218a173c0172291081600b877281d3005c87940c3802e42ea05dc017018500ce00b803280db040c07f8994808f0f4c4dc40159fa600540368047175a03a43494047802a01b429582050262005403682050a56445407480bb05ce0ea45dc8bd7147a2bac248856b0572040c761913506421c2c382870f0d3e1b0c31786b9008e17e454c921d166d0ea630f8bb117922b9424885f10ad60ae491e91a70eb10b9e00a806d01d20b9a102c01700da00542958f6d238a08140f78514840b005403680e909e904c62a583a880db00540988bad00da1a4a098c017002a110424d8205094a18042a5917f0c3a0e5c1d48611144a149435489d1077200bc26f84ff02621342102c49b088202ec17384210c9e081415c83c90c3e3a3c5d88725178d126e00a806d8a8a149c0364441802e005422086010a9645fc0f792048883005c00a81f306fe14b405d84410842225c32781ed0a9e2fdc7ec442189362ee45eb8421166e12442b5870d057617e43ac449b8c3e3a3c5d88bc9165e41d4248856b0576382a220c1f305cd10865cf8e0f17710f265cf8bb917aa28f42fa85691af50ea630089d287230e0c30b43459c9e37d2086c39121ed02ee7e9801516de02ec12380e98a561514036c89703f201b205dc01516d22dbc5af824716c20f4c5b785450a4e225c5b5872516c613a403640159fa60052010c2171ac9005600a83a900422d845d38bad15161a4c00b88c50a62445456f821f01760ca490989ba81770ae426d8ba8804304341a280e9021a00541d483c9004202ec00a83a9079203a4086802108421ab430f8a9108822b92210c8d708410086327802117a22a6451e8b3703020aec5eb83f98ad64622010c64f04921ab40c0849306ae0aec30f8a91179215ac13880210d8e0d6a1abc61f165d043600a83a9079203a42438531222a04345de8a8f14662b8c10f8103057220ec33783c50d6e3de43428eb8821b0054298911501d20ea41e4810d01772f4454c8aeb0176087c1fc410d89260054298911510120ea41e480e90842043424d8357064a31dc081859486af29dc2208a12821b14c488a8a0109362b040fc810d06ae0e1c3f4449b802e202437488968843005c573842118ee0ca490989c081d307cc1a2801506fe0ea41e480e909362bac0f689c5221a346459b449b83e60dfc074849b0c3e2a44572821f0572132c5e38b2f24aa136a265c4930af215a45e3449b83e609221e4cb6916ca2dbc54083c91446110456885eb06f63d941234441843e040c7ef870b0e1e1cd435c82df05c2172474b43c983e6091a1d4c01507522eb43498ba717562eb41be84870b7e167c5d48f090bde34643b4862116510ea600a844109360ea45e18a33092e2ef45e08bc306fa121c29885bf222a167c5718f090206346435a8c8516590ea61e48a3d03020ea457581031fbe31dc38283210d86479c1c3904687530ea48e989c48793132c1be85970da61ab40c0861f15ca040c63b832107911b4e2cb849306fa1e4435683a90c3e2cbc5e489bf057617cc2b5889b1a4d0ea619f83a88d5b187c51a459789260df424385310b7e44542cf8d1903f216542cb810318ee18ae19483251345165e5748ac10eb626542f791e3064e43da2caca3b140235bc50944cb97a2132c12443a9802e462c1d491e689972f442498531222a2f3c5738421179a0ae43158fde893700545b2849316de091c5b78b6906fa14c488a8b6d15a215ac68c8579163d125e30f8bba888322ec80587f0821b26144ca8979021a040c1fccd630cdd0f56080832318ed0d5e0c08d2712720d5a1e4cae5247a3f7c63083a6840301542ca40159fa600545ca8b5f17260f242498b99173e2e6c2b485a10bde08045ce43c985760ae4593864f15b9080639f862f0e8e1cbc89391ab04de09c410b907b1511005600a83f88043))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec400c61f161d00ee45d85a5073a167c45f83250c3e2ff461a8b8515622974138803b020632141e286b50b161d0440048bf8c3e2d4245dc61f101522d606a8298914f229c79d47678d6e03f474141dd83ba1d9a456c2372289229e06b8298913714bc24f817b0a4522561388dbe91230494000488b8b2a431a444d1d5020646a243fc5f10bde2c0227cc60709f1043e2a5852910fd03ae2cf855f0a6a043c8dd8f9301d61dac2a58435204e421a435c3e50b1508e62a590e6821f14dc2cf81b50b22043c090422b847208ac019463f80360fac43581218b3e46ec2f380e50b1617742eb863e81d703ac090805710d52216724829890d703942cf85910b1a0fac392486581ca167c019872507c30f842c5484181ca167c3484825902616fa40ac0e50b3e042e8dd83e5036a162c2b9810a9027122405d480b8b4e35523f8cfb1211d1f9e1b985088d0703942cf86830b7d0e761ce879781ca167c2df80dd03d602ea1cec3950f2e181c2cf8335074e16fc1bf80dd03fa075c0e98dcd00fa0e7482284fc8f2f0394349476b893a137a2a6c4a50a991d4624f85290d5b045407685228d3740d4872922c8bc717a424f85e28097012c26243d7823e0f5a341c48b01750e2622f838908c518fe3b584c486cf127c1b345cd8fe241221ebc11100650d9e2f48f9921250b1e1c38318857b124408188da8553124c8b1904884931a140d1424783da26fa0c5c26f20f500567e9801482f735e421740c19f0e4182010c2c703c20774154831e802b00542f4802101820dcc1c98fcd173e05ec54c800f147a025c40e817d03162bac0358b371f7230844e2406b87260dcc301806b112d062e33080c082f7008400a80c11f9a2e7c1c9837317a20c4486c88d30cc2479c5e1882f166e2bac911832117ae0adc213817b042e0a7406a91e103f905ee16c86b50e823afa060c02117a200545b7817b15320f5c51e80c10c2a0dec575879705722f5c2b582712312449c0c087471786127c7cf40c180420f5c51e817b15322dbc5e88015043a2e7c0608aeb0f2e2f5c15c80970ad609c4146818b0d360d6c39d817d030216e45e1842510810306010817b15320f5c51e8b9f012e03045b78bd1002a045c3a88bc303020694341874123422f5a0c5c56b0d8e1b24396869f0e82160c31a843d0b7105ee01080c117962dbc5e888e3002a17a4188837d11a62f0c10e8b37173e2f542b48bd7084e05ec5dc86010a2a127406a87e682f70aec89740c180422dbc5e888e3002a17a429784e110de3e545dc8b3715320aec0f98a3d031620bc1bd8aeb0f2e2f542b480c11786127c7cf86c7244e2f5a060c2bb0bf212542e68bd680d70d9c48f4021804200547e680c102ca01ac0bd800f0d5a187c5488b97178e2b9404b85690b42087c2bf873924421a84190828d09b609bc15a820282f71984010406b802a01ac010416586e620ba060c015004219841c991e724460dcc41788d321b2030430f8321165e2f1c57282b709b6085c14e80d502f5030600a806b86e620bc124402190d60304010839511a6059468f86ad0c3e2d9c5488bc715ca2f242b485a1043e0b0c2bf40218042030443582bd0c7e01ac123431b884a0c6a31fc0c1004218fc0cf8015022e125c3a8c529133a13f215ec0150622125a010c0c110d60af401088d30ea2193c0c0861f15222f1c5728bc90ad20ae48c447519a3e1ab21c8c0e90b7d008615e80c110d60e44010806b86ae187c15d8ae5064a01aa31fc0c10d5a0f5e40b801480d72a445e38d7f15c900861c882bd018221ac00a837d21b20874356818106ae0aec010806b064a1e1a035c5010862187c1be8501178e2f245cb8ae509b6109c10b8c21069241ec0f4806b1d5d008644d82bb0c3e26fc5e38ae51f72136c04a802087231e2c06087510c7e0d5c00a837b043a21ac15e811701820f5c4058181072214042f487e50c02145424e8431017a084c0cc861f172e3aa45e4480b83020aec2f9849511111e0630f89be87af0f5c00a475186f6005410e80c1057a0d5c3a8811710d61e043f285e90c02127410989348fcb187c5d8478183020aec2f98495110a15ac30f873f172e1c747b14751802a03041ebc3910d590af612380c190d607cc405886501820af444b882510dd0af600a82bd07ae0aec3a882bb043e0c9416c84db0d5e1b0c5e98bbf244e127c3c047518ea2222c57143d789c247c4560821f09de2ccc40985a107490af627091f10bd214bc7ca8a6d13ea29dc19284ef152a26142d080fd19f9030640581f3002a17a42978f9509c221ac060886f0fca202440a88c9117a0f5c46f40c190d607cc4058865002a17a42978f9509c247c444888950182060415e849515c22edc10f83251ad50af60c082bb0b9a1d6c5e9821f064a136a060ca011462030451d84950579226e1938325132922568f88ac116560ae410f8495166615a47934891a3e229b45468a77092a0c9454a85690b423c947b4488b84e2127c2a291dd0a1e05f4212835b230e441a444c8850b9b15ac13885cc910b270c5e983270ad2168423c487384e235721ebc181092a0f5a405c0150bd214bc7ca886b15022194568821f10e62d942a2889709de2dac58f880b11030adc26d4873802a138444a85e90a5e3e54435850110de2d8c5408b6515a22db458f8495043e0af2437c6e9112d) (ReplayFast.packedGroup 6 0x17602e841b082a3bba02ec05d1ded22b601c80370001226e6a1840d1a8922560ab8e8b10b7106c2088e9284d3373c86082690001047e3bb8081023e0bba3bdc77b10b629246a843d787ae0baa439c0ff10c521962d1886387a238dc459485ba2f610346a542e985d20bac02b8f7a845b0f448488cde802f05bc69083e50a6a3bfc8438053002e08b405380d7086a3ea2424c7310e8a22bc7fc8ebe902b127c3d883b30a45202e2b78e56853718c487b423b892608ea050c29b014202ea400c5ad06b91fb61f288c08f73085c3ee47b1893e3d2a3d4c5ef0c151e7616c85c50c151e5e1518f9a80db01b43ce8a008f0f187c5864399852a0a747af91e480430e64010468387261ee2333c0c70f510f261f083c8822f0dec08b463f86461fb22b8c4871ef11286017915887c315c41f043df89420f7a260c1710376130409245c986720e9a2c9c5ad1091134692d84d080e303240384123857e048a158c0cd0561046e690811a8adb422c2e443c7878e15b42be4117867a22b408b456381460a722a6c42f0ea115261e883cf138d133e09a84cf1fb508ce119826c8a430aec912450f8be217cc5a243d58be617bc5ab419183220e0c29085e103c50e0e0c885228703007411391de86c70df4442435781fa3eda1a1c56f23110bb60f78514858b2c6405d423b884e03b211bc5f31de908a62ca83a6824317bc090412b84da02ac135411986c6076c09582ea80d3046411a822900d106362a684a5031a387a08cc38321a60bbc08c844080d30e0c034844105d50596212922c8223187c50c40ed857621ca075d1770af100ee01d80eb0b3e1ec2075c015007603b4072859f01d6044411b82ed0b1a177c11d4111807603b407581f3117503b61ce859f070224d41178f5f053a099c132834320f903ae075803b01ca167c076852f022246ec31f84411fe104862f885f3168d0446076811101d616942d3803b073a298455b8b5718762fac277809713d20c9c19e8661071609f444a8b8a822303ac01d8111048e22ea088c5350b3e0f940da859102220482075c03b0b3e1ec407585a50b4e00ec6018a61156e2fac1f683cd012e182419e838b1ba503b601d859f0f6222ea075c2470076167c45d83e91f8621941628ff0807705942cf80eb15d21684573803b119e2b4a01dc0eb02ca2ba42d08ae7235e03ac0b28a010eb600ec57485a115ce167c8dd856f01da2b741ab84e10ac61a0c5708ad1085e1524333850f15c50d5e075816501da1d6c57485a106ae2b9a076c16501d6167c1ae878681d703ac8d7880081d7167c0758ad3100103ae075880100760f54076832502ca0e742c98a971476202c5ce45938076059440080eb01da0f5415b87970ade164c42d881509c21a0c54685491f56464c2878a8e90b7200407580ed056e0f543cb856f0b2600ec0b284e10d0628c42a48fab2326143c5194815900203ac07682b707aa00ec3cb856f0b260c941ce880b812e14bc31f84ef1015164e01d8165145a2a242b1868316be15248c491930302143c5ca43d582ca0f5430f8bc887ab03ac400879706af00ec2cf91bb02ca0e7430f8a3515222e5c04b91b71f860f5413e824d1f2602bc5b382711b8a164c6da40ed82ca03ac01d88010b3e46ec2f4839d01ca2cd453b8a13164e46dc7e18097015e00cc1ab852f09de268c07e800101da226c5968433084e36b40c0861706e62c7a1abc39d02ca0d5a400c16500291e5e0b28a39152a03ac5cd8097073a0054599861f102a2f1a075c165002a167c1ae80ea82cb00ec2d385a502ca2c548d785a70b4a2c542cf8ad30b4a282c3cb85a515e21d6c2d38b150b3e0e7456688010ac6138456c8a730b7e2c0415d91930ab2218c2878b089003169440047978b4a167c1ae880082cb05940f988bf02cb00ec0b28797103714bc2f48f948f2f216c45d41658f2e059240ac03b0a5e18fc2778325073a202e2cf8fc30d0616fc05e83970a9211d4040861d1092175c10b858b1dba0f1440d86b482cb00ec0b285a5236e167c07580af2376202c30f8c3490171694405861f14b9202e2cf8fc304f6169430f83d515622f945c285bf012e09c47c98f3b1b8a036c20b8cd681d700ec303859f07ca2054435859109fa175c07541658b4e1694530839d16ae30ec55b861f10160adc01d84e1182a091c5f5809702ca2e2c1388863184a13bc44d89e902fa3ee2123c59f06b900ee46282470075233e57485a1235e2b9a01dc8c50076167c5698014910b221414a48cb820639d2462c03b118a07cc2d285a7119e232c14b8c02919f16942d382971629232e14b85a50b4e0e745ab8325056e232a462c8bf117600ec42dc59f15a500ee42d803b07aa005242dc03b10b616942d383d51629216e42d81f3118a216c2d285a70076158c60148c590b616942d3803b073a231419282b71196158e2f3859f0ac5232e2d285a70b3e29840818e7506ba19261e68648918b287453e8b570206179c47b81f90a623b3c0928b3b0a7e275242dc03b11760f562cf8fc301ca0e4c13d84d11d9d091e8d78014807700ec30380e50b3e16fc245851519e100ee01d87870076005442d88c50c3e2e945b3824706fe0f548e6852d1775216e01d88c5064a0adc42d861f179248f45488b670ade0b6c13888c78d6a1d042da48c5873a0d5a01dc03b117f46bc45d403b8b4a)) (q (ReplayFast.packedGroup 6 0x35dc4e580fd1481165652e80fd13c505ee0aa88d30a921e0c0118aef161e15a4469831720f635947af80d304c60054190886c82ab00ec30f817b02aa15242ca88f10d25165618b80150a920f3c349808d10461fe46678594857f087c8d987390d72368c5a982c3164105ee2a4815500460c5c5778b0f0ad2008c53783492442005456a8d770e5e1cec8ca875a82ab187c0bd8549062e0afc3f3801502aa0f3c54d89cb11c229020aac7d9122a26244f289b30586055248ac32911c203f45588a830bde33f23ecca5f144e1f644fb42bf8f0640ec30587630d6218c44fb89890c7e29ea0bdc549057e187c011854915de281c4268a6f012e245419a87e7072a225c56a907304fa05ec3ad838b01d209c46e48dc70872113248ac54900462c3c2f78aef13320c5c56483270c161d8c3988d7700290afe011861f15de281c57a8b0f057e2662485c9e114b618fc5a748f993c20ca458648e1843e0ca407e863105c21d8c35a860b0e6a2d0a2cac21f012e36c22a4c8df0b29011e2a4804691bf156c44b48dda4421e2c39245958b2a236e8c587248b2b236c1c9859491b749743924595899a16521dfc577077d205629488148f6314a43d848d18bd23972467c6151249133e2fc84ce821f1804087406b80d63982462c19f12ed019e30f8066913717cc9254895a4460812440c27115a921e65a98881186911e62488478877f0f3c00a407181b63cea033c06700e10b4616883be90c709542a581de90971984460431782ae218c42588970aba3b3a18ac31721ea0c52431c33502ad216e13691b9009e1642425c5ad1a7e3cea40fc54b112d1fb61bf8ed28f9329bc2908ad48f8b0aec1ad45c38206170c6dd860a8f7b152c26e47b78c3e29ea3c1c5ef0be62d42392c1eb0f051986099854c8cbf438c735415799f616b47e1824d02ae0d24132465d8f924302327c61f0f7912ae39284aa832b2dcc2138b80815f02bc056801b0329192605e85528b37277c21389cc8b332fb46138427187d15fe30f89f6831b180474e854b031915d68a080a31ad911062208a43092a291226fc61f167d114630f8be48883124c2488a5087af0f5c5a485f516b50f5e2fb85f91835005e3f68016876f351c467889a86f712947034375a26a3032133cf55096d055e0ab8266869f10bc356411d87fa04720bfc11302fd0cf623d8427103d048e0918c3e831b0ee40c64333893a2be2197c58311aa15a4620432b884e3a42180d09d076e15d20cac0bd03290bde0cc81db1cb50bbe30384fe85d3041470042e3803200ac1f991c6858317c42f78c14857f03fc42542a58ad2166a134c01308bd09562948130846b2f5c5cf8427178508961e98df1044908be201815319a508662d19196808f26ec02389c08233044c08c85a50c91057e3bb848b0b7d055e7b985be82ab22bc8cb89ee828f459c31483da82472e341388ab8823f055432f411d8ad21664899857e823316942d38c028227044c60283cd07a22fb2089c3cf07a22f72084c25f00fe3cea05ac4f710f213fa034cfdf180d008e19e8023054a008c1bd82ee8047008c0f98069023e1814788806900460cf408e811309fd01a61a780b500460cf4034822f00623d4a05ac37500460bb408f407197f60f345f14067879e0f445ec4061967e2d3c4318b528047008c19e811f06f601840fc8605057e138409182e9005e129c7c98de880c3047c01181fb069e1452011c0231f12047a011c0610012008c7bf406180460d3c19e837b0ee613fa011c0230a6a445202ec16109bd008e08f8f8900460ccc19e802303ea047c02e878b0a2901760b882c08047193c27f8023097e4452011c11f09fe12742f5860100463fbc1264023823e0cf41bd83a70cc2046427f81d508b618040a3849d095e07f406280b91ff608142f582d31d9e098c00a82351f1e08bc1eb827f0862017426990d705c6008c033807100c202d40ab82690c3e272a05ac85b1dc9018645682d300c20bdc0ab832a80c3018412a915505421edc1974071915a23143e280e10cba0422033c05f08a2019c05a830108d2399c6cc8e551ce63a340e48070816b02d4468898680cf3a6420d8e888047019c0af821900460bdc46d40238046018210ccce71a1e344c6858cd11a060864688405d80ba0fec3bd82f708822254033834091b722541a0c61f1671057e1a08d3119da345c6978cd5043234aa0a3c15f1fda051a46cc61f1565235e2618fa485cb235c172841108363d2246bcf471aae10547a248d19b3e39b41438e76919f106c20a8f1e918b34e469e8e38917f00bc1f9411f867a047a19fc21d07e10b966ac840d1ab5047e172811706f60cfc06c811e917711ec05a489588c22cf43e289ac867f0dec19f882f05c90bae1758d2890b73b8477383011a510fee745885b07f5110644a832a86830d0477e437586ea13321fdc3fb1a190cfe172811709fa16c419f43d788820f5a3fac53508c91afe2978f94868334cc20d8ef285d73b8c20a8ee685cb0dec17282eb067a0bbe0b682ee80b301641f942e585ca269c175c2eb05ca13ec1a0833fa2e204aa175c2e50b6213ea172c6bf02e20cfc1bd82eb0bb60b949264691a3161a4235fc1f90b6213d2195d08d06561afc31e90c11b86106c6e4432f819a418a02ec05d065e34c2360c7f523550cbe695840d1a5909a619786c104d1) (ReplayFast.packedGroup 6 0x2462146c21f0519014e10282988027014c00944a7842e2392134c53504d21fd2185c30b04c511e623c80190052234c2bb8023047a129c23c84df0046193c194916c89bf137c46984790aee00640148023047a129e0f984a689bf137c23c88d3004615dc00c8029047a02e419081ed02aa0b8c341907289bf11e4272918f017e136e2a98896894f20240aa447990de008c190921b06fe225c29d922108f2129c30f8a07160a2b540c08b0f0eb6075c2bc85691a46081409e8aee894f0c8490d837f24421a4c46983290c3e278c4c4897b13b626cc2b48181057246244f244798d26181c40f84fc80af015c11e40f9894e03e2228c3210d210d8e29891c501750d065268856857f0afc72981cd1d650afe0e281c91d010a6e8f3825d0c4216fa002d09d23d20012030c0610bd223bc01a411183da13fa030c061006a07b4177406183e600d608886090046044414d8035057e14d42f4811100c20c942f985771f2a1e1c3ad856b0c3e29bc56a8a070576005426d8b0f15aa17a429a8f9514de09c424f813108f22bfc39e83fd0de10afe0888321006a1e2c15f837d23ce0e5c2ba80ba857f044403083250f0e11443ad406180c2044414dc3212441018614d80610bd200d429a8f950c3e15dc5a98ac9164228644a9828d14f5018614d85770c3e2b2450c8b3f0206018400a429b8f0e044608885a7046f15dc00a4111804600d408885e90a6a3e5408880351f9a0d8c15f829b0afe08dc2f987b6846f0a6c1b182bf0afe133401a81110a6a137c30f85a1046e0d047b442378a2a122411b45a1893e182c67e876301f61cc47d7818289bf187c5414363822200d47e682bf11360a6c15f81110ad600d4925861f14de281c56a8d4906c6136e4ad8b0486c70d8c30f8535093e43dc23cc6c50e8a1f2418dc31b220d0d8e30f888114dd0afe08885e90d7e044423c84e106c617c42f982bf14f10d8e088829b06c600d223cc035053604442708ac706c714d42438237909243da088c29b046e0d8c26f84db0222187c59f8533056e1ee2088c0350222170c23c4533912a359226fc3630536136c29984df056e187c88f8a9e8a67170c29941118b86044226dc3631c660d8c92585f30c3e182c3b1883315c90d8e11b803506ab0dcc1c9908b1eca173c3749060846f0a6c01a836306fa136c1aa82370be60adc2d0861f0fba085c2e1890916ea158c14a826f0a2a2fcc3c1860b139e1d8c8f086c52431168623c861f148d11e615b87dd042e17cc1be856b0c3e11e43fc8a530ac6145211bc35509b608dc088435589b60d8c01a829b0ad6492c2f9837d0c3e213457a8ad51a9211e41aa8afe89b7236c1b1c29b06c6136c299857f0c3e170c54f457fa23e187c815453382220adc88f857e89b70a6c1b184518aee187c5378af515aa09c422683d100290d8e266860711ba0d2444584fa853700d414d8363077f17a429a8f9486c70a6c3ad8363077e187c5ff85c314bd0efe01a853105f623dc2ea90610ef207ec475436385361d6c1be803511b6187c8c58bff14be2e1c4448c1106ab15d428a418b842e062a14dc75b0536236431882bf21ed0d065588a7b154a1fdc555429b8eb60a6c27788870be6182c3b186b10c621f5c4c680fd13f50afe10f860c85370a6c3ad88d9043e187c43c429b8eb6221c14d89fb0b862a8214dc5f3053508de2e184de806b15dc011803482f700bc0cb403582f608dc01a8155042e0afc15b832509b6114215fc17b006a0d020bdc03b02f50a3616191aa82f708dc01a828d03f205ea146c237006a055410b8533167617bc1df4237806a08dc30f8aee846f00d40aa821715e2168489b87350ed22b0c11b832703f2265a11bcac3021b17cc30540358076043411b828d06520c941908787057e479c1c3922102aa085c00a83cf006a1cbc361861f135240ac59081f506aa09bc1b142bf8f0e0c941909221002a187c15f8a7a851b1e1c146832123ce0e1c9108155042e00541e780350e5e187c3618ac915aa3524193835513321a8613781f506c50a363c3832102aa085c9108015079e00d439c86a10c3e29bc56a809710560a323c3c32111b908a61be8228846f08dc0aa8217002a0f3c01a87390e6a1ae43b4879c8edb42747be4237802a055410b83cf006a1cd43b482370c150efe7b39136821b00ec3c3810d077e0c94194897509de04421dfc787021a055410b83bf02220adc3ee861f14bd0efe0aa8217077e14ce15b85f30eda0b621dfc21709c2285c2f887d9143d04360aa8217021a0c941948a15022225d41e984e90b0a285c4708736821b055410b83bf022217cc30f810d148d0efe2998edd0d6a1cd41df85848a6728541e985330b0a284439b894f0e1a383c50b4787807621b44ff832712e623c4277878691e3055410b8a030c3e0f4c503858509d21cdc50288e18e1a383a436c9ff0be6055410b875b0fb33d9c8d547878c3e281a25bc3d3096d1e0e07e85f119f905562a4831702aa1e0c68286928f071e0c19a922111a6152418b8155004609f41c5861f155e23e467a8ec08f070c5c2a4815507aa00ec011859587961e1c30587630d62187c48542bf879e0afa0aac31702aa169c00a41558c3e05520bdc325065226920aac17b02aa234c2a48783062e41ec6b28f5f01a62254131902b002a0c841a4860b0ec61cc435882db0b2a))) (q (q (ReplayFast.packedGroup 6 0x198431740a9815230f4057896b033b14542448ece815f2af40888333180e299c0348c3717de025c5ea847b079a458425c40a982220ccc0d48b5b056e0b4c6038f6f05be1ad439a8c411a022f52034c11114ce008c58d8069187a3dbc62080a9180e3ca41e88bd4815331040118069187a2af40d48b5b163614bc05484e1183602bc615831b1f9a2e3a057c5f9092a091c49d40a980d230f4620856b00463dbc55e811114ce2fbc04b80a91856109c7e584468153044401180a9033901a662080af185606a45ad8023163604445338abd00d22e3c0c085210d8e1acc384863f13e213bc60383331fbd01a655e80691836044453380af1856179c1b988f70d0614bc5f78c07084e0b2c5ea406989d202bc61580231636044453381a916b627c407e863f0d6e1c342708068815f200420c852700462c6c0888a67157a2fbc04b819d06661d9c2a190df094a02bc1e0834f00011d9e60381a916b6008c58d82b70222299c60d83d709222f541e682bd1c16085c330c56719d1067655e8a6717de025c2938b1b093e067427789f10cc203f400044198a4e3b42088c1f302221d9c61e411183522d6c40b8c07157a31040118b1b056e044420c877f03da48a23b3c817180e310461b811117de0dfc2f38ed3185643ac5ea411182220c7e29c911286372af41388b1b056e127c2b58f6f1f3e1b1c3a3831b0a4106a60d4896b0f2106a6533831f17de1d9c55e80970fb21adc34281a914ce008c58d896b01fa1a4c4f847d98ece2af43f38b8f00462c6c15c807d12d60b6410f858518791d9e4b586930fce2e3c0118b1b14ce01f44f880fd20921adc34281a3030230ac1888c071d76207c60d433781fa068a18fc07d0fce2e3c6208023063e0cdc61e896b0b090cde55e827116363dbc89389290d150c7e533839500462c6c18f837d0fce2e3c03e91e720f60cdc14c821713e202543b3868a863f31043f38b8f00fa09bc3ec8b1b063e0e1c85286c70d921acc3a09049224e03ec199801718790c7e30187e7040f33e44bf8897050209f418f81e1040e1f961028d648fb3402c6f747c980462c6a3e1c07d06462d022a2c02315d50e3e41e806116210d8e081838e83b7151429885d30c26173c28f861d03b60d8c0518cf705311ee603e83ca88671464219450789864692174c4950a0d08be1178105820a0ba23c1c01d23fd092e01982c904950cb61968a748c5701f4315807d166e0c8c4e2477d8efa008c570477d919208dc5d9877d16560c2405c8bb903f21f923bec77d176a17dc3dc8b630f062a347e98bb9176e00ec2b7827105fe16d23dcc237176616b446485bf244615e23dbc5bf0a4a20723c3c3931d9e3f0c13d84d08f071e0c11b829717651e0e11b91af17651df611b8bb3064201f45958325177216bc8b547698b6205e4095472b869616c43484727915a01da378c2a119fd1bbe046809308c51afe10380230479197e10f865e8d7b121c298835d0b3e2122341c5e71ec9197e0118ace8c9f263c13889b68c9311a421c87568c43198c37084c908e6292c157460d8c9212322c5c01b117d07060e084068abb346c75884151d59154e6ea8cdb082a3762134c05f00ca3532028c05104d1099678e8264862b180c1ca8315112d148e18b83e50b2105be0b78316856b159476741418e06413a08ad22f131d02e643785ff09f9012e0408073009501f601180b903f217fc2a98321022a01f40a0839503da252c8da85ad056a33a42c58217078a1394291861f109a242441d87f88a47217c48c883b100901f62a981150bce023c05f809306420e5426d907302ce01f429141158bfe154c08a8d0512c502e62a9860d017e02e41908395112e0e9c767837f0aba07f2306c023022a154c3e188510652497a2a9c0230aa518261be85d1916a22122e4d1af052d154e2a983212439141e29e85068aa721bc2a942cb97ce0f3432f407d83e201f207cc2cb01f116868188e9504d9154e2c285a10aa6045458683290d2627822d0c61f0aa7154c40f85ff0d2613f22a9c5ff0aa604542c28b168aa717fc2a985858b5a15fe1c888968aa7045455c8c27022a0c843f38553171a299461e8d35187d154e1bf921a88f317c42f78c0e87f7174484b858a877708f47be8f8a876f204c233438f9c7a16121c6ca6902063022199cc070206299a196caa3020627f2082c001020a0a2c70a41c182660eea08ac02308f204542ff808f065a398445c87cd12e2462c2b5885f01ca15dc90088290d2a0a3407d8101100a24641bf81c0822b21bc08a430393fa03f44c742e583022c2a08ac115065a17fc27f4145828a075c03e9118822b17fc08a42b3871e0dcc2e441158fce0cb423c83211a3e045429a88972436075c0748205027a04c427e419582660f7a08acd1f004615dc17884fd093a04544698395112e1454839853b01d2031406c85bf002a167c26b84d3032a235c17283b707f60a8c15981cb1f2e0e320cac4c5078a0ccc457844d0ffe1cdc0ca872b04e22ad41818a9c866730e44f988bb17e1045624e85290cc21c9c1998114823b087c08e44df8e7a0a9208ec5a30239100e1e786ef1aed0cb60fc85ff08f20544178832d0d7a198c349808d0032024401480230aee25ac8c59201047a20a46d088e3201e137c0a0840289bf24bc4ac885f0a8217d42b488b9057235d44a0918f0efa) (ReplayFast.packedGroup 6 0x16c7738025086e093a012c05b1dce130c770830f095e010c11b84e502e634a401e92350c721b6c01283d91dc60eb4165423780b63b9c2618ee1061e12bc02180790eba34a401e92350c721b6c11b83dc861f01e420d89131a51093e2618ee1087e0c3c6db405b80f2016c24641b98516197202dc437095e010c12784c31a523b8401e817100b63b8c3f080250dbe190403b80cd1db5016e10e81b9004606547c94043869e34a403c815100863b9c2b2837103fa074c72f81531c1a075402d8db7193645dc011843723ce130447b8edb07621d0c02082871d7a3c7476a43b180f205440218ee70aca0dc40fe834f1a52074c72f81531c1a008c76d812509863b84323903f21da0eae2de8eea86e3326c7ce80431dce159464d837f06e23c047fd437180863b9c0a881b78aca06dc197434f80863b9c0a880791ee6093c2b283418eee052418e832f897a13fa18ec565036f02d47e785d9241d05262b281fd22ee3dc42c0405b80b606f40df8c9b0c2d05062b28ee680b7010c773815100f219548148d2900be010c77388551dc2070c0e881d703aa074c7508ee91dbe397c04381531c1a0c3c76d8437089e03341518ee5075a11c432883708087010c0a0815100f2016c2b081fc80b7010c0ea9072808706dc2aa814100b63b8c235804308ea054464d81eb05a634a417580cf063a40441c58f371c1a10dc00d805502a611fc7708e5f0e020eac0a4902d098e0ffa18ecc9b1f290b4e7ca9030836f050402d8ee300ca010c0a8807903fa070c0e881d703aa3a847748edf010e06dc81882830f2e3b6a0dbc07902a205040fe81d31cbe07540218d2902a638348f390108283016c771846b008611d40db81ad037e383475081411a520bac0a980391cbe0b4c135414d81720532169c1510392071c7748edf072a18a2135cd29010e326c0f88edf1db60a8c329414182a241f4021405b8086054483e80430282383418790111a52016c23a815100f2326c13584551f2909ae187874908bd050669481530eea397a02dc0431936016c70681532192397a02dc30f202211747ca404380863b8483f805a818b032c240809a80b7010c770826b04c6162402d8d290282008c6db815100f2102470681531cbe074c8648ee308d60b4c21b843b018a0fc2169c037216618e432280cb0136243c0cf855503f9050623a815100f239040398d2905d6098c1d88993098638340a9831d1cbd010e0a880790086103420d8ee31a5210040404043808634a476d8db7028210fc323874300820a0c19740439b6e0b4c00f804d00863af2199c0b71cbd010e21f80430196054476d80410c8e193481686dd0e063e4c771846b004a248423f84af098e155427b42d382a201e4040416980f201cc770916f098e05a412f8ee320fa3af476d8db70516196a165d0811dc90b2621b8698818b0ecc772407981b203546db80791dc634a416580dd1dce11ac16480c4859710dc06a8db701ba3b9c21d82cb1dc901e689f80dd1dce02f4774846d01b208146948db700f20b2406e8ee7018b03148a5885680f301e41698ee3017a037477382051b6e10dc21d83b91dc90b4e05e8ee9040a36dc1a78ee505a602f41028db71db60ccc05e82051b6e036469482c906821d0a1a7c0dd1dce3b6c05e82051b6e0364694846d05920ebc21d83331a12191c321902d0db221ec29e842886670a0c145832f850e3af47d08ed485a703747738437059710fc21783b31dc1050681f885680f30b2c06e8ee71dd211b416480c501b234a476d803700f2050432042c981ba036416442cb81aa36da164cd291dce0bac20d82979eea3b820d4cc830c2d0576409815c83170ae410f91ab04e21f7439783210d8648641d3411180c2087c03e87dc815f0f8411583c880db01b44dd8a2f01fa2b7a054c2c90ee101a60548b8f07263104088802300d206a405789f1163602a45c78b5b12d61e4453382970c7e30f435a856b0e8216d413784d08223008c03491e7035202bc4f88b1b06fa2d6c2df8ecf0b3e097461e8bd520f631041378f09089a1ad41e8863f180e436453340afa3c201a2054c0af00d20a5c05440afa35e02a63e48c3d188202a460380af0e8e06a45ad82bb187a01a45ea83d102221a441908e130316449a088cc3d17aa0f440d48b5b0b3e22cc39b87390e1a1ae489d89f103da1b3c53340af8f921cb4359806903522d6c89d89f1069221044598bd48153310461e80a90f9201a41888c2b17de109c0d48b5b0576205c5338181015e0d6c1378608815f299c03481a916b61b1c36486b30e8218fc88386a113e102a61df806983522d6c55e811114ce02a40578bef1f9a2e3c15d802300d230f41658c2b03020fe46204069815e2fbc1698095015214d41f2846709120444034896b002e145418dc17109f90b4e0118b1b015202bc5f7811114ce06a45ad896b057a27c41698c3d0b5a042a169c023163602a40578bef1f9a2e3c55e811114ce06a45ad82cb1856060462082710a42444431a42cb8a6a0c6c62040af8f922af40888a67012e10dc03481a916b602bc61e82bd13e20d242d68ecf1e76036c09542bd81fa3a1431f40af80d230dc057847b17a902be1698f6f1f962af40888a67012e112437c872d065d02a63e48c070222299c0d48b5b05a60adc19980a918360f5c89a8491057a1c1410b8f6f187a)) (q (ReplayFast.packedGroup 6 0x21ec01e819f018a36dc37186f3035a3a8486780b2807b009c0088ee3000a3b940128e0d008600fc773803d1f0a34a41758039019e038a01ec03f1dce009c0088ee3000a3b940128e0d1936155401e8163008a36dc06280cb08763ddc0d084131d4205a4775404581a60b4c22e8bda807b00fc77380051dca3b8c2378d2905d600f201fc5650022074c03c816703f900f60028ee5004a38340218039019e016c03b8ee10c821c0c23f8437087620346db4027898e00440e980b702ce009c0a640119dc601e472f8011007a131c2648ee902f241340cf907d20fe009403c8db7009a031201ec011007a009470680051dca3b8c02286650de619143b2850100923ba42818ea100f6067c01f407b83a216a40cb40499dc6001477283af08de397c01e807b080a011433286f3085615bc3b285010cd61b543228675002201e40eb82e71daa026c30d8edf00923a840cb8d61003600bc1b9856c8093001477280251c1a010c2828353210a19dc2fb82f91b6e406c02488411e6d026e0eb807905ce3b540128e0d01c2067c04d8ea1217e186c76f409b833e0094706803f835a36dc76d803f0192026a022cee31cbe009470680e1008601e4022407b804a3834070804300f21b9c3348045855e1eac91b8ee91d423b7c04780c28023397c77180051dca009470680431a5200e40088045016221ea022cd2900f63b8a008c0111a5200f472f8ee3098e1324774804500f702d41754045804a383401c80051dca3b8c2378043008a3b9c067914b00ed011677180051dca010c83b80df0a0211643b28db70dea40fc44f4011804a38346948039007a397c07080051dca3b8c23780431dc21f8400880451dd2131c0778ee720ee14043b286f5207e01ea077c0051dca010c91a80cf0c821c0c4cf40df80f21f42022c045217202c637386eb0cd219040588f22807b397c01e8ee7086e15940a040b5882e0eaa01ec437000a3b9421d84391b6e3b8402a880d08fa06fc75081c508ea009470680051dca3b8c237907f1a520bac01c826a800b00f46db8005089e1a32002cee701de07240028e5f03a60c3a002c0ef01be010c0028ee1016a34a491a86370cc601e415780f31dd1037e0128e0d01be038419940ef800a3b8402180ef0c6e48d469480b582f202d2077c4c7000a3b84370866312423b8c269813b1dd102d601e907d1b6d02ce26b8ee8807b001477080251c1a03bc263803d02f2041c77180b51dce0314065843f124211ac206819f034240b47508701097602ca05ac1790aca1a342af80b4820f052406581071dcd05260128e0d029206840c28ea0807b00947068079007a06843a78ea0807b34a406380251c1a00147708045008603142b281490fc200f41654149818a03bc0128e0d000a3b84022868d09a610dc774809b21de04ea077c005004a383403c80ef1d420684062804d029242043f0414980f200940028e0d01de3a840d080c5009a34a4770804500860b2c21b8296809b15947c08179009a13f418e814881df14940778e5f03ee3ba40128e0d01c2001477080431dce071c0e4d0811dc5071e206846b00230abc264866d0dd642e2002c0251c1a010c0028db7002242047718e3b1dce031406581a11d4241fc69482eb0e4e18dc0778e5f0c4207dc77440ef81de02da083c68d089e36dc0648eda81c7419403b40c59dce0094706803f01c6071c0838ee3018a41fc77040c588d60312083c0cb004a383401f804309a613647748e5f0276038433286452002211404d81071dc210dc257804f213d071e0718ee701960094706803f012a071c77190811dca10ec234809b0c86193436c8703090641fc8408ee51dce010c7708461068e44fc774853d02f227220e3cee7004a383401f846b038e3b84062c43f081a03120e3d07f01c73b9c06580251c1a00fc0218d29054e3b840e3889f059618dc320843708761c0c772801121023b8c23584850aaa072477492470d323a8428080e28393010c31082371cbd071e77380431a520a9c77080cb05d644a48538ee51dd2453c323901d212e04ee0128e0d0086131c26c813b1cbd001603c845321f646bc0024011a252004471d8ee68023004483f8d288023032c0e38ee308d60094706803f0766131c021890100ee19e431b86390c821b84322870307fe00441868e5f09ae3ba40ec8ea103920684325809b0a020b220ecc4c707663b8c0e380cb00860094706803f00ee1904381846b0c6e1b841ff8011061a397c0ec830f812601e405d430d80862404334846b0f560abc7508ee90dca10ca0e3c47520fe0baa0c2c0790e9d038e0128e0d0342038c31b86390ce619140e38184852f00947068ea1034234a40218ee1054e1a3477341c7804a38340d08079038e3b7c1d4830e846f059c18a87e8828301e4246405ba46a41543244025846e0a5c0128141046e01e44898d2900b611b42348ee9243e3b9211bc079004a244c69485551dc60d3c77382eb08d6033c02d8ee109860c3421b847f046e1c02186c05b1dc2033c18680250aaa010c03c90fb07de36dc1d9889f1dca190421d90a8869f1594012405b861a00942aa804300b648d482a8756861f3b543338eda861b07cc01242cb913e031c861424f9a52010c03d42379a52010c834405b80f210dc21f830d1b6d00960128171016900f603c8437087a45dc3ac8ee4804b) (ReplayFast.packedGroup 6 0x11ec22486fd1aed02d624f83b48167166c4f9409d8aa615740d08f5680ef16b467d8ecf1ee609b201cc9cd23de260a009c03900ee004c295818f06f202da009c0770a56027401c80b3007e02d400980f106e602de47b85d51f45004e05a8039016601dc295809d007e004c30c83668027004c7a6845e816b14ac1498e650a3a174c2ec896880273d340098464816714ac76840778a5601dc2f38ce919f60fa42ee85df0bae15cc8e284ab032643f471d8ece80ef01dc29588f70baa080a04cc65f16b101de1b980770a56026414986170baa186c1b5409d8bd63b6204cc519052501de01c852b00ee185c1b090fd093e12a404c84650cf60fca04cc03900ee3f7404c867b014d026603b852b0c2e0d8487e849f0bb20d7c244838880ef024429585d3070605742e990fd06ca14ac7c883830c2601dc2438489184207f203bc5d31f2200e429580d5013900e629583770072064403b829d052a028c1734077807214ac1bb86172306064404c80770522057203bc5d506ee460c14c83690146030a01cc09906ee14ac28c80390c2e0ddc2ea81e306de0b9c051848900ed00e604c842d0a32024c2958377059e078c1b782e701460a741db801b0a56473401c4099852614ac1bb8e690a3901de1bb8299053a119c13b8732808b008c0a8804510be0c848f381d524420df403e8399044e0a0414c80d501750116011804510be1c92022c07700462c4c58b875b00fa0544022859f159e0c84062922115b63c84059805b10e602dc065861500d2167c13e80990b7a0aec2fb856b0632212417984de8133054402d80c500fa02d404c40cb80b60c840a892210046031403e8099043a09f405ac0b507163fec04b847b1b9102ce011815110be0bb427e40778b5a01160a880450046217c03e83210256036428a84fc809b01e403b804d01360c8c19380231625026e03e89e72076008c4cc407980fa0134011809b01620c84348809924422c945ae8b590cbe2b3c03c80690c56442c2d182c303160dfc02d40b180fa01841e5409b813601dc057c5bf01ba3cea04dc07d06420fa42df8489013501e603e832100f201f403b861f135101e68b589ac80ef01140f98079064201dc8b5898280f30c848b5807900ee01141ae89cc80f70df417d85311f2a488441781db136e0bdc588812513be0604638407988a201dc022832100f245ac4c74079886e01dc02281f30642025c01185a1009a02b403c807b13da025c21b89c5079e02bc0fd80810eee013c6d840af804609b43b6803f09c2378c66e8417080e377203dc1f30046025c03b8321086e1684056807d00f5026e040812a80f3008c03b804513420c8410b82d704da000431285be80ef07cc1ae80b102a901160f9807d00ee139c02d8023008a0df404d8329064e02bc092805306ba01e40aa40af89c201da04dc07d00ee139c022837d004602640f9805b06420d7405a80970b4202ca022c02300ee139c03e809b008a217c191888e808b01dc2738023013603140fd81f300fa01143ae808109c2006c0278b11016e032c0578f6518fa0f4458b832316b1032e03b84e70046026c19084e103e641f4056805b00fa02d404b8691013103163158aea816f1f0c57e40b580fa2bcc1918b3c81671384056cb111121026e03b84e70642008c0fd81f300b601f401a8329064e1ee404d823314d61a0c0568ac3012e00ec011807703e633940ac84e11121026e3bb815680f329ac5618e9513a901de0f9807d00ee008c03c803506522b2c04d8ac50a4602c60af80448137008c03b807d00f20ca40f9803515960c84257804506ba057c42d4079809a13ec0f9804d00b6008c03e8077159e03f45a48069064214bc59b81c107fa01e472285a316b201ee09591b70b7e122c040407980fa0c8409581fb0eb901de02683270646008c5758323064e01340118b03026a01a40f9805b07fa13ec29781c1004601f41908691025602641ae907d21fe2bcc04b8d9a80b7016c19183270046283a02dc07d14420ca401189fe80a703fc07e8ac4809b0c848b5404b8a9633aa024d1bd062d0116190807d0255010e52a83fd147900fe018801f047900e619f8f4c802300e4008872b153d00e601c8c0100222a7c03085c917f500e601c87e716e900e60088a9f06a2009e1be8395112e180c0eb820700a500461418fd3180200445ba87e700c22fec012c5ad0f0d00460118af505722ffc1388909007604445fd85851d9e2cfc5fe83250ade004418c838701d21872008c5ed0bae008c57a82830bf63004030803b17f633a42d687b7042e0e945ba4005800a34a40138ee10022107420d8eeb0b7a3b9a008c0431dd200fc0128e0d000a34a401c8011027619a431e824e808700fc2698010807f102c008403d86fa4732013cf75002100160138005004a3834021807902f241fc7c1907d003636dc3df8461004603144cb819f0342040c75089c703a203dc120804a804f009403c856502f241fc1a04011804a004401e803f004e058c7b981b6804f00fc7718d29016a00947068039004e00147728ee3008648fa01fc03f007a067c0628db7037a06fc0d682eb20263e0a01fcee7007e034476d403f800a3b940138ee310f61bac320803d033e03146db808d1dce00440e980251c1a010c03c91231a52058c0a6803f087201cc770403f8022001477280271dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x50a039c5e924b2049202dc15120fa3f4c06c816d00e6016c2b8858080b7001412f815120fa359406c8081003a09fc039816d1fa616b4022801500b6055403a807714ea2a7455c8303079e389a03bc0451d82041407e8b1c80eb29a44fe80751455016e0b681f3065d00160228005025601063488395011a15fa002c691018a3f4c022815120fa00144d3815120fa1a440628fd3008a01dc020803b035a3b0409185a316de09c45eb4041808a054478d8ddb1e1a1f1c15586a50c8a3b3402d8ab9008241b453a8a99086e067c07e83cf1c62235c79a400580d200ec78d8ddb1e1a1f1c14f82ab150a2aec35386a504e641043228245000a094402dcecd008241b40cf80e2808b016c19183271fa20112062c31304c9016e0a880790b6205341948069036a054403c85ad02a20534194807d16b215a406281f300b603f403e8b59111e01e42cf832104520722062c15100f2053419480c500fa2d642b4859f020e074c02d837f03a2056408084231682087459e41d1864201e41bf807d16b215a42cf81d10732085c3c986951649074e0a8814d065201f419080fd03a20df48f381d50732081411390830531074603e8b5900f2167c19081c981321a549108b24829b054403c85b1029906d60a885b100f105360a88079008a16b4058414789ca051c087409fa1b21394300837d093a17a40a68019036a084c28a809f053106d60a682310a6505361be821d09c217a40e4814d09ba488c0fe80d50e9a152c2189217036a1de40e884bf1f29074626983c2836b18040cb802f036905ee2b6817b06d905360e4837d043a1384300849d0bd2084c14a825d029907261be821d0c0212742f49221042617420e3c2e515b5071630285e9060222a20d7cbc3030a2bac5b78357147903960e285848123152c34d841e811b03940468091011e06ba0e2c5ad0a8203940468091011e01f41ca918b24ae06be0d787c71021024e049808d0f7e1dec45e41c1860629d20dfc011169e3efc60f41bd87e6015414e406380c647d2029c99100a6285408089fe836f422c17e41b5805a006c7d886d2835b2a642d18ab8834346ac011821f019d064e1e68184832306444da81931fa626da0c9c61f056a00ca0c8c7a11fa626dc30f803310de01820c2c185002a17ec8824185938a005415a8780808f20f41e783d1008e28fc07e8aec81c30384217414583aa051206bc5a30805000e06b800282df03743e8410b9a42042a090c12107ad05a60ee8d6082cb07cc3f140a1870a02820b1c103092606042e689311c05057603e832102ba21a42d6807f00f1057619085ad22d616b4191832500fa0c8447189c500ff04ac03f815b83d202ea0abc5c3002100d60a48b13006a17240ab41498e5600d2084c339243900d60108fd316250086303816302122c3401a860302ba0e6c7088021029220741218013032d04260b2803b0eb604240b18a07161e17bc537802521ee1d14362856f0bde00cc0ad8d4904e20d6c3aa85b902fa0604247842521fa2c120b2ca6f0eb600ec0b18a0715de0c5c74a8097004a00cc78e82710b5a372a084c32100fa05045648b0d064e26640b283170b5a0424095416580fa050458683210b5a0fa42df8f810255058e0ab815b02c5055e58680610fce055a0b1ca6f026e00cc0308b0d15921d6c58785e70be615bc8de8dab0fda2bbc008823b1609057e13886010a9618741c3839722f20c6436485670e820dec2db894d02c9057658681570069056e426858482af00cc58785ef073a01f40138a6f0eb60bfc8ce414995de2c3c0a483cf15c905262b48b13073a465c397873b0eb616d4137891f0066009c1388a6e828301f40304135843e15ac13888c70d15041e083804481f30df428440d3842e0552019c135006601f4590832501f22e22019c03301f22e2400880d316ce2e142d2802315aa170c8d78a2681f3034c2d7803306963a8c7d6403380662e240698b6700462b5407c8b210be60c945c285a50c161d8c3588e2302de03ec64240f980662e241ce807d01a62d9c5c285ad01f22de41fd83fd1e7a0cec27e40f981a62e142d6803317120e7403e85ef0c161d8c3588523042e008c56a82e101f606d45b882d90b9622948dd822b1f8646dc38d80f9170e13940be89b31ec603f45bf84cb144d00ce01980d381a62e245b38023170601842d38ad50282009c541414180fa18c43b1860b0bde2e12069cb830bfe0502019c4e30066034a0a0c14100c22e220a0c02315aa16c41a591030bfa3a8c4d98141029104d60118ad481a713c44d9403396f22d9c0a888a50b5617fc8dd804d164204d45c2840b07fa008c8db8fc315aa00cc0ab86af0c7e289c0698e2316e217fc5c384a116fe163c3f4832a82af008c56a8b7916421aec38884cf070e0d2c0a4414d86fa229c2df414996f22c8409a920902b6289a0a0c9b302822c845bc8135239e2de45b3840b1cfa0ff45c2414180fa0c8c590413b998e1044660411b931e29d40808aa2822337dc392410780fa0c8c5aa4099813229fa07bd0191d6d02fe05f84db0f1503ce2b780f1939a0ba44ef40df9096037a077c2e105be01f415b89ac81c710dc0aa40e1802610d206fc9f3007202cc3278dc6819f037c4cd80cf1fa6268206fc2b513323f4c67140d38b56046a067c0610f2a187c4cc81390171032e3f38060816f) (ReplayFast.packedGroup 6 0x3c49f885d010a17a440b809f10060af41ab888d00d622da007c023010e023402d806d001e1eb427187b3013a0612007c06d0172022c043800f0a1614ec28685c71eba021407184f7102e225c02987ee81c714ec045808909c617f483088990ce21b243a085bb1221003e2f280870116021438e871f0e461c5437d86870d9a0cdc33881e701c6003c27187eb1132230c6e088e708f61112071c08b092a14f407b8fe910ce0acc449400f91fe227400787ee8173021c41f84e3108620dc04ec4950a7a283438e87151fd2079a036c7fd00da033c07f87d506fe027484d8838813b022c0438d71079a20da036c08b010e440439186cd0e3a1c246b887fd0bca2d2c08186710f3e1e246e0806c80b702342f28085108e1ed4022809d123a138c48188cd020202a445082b310ee016c15e88ed1b821fca02dc08b010a016a054c9650ce1027604687b5008a211c043809d120602e445086710d961a1419b80a88173211c04687b5008a027448182b310ee1a24054c8170fe502767378ebb0e1e228435c82b3227621da046c087010a13ac1a684f1011a211c48e88cd1206124491088a10ce21b1c36587090d0a3d3c5f3910f126e23b48de87f2811b13c4275809d069a13ac278808d0e461b34338922101510276046871d0e2a210c41b809d107d02a6046871d0e2a226444e8893013b14f48c081e6811b021c04591011eba23fa03bc04b12ae24cc03b8923092a021c04580230a1a052439186cd0ce200cc159887d0bf64884830834d0a761c4c3dd40778046138c275814900221eec039c1010ff901b60c987a680b711ec1e684b921c6110a029c2bd10e9012e04380850046012c42e8053116e19c436486cb0d3e1bec342805b1006443c0d3891701f6230403685e90a523e54413406d878a022c04280890c6a258473583e511f5016e011885d00a622dc33886c90e82015c4b0910912dd015e1bf85e71da5014e01183730726145c3de892d00a6200c0b2892680a7217404380852422245c0818e09221d012e02980230bf6012c275834d09e2210c307883f106e167c2d5875b1eb2213a025c0230bca1fb43ea8083010e021404480cf034a19f4361805710620d6c1ac82bb070e20b402580b880af008c2f287ed0faa17ec1b982b307264184908882d009614ec41f87d31085014e2fd8023010e022c039828300ae01dc04e805b011a02a4092806d0566418473d80530a2614446ff406d80da008c0448861118a207c19c831504f2385a054c5e50106138c29488f701722182046c07300ae01dc04e805b010e021404486710d921b2c34f86850c6a0cdc3e083090f31016e03b85fb010e0214044815109e2023402d80a90ce1016e2788087010a016a04ec0770bf6021c04282bd011a027427880e30ce2016e44c8103221e3f5402d40e3810e021404480a98d921b2c34f86850c6a443c882890c813b0214044879f0ce21b2434f8635220a1f02046c5fb0046021c04583732442418473d9211069a144c28881250f5a040c6ff40778bf601dc3d187de80ef021404486710d921a7c31a91050ff501ce2f280830fda01cc3e7837d021248443ed87eb00ee1e241a6877280ef01dc3ef913b1fc619c203bc5fb07264184025853b1d361fba039c08700e614a4278851b1cf61e3c4078853066d01ce043808500ee069c039868080ef020c07e81030f5a20641a6837d0ee501ce38486b3010e02140d3867d0d8619c402d806d0fae0b6c2e584b510e2042440c406d80460c8402292210f3d016e275834d2442226489a889c80af17943f640478c3e008c01a8141043e01841ce86310ec60e7403e860b0f3a17044514007a442001602281511fa600142d6805b00ae001c02381f309fe0dfc1d381f302a214dc86c8077043a1e943b6830b0389011e0038151008a3f4c002805b008e01b403b879b093a015c03984c500eb185468c40738b5a015c03987f11292234c13e849d0c0a12fc7ba814503fa081406e8075041a0f7c23181f10152039c12540758eda20540aa81af013a01d203bc15109f901b646f8006808f05440228fd3000a016c02b800700e616b40238e1b008a33cc066805f02a213fc17885610aca156c27d8f951c5a38bc26387f1129237ec0368deb09b23d5c00a406d88da07346d2901d1b0209f470b4047800a16b42cf8fd3008a054458883e700da260441e85ef0c161d8c39888af008e1af427f40738c26486a003c151008a3f4c002805b00ae16b403980070bd20e3c63d40078f161c940a88073008a3f4c002805b00ae16b427f84fd093a01dc30a837d0742131413e82011eea09a40718263049a00b401881ff000e42747f78949023e08bc21b84d5057e1aa4787808d05460ab435286a30d2e19140748d3704ea346a074c0cd0e8645746eb40e3893a13141dd820b04122342046ce1b1ce2054c6a0407789fa13fc24e85ad002a08743468601013e01dc01f876d1f261dea03bc2631fde3d4a039c151008a3f4c002805b00ae16b40f9837f09fe0cbc10e90d9213a1db47a940578b5a01cc03b83a100ae07cc0dd808d018b17a427f408d83e201da02bc783024a3d4c140821d0ba2015a03bc5ad074e479c1bf878300ae3d4a039c5ad00e60e541d391e71f3a233c3c181330aae015c13180770172181484788a90a0e04fc7c9876b01d21dec00a40778032)) (q (ReplayFast.packedGroup 6 0x1ce02282dc80db01b40394077961601a452c8c0d17022fe40d585f50206395c382837480e73f4c5e1406d80da125a020c07d008101b615a801480830cd4020405b83f20022029c34b000d013602682890516328a026cc93050e3252025c07900120c9401180ce8073040c7619135164a2bec387401ba0c21e341b981e2801f06640cb801b02f5002600784fd009600e42948239084a002201cc9f300a627b42b5800f13ce013405980f113b200264f9805313da15ac02689cd0096008c3e6809f0a2a0454004804d03de00e2029c00f13ce01344f9804b235e014c188809f00d203cc4ec40538046012c026805300b634940128e4d13a2037a02dc53f1d9d014e4f9800f13ce260c034856f009a263c4e6804b078a0f8c1f5818508f604bc37b873b0b6a27cc3e6826f0c9e0b34101404d809614d42f48f95131e003c4f98023019e1f3410e8fcd06fe06444c1805313da0454161804d2355014e10e837f032a3f3427e82550a2a10d42448fa8809b01a42d18184809713fc007c2b50046012c0f98111001e00e405989cd13e627b408a856b00130024223400f903601b408889df13ae124c0f980231622012c4e689830aaa27cc067856b07a612dc112800f0e1e167c0c886b9009a03e48c689ac809707cc0298023019e260c025805b032201cc6b280f9012a26b415b8e8505b60c8403d407393e6016c0c883730d0627b40258023019e263c08a80ef0d6a1cd412381a080b70444011804b00b6263c067898313e6277c0c0922704921b2a036c2b513d9016e1a8804b0a62014c011828306fa0efc092805b1b7a31cc6b2829518f233e463a82a1056241f4622405b86a2260c4ef81811f2a31c40f58198801f124c6f3800f0551012e4c1855513e6008c06780fb1622005c4f6805b0322012c1df898e80b7008c7e68b1080a7016c029837d004607cc4178b1080b7085c01180cf00da016c39c86b901dd01b6036819100a60df410e89d70a620ad44f6821713e6121c009835d13be167c24986c11ff2379a036c9f3056a27b42b582170046033c33786950d6a167c39a835d00b70ad44f689f3042e016c46a405380da06444c782b513da15544f98023019e014c025898280db008c067898f056a27cc4f6856b042e01b40298b111f9a273401c8009088e02cc2ad81de80db008c06782b50fce26b415b803f01c2263c4f689f30efe0f14906805b80122732025c04b0519014e2aa837f104206440c5804b826a003e2cf804c80130f3c4e24003801e002402d803b000601cc441804b0219000e007803b0006020c0308053112e187c37489508007016c007800300c2220c2f9804b001200ec3054003842e000c043808b011237bc039806d108e225c29d875b1826449a039c05b0006021c0458089126e225c29d895d03ce15bc60985ba80db085c6f7821f066a001c04188d30d261e3a02dc00f00763b3c2e4805b0b5a0214044806d224a3e846e5406d8b5a3f0c2e48003011602241f0843504f63c4a02dc5ad001e022c042803b062e33ec22590591bc9012e0078883064a008c427400380b6012c2f387ed0116021404485ad0b923b3c7e1806d04f6372c0018f1280db00ec007404b801e0184025405b801e0e7403e80090f52079a025c00f0c3e04444a240098ec601dc02580230d8a016c2f483110a52002447b807280131d14362869d001e021404480612212002431a875a80b71b1433f806d011a1b143a2910900b50236065800e80db020c043808b010a02244278073121a004c88787fb0a5a063c47b8c630baa324464789070cb2126c148894280971d8c38d800f010e022c011808d00da1f9c030804b126d02363b186c50e361d14011800f013a0234030409d810e022449b807312ba3f3447a8f630b8e467a046c7450d8a44243f3805a80e71bb4427406d8e361b14043808b00da02343388072811b1c6c36288990ce201b203bc0770b92009203bc76300ee020c2c240778d8a1ac40438089004601dc33887c5105901de011800f0116022441888611b46085c2d68cfb1d9e00ec18b821508963c4a039d101114101b6043808b107e4404423405b8eb619c445840098aee01f40078087010a0224065880f0ce2201c0d883311bde002435f8dbf1d4a36440d98ff280a746ac1fb910880974404486400f801e012c01184ed09e6021c0428053107e1eb402281f30fd603f4054889905663ee443840538046139c279805300b607cc3ea405b89e6139c011805300b607cc3c4405b89e6139c0118053008a0404054805b0e1e1ae489d81f30fbe0acc3ed405b82021ff427385e5226a24743f687ee80a7014c34086b30e12016c08184b50b96124416d80450f65016e06788e91085014e0438085221e069c07f80ce8097003c02d896f001e44243a58053104e0df4025881b122d014e029806c8097012c401800f010e022c04286850e42443c880885d127e17ac6de405b856a2582029c085011218b2025c1f3001f021c0458085009601dc007893f00a61f2c02d891722021c8c343802310ba443c0f6880280db008c42e405b809601dc00780530f9624fc043808b010a045c42e88171006069438c867d092a3f24361892d0a1619c4300853b20c222da029c04b00ee003c49f802310ba01cc48b8087010a014c49684950a7a23f440b880280a7008c02280770096) (ReplayFast.packedGroup 6 0x5742f3806115322dbc00b8bd7175a057c01c877c80c7039400a40618b92005202dc05b1fa615dc00a83d100461d6c008838d09721c2c39a821900d1016e0088fd31811009e015802710121c92013c6030022018400a80270bf601a4019802b022218040d5805b0bda05fc04780630b463ffc15b82d5045a2d22047cb592112305a013c5fb002201a4030860100b6008c5818027162d018e088801107a2168c1338de70e0a3c944434061856a00aa02dc02b056a016c2fd801100d200ac0888bf90c062d043008bf500462bf460285690f0a1cbc551821f22162eb202dc0230bf61804015811100222bf43018b4117f23014034856917ea1e1435785cf0446293c31f805a8093168c146404783da002201dc0d717c100ce2b4856f187d00ae2fd860109e9009e3ad863315d5006e1c9801b06e6308200dc02b08ee3f4c27e8019813e003a008c0190b92006415a8019002e006400880e50b5a133403f82ee8023009c09b801900220e4c83085e706e6006c0b4881c804f00441c9906124b61ba2008c019056a180c30085ed0032006c011803b002e187c3b78035004e00cc02383a50022085c02440478032181c0118045013600f62d6807e8023004401d860b0b861d842208a5d1016297a013c019002e187c008801b0c0200ec2f685db2442080c1908d250c160f1425940198032079401e8019004e07bc1bf83a7036e02ea01ec393004e00640f7878b0b2d009e68f801880433d340de4019804200641be91830c0e02cc3928cd903d213f2010c027004200ae1c9925b0e49008601084cd0e4a009e013801900760084030802307aa187c01a8b4f064a182c3b186b11b46085c1a4817904d9009e01d802100c2008c1ea859480431f9c0208019803600841a481f9004e01f41ca81e90d26136c0fa90730b7a0064015907105ea1bbc1f882590125009e1a492210f161a4a010c59f0036008c0588027066a0974030815507aa182c3b186c50e0e00f45658b071412033c6938af70bd2008429a8f9515ae29c40c085210eb500f601180b100c20f5430587630d62055401e8063008e26d2031c15500c2008c058801b1f9a0d54299808f0c3e06fa023cb230c7e28a201ec7450d8a1ac403083d5004602c400d860720920e3c2f485351f2a00f407e8a1b13f2298452b8a6304e214842b7863b0a0a16e201ec9ab12fa27744c581810a4227aa013c0230162167c00d9221000e033c0c8802700c60e5444b8763074e075c2de86b1040a1a2c09e80d2804f008c067922103220ae4058801b00c20f544be89dd0302182c1d28cfd0ec6085c41e867f0d8a05542f4835b0a6a3e544c58289034900867e6922104ba055200dc607022200842a5854f0036463c05d81f509f9006e05080210a9602e401e8111004602d40aa803b042e011c013801a808f028405a8155042e00ec08880210a9e152c05c803d0046187c01a8033008e11e41d280bb03ea02c200dc0610a1e187c00d8034816b0084295803d05c6152c088869309f102860f680210a9604448354021912e018405c803d0222008c01d80210c3e00d44a38b4f06220c9400880a10b86296a050c37d0a5a02d40c48d690c3a165c3af80a08043225c05c84cd004202fc05ac52d0a3e176430e81ef0b2d006e5a7801b006500860658023112e018401e803b02220f6c30f802114b602d45a740cb912e02e405fc061007a0444011817d0c3e30bc5578c31006635241a140b982221ef430384fd01230d24910403d807a044430384f50bce207c3de8835072e024405c852b237a04c2048c6011d3a45f4048894d077a0dea05cc6010bce008c168842e816b0c940ab407f869201fa025c0450095023e30f80211a2a004201ec529007a005a038c81f0319014644283810501006e19283a4802f005c1f285ad00360ad403885be803716b400d86030c0217ec15a80be803716b400b83e5056a006c072800f099a02d200dc0170b5a006c1f2881707c60ad42f3808f017214a43d888f7085e066c028802d1e7616fc2c380db0b0a164a05cc0b9072e0e5415a808f0b5a02ec2df80db1e2202fe68e812a8173005c15a83e501bd023e047918f103a02fa05ac0eb0b7d006e1f183e5056a17742f0849d016a128c2c6801b017e08aa028c3e507c61ec429485e301ea416c0cd4017902e0ad400b8863118201442d5831a80a3205c2f380170a5223dc460849f0d5a0f042a68863056a042c43584fd0bae441200bc2b52332349405c801701ca133428a80bd00a1005e8cc82b51a4a02e405f8017072e014602880eb1d9d01464098fa8802f205c8cc80cb002e01443fa40cb81960ad406fc61d0c1a3b3a065c5d71c9902e600782030bb60302031c7e70c3e0e7403e8023004e018c30585c50be217bc43f8479154e306415a911f0581018e3f38027112e187c2a3855101ca011c210869300c5011e4118047128d018e30f8023112e151c01a80e50fce009c031839d066a00144f089e512f60a344c440b38af216fa031c61f00660e7403e80630c1617bc09c8b7a80c717c4305400f86e6137440e83930f7a04dc2a881971e82003a001c00300c502a60018656801b000c006409d8006419a046c0032071022e0018c0a8113000c47940878006188a042c0031fed020e575815d002901ee2fa811c80f3442c03c83cf17bd01e646a910b1851))) (q (q (ReplayFast.packedGroup 6 0x2ca009c37300263f3401c8027001e0302000c00105a1011600087ec807f0004035403b8002289201cc0011ec900de0008fee805f000430b402581620114004401f80460112001cfd3002200dc00a8003005e0e1410b8025184e0a7404a801f17c20f3c03480b703e6308a01bc025184e005401780231616000c86c8bf900e6011a017c037169a00bc0118b0b004a309c556821f003e1f9c5c0868b0d6a01b439a8078806f01b40178023161600946138aad043e3b7435a8735003e2f846bb8068805f008c0018045008d00968d78002803f00047b580038006004400f40038bfe000a00fc01f11a6000a00fc0030fce25040018b81003e1614613401f80d22ab40118b0b000601f410f868b0d6a1cd4006d10b0029000e00680031fa6007c0088a59169a309c5fc82b702060094556806d07a21b3c41d870f042e1a1c75c8d64804b040c10f82df0d6a1adc39a870d00da0f4425888ca80430f4400a401f8022000400680031fa6309c00f837d225a3f4c611837d00da027c10e8c0d007601a200fc01f1fa62ab410f8b4d056e008c61684ef00120114709911f0b3e0d7400a83cf17c1007e7e98a5918462ab410f806d185a15ac00f8be1079e11ec2c186fd025d007e0368fcd17020124034400d800600442e48017001a3f4c2e48941004630b401280690ade067403b400d9fa617245568b4d14b225045f08097057a00f4004400380463f4c0088b0a8003004400680030c2617942f485eb01b205dc12d816d010241f400e804f04c20a74000811b04f60132000c613053a18442f385e5035231cc63c8c7d000215ec1458ab8801b003400f8056801b00342f280c5003f05e4001400d8bce17942f4800d0b7a121c00a8cb307da0464656400d800600343688cae801b000c00a8cb1081a41fc6564003802a003400f8c5700063154030840d18be16f462d4003801a000c2f385e90b16008462381e109ae412c0a7816b011500862f385e907da003400f8c5700ca313c017802108b201541fa8c5b07e6020c01b803905420a7c6258c4d04ae022c7af4039989231642348c4f000600e401f8c4d20a6186c80a80a918a500fe00185d50c260a3c0f182048073184c1418563052a02140e182e6806f17a42f3805507e60fb430882e30b16000c2f5825d007e094c62880a3014a0a446258045018604a46268c5311563112010c02f001a310c2f385e907da10dc62786110c2616f423183b31e9a00846248cef05420a7c6258313189900be00685e90bce18441f682e3003e315c0328c4f000616fc22584590912316462180c308de032462981cb01190036006801fa27e000a006c0150006179c2f285e9001a007c20d84110226330c2ac8066803f00542f385e907da000c0b7808e801b00540068063003e106c20885bd1985007e00a80630b7a023a006c4370006179c2f285e90bd60034653801f0ab2116427f8c6b02a21974141828b0d56325a00fcca7019a17a42f3861105c6000c2f285bf003e13d427f84d702a23224017846300aa0fcc0188037193e1a3c65a80d5018500de12b824d00fa32ba017c5e9198616fc7c68052803f156c001400d8006156c2f485e7002a105421b80030bca13d427f84d702a200346548c8b003e33241d983f51e9a31b40dc8c98803f005420a85bf0bce17a430882e300061094231805507e600c49228151005e32843478cb703ea030a006c5e50bd2179c30882e3002a105c27f8151000613d426b84890896116403785bd195601646468ccb018600dc2378cb90546072c04e4003800600342f285e90aca13d2006c0030aca17942f484ff22e603740ad4003803e0034623800318a2015c3d781611889000e0068093003e311c26c8c5718b6000c62a840d0029000e006801f188e05ac62d8c5d08da020c2f385e50bd213fc1f6858b0aaa10dc1828483060e314c37f8c4b039e000a006c093003e179c2f285e900be491404d805d00ae022400a8415083602841f6858b1eea10dc01c8cc5194e13fc182846d0aaa32d40068482811316fc26c8cc3002a33342398057196232a492285e70bd2104465e858b060e0c148038ca1196e0bc404490410de2097464c405d803e024c04d805d09b205ac0b0801500721ebc640405d802a007c049809b0b9e174c20a841b01423dd402e8c7f02d61ebc01c40a189b2023a04dcc8b08ae00547ba841b190d003637f82a30019024e00f85e50bd2102c0498c4702ce13ea049c0150bca17a427d816719161054644408f997632f420a8c54803f49442f48611025a115c8948f7508be179c2f2801f002205fa045c07d18a100be12b824d00fa32c200fc5bf025a115c7c9801f005e00c47ba84c7197a31546528cbf08da0734047808b193a095c126807d1959023e2f485eb02a2054c0938c7c810749140688c4e809b01346348c65050a319a037c0cd018e31a2031c06f02760186030872918ad0186207841718a901666378c6b082e310a02bc5eb008a179c2f280b10011014e00a85e70bd2106c20a8caf19761ebc1d9805918fd00e66588415195d00560318023002a0d2c02987690309005600880150b92009401c8061153100e6031802315d6020c5b7828300722f0c59b8015002e01a45eb8027175a15bc2fb8163092603b451e91bd046900e62a2801500ae018400a802500c62cdc15b8a3d002a) (ReplayFast.packedGroup 6 0x3c19e8066801f008c03180690ade012400c80852311002e0118011001a018c030807700d2002c036801507fa102c13e82bb00d215bc2a48ed709fa0d2478382f30631003600a8011001a011c2a4805b001e008400b8005001601a4009804900d6035c71084270072051c00140138a92016c02b8017000a01a42b78065003a01ac06b8e21084e004c01c800321ca043a00ec54900b6005c00280690046087400e83c5003e002402680070d12000c1cf88350071007e29a85a309ca00e46ba8003093e2304253801e803b005c00280690b4615f439c86b90c7e00242728d67007100360088021002e0014034821f003a0054885800d09ca359c037401d8022008400b8005001e008c00e8068804300842a484fe8043008400884cd00d207b400a8025007a0012012c21f0b46442c397873b233a014c028803e80430044266802300d2015c02e8029000a008401281ed002a01e4432402180ba008415c8023005601740f6801513620192015c05d010239d2014c2b900ba011c034856f004616b4767807f0012012c040913b1d76443473a86b50072000c1e28741033a01142c885b300d6449421e807a801b001410f80290e5a0032014c2710e8e449a00fc4c502e605d2005c0110015003e15c82b700a9002e000800b002a094c12b82590b3e01a404880050ad2008c7af823f001e01c40308063006601dc2fb82bb00521804036840b07fa16747628f031e0e34ec39e82210436007c93187310eaa18dc1e38499010d00a61268037091e022a007c0910002002c12b859f0046001411f8069000e00240f6824d005200dc247802b043e44dc397923900aa0a34007402b891e15a402b8047057217dc80d4029802a01a42b485490bb217b4300802b0052016c01c80d707fa01ac2ce873d0e62465c1e28171030500a600a8569043e44dc39786d70b3a0ff402182c300dd0076012803b223d002e0058549015d002e126802901260c7c41280bd010602440028069012600542d1824d00623e4c108820f11a200b400e80ab1ebe008c00880a703d2002c30c814b0f0602241a28038810702440028069012600542d1824d0422083c4688121000215a4011823f006e123c80d82a50e7a1cc43a29137224e004404182b700ed024e1268027006e00a4018802d0b7e204c1cb80270c3a122440982c50a9e12b2048c5ad1f860932047c2c70c3902367e9801081171d4c3a0919c802710dc212842700061d44009401191b60042028c3d106c5004600884ff03ea00448c5851509e9004600890d906fa01440fa821d0ba20e0484140518022008c00483a3000d00468c591e7002202cc028825d20f5014614d87e48023436405e80511f9a0042028c0bd21b20df410e805080230df400d8050800b0044002408980220702004c0110011021600881c68107004404c40818022046a03dc011015901e6008832c808700440214069802201a203bc0111e4101ce008885e80e3004442c406f80222df2036c011160501ae0088a9c80cf00445794065802227f2031c01115b501860088ace80bf004457e405d80222a8a02dc01115690166008882880af0044543405580222c92029c01116ed013e00888b8808f004453f403f802228aa01cc011155100ce0088a7480330044507400f80222882000c0110032004401980010012003c4b8803c8067004400789710b09000600880230eb60ae41a88039001e29a44b8801f01fa0d5c16d80030d6e1a140d1817d0b0a004401c8a6900461d6c5ae8689183a18042a580008033006c5c8400f8022008c3ad80050032087c0078abe803300444b88693002200640888003007229a40198b910046011c3ad4033802225c44378b5d0222000c002803914d2008c3ad894f183a12540fc80090c7e1abc91c80688033004400280230eb600e4534805b001e00cc5c88019007e30745ae868901220022019c0110072008c3ad8a6912e200cc0018693009b0044023c009004a0d5a019c01100461d6c01c800500b601a4019817d08b630740078abf00f6005201dc5a3002900ce00880230eb600e4534800500b60ae44b88011093e14a4002806900663e7c34083370d260022007c01100461d6c01c8a69000a016c4b8809f11a630745ae86890012003c8f04039802200ec0f6803921b2302201cc011009200e4011875b0f262e4415c8009233638d40018071183900ee00880230eb62afc8d78005043e00443c98b910072008c3ad868b0d6a1cd48d78005001a01a201cc011003e011a009c815118100160268004801f07d42cb400594ca006c61f800f182e008c4b18013000a1a4c4f6401380462c5c1a4833500121a245ac400f92c6003c5c6804d0025003e4a784dd2442003c299825d0721004e53280390006060401d853b0a8e004a01dc023162e0ae401c8003112e45a45ac8069070e17dc2b7904723121b1c55c873f013e124c602403992c6145405e860100460134252854b0f7a207c01d8001a2fa00048af4013986614040118b17009e00e4009800f0fce16640348c1716b200cc0c3404f80462c5c61f8963171a0ae4027804914ca0604034803300a6305c28a918915720df42ba4053892a014c7d9404f809e01a2029c5f51f89013e0198b8d187e2fb4691818114ca01360f9862712c60bb2024c53906fe00ba01cc963072614cc8f3922304ba)) (q (ReplayFast.packedGroup 2 0x13c09a80728017006c02080039fa6000401180690ade0044006806100c600cc03b82bb0016009c02f808f0a76003c001854b00da124438b8014801f01a42fb856f0046124c0768905084e0064024806680170044011800d0066018c03082bb00ee152401a80690ade005c002800b0c02023c00a854b0006) (ReplayFast.packedGroup 1 0x801b000500060468075005e0dcc072807d0016008c2d883350002001c34980088003008c000800500b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29849 : (runProg 6 (evenMask 217) (s29849,get4 s29849 0) p29849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h64 h80 h84 h96 h100 h108 h118 h119 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u127 (R u120 (R u119 Z2853 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2856 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2859 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2860 119) 120) 127)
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
  have good : Claims4 f s29849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4940 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5772,Z1788,Z1788⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7083,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z189 u100 100),Z4346,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5223 u100 100),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z2053 u56 56),Z6150,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3454,Z7254,Z3454,Z3454⟩⟩,⟨⟨Z456,Z4558,Z456,Z456⟩,⟨Z1370,(R Z5385 u115 115),Z1370,Z1370⟩,⟨Z2295,Z6746,Z2295,Z2295⟩,⟨Z3691,(R Z7634 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z609,(R Z4747 u117 117),Z609,Z609⟩,⟨(R u126 Z1544 126),Z5564,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2584 u58 58),Z6891,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4226,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4964,Z883,Z883⟩,⟨(R Z1839 u44 44),(R Z5818 u115 115),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R Z7123 u88 88),(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64)⟩⟩,⟨⟨Z287,Z4391,Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5273 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6430,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3534,Z7322,Z3534,Z3534⟩⟩,⟨⟨Z487,Z4594,Z487,Z487⟩,⟨Z1394,Z5424,Z1394,Z1394⟩,⟨(R Z2345 u125 125),(R Z6795 u88 88),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3739,(R Z7707 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z657,Z4797,Z657,Z657⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5663 u100 100),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2668,Z6918,Z2668,Z2668⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4276,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5005,Z932,Z932⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5864 u115 115) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3359,Z7153,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z327 71),(R Z4474 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),(R Z5315 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2175 108),Z6622,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3586,Z7502,Z3586,Z3586⟩⟩,⟨⟨Z529,Z4644,Z529,Z529⟩,⟨(R u96 Z1433 96),Z5471,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2427 u63 63),(R Z6829 u88 88),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3799,Z7757,Z3799,Z3799⟩⟩,⟨⟨Z703,(R Z4843 u100 100),Z703,Z703⟩,⟨(R u65 Z1704 65),(R (R Z5683 u100 100) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2939 57),Z6973,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4315,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5042 u115 115),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1973 u118 118),Z6030,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3417,Z7220,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z389 1),(R Z4506 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5354 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2269 108),Z6725,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3642,Z7589,Z3642,Z3642⟩⟩,⟨⟨(R u108 Z576 108),Z4687,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1481,(R Z5522 u100 100),Z1481,Z1481⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6857,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3858⟩,⟨⟨(R u71 Z749 71),Z4883,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5730,Z1744,Z1744⟩,⟨(R u121 Z2963 121),Z7013,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4192,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4946,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R Z5784 u117 117),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R u64 Z3089 64),Z7090,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5247 u100 100),Z1082,Z1082⟩,⟨(R u120 Z2072 120),Z6206,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3491,Z7266,Z3491,Z3491⟩⟩,⟨⟨Z464,Z4564,Z464,Z464⟩,⟨Z1376,(R Z5392 u115 115),Z1376,Z1376⟩,⟨(R (R Z2318 u46 46) u61 61),Z6755,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3710,Z7646,Z3710,Z3710⟩⟩,⟨⟨Z629,Z4777,Z629,Z629⟩,⟨(R Z1574 u32 32),Z5570,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2602,Z6895,Z2602,Z2602⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z4973,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R (R Z5828 u115 115) u117 117),Z1893,Z1893⟩,⟨Z3322,Z7130,Z3322,Z3322⟩⟩,⟨⟨Z295,Z4399,Z295,Z295⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z6514 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3548,Z7337,Z3548,Z3548⟩⟩,⟨⟨Z491,(R Z4608 u117 117),Z491,Z491⟩,⟨Z1410,(R Z5444 u100 100),Z1410,Z1410⟩,⟨(R u126 Z2380 126),Z6808,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3760,Z7734,Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4806,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1659,(R (R Z5667 u100 100) u115 115),Z1659,Z1659⟩,⟨(R (R Z2689 u20 20) u56 56),Z6924,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4284,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z5015,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5974,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3376,Z7161,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z337 7),(R Z4480 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5320,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6654,Z2207,Z2207⟩,⟨Z3594,(R Z7520 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z541,(R Z4654 u115 115),Z541,Z541⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5479,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u127 Z2437 127),Z6839,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3806,Z7777,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z720 7),Z4850,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,(R (R Z5689 u100 100) u117 117),Z1718,Z1718⟩,⟨(R u57 Z2946 57),Z6977,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4324 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5052 u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1981 7),(R Z6058 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3427,Z7231,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z402 1),Z4516,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1336,(R (R Z5358 u100 100) u115 115),Z1336,Z1336⟩,⟨(R u108 Z2275 108),Z6732,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3649,Z7594,Z3649,Z3649⟩⟩,⟨⟨(R u108 Z581 108),(R Z4703 u115 115),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1495 u125 125),(R Z5526 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2509 57),Z6864,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3862⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4889 u115 115),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7041,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4952,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5798 u117 117),Z1822,Z1822⟩,⟨(R u126 Z3205 126),Z7102,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4374 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5251 u100 100),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6270,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3503,Z7272,Z3503,Z3503⟩⟩,⟨⟨Z476,(R Z4575 u117 117),Z476,Z476⟩,⟨Z1385,(R Z5399 u117 117),Z1385,Z1385⟩,⟨Z2323,Z6759,Z2323,Z2323⟩,⟨Z3716,Z7662,Z3716,Z3716⟩⟩,⟨⟨Z641,Z4784,Z641,Z641⟩,⟨(R u96 Z1582 96),(R Z5582 u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2612 u118 118),Z6901,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4259,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R Z4993 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1921 u103 103) u117 117),(R Z5839 u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z3328,Z7135,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z304 7),(R Z4407 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5293 u115 115),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2145,Z6550,Z2145,Z2145⟩,⟨Z3564,Z7357,Z3564,Z3564⟩⟩,⟨⟨Z499,Z4622,Z499,Z499⟩,⟨(R u96 Z1421 96),(R Z5448 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2388 126),Z6813,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3776,Z7742,Z3776,Z3776⟩⟩,⟨⟨(R u80 Z682 80),Z4816,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1689 65),(R Z5673 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6951,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4292,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),Z5021,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1955,Z5990,Z1955,Z1955⟩,⟨Z3384,Z7176,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z344 7),(R Z4486 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,(R Z5328 u100 100),Z1282,Z1282⟩,⟨(R u108 Z2219 108),Z6714,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3609,Z7547,Z3609,Z3609⟩⟩,⟨⟨Z546,(R Z4659 u117 117),Z546,Z546⟩,⟨Z1447,(R Z5489 u115 115),Z1447,Z1447⟩,⟨(R u127 Z2446 127),Z6843,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3830,Z7801,Z3830,Z3830⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4862,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1726,(R Z5696 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2951 121),(R Z6990 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4056⟩⟩,⟨⟨⟨Z156,Z4331,Z156,Z156⟩,⟨Z1032,Z5202,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6106,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3434,(R Z7238 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z427 65),Z4528,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5368 u115 115),Z1341,Z1341⟩,⟨(R u108 Z2284 108),(R Z6737 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3661,Z7607,Z3661,Z3661⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4716 u117 117),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R Z1499 u125 125),Z5535,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2541 121),Z6875,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3868⟩,⟨⟨(R u80 Z799 80),(R Z4896 u115 115),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1761 u100 100),(R Z5748 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z3021 57),Z7047,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z869,Z4959,Z869,Z869⟩,⟨Z1830,(R (R Z5807 u115 115) u117 117),Z1830,Z1830⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7109,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z268,Z4383,Z268,Z268⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5256 u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u57 Z2099 57),Z6382,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3524,Z7278,Z3524,Z3524⟩⟩,⟨⟨Z483,Z4584,Z483,Z483⟩,⟨Z1390,(R (R Z5408 u115 115) u117 117),Z1390,Z1390⟩,⟨Z2336,Z6767,Z2336,Z2336⟩,⟨Z3733,(R Z7692 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z649,Z4792,Z649,Z649⟩,⟨Z1591,(R Z5657 u100 100),Z1591,Z1591⟩,⟨(R Z2634 u55 55),Z6909,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3991⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4271,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R (R Z4997 u100 100) u115 115),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,(R Z5848 u117 117),Z1925,Z1925⟩,⟨Z3352,Z7146,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z318 71),Z4416,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6594,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3570,Z7372,Z3570,Z3570⟩⟩,⟨⟨Z514,(R Z4631 u115 115),Z514,Z514⟩,⟨(R u96 Z1427 96),Z5457,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2394 126),Z6820,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3783,Z7749,Z3783,Z3783⟩⟩,⟨⟨(R u80 Z690 80),(R Z4838 u100 100),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1698 65),(R Z5678 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6963,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4305,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1006 84),Z5034,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨Z3390,Z7203,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4494 u100 100) u115 115),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5335 u115 115),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2224 108),(R Z6720 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3620,Z7572,Z3620,Z3620⟩⟩,⟨⟨Z560,Z4668,Z560,Z560⟩,⟨(R (R Z1471 u30 30) u61 61),Z5497,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),Z6849,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3839,Z7825,Z3839,Z3839⟩⟩,⟨⟨(R u71 Z742 71),Z4874,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z5710,Z1734,Z1734⟩,⟨(R u121 Z2956 121),Z6996,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4062⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4340,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1070 u87 87),Z5213,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2035,(R Z6126 u88 88),Z2035,Z2035⟩,⟨Z3446,Z7248,Z3446,Z3446⟩⟩,⟨⟨Z436,Z4546,Z436,Z436⟩,⟨Z1353,(R Z5377 u115 115),Z1353,Z1353⟩,⟨(R u108 Z2291 108),Z6741,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3674,Z7615,Z3674,Z3674⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R Z4739 u100 100),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u126 Z1536 126),Z5552,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2563,Z6887,Z2563,Z2563⟩,Z3895⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4931,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1768,Z5766,Z1768,Z1768⟩,⟨(R u57 Z3034 57),(R Z7057 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4942,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5774 u115 115),Z1790,Z1790⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7084 u88 88),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z194,Z4347,Z194,Z194⟩,⟨Z1076,Z5228,Z1076,Z1076⟩,⟨(R Z2054 u56 56),Z6162,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3455,Z7255,Z3455,Z3455⟩⟩,⟨⟨Z459,Z4559,Z459,Z459⟩,⟨Z1372,Z5388,Z1372,Z1372⟩,⟨Z2310,Z6748,Z2310,Z2310⟩,⟨Z3696,(R Z7636 u88 88),Z3696,Z3696⟩⟩,⟨⟨Z620,Z4749,Z620,Z620⟩,⟨(R u126 Z1545 126),Z5566,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6892,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4228,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R Z4967 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1844 u44 44),Z5821,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3317,(R Z7126 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z289,Z4392,Z289,Z289⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z6450 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3545,(R Z7332 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z488,Z4595,Z488,Z488⟩,⟨Z1397,Z5425,Z1397,Z1397⟩,⟨(R Z2346 u125 125),Z6796,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3741,(R Z7713 u88 88),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4801 u100 100),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5664 u100 100),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2669,Z6919,Z2669,Z2669⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4279,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z5012,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1946 u46 46),Z5954,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4475 u100 100),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u121 Z1270 121),Z5316,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2177 108),Z6634,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3589,Z7503,Z3589,Z3589⟩⟩,⟨⟨Z535,Z4650,Z535,Z535⟩,⟨(R u84 Z1434 84),Z5474,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2428,(R Z6831 u88 88),Z2428,Z2428⟩,⟨Z3801,Z7761,Z3801,Z3801⟩⟩,⟨⟨Z705,(R (R Z4845 u100 100) u117 117),Z705,Z705⟩,⟨Z1706,(R Z5685 u100 100),Z1706,Z1706⟩,⟨(R u57 Z2940 57),Z6974,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4316,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5043 u117 117),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R Z1974 u118 118),Z6038,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3422,(R Z7227 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),(R Z4508 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z5355 u100 100),Z1322,Z1322⟩,⟨(R u108 Z2271 108),Z6726,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3644,Z7590,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z577 80),Z4688,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1485,(R Z5523 u100 100),Z1485,Z1485⟩,⟨(R u80 Z2495 80),Z6858,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3859⟩,⟨⟨(R u71 Z751 71),(R Z4884 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5732,Z1746,Z1746⟩,⟨(R (R u121 Z2964 121) u125 125),Z7014,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4194,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z4947 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),Z5789,(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7095,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5248 u100 100),Z1088,Z1088⟩,⟨(R u120 Z2076 120),Z6214,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3498,Z7267,Z3498,Z3498⟩⟩,⟨⟨Z470,Z4566,Z470,Z470⟩,⟨Z1378,Z5395,Z1378,Z1378⟩,⟨(R (R Z2319 u46 46) u61 61),Z6756,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3712,Z7647,Z3712,Z3712⟩⟩,⟨⟨Z631,Z4778,Z631,Z631⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5572 u115 115),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2607 u118 118),Z6896,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z4977,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,(R Z5830 u115 115),Z1894,Z1894⟩,⟨Z3323,Z7131,Z3323,Z3323⟩⟩,⟨⟨Z296,Z4400,Z296,Z296⟩,⟨(R (R Z1203 u20 20) u32 32),Z5285,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2128 121),(R Z6526 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3550,Z7354,Z3550,Z3550⟩⟩,⟨⟨Z492,Z4614,Z492,Z492⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5445 u100 100),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u126 Z2382 126),Z6810,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3762,Z7736,Z3762,Z3762⟩⟩,⟨⟨(R u80 Z679 80),Z4807,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1663 1),(R (R Z5668 u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2703 120),Z6925,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4286,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),(R Z5016 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨Z3378,Z7164,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z338 7),(R Z4482 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5321,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u44 44),Z6666,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3595,Z7526,Z3595,Z3595⟩⟩,⟨⟨Z543,(R Z4655 u115 115),Z543,Z543⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5481,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u127 Z2439 127),Z6840,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3808,Z7780,Z3808,Z3808⟩⟩,⟨⟨(R u7 Z722 7),Z4852,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,(R Z5691 u100 100),Z1720,Z1720⟩,⟨(R u57 Z2947 57),Z6980,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4326,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5193,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u7 Z1984 7),Z6074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z415 65),Z4520,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,(R Z5361 u100 100),Z1337,Z1337⟩,⟨(R u108 Z2278 108),Z6734,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3651,Z7595,Z3651,Z3651⟩⟩,⟨⟨(R u108 Z582 108),(R Z4704 u115 115),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1496 u125 125),(R (R Z5527 u100 100) u115 115),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2512 57),Z6866,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3863⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4890 u117 117),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1758,(R Z5738 u115 115),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7043,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4206 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z4954 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z5800,Z1824,Z1824⟩,⟨(R u126 Z3206 126),Z7105,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4375 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5252 u100 100),Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z6354,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3505,Z7273,Z3505,Z3505⟩⟩,⟨⟨Z478,(R Z4576 u117 117),Z478,Z478⟩,⟨Z1387,Z5401,Z1387,Z1387⟩,⟨Z2325,Z6761,Z2325,Z2325⟩,⟨Z3718,Z7676,Z3718,Z3718⟩⟩,⟨⟨Z644,Z4785,Z644,Z644⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5653 u100 100),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨Z2623,Z6903,Z2623,Z2623⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4260,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R Z4994 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1922 u117 117),Z5841,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3331,Z7138,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z314 7),(R Z4408 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5294 u117 117),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6562,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3566,Z7359,Z3566,Z3566⟩⟩,⟨⟨Z500,Z4623,Z500,Z500⟩,⟨Z1423,(R (R Z5449 u100 100) u115 115),Z1423,Z1423⟩,⟨(R u126 Z2390 126),Z6815,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3778,Z7743,Z3778,Z3778⟩⟩,⟨⟨Z683,Z4819,Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5674 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6957,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z4015⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4295 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1000 84),Z5022,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨Z3385,Z7178,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z361 71),(R Z4488 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5330,Z1288,Z1288⟩,⟨(R u108 Z2220 108),Z6717,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3610,(R Z7567 u88 88),Z3610,Z3610⟩⟩,⟨⟨Z548,(R Z4660 u117 117),Z548,Z548⟩,⟨Z1461,(R Z5490 u117 117),Z1461,Z1461⟩,⟨(R Z2449 u103 103),Z6845,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3833,Z7809,Z3833,Z3833⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4863 u115 115),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1729,(R (R (R Z5698 u100 100) u115 115) u117 117),Z1729,Z1729⟩,⟨(R u121 Z2952 121),Z6993,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4058⟩⟩,⟨⟨⟨Z159,Z4334,Z159,Z159⟩,⟨Z1041,(R Z5203 u115 115),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z6114,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3441,(R Z7240 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z428 65),Z4530,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,Z5371,Z1346,Z1346⟩,⟨(R u108 Z2287 108),Z6738,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3663,Z7609,Z3663,Z3663⟩⟩,⟨⟨(R u108 Z587 108),Z4735,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5540,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u121 Z2542 121),Z6876,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3875⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4899 u117 117),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1762 u100 100),Z5754,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3022 57),Z7048,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z4960,Z871,Z871⟩,⟨Z1831,(R Z5809 u115 115),Z1831,Z1831⟩,⟨(R u127 (R u119 Z3257 119) 127),(R Z7118 u88 88),(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z269,Z4384,Z269,Z269⟩,⟨(R Z1127 u118 118),Z5261,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2102 57),Z6410,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3527,Z7308,Z3527,Z3527⟩⟩,⟨⟨Z484,Z4590,Z484,Z484⟩,⟨Z1391,(R Z5410 u115 115),Z1391,Z1391⟩,⟨Z2339,Z6769,Z2339,Z2339⟩,⟨Z3735,(R Z7695 u88 88),Z3735,Z3735⟩⟩,⟨⟨Z650,Z4793,Z650,Z650⟩,⟨(R u127 Z1592 127),(R (R Z5658 u100 100) u115 115),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2635 u55 55),Z6910,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4272,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R (R Z4998 u100 100) u117 117),Z910,Z910⟩,⟨Z1928,(R (R Z5853 u115 115) u117 117),Z1928,Z1928⟩,⟨Z3353,Z7147,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z319 71),(R Z4470 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R (R Z5303 u115 115) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2164 108),Z6602,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3572,Z7489,Z3572,Z3572⟩⟩,⟨⟨Z515,(R Z4636 u117 117),Z515,Z515⟩,⟨(R u84 Z1428 84),(R Z5459 u115 115),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z6822,Z2401,Z2401⟩,⟨Z3784,Z7751,Z3784,Z3784⟩⟩,⟨⟨(R u80 Z691 80),(R Z4839 u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1700 65),(R Z5680 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6964,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),Z5036,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1965,Z6010,Z1965,Z1965⟩,⟨Z3412,(R Z7204 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4496 u100 100) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5338,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2225 108),Z6721,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3633,(R Z7578 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4676 u115 115),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5501 u115 115),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6851,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3840⟩,⟨⟨(R u71 Z745 71),Z4876,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R Z5712 u115 115),Z1735,Z1735⟩,⟨(R u121 Z2957 121),Z6999,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4063⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4342,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5215,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2041,Z6130,Z2041,Z2041⟩,⟨Z3447,Z7249,Z3447,Z3447⟩⟩,⟨⟨Z440,Z4547,Z440,Z440⟩,⟨Z1358,(R Z5378 u117 117),Z1358,Z1358⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6742,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3675,Z7616,Z3675,Z3675⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z4744,(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5554 u115 115),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2576,Z6888,Z2576,Z2576⟩,(R Z3927 u100 100)⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4933 u117 117),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1771,Z5768,Z1771,Z1771⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7058,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4943,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z5777,Z1791,Z1791⟩,⟨(R u121 Z3060 121),Z7085,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4350 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5230 u115 115),Z1077,Z1077⟩,⟨(R Z2055 u56 56),Z6194,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3456,Z7258,Z3456,Z3456⟩⟩,⟨⟨Z461,Z4560,Z461,Z461⟩,⟨Z1373,Z5390,Z1373,Z1373⟩,⟨Z2313,Z6752,Z2313,Z2313⟩,⟨Z3707,(R Z7641 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z621,(R Z4772 u100 100),Z621,Z621⟩,⟨(R u126 Z1546 126),(R Z5567 u115 115),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6893,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4246,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),Z4969,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,(R Z5823 u115 115),Z1871,Z1871⟩,⟨Z3318,Z7128,Z3318,Z3318⟩⟩,⟨⟨Z293,Z4396,Z293,Z293⟩,⟨(R u7 Z1141 7),Z5278,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R Z6502 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3546,Z7333,Z3546,Z3546⟩⟩,⟨⟨Z489,Z4596,Z489,Z489⟩,⟨Z1398,Z5429,Z1398,Z1398⟩,⟨(R Z2347 u125 125),Z6799,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3756,(R Z7716 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4802,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5665 u100 100),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2674,Z6920,Z2674,Z2674⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4282,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5013,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5958,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3373,Z7156,Z3373,Z3373⟩⟩,⟨⟨Z334,(R Z4476 u100 100),Z334,Z334⟩,⟨(R u121 Z1271 121),Z5317,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z6642,Z2187,Z2187⟩,⟨Z3591,Z7505,Z3591,Z3591⟩⟩,⟨⟨Z538,Z4651,Z538,Z538⟩,⟨(R u84 Z1435 84),Z5475,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2430 127),(R Z6832 u88 88),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3803,Z7769,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z716 7),(R Z4847 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5687 u100 100),Z1712,Z1712⟩,⟨(R u57 Z2941 57),Z6975,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4030 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5045,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R Z1975 u118 118),Z6046,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3424,Z7228,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),Z4514,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,(R Z5356 u100 100),Z1326,Z1326⟩,⟨(R u108 Z2272 108),Z6729,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3645,Z7591,Z3645,Z3645⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4695 u115 115) u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1487,(R Z5524 u100 100),Z1487,Z1487⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6860,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3860⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4885 u117 117),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1755,(R Z5733 u115 115),Z1755,Z1755⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7025,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4196,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4948 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z5794,Z1819,Z1819⟩,⟨(R u108 Z3117 108),Z7097,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4363,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5249 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6226,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3500,Z7269,Z3500,Z3500⟩⟩,⟨⟨Z472,Z4567,Z472,Z472⟩,⟨Z1381,Z5397,Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),Z6757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3713,Z7650,Z3713,Z3713⟩⟩,⟨⟨Z632,(R Z4780 u117 117),Z632,Z632⟩,⟨(R (R Z1578 u32 32) u63 63),Z5575,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2608 u118 118),Z6898,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4255,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z4991 u100 100),Z897,Z897⟩,⟨Z1902,(R Z5833 u117 117),Z1902,Z1902⟩,⟨Z3326,Z7132,Z3326,Z3326⟩⟩,⟨⟨Z297,(R Z4403 u115 115),Z297,Z297⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z5290,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z2131,Z6538,Z2131,Z2131⟩,⟨Z3551,Z7355,Z3551,Z3551⟩⟩,⟨⟨Z493,Z4615,Z493,Z493⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5446 u100 100),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u126 Z2384 126),Z6811,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3763,Z7739,Z3763,Z3763⟩⟩,⟨⟨(R u80 Z680 80),Z4811,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),(R Z5670 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6926,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4288,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z5017 u117 117),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨Z1952,Z5982,Z1952,Z1952⟩,⟨Z3380,Z7165,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z340 7),(R Z4483 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5322 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u44 44),Z6678,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3596,Z7529,Z3596,Z3596⟩⟩,⟨⟨Z544,(R Z4656 u115 115),Z544,Z544⟩,⟨(R u96 Z1439 96),Z5486,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2440,Z6841,Z2440,Z2440⟩,⟨Z3809,Z7798,Z3809,Z3809⟩⟩,⟨⟨(R u7 Z723 7),Z4857,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R (R Z5693 u100 100) u115 115),Z1723,Z1723⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6982 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4328,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z5196 u100 100),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u7 Z1986 7),Z6082,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3430,Z7233,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z418 65),Z4523,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,Z5363,Z1339,Z1339⟩,⟨(R u108 Z2280 108),Z6735,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3656,Z7598,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z583 80),(R Z4714 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1497 u125 125),(R (R Z5528 u100 100) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2515 57),Z6867,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3864⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z4892,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R Z1759 u100 100),Z5741,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z3018,Z7044,Z3018,Z3018⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4208 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4956,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z5802 u115 115),Z1825,Z1825⟩,⟨(R u126 Z3209 126),(R Z7107 u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z247,(R Z4376 u100 100),Z247,Z247⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5253 u100 100) u115 115),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u57 Z2095 57),(R Z6358 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3506,Z7275,Z3506,Z3506⟩⟩,⟨⟨Z481,Z4582,Z481,Z481⟩,⟨Z1388,(R Z5403 u115 115),Z1388,Z1388⟩,⟨Z2330,Z6762,Z2330,Z2330⟩,⟨Z3719,(R Z7689 u88 88),Z3719,Z3719⟩⟩,⟨⟨Z646,(R Z4787 u100 100),Z646,Z646⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z5655 u100 100),(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨Z2629,Z6905,Z2629,Z2629⟩,Z3988⟩⟩,⟨⟨⟨Z35,(R Z4266 u100 100),Z35,Z35⟩,⟨(R u84 Z904 84),(R Z4995 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5843 u115 115) u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z3337,Z7140,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),Z4414,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5296,Z1235,Z1235⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6574,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3568,Z7360,Z3568,Z3568⟩⟩,⟨⟨Z503,Z4624,Z503,Z503⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5450 u100 100) u117 117),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u126 Z2391 126),(R Z6818 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3780,Z7746,Z3780,Z3780⟩⟩,⟨⟨Z684,Z4820,Z684,Z684⟩,⟨(R u65 Z1694 65),(R (R Z5675 u100 100) u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6959,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z4019⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4298 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z5027,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1959,Z5998,Z1959,Z1959⟩,⟨Z3386,Z7180,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4490 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1296,Z5333,Z1296,Z1296⟩,⟨(R u108 Z2221 108),Z6718,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3611,Z7568,Z3611,Z3611⟩⟩,⟨⟨Z549,Z4666,Z549,Z549⟩,⟨(R (R Z1469 u30 30) u61 61),Z5492,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,Z6846,Z2454,Z2454⟩,⟨Z3835,Z7810,Z3835,Z3835⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4864 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1731,(R (R Z5700 u100 100) u115 115),Z1731,Z1731⟩,⟨(R u121 Z2953 121),Z6994,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4059⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4335,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1044,Z5206,Z1044,Z1044⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨Z3443,(R Z7241 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z430 65),Z4531,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,Z5375,Z1347,Z1347⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6739,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3665,Z7612,Z3665,Z3665⟩⟩,⟨⟨(R u108 Z588 108),Z4736,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u126 Z1533 126),Z5544,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2556 u115 115) u117 117),Z6884,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,Z3881⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z4925 u100 100),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1763,Z5759,Z1763,Z1763⟩,⟨(R u57 Z3032 57),Z7051,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,(R Z4961 u115 115),Z881,Z881⟩,⟨Z1834,(R Z5812 u117 117),Z1834,Z1834⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7119 u88 88),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z270,Z4387,Z270,Z270⟩,⟨(R (R Z1128 u88 88) u118 118),Z5266,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u121 Z2112 121),Z6418,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3528,(R Z7309 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z485,Z4591,Z485,Z485⟩,⟨Z1392,(R Z5413 u117 117),Z1392,Z1392⟩,⟨(R Z2342 u125 125),Z6771,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3737,(R Z7698 u88 88),Z3737,Z3737⟩⟩,⟨⟨Z651,(R Z4794 u115 115),Z651,Z651⟩,⟨(R u127 Z1598 127),(R (R Z5659 u100 100) u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2637,Z6911,Z2637,Z2637⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R Z5000 u100 100),Z915,Z915⟩,⟨Z1931,(R Z5855 u115 115),Z1931,Z1931⟩,⟨Z3355,Z7150,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z320 71),(R Z4472 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1250 57),(R Z5305 u115 115),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2166 108),Z6610,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3581,Z7491,Z3581,Z3581⟩⟩,⟨⟨Z518,Z4642,Z518,Z518⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5462,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2402,Z6823,Z2402,Z2402⟩,⟨Z3786,Z7752,Z3786,Z3786⟩⟩,⟨⟨(R u80 Z692 80),(R Z4841 u100 100),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1701 65),(R Z5681 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u119 Z2910 119) 120),(R Z6971 u88 88),(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩,Z4024⟩⟩,⟨⟨⟨Z88,Z4307,Z88,Z88⟩,⟨(R u84 Z1011 84),(R Z5037 u115 115),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1968,Z6018,Z1968,Z1968⟩,⟨Z3413,Z7208,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4498 u100 100) u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1312 u58 58),(R Z5352 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2228,Z6723,Z2228,Z2228⟩,⟨Z3635,(R Z7581 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R Z4679 u117 117),(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨Z1476,(R Z5504 u117 117),Z1476,Z1476⟩,⟨(R u80 Z2489 80),Z6853,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3841⟩,⟨⟨(R u71 Z746 71),Z4877,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,Z5715,Z1738,Z1738⟩,⟨(R u121 Z2961 121),Z7009,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4064⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4343,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5217 u115 115),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2048,Z6138,Z2048,Z2048⟩,⟨Z3451,Z7250,Z3451,Z3451⟩⟩,⟨⟨Z452,Z4548,Z452,Z452⟩,⟨Z1364,Z5380,Z1364,Z1364⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6743,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3677,Z7624,Z3677,Z3677⟩⟩,⟨⟨Z599,Z4745,Z599,Z599⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5557,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6889,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3931⟩,⟨⟨(R u80 Z806 80),Z4935,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1773,(R Z5769 u115 115),Z1773,Z1773⟩,⟨(R u121 Z3047 121),Z7061,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4103 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4191,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4945,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5781 u115 115),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z3071,Z7088,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4354 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5233,Z1079,Z1079⟩,⟨(R u120 Z2070 120),Z6202,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3458,Z7265,Z3458,Z3458⟩⟩,⟨⟨Z462,Z4562,Z462,Z462⟩,⟨Z1375,Z5391,Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),Z6754,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3708,Z7645,Z3708,Z3708⟩⟩,⟨⟨Z628,Z4773,Z628,Z628⟩,⟨Z1553,(R Z5568 u117 117),Z1553,Z1553⟩,⟨Z2596,Z6894,Z2596,Z2596⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4247,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4972,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1879,Z5826,Z1879,Z1879⟩,⟨Z3319,Z7129,Z3319,Z3319⟩⟩,⟨⟨Z294,Z4398,Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5280 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z6506 u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3547,Z7334,Z3547,Z3547⟩⟩,⟨⟨Z490,(R Z4603 u115 115),Z490,Z490⟩,⟨Z1404,(R Z5443 u100 100),Z1404,Z1404⟩,⟨(R u126 Z2377 126),Z6806,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3757,(R Z7721 u88 88),Z3757,Z3757⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4803,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5666 u100 100),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2680,Z6922,Z2680,Z2680⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4283,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z5014,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5962,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3375,Z7158,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z335 7),(R Z4478 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),Z5318,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,⟨Z3593,Z7510,Z3593,Z3593⟩⟩,⟨⟨Z540,Z4652,Z540,Z540⟩,⟨Z1436,(R Z5476 u115 115),Z1436,Z1436⟩,⟨(R u127 Z2433 127),(R Z6834 u88 88),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3805,Z7771,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z719 7),Z4849,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,(R (R Z5688 u100 100) u115 115),Z1715,Z1715⟩,⟨(R u57 Z2945 57),Z6976,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4323 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5049 u115 115),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R Z1976 u118 118),Z6054,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3425,Z7230,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z401 1),Z4515,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1328,(R Z5357 u100 100),Z1328,Z1328⟩,⟨(R u108 Z2274 108),Z6731,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3647,Z7592,Z3647,Z3647⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R Z4702 u115 115),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨Z1490,(R Z5525 u100 100),Z1490,Z1490⟩,⟨Z2507,Z6861,Z2507,Z2507⟩,Z3861⟩,⟨⟨(R u80 Z788 80),Z4887,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1756,(R Z5734 u117 117),Z1756,Z1756⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7037,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4199,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4950,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z5797 u115 115),Z1821,Z1821⟩,⟨(R Z3119 u128 128),Z7100,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4364,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5250 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨Z3501,Z7270,Z3501,Z3501⟩⟩,⟨⟨Z473,(R Z4571 u115 115),Z473,Z473⟩,⟨Z1384,(R Z5398 u115 115),Z1384,Z1384⟩,⟨(R Z2321 u61 61),Z6758,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3715,Z7654,Z3715,Z3715⟩⟩,⟨⟨Z635,Z4782,Z635,Z635⟩,⟨(R u96 Z1580 96),(R Z5579 u115 115),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2611 u118 118),Z6899,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z4992 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5838 u115 115),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z3327,Z7134,Z3327,Z3327⟩⟩,⟨⟨Z298,(R Z4404 u115 115),Z298,Z298⟩,⟨(R (R Z1205 u20 20) u56 56),Z5292,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2136,Z6542,Z2136,Z2136⟩,⟨Z3563,Z7356,Z3563,Z3563⟩⟩,⟨⟨Z496,Z4616,Z496,Z496⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z5447 u100 100),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u126 Z2386 126),Z6812,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3775,Z7741,Z3775,Z3775⟩⟩,⟨⟨(R u80 Z681 80),(R Z4814 u100 100),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1672 1),(R Z5672 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2707 84),Z6929,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4291,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),Z5019,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1954,(R Z5986 u88 88),Z1954,Z1954⟩,⟨Z3382,Z7170,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),(R Z4484 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z5325,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2213 u44 44),Z6713,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3606,Z7541,Z3606,Z3606⟩⟩,⟨⟨Z545,(R Z4658 u117 117),Z545,Z545⟩,⟨(R u84 Z1440 84),Z5488,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 Z2443 127),Z6842,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3823,Z7800,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z725 7),Z4861,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R (R Z5694 u100 100) u117 117),Z1724,Z1724⟩,⟨(R u121 Z2949 121),(R Z6987 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4055⟩⟩,⟨⟨⟨Z141,Z4330,Z141,Z141⟩,⟨Z1023,Z5201,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6094,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3433,Z7235,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,Z5366,Z1340,Z1340⟩,⟨(R u108 Z2281 108),Z6736,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3658,Z7605,Z3658,Z3658⟩⟩,⟨⟨(R u80 Z584 80),(R Z4715 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1498 u125 125),(R Z5530 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2518 57),Z6869,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3866⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R Z4894 u115 115) u117 117),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R Z1760 u100 100),(R Z5745 u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z3020 57),Z7046,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4212,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z4957,Z864,Z864⟩,⟨Z1828,Z5805,Z1828,Z1828⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7108,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z267,Z4380,Z267,Z267⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5254 u100 100) u117 117),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u57 Z2097 57),Z6374,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3519,Z7276,Z3519,Z3519⟩⟩,⟨⟨Z482,Z4583,Z482,Z482⟩,⟨Z1389,Z5406,Z1389,Z1389⟩,⟨Z2334,Z6766,Z2334,Z2334⟩,⟨Z3722,(R Z7690 u88 88),Z3722,Z3722⟩⟩,⟨⟨Z647,Z4788,Z647,Z647⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5656 u100 100),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2633,(R Z6906 u88 88),Z2633,Z2633⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4267 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R Z4996 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1924,(R Z5845 u115 115),Z1924,Z1924⟩,⟨Z3351,Z7145,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z317 7),Z4415,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5298 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6582,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3569,Z7370,Z3569,Z3569⟩⟩,⟨⟨Z509,Z4627,Z509,Z509⟩,⟨(R u96 Z1426 96),(R Z5452 u100 100),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2393 126),Z6819,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3782,Z7748,Z3782,Z3782⟩⟩,⟨⟨(R u80 Z689 80),Z4824,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1695 65),(R (R Z5676 u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6961,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4300 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1005 84),Z5030,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1961,Z6002,Z1961,Z1961⟩,⟨Z3388,Z7181,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z364 71),(R Z4492 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1302,Z5334,Z1302,Z1302⟩,⟨(R u108 Z2222 108),Z6719,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3613,Z7571,Z3613,Z3613⟩⟩,⟨⟨Z554,Z4667,Z554,Z554⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5494 u115 115),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),Z6848,(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,⟨Z3837,Z7824,Z3837,Z3837⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4866,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1732,(R (R Z5703 u100 100) u117 117),Z1732,Z1732⟩,⟨(R u121 Z2955 121),Z6995,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4060⟩⟩,⟨⟨⟨Z163,Z4339,Z163,Z163⟩,⟨Z1054,(R Z5210 u100 100),Z1054,Z1054⟩,⟨Z2031,Z6122,Z2031,Z2031⟩,⟨Z3445,(R Z7243 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,Z5376,Z1349,Z1349⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6740,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3671,Z7613,Z3671,Z3671⟩⟩,⟨⟨(R u80 Z589 80),Z4737,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u126 Z1535 126),Z5549,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,Z6885,Z2560,Z2560⟩,Z3892⟩,⟨⟨(R u80 Z802 80),Z4930,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1764 u100 100),Z5761,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z3033 57),Z7056,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z4962 u117 117),Z882,Z882⟩,⟨Z1837,Z5817,Z1837,Z1837⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7121 u88 88),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z285,Z4388,Z285,Z285⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z6422,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3531,Z7320,Z3531,Z3531⟩⟩,⟨⟨Z486,Z4592,Z486,Z486⟩,⟨Z1393,(R Z5419 u100 100),Z1393,Z1393⟩,⟨(R Z2344 u125 125),Z6794,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3738,(R Z7705 u88 88),Z3738,Z3738⟩⟩,⟨⟨Z652,(R Z4795 u117 117),Z652,Z652⟩,⟨(R u96 Z1633 96),(R Z5661 u100 100),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2666,Z6912,Z2666,Z2666⟩,Z3995⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4275,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5002,Z917,Z917⟩,⟨Z1937,(R Z5858 u117 117),Z1937,Z1937⟩,⟨Z3357,Z7152,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R Z4473 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1265 121),(R Z5308 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2173 108),Z6618,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3585,Z7494,Z3585,Z3585⟩⟩,⟨⟨Z519,Z4643,Z519,Z519⟩,⟨(R u96 Z1432 96),Z5466,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2423,Z6826,Z2423,Z2423⟩,⟨Z3787,Z7754,Z3787,Z3787⟩⟩,⟨⟨(R u80 Z693 80),(R Z4842 u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1703 65),(R (R Z5682 u100 100) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128),Z6972,(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128)⟩,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4308,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5038 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1971 u118 118),Z6022,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3415,Z7217,Z3415,Z3415⟩⟩,⟨⟨Z387,(R (R Z4500 u100 100) u117 117),Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5353 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2241,Z6724,Z2241,Z2241⟩,⟨Z3641,Z7588,Z3641,Z3641⟩⟩,⟨⟨(R u80 Z573 80),Z4686,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1478,(R Z5521 u100 100),Z1478,Z1478⟩,⟨(R u108 Z2491 108),Z6856,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3854⟩,⟨⟨(R u71 Z748 71),Z4881,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z5727 u115 115),Z1743,Z1743⟩,⟨(R u121 Z2962 121),Z7011,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4067⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4344,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1074 u117 117),Z5220,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2052,Z6142,Z2052,Z2052⟩,⟨Z3452,Z7252,Z3452,Z3452⟩⟩,⟨⟨Z453,Z4555,Z453,Z453⟩,⟨Z1369,Z5383,Z1369,Z1369⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6745,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3689,(R Z7633 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z602,(R Z4746 u115 115),Z602,Z602⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5559,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6890 u88 88),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3939⟩,⟨⟨Z811,Z4937,Z811,Z811⟩,⟨Z1787,(R Z5770 u117 117),Z1787,Z1787⟩,⟨(R u121 Z3048 121),Z7062,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4108 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29849 ok29849)
