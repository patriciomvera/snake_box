import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s21900 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119855827861590) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 1026920777309962294) (lf 12282355879) (lf 12282355879)) (node (lf 16040845519) (lf 747685501624123400) (lf 16040845519) (lf 16040845519)) (lf 3522845)) (node (node (lf 6346382602072256233604) (lf 8486313007608072929308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 126450683002938) (lf 11879702701) (lf 11879702701)) (node (lf 139652943790286) (lf 891813891356016662) (lf 139652943790286) (lf 139652943790286)) (lf 3375457)) (node (node (lf 47832447049751) (lf 8412526040109193527340) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 1026932873280389196) (lf 34638576050203) (lf 34638576050203)) (lf 130857051963562) (lf 810742494416699403)) (node (node (lf 14966579351) (lf 819754094670823476) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 134703462531080) (lf 55531042021381) (lf 55531042021381)) (lf 25233924200) (lf 100064618610742))) (node (node (node (lf 1335443) (lf 119855828107354) (lf 1335443) (lf 1335443)) (node (lf 10994520702000933650442) (lf 918834387595395126) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107586627) (lf 1071978764487606280) (lf 6107586627) (lf 6107586627)) (lf 3309873)) (node (node (lf 1433735) (lf 85767678803996) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 918839882737614912) (lf 3959873587) (lf 3959873587)) (node (lf 1876195) (lf 8191246169420499304480) (lf 1876195) (lf 1876195)) (lf 3506547)) (node (node (lf 1269787) (lf 981879282807029804) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 125352379449428) (lf 35738356211759) (lf 35738356211759)) (lf 17114718439) (lf 1035922479140667403)) (node (node (lf 12953329809) (lf 864790090139303988) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 1103489670912180246) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153061708850118878) (lf 9060483130))) (node (node (node (lf 13221798021) (lf 125353386246244) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 1035927976699232310) (lf 103915460059301) (lf 103915460059301)) (node (lf 1794139) (lf 765688909446594572) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 11879456909) (lf 8486421093999130017820) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 105559559422016) (lf 101716973625493) (lf 101716973625493)) (node (lf 13134550210374361710628) (lf 999907981276201030) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3441023)) (node (node (lf 18143888187405) (lf 918828888426643500) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287656622) (lf 139646433427542) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1666396739890462770) (lf 98965106884660)) (node (node (lf 15235113123) (lf 98962489638964) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1103473179177041956) (lf 1679437) (lf 1679437)) (lf 3449251) (lf 981890280943468608))) (node (node (node (lf 352267) (lf 7084324429206577840156) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 112155958018106) (lf 7449468967) (lf 7449468967)) (node (lf 14832853149) (lf 7010483405318030360596) (lf 14832853149) (lf 14832853149)) (lf 3342673)) (node (node (lf 14161240211) (lf 1026906483659112476) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 1144019866925072448) (lf 135802505322663) (lf 135802505322663)) (lf 108203214755541699262988326) (lf 85771235786780)) (node (node (lf 2214846487) (lf 981879284820557868) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 139646433427552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8121147495) (lf 98965107179572)) (node (node (lf 12148056197) (lf 1026919677798645812) (lf 12148056197) (lf 12148056197)) (node (lf 990906280989720716) (lf 1103490773108179006) (lf 990906280989720716) (lf 990906280989720716)) (lf 3293455) (lf 1035940073810214988)))) (node (node (node (node (lf 286739) (lf 9060679766) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 864791189650931766) (lf 12416508069) (lf 12416508069)) (node (lf 14027448525) (lf 999890383049900040) (lf 14027448525) (lf 14027448525)) (lf 3227941)) (node (node (lf 253969) (lf 7084369465202851627036) (lf 253969) (lf 253969)) (node (lf 1450157) (lf 1026940568519524410) (lf 1450157) (lf 1450157)) (node (lf 139652943691934) (lf 8191246163922941165590) (lf 139652943691934) (lf 139652943691934)) (lf 3514795)) (node (node (lf 12282159251) (lf 7084369473998944649260) (lf 12282159251) (lf 12282159251)) (node (lf 1414162721943142426) (lf 119852807929940) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1957999) (lf 94567328596012)) (node (node (lf 35736342749213) (lf 9371765743541136310324) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840311491) (lf 1103486372243030036) (lf 125907840311491) (lf 125907840311491)) (lf 2007261) (lf 1035927976698888203))) (node (node (node (lf 872488965) (lf 1144034161448697946) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 100063611879478) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 46734814781461) (lf 828744804203675660) (lf 46734814781461) (lf 46734814781461)) (lf 3506485)) (node (node (lf 1695919) (lf 85769960505372) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 8412634137495366893632) (lf 12282405043) (lf 12282405043)) (node (lf 15504007363) (lf 7305766428382346068006) (lf 15504007363) (lf 15504007363)) (lf 3408249)) (node (node (lf 87421711769747) (lf 1144008871808286764) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956063) (lf 139646433427540) (lf 69823350956063) (lf 69823350956063)) (lf 17248936113) (lf 1144008871808172043)) (node (node (lf 2885984291) (lf 8412580087702768582708) (lf 2885984291) (lf 2885984291)) (node (lf 1712325) (lf 1103473178505953306) (lf 1712325) (lf 1712325)) (lf 1148553160883421374) (lf 125353654517818))) (node (node (node (lf 319495) (lf 1144039658134208523) (lf 319495) (lf 319495)) (node (lf 846773498580123812) (lf 9371972910223507357750) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1558295504352788506) (lf 855760901994168332) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506497)) (node (node (lf 14027202705) (lf 1026906483659014172) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1144019866924793920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155788124324) (lf 130854232637544) (lf 134155788124324) (lf 134155788124324)) (lf 100064618266635)) (node (node (lf 1279039888305586188) (lf 9371864818334892130348) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1144019320927797406) (lf 1144034160576036954) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 2007219) (lf 981883683873701940)) (node (node (lf 55528894341157) (lf 1144013269855010868) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436448837) (lf 134701315325990) (lf 5436448837) (lf 5436448837)) (lf 3178761) (lf 1026926274868150283))) (node (node (node (lf 1400971) (lf 8412490002516081475612) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 1035940071326974010) (lf 12819243183) (lf 12819243183)) (node (lf 53332690034775) (lf 855785094202769428) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 46732801187861) (lf 8486529180390187106332) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 112158239785036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1071983720075411622) (lf 981870486713761803)) (node (node (lf 4228112411) (lf 94566053838892) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 1144040757646000230) (lf 6644359235) (lf 6644359235)) (lf 8523800663) (lf 1144013270459334708)) (node (node (lf 125906229502117) (lf 8486529193584326639668) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 134703328591940) (lf 7449747535) (lf 7449747535)) (lf 3162391) (lf 119855827861588)))) (node (node (node (node (lf 1106053) (lf 119856096346202) (lf 1106053) (lf 1106053)) (node (lf 101166882275492) (lf 8412580088802280210486) (lf 101166882275492) (lf 101166882275492)) (node (lf 1712273) (lf 122058139484168) (lf 1712273) (lf 1712273)) (lf 3309863)) (node (node (lf 1187975) (lf 819740900531290140) (lf 1187975) (lf 1187975)) (node (lf 1581233) (lf 8053850170) (lf 1581233) (lf 1581233)) (node (lf 1585320401457250336) (lf 855785094605422618) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309929)) (node (node (lf 10805764245) (lf 819749696624312364) (lf 10805764245) (lf 10805764245)) (node (lf 12685058221) (lf 119853210615892) (lf 12685058221) (lf 12685058221)) (lf 1958119) (lf 94563637493767)) (node (node (lf 53330676293661) (lf 98961818337332) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 134700107366420) (lf 125907840311429) (lf 125907840311429)) (lf 2089087) (lf 105562176487482))) (node (node (node (lf 4630618117) (lf 125353654517856) (lf 4630618117) (lf 4630618117)) (node (lf 3288703019) (lf 1035927976699150390) (lf 3288703019) (lf 3288703019)) (node (lf 186922681532436) (lf 828750301761896460) (lf 186922681532436) (lf 186922681532436)) (lf 3424567)) (node (node (lf 5435957261) (lf 864776896133988380) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 105558888316992) (lf 12282388627) (lf 12282388627)) (node (lf 7047258211) (lf 101166479114282) (lf 7047258211) (lf 7047258211)) (lf 3506553)) (node (node (lf 711654513434574986) (lf 8043645201829859950636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251522628260181950494) (lf 125351037239382) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17181819056) (lf 98965106671668)) (node (node (lf 3422904355) (lf 918833285667848244) (lf 3422904355) (lf 3422904355)) (node (lf 13893214411) (lf 1103503964831989786) (lf 13893214411) (lf 13893214411)) (lf 3162371) (lf 9060679738))) (node (node (node (lf 1630343) (lf 126453166309478) (lf 1630343) (lf 1630343)) (node (lf 846773498580074636) (lf 918839882200645690) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122610245001371) (lf 909804097522712588) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 5570207763) (lf 85768350122012) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 1026926274868412480) (lf 34638307581975) (lf 34638307581975)) (lf 57731273482279) (lf 119855827861515)) (node (node (lf 103914386137229) (lf 1144008871808499756) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 1035947769116541018) (lf 175926223028256) (lf 175926223028256)) (lf 1859795) (lf 98965106982964)) (node (node (lf 12148056227) (lf 1035926877187522612) (lf 12148056227) (lf 12148056227)) (node (lf 121510062301387) (lf 1103503966308384816) (lf 121510062301387) (lf 121510062301387)) (lf 3293449) (lf 1035933476740448320))) (node (node (node (lf 81000834017446539126980612) (lf 6715425576528734748700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 6443139130) (lf 16040452267) (lf 16040452267)) (node (lf 53332690001999) (lf 6125039690877872898070) (lf 53332690001999) (lf 53332690001999)) (lf 3424599)) (node (node (lf 12147925139) (lf 1144000075715772444) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 1035940071327055948) (lf 12416639157) (lf 12416639157)) (lf 197920146923620) (lf 1026906486007955484)) (node (node (lf 10805829787) (lf 1035922480349102124) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 134700912082952) (lf 15235326147) (lf 15235326147)) (lf 7986667575) (lf 100059450884107)) (node (node (lf 1368103) (lf 9371981916323250487348) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 999880487445102600) (lf 7449862223) (lf 7449862223)) (lf 3293463) (lf 6443139083)))) (node (node (node (node (lf 1597573) (lf 1026940571136852058) (lf 1597573) (lf 1597573)) (node (lf 12349472932) (lf 918834385313693750) (lf 12349472932) (lf 12349472932)) (node (lf 5704933443) (lf 104460584468488) (lf 5704933443) (lf 5704933443)) (lf 3309867)) (node (node (lf 1302667) (lf 9371765730346996776988) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 1144039658134208570) (lf 3691421747) (lf 3691421747)) (node (lf 6913040483) (lf 8191102054232423186464) (lf 6913040483) (lf 6913040483)) (lf 3482023)) (node (node (lf 1319061) (lf 864785690750566444) (lf 1319061) (lf 1319061)) (node (lf 1564735) (lf 125351037239380) (lf 1564735) (lf 1564735)) (lf 17114718439) (lf 94567060471852)) (node (node (lf 10805829789) (lf 1035926877187293236) (lf 10805829789) (lf 10805829789)) (node (lf 12027664488512300269574) (lf 1103475377260806166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1720444884563509310) (lf 9060384826))) (node (node (node (lf 11074117765) (lf 139647037456480) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 8412697182392592056374) (lf 3288702989) (lf 3288702989)) (node (lf 52232641372183) (lf 7453232280287582666764) (lf 52232641372183) (lf 52232641372183)) (lf 3440955)) (node (node (lf 3288604689) (lf 864776898415689756) (lf 3288604689) (lf 3288604689)) (node (lf 169328347856916) (lf 1035933474257272896) (lf 169328347856916) (lf 169328347856916)) (node (lf 7047258181) (lf 101166881767472) (lf 7047258181) (lf 7047258181)) (lf 3416479)) (node (node (lf 1286173) (lf 864785694508711980) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 125352379449430) (lf 140200686117039) (lf 140200686117039)) (lf 974931) (lf 864790088797028363)) (node (node (lf 15235063971) (lf 8412634130898297126964) (lf 15235063971) (lf 15235063971)) (node (lf 13893198019) (lf 134702523744288) (lf 13893198019) (lf 13893198019)) (lf 3260675) (lf 918839886160166976))) (node (node (node (lf 145136608681990) (lf 139647037456504) (lf 145136608681990) (lf 145136608681990)) (node (lf 7449485359) (lf 1026926274868150330) (lf 7449485359) (lf 7449485359)) (node (lf 999920078253801626) (lf 675621314945531924) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342663)) (node (node (lf 10403094675) (lf 981870487116922908) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1026926276210622528) (lf 105015777091751) (lf 105015777091751)) (lf 61029808365607) (lf 810733698323546123)) (node (node (lf 8117414157133615939724) (lf 94566053756972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7121298999747529801888) (lf 125352379449440) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2007269) (lf 1026919677798285323)) (node (node (lf 125906229436579) (lf 8412697181293080428596) (lf 125906229436579) (lf 125906229436579)) (node (lf 990906280989769924) (lf 134703463465030) (lf 990906280989769924) (lf 990906280989769924)) (lf 3162383) (lf 1144019867529101376))) (node (node (node (lf 95118293049477) (lf 810733700605444124) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 139646433132602) (lf 1450033) (lf 1450033)) (node (lf 69825498701855) (lf 720658410730946582) (lf 69825498701855) (lf 69825498701855)) (lf 3440987)) (node (node (lf 99516339626117) (lf 810742496564248620) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515703) (lf 9371927886321861476428) (lf 1515703) (lf 1515703)) (lf 15973761226) (lf 85770967646236)) (node (node (lf 10671579287) (lf 7084369478396991160372) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 134701985955848) (lf 15235375299) (lf 15235375299)) (lf 139654554501302) (lf 918834388870463542)) (node (node (lf 10847144907794593103878) (lf 100061195747382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198023) (lf 855766396733407240) (lf 13893198023) (lf 13893198023)) (lf 3375389) (lf 126450682986507))))) (node (node (node (node (node (lf 286725) (lf 9060483158) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 1035927976698921014) (lf 15503646887) (lf 15503646887)) (node (lf 1712209) (lf 101165807435784) (lf 1712209) (lf 1712209)) (lf 3178785)) (node (node (lf 7526974222789667537028) (lf 810733702887145500) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450159) (lf 8053768250) (lf 1450159) (lf 1450159)) (node (lf 122610177917086) (lf 999900282413105174) (lf 122610177917086) (lf 122610177917086)) (lf 3408225)) (node (node (lf 10256632915856606773254) (lf 810742498980167724) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814629418) (lf 9371972922318135263308) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 827469) (lf 819749693805658123)) (node (node (lf 14966841503) (lf 8412535051706494795828) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 134705073340424) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2105589) (lf 1026920777309929483))) (node (node (node (lf 1597587) (lf 119854821228555) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 9371864823832450269238) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 130849266532360) (lf 14698569923) (lf 14698569923)) (lf 3375413)) (node (node (lf 1695879) (lf 981870486714007580) (lf 1695879) (lf 1695879)) (node (lf 3691405347) (lf 918839882871832640) (lf 3691405347) (lf 3691405347)) (node (lf 15369789635) (lf 891813892429758502) (lf 15369789635) (lf 15369789635)) (lf 3539315)) (node (node (lf 50031738724379) (lf 94564442914860) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211743) (lf 1144039658134208596) (lf 35738356211743) (lf 35738356211743)) (lf 17114718415) (lf 1035922481624170540)) (node (node (lf 864779649745649808) (lf 864790090273521716) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14027382981) (lf 1103490770423824406) (lf 14027382981) (lf 14027382981)) (lf 1153061708850118846) (lf 9328918586))) (node (node (node (lf 1105927) (lf 125352379449355) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 100063611977782) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224275530) (lf 855785093665898508) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375425)) (node (node (lf 14026940557) (lf 918820093944234012) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 1026926274868330560) (lf 103915996881045) (lf 103915996881045)) (node (lf 134155788370116) (lf 108864000032838) (lf 134155788370116) (lf 134155788370116)) (lf 3506559)) (node (node (lf 1279039888305635348) (lf 8412634126500250615852) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019871287656606) (lf 1026940568519573594) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 2023669) (lf 98961684070411)) (node (node (lf 8338730055520019054755) (lf 1026919677798547508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 1103486373316771876) (lf 44535388921925) (lf 44535388921925)) (lf 3514795) (lf 105562176749632))) (node (node (node (lf 614411) (lf 7527046286976412385308) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 981896874993221690) (lf 7449600047) (lf 7449600047)) (node (lf 14832738461) (lf 7305631310497920057364) (lf 14832738461) (lf 14832738461)) (lf 3375445)) (node (node (lf 7748434236364146507923) (lf 1035913683048071196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 112155958083660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131407143297191) (lf 85770967367708)) (node (node (lf 4228128799) (lf 9371927868729675431980) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 1035953266674679908) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8121147479) (lf 98964099989515)) (node (node (lf 15369412773) (lf 1035926877187604532) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 1103503967247908926) (lf 5436465227) (lf 5436465227)) (lf 3178773) (lf 112158239719435)))) (node (node (node (node (lf 548883) (lf 9329115222) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 864791189785149494) (lf 12416589991) (lf 12416589991)) (node (lf 1712335) (lf 91266444738568) (lf 1712335) (lf 1712335)) (lf 3162407)) (node (node (lf 385035) (lf 7527091322972686172188) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 119854821228602) (lf 12953460909) (lf 12953460909)) (node (lf 53332689952801) (lf 999881587628425238) (lf 53332689952801) (lf 53332689952801)) (lf 3539297)) (node (node (lf 12282224791) (lf 7527091331768779194412) (lf 12282224791) (lf 12282224791)) (node (lf 12953559221) (lf 6443155540) (lf 12953559221) (lf 12953559221)) (lf 69826438291535) (lf 864785695515344940)) (node (node (lf 53328528793629) (lf 864790088797077556) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369609413) (lf 1103490770289606676) (lf 15369609413) (lf 15369609413)) (lf 2007229) (lf 100064618807350))) (node (node (node (lf 1409359877) (lf 125351037239303) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1144014369366638646) (lf 1417261) (lf 1417261)) (node (lf 186922681647172) (lf 828747003226963980) (lf 186922681647172) (lf 186922681647172)) (lf 3522869)) (node (node (lf 7600842271574581133446) (lf 1144000075715264540) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170915) (lf 8486421113790339317824) (lf 12148170915) (lf 12148170915)) (node (lf 1859779) (lf 8191210143922015158310) (lf 1859779) (lf 1859779)) (lf 3424633)) (node (node (lf 120407194837147) (lf 7527136367765052981292) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705591) (lf 1026940568519524438) (lf 69823216705591) (lf 69823216705591)) (lf 16040730801) (lf 1144008872681259052)) (node (node (lf 2886000675) (lf 8486367063997741006900) (lf 2886000675) (lf 2886000675)) (node (lf 13960265924) (lf 134702523695130) (lf 13960265924) (lf 13960265924)) (lf 2105599) (lf 126452897726522))) (node (node (node (lf 581639) (lf 1144039659006836836) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 1035927977907241014) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610379350219) (lf 7453376395475658784780) (lf 122610379350219) (lf 122610379350219)) (lf 3522881)) (node (node (lf 936845490254913676) (lf 85769960718364) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9002857885867424645268) (lf 981890278326222912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1892455) (lf 8191246185913173721150) (lf 1892455) (lf 1892455)) (lf 9060171787)) (node (node (lf 88521223397517) (lf 94564443127852) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 8486529214475047567450) (lf 1581121) (lf 1581121)) (lf 2023651) (lf 981883680853491723)) (node (node (lf 55528894275589) (lf 981883680853770292) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 134702523875376) (lf 44535388872717) (lf 44535388872717)) (lf 3211529) (lf 1026926277485690944))) (node (node (node (lf 1663115) (lf 8486276978811053899804) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 112158239719482) (lf 16040468655) (lf 16040468655)) (node (lf 53332690034767) (lf 8191237155624174780436) (lf 53332690034767) (lf 53332690034767)) (lf 3539285)) (node (node (lf 46732801122309) (lf 1026906485001322524) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 1144026463994544204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108012517094375590) (lf 981870490002604060)) (node (node (lf 4228112407) (lf 1144008871808598060) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 134700106678280) (lf 13356277955) (lf 13356277955)) (lf 8523800631) (lf 1144013269854748683)) (node (node (lf 125905692565637) (lf 1026919679140855860) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 1103503967784779846) (lf 5302214727) (lf 5302214727)) (lf 3211543) (lf 119856096297044)))) (node (node (node (node (lf 1138821) (lf 1026940568519524359) (lf 1138821) (lf 1138821)) (node (lf 11812520100) (lf 8486367065097252634678) (lf 11812520100) (lf 11812520100)) (node (lf 1728595) (lf 12348882952) (lf 1728595) (lf 1728595)) (lf 3195179)) (node (node (lf 1302673) (lf 8412535038512355262492) (lf 1302673) (lf 1302673)) (node (lf 1450129) (lf 139646433230906) (lf 1450129) (lf 1450129)) (node (lf 1585320401457250336) (lf 101165405372442) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3285391)) (node (node (lf 1237141) (lf 8412535047308448284716) (lf 1237141) (lf 1237141)) (node (lf 12685058205) (lf 1026940568519524436) (lf 12685058205) (lf 12685058205)) (lf 2089199) (lf 94567328809004)) (node (node (lf 53330676293649) (lf 981883680853540916) (lf 53330676293649) (lf 53330676293649)) (node (lf 1026932878448541828) (lf 1103469879702585366) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826438225983) (lf 105557411708939))) (node (node (node (lf 2483200005) (lf 126452897726560) (lf 2483200005) (lf 2483200005)) (node (lf 3020251173) (lf 100063611895862) (lf 3020251173) (lf 3020251173)) (node (lf 52232641470535) (lf 7010483400919983849484) (lf 52232641470535) (lf 52232641470535)) (lf 3522871)) (node (node (lf 2214731785) (lf 8043645193033766928412) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 981890277923520576) (lf 1482805) (lf 1482805)) (node (lf 57731139264549) (lf 855777394668585002) (lf 57731139264549) (lf 57731139264549)) (lf 3539321)) (node (node (lf 981871590655615114) (lf 864785692898099244) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372719) (lf 126450683084886) (lf 106115691372719) (lf 106115691372719)) (lf 15973613744) (lf 98959939239947)) (node (node (lf 11208532131) (lf 918833285802065972) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 134700510019610) (lf 120410282221763) (lf 120410282221763)) (lf 3187075) (lf 8053538827))) (node (node (node (lf 1188959098322862084) (lf 1144040758250029158) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719403) (lf 105558753935418) (lf 3288719403) (lf 3288719403)) (node (lf 120410684874907) (lf 1071933684510949388) (lf 120410684874907) (lf 120410684874907)) (lf 3227975)) (node (node (lf 1812127763) (lf 1026906483659030556) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 1035933474257371200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61029942616135) (lf 9060483083)) (node (node (lf 6936696433977169445004) (lf 981879282807259180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926222913568) (lf 9371981937213971415130) (lf 175926222913568) (lf 175926222913568)) (lf 1859763) (lf 98962489376779)) (node (node (lf 15369281699) (lf 98964100268084) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849541) (lf 134701986414640) (lf 121509793849541) (lf 121509793849541)) (lf 3326217) (lf 105562176946240))) (node (node (node (lf 95118293082253) (lf 810733698726395932) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 125351037141050) (lf 12819226791) (lf 12819226791)) (node (lf 69825498701911) (lf 828750302432985110) (lf 69825498701911) (lf 69825498701911)) (lf 3490135)) (node (node (lf 99516339626131) (lf 810742494819418156) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 112158239801420) (lf 12416639157) (lf 12416639157)) (lf 16040878283) (lf 1026906486276390940)) (node (node (lf 10805829783) (lf 9371981911925203976236) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 134701180551176) (lf 13624729795) (lf 13624729795)) (lf 17114783975) (lf 864791193073483830)) (node (node (lf 56628540137507) (lf 1144013269855305780) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448523) (lf 720658405899026440) (lf 14027448523) (lf 14027448523)) (lf 3195163) (lf 9328918612)))) (node (node (node (node (lf 1204359) (lf 1035947770123173978) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 8043699250522946633782) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 999907975236206600) (lf 6107619411) (lf 6107619411)) (lf 3326251)) (node (node (lf 1433739) (lf 864776894657544220) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 126451891093562) (lf 3959857203) (lf 3959857203)) (node (lf 6913024067) (lf 891813892027105312) (lf 6913024067) (lf 6913024067)) (lf 3359091)) (node (node (lf 1515669) (lf 918828887084318764) (lf 1515669) (lf 1515669)) (node (lf 35738356244535) (lf 126450683084884) (lf 35738356244535) (lf 35738356244535)) (lf 16040911023) (lf 94567328907308)) (node (node (lf 12953329823) (lf 98964100038708) (lf 12953329823) (lf 12953329823)) (node (lf 12027736546106338197510) (lf 1103478675795738646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1720444884026638398) (lf 5637619723))) (node (node (node (lf 13221601413) (lf 139647305891936) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 8486484158687564480566) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856248672326) (lf 747674510937079820) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3506491)) (node (node (lf 5436088337) (lf 9371810766343270563868) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 105561170018368) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7047258149) (lf 891817192172601406) (lf 7047258149) (lf 7047258149)) (lf 3359103)) (node (node (lf 18143888236565) (lf 9371810775139363586092) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 1144039658134208598) (lf 140200551833775) (lf 140200551833775)) (lf 974899) (lf 864790093830291508)) (node (node (lf 11476983971) (lf 8486421107193269551156) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 1103486373048336416) (lf 14698537163) (lf 14698537163)) (lf 3293443) (lf 105562176651328))) (node (node (node (lf 1138699) (lf 6641602571436743295004) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 1035933474257109050) (lf 3154468903) (lf 3154468903)) (node (lf 990912328639266970) (lf 828747003763834900) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195211)) (node (node (lf 10403111059) (lf 8412697168098940895260) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 9371972915721065496640) (lf 105015777091735) (lf 105015777091735)) (lf 56631493189671) (lf 85765799510027)) (node (node (lf 8117414155484147122316) (lf 1144008871808516140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545776) (lf 1144039658134208608) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2007221) (lf 1026919680415924276)) (node (node (lf 12148121765) (lf 8486484157588052852788) (lf 12148121765) (lf 12148121765)) (node (lf 936861435992506508) (lf 134704134553680) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211535) (lf 1026932871938015243))) (node (node (node (lf 112710479093893) (lf 8043591149838238384156) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 119852807929914) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364451415) (lf 828753600967917590) (lf 69825364451415) (lf 69825364451415)) (lf 3490139)) (node (node (lf 810733704834072708) (lf 810742496698466348) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 1026932871938179148) (lf 12953526453) (lf 12953526453)) (lf 15973761194) (lf 85769960259595)) (node (node (lf 12819095707) (lf 7527091336166825705524) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 16443179016) (lf 1613893) (lf 1613893)) (lf 206716307161192) (lf 100064618512438)) (node (node (lf 88859811120685952352403462) (lf 100061329965110) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 891795194289242120) (lf 14966972619) (lf 14966972619)) (lf 3391773) (lf 9060679764))))) (node (node (node (node (node (lf 548869) (lf 125353386082390) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 100063611666486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750395921) (lf 999887084514967560) (lf 53331750395921) (lf 53331750395921)) (lf 3244321)) (node (node (lf 7527046280383705464964) (lf 9371756723147742019612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 139646433148986) (lf 12953460911) (lf 12953460911)) (node (lf 139652943790238) (lf 101165136936982) (lf 139652943790238) (lf 139652943790238)) (lf 3440993)) (node (node (lf 10256777031044682629126) (lf 9371756731943835041836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814629402) (lf 1035940072535146572) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 827437) (lf 819749699509993516)) (node (node (lf 8191210140627843104918) (lf 8486322028001467220020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931139) (lf 1103492968776024076) (lf 13758931139) (lf 13758931139)) (lf 2105565) (lf 1026920779927552054))) (node (node (node (lf 1597603) (lf 119856096542810) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 1026920777310175286) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 828743704692031500) (lf 14698569875) (lf 14698569875)) (lf 3391797)) (node (node (lf 1433759) (lf 85768349892636) (lf 1433759) (lf 1433759)) (node (lf 3959840803) (lf 8043699256020504772672) (lf 3959840803) (lf 3959840803)) (node (lf 15369789603) (lf 999900283486847014) (lf 15369789603) (lf 15369789603)) (lf 3252619)) (node (node (lf 85231410240267290920763402) (lf 1026915279751823404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 126451891093588) (lf 69823350956087) (lf 69823350956087)) (lf 17114718383) (lf 94566053412875)) (node (node (lf 1335331) (lf 8043645206227906461748) (lf 1335331) (lf 1335331)) (node (lf 1630405) (lf 1103503964563554326) (lf 1630405) (lf 1630405)) (lf 1153061708849987774) (lf 125353386082362))) (node (node (node (lf 73735) (lf 125353654681700) (lf 73735) (lf 73735)) (node (lf 103915728511141) (lf 1144014369366736950) (lf 103915728511141) (lf 103915728511141)) (node (lf 1558297154224275482) (lf 999900281742016524) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408193)) (node (node (lf 11879587985) (lf 9371864809538799108124) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1035933474257289280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134155788370084) (lf 111063023288394) (lf 134155788370084) (lf 134155788370084)) (lf 3539327)) (node (node (lf 1279039888305635340) (lf 8486421102795223040044) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019871287591070) (lf 1035947767908532314) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 2007267) (lf 98965106901044)) (node (node (lf 1351717) (lf 1035926877187506228) (lf 1351717) (lf 1351717)) (node (lf 5436448843) (lf 1103489671851704356) (lf 5436448843) (lf 5436448843)) (lf 3547567) (lf 1026926274868150279))) (node (node (node (lf 1155211) (lf 8043555121041219354652) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 112156629106746) (lf 11879702699) (lf 11879702699)) (node (lf 121510666272924) (lf 8191075026037589147668) (lf 121510666272924) (lf 121510666272924)) (lf 3391829)) (node (node (lf 1220629) (lf 85769960816668) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 112156629172300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108016365720846534) (lf 85767678558219)) (node (node (lf 6375612447) (lf 1026915279752134700) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 9371981942711529554020) (lf 4765294659) (lf 4765294659)) (lf 8121147447) (lf 98965375615028)) (node (node (lf 15369281669) (lf 98964100350004) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 134702925938750) (lf 5436465223) (lf 5436465223)) (lf 3195157) (lf 112159515148364)))) (node (node (node (node (lf 548899) (lf 139647037456470) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 8043645207327418089526) (lf 12416589989) (lf 12416589989)) (node (lf 1712333) (lf 1071947978161569800) (lf 1712333) (lf 1712333)) (lf 3211559)) (node (node (lf 81605370723245044590002182) (lf 819740899860201500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 125351037239354) (lf 11879686289) (lf 11879686289)) (node (lf 193520556818512) (lf 828750302701420570) (lf 193520556818512) (lf 193520556818512)) (lf 3391845)) (node (node (lf 100615985488019) (lf 819749695819005996) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 125351037157460) (lf 12953559213) (lf 12953559213)) (lf 69826438291503) (lf 918828891043889196)) (node (node (lf 53330676293663) (lf 918833285130829876) (lf 53330676293663) (lf 53330676293663)) (node (lf 13758931077) (lf 1103492969312894996) (lf 13758931077) (lf 13758931077)) (lf 1810621) (lf 100064887242806))) (node (node (node (lf 2483101701) (lf 125353386082400) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 100062001283126) (lf 26941055131685) (lf 26941055131685)) (node (lf 186922681647124) (lf 7010456379322219577356) (lf 186922681647124) (lf 186922681647124)) (lf 3359031)) (node (node (lf 1140957193) (lf 7527136358968959959068) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 918839885153534016) (lf 12148170899) (lf 12148170899)) (node (lf 1859747) (lf 999890383721447462) (lf 1859747) (lf 1859747)) (lf 3449251)) (node (node (lf 120407060603027) (lf 864785692092792876) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705567) (lf 1035947767908483158) (lf 69823216705567) (lf 69823216705567)) (lf 17248690353) (lf 819754097288069172)) (node (node (lf 3422871587) (lf 864790092555223092) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1103486372645683226) (lf 1663051) (lf 1663051)) (lf 17249067201) (lf 126450682773515))) (node (node (node (lf 1237127) (lf 126452897874022) (lf 1237127) (lf 1237127)) (node (lf 846773498580123788) (lf 9371981917422762115126) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510733373595) (lf 891789699013197836) (lf 121510733373595) (lf 121510733373595)) (lf 3547567)) (node (node (lf 1543675923) (lf 1144000075715477532) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8412697187890150195264) (lf 1499191) (lf 1499191)) (node (lf 61029942616163) (lf 891817186803892286) (lf 61029942616163) (lf 61029942616163)) (lf 105562176487435)) (node (node (lf 86322065875085) (lf 1026915279752036396) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 1026940569861783642) (lf 35738356162593) (lf 35738356162593)) (lf 2023635) (lf 981883684142137396)) (node (node (lf 10773348923200854310916) (lf 98962489655348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436448781) (lf 1103489672657010736) (lf 5436448781) (lf 5436448781)) (lf 3227913) (lf 1035933476472012864))) (node (node (node (lf 1155085) (lf 774704905868115996) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1144026463994478650) (lf 11745452199) (lf 11745452199)) (node (lf 69825498701915) (lf 8191246162823429537812) (lf 69825498701915) (lf 69825498701915)) (lf 3359063)) (node (node (lf 10182836931262867980292) (lf 9371972895929856196636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 981896874993303628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1108016365720617126) (lf 85771235885084)) (node (node (lf 6375596055) (lf 1026915281094344748) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 134700240912392) (lf 13624713411) (lf 13624713411)) (lf 7986798679) (lf 1144013270727770164)) (node (node (lf 125906229436549) (lf 9371972909123995729972) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989319) (lf 134703462809670) (lf 6375989319) (lf 6375989319)) (lf 3227927) (lf 6443139079)))) (node (node (node (node (lf 1204357) (lf 1026940570868416602) (lf 1204357) (lf 1204357)) (node (lf 12349391012) (lf 864791192066850870) (lf 12349391012) (lf 12349391012)) (node (lf 5839167571) (lf 891817184522125320) (lf 5839167571) (lf 5839167571)) (lf 3244331)) (node (node (lf 1433745) (lf 8486322014807327686684) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 1035953265466703930) (lf 12953460881) (lf 12953460881)) (node (lf 193520556703776) (lf 999883786651680794) (lf 193520556703776) (lf 193520556703776)) (lf 3309935)) (node (node (lf 1319063) (lf 819749698234925100) (lf 1319063) (lf 1319063)) (node (lf 12684992669) (lf 119854821228628) (lf 12684992669) (lf 12684992669)) (lf 1958095) (lf 981879282806915079)) (node (node (lf 10625612834976808796176) (lf 98962489425972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687883331) (lf 1103472078725873686) (lf 56630687883331) (lf 56630687883331)) (lf 1720444884563640414) (lf 112155286781959))) (node (node (node (lf 4630683653) (lf 126450683084811) (lf 4630683653) (lf 4630683653)) (node (lf 3020251149) (lf 1144014369366655030) (lf 3020251149) (lf 3020251149)) (node (lf 52232641470487) (lf 6272640659568023879692) (lf 52232641470487) (lf 52232641470487)) (lf 3359035)) (node (node (lf 3288473609) (lf 864776896805077020) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 105559559405632) (lf 29140480991253) (lf 29140480991253)) (node (lf 6778806341) (lf 999892582744703018) (lf 6778806341) (lf 6778806341)) (lf 3187075)) (node (node (lf 981870491076804746) (lf 8412580083304722071596) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691372703) (lf 8053850198) (lf 106115691372703) (lf 106115691372703)) (lf 140753461969072) (lf 98965375107124)) (node (node (lf 11476967587) (lf 8043699249423435006004) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 1103472079396962336) (lf 13758980291) (lf 13758980291)) (lf 3195139) (lf 139647037456442))) (node (node (node (lf 1188959098322862084) (lf 1144040757645852683) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 105558888153146) (lf 3288719399) (lf 3288719399)) (node (lf 999920078253867210) (lf 5903633724897170210836) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260743)) (node (node (lf 5570224147) (lf 85769960734748) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 1144019866924875840) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 61029942616103) (lf 9060679691)) (node (node (lf 8117288054694580748428) (lf 1026915279752052780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421881) (lf 1144034160576233562) (lf 106115691421881) (lf 106115691421881)) (lf 1728691) (lf 98965375418420)) (node (node (lf 99517413499043) (lf 1144013269855027252) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713566560397) (lf 134702926594110) (lf 112713566560397) (lf 112713566560397)) (lf 3178765) (lf 105561169854475))) (node (node (node (lf 112710479126669) (lf 7084360458003596869660) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 126450682986554) (lf 16040452263) (lf 16040452263)) (node (lf 53332690001951) (lf 7305631311597431685142) (lf 53332690001951) (lf 53332690001951)) (lf 3359067)) (node (node (lf 12147990677) (lf 7084360466799689891884) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 1144026463994560588) (lf 12953526455) (lf 12953526455)) (lf 16040878251) (lf 1035913683047514123)) (node (node (lf 12819112095) (lf 1144008871808794668) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 134701314785288) (lf 15235342531) (lf 15235342531)) (lf 17114783927) (lf 864791188308672523)) (node (node (lf 56628540203047) (lf 864791188308705334) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966989007) (lf 747680004065902600) (lf 14966989007) (lf 14966989007)) (lf 3277083) (lf 125351037141003)))) (node (node (node (node (lf 1204363) (lf 1035947767908483083) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 918834385984782390) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839151171) (lf 108858631045128) (lf 5839151171) (lf 5839151171)) (lf 3178801)) (node (node (lf 1695883) (lf 918820090991296540) (lf 1695883) (lf 1695883)) (node (lf 3557187619) (lf 1144040757645852730) (lf 3557187619) (lf 3557187619)) (node (lf 6913024035) (lf 999900283084193824) (lf 6913024035) (lf 6913024035)) (lf 3391859)) (node (node (lf 1515681) (lf 94563637608492) (lf 1515681) (lf 1515681)) (node (lf 35738356244527) (lf 8053850196) (lf 35738356244527) (lf 35738356244527)) (lf 17114718415) (lf 1026915279751708683)) (node (node (lf 10805813393) (lf 1144013269854797876) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511622) (lf 134702523662358) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 140204310388959) (lf 9060401210))) (node (node (node (lf 11074183301) (lf 1035953265466703883) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 981884782378696758) (lf 103915728511147) (lf 103915728511147)) (node (lf 12618104422856248672278) (lf 8781397853597086302220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522875)) (node (node (lf 5436219409) (lf 918820092333621276) (lf 5436219409) (lf 5436219409)) (node (lf 169328347742228) (lf 1144019866924777536) (lf 169328347742228) (lf 169328347742228)) (node (lf 57731139018789) (lf 999903583229689918) (lf 57731139018789) (lf 57731139018789)) (lf 3383707)) (node (node (lf 18143888236557) (lf 918828887621337132) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 126451891093590) (lf 140200551833759) (lf 140200551833759)) (lf 811059) (lf 918833285130780683)) (node (node (lf 15235080355) (lf 918833288083767348) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 1103490771094913056) (lf 14698504387) (lf 14698504387)) (lf 3318163) (lf 105562445086784))) (node (node (node (lf 106507) (lf 6715389547731715719196) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 105561169854522) (lf 7449468971) (lf 7449468971)) (node (lf 999919527894007962) (lf 7010456383720266088468) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178833)) (node (node (lf 14161207443) (lf 981870488727535644) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 1035933475465379904) (lf 135802505339063) (lf 135802505339063)) (lf 61029808136231) (lf 918820094950866972)) (node (node (lf 8117414157133615890572) (lf 8412697176895033917484) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 126451891093600) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023543) (lf 1035926877187244043)) (node (node (lf 11611185285) (lf 981883682867068980) (lf 11611185285) (lf 11611185285)) (node (lf 990906280989769868) (lf 134705074077790) (lf 990906280989769868) (lf 990906280989769868)) (lf 3244303) (lf 1026932874555457612))) (node (node (node (lf 112711552835717) (lf 810733701276532764) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369121227842879504) (lf 6443155514) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 140202699612367) (lf 8191102048734865047574) (lf 140202699612367) (lf 140202699612367)) (lf 3539291)) (node (node (lf 1237015) (lf 8043591158634331406380) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 1035940071327137868) (lf 1515701) (lf 1515701)) (lf 15973564586) (lf 1144000076319801372)) (node (node (lf 14966579355) (lf 819754093999734836) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 134702925594632) (lf 55531042021443) (lf 55531042021443)) (lf 206716307161192) (lf 100064618528822)) (node (node (lf 12282290339) (lf 981884780365168694) (lf 12282290339) (lf 12282290339)) (node (lf 16040714443) (lf 999881586956746760) (lf 16040714443) (lf 16040714443)) (lf 3440925) (lf 8053751819))))) (node (node (node (node (node (lf 286731) (lf 125353654517846) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 7527136373262611120182) (lf 11879637157) (lf 11879637157)) (node (lf 1513254010252525584) (lf 891803990382395400) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3277089)) (node (node (lf 139275) (lf 819740897981153308) (lf 139275) (lf 139275)) (node (lf 12953460909) (lf 119853210615866) (lf 12953460909) (lf 12953460909)) (node (lf 1144036915530023070) (lf 8191210135125922136086) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490145)) (node (node (lf 10671546515) (lf 819749694074175532) (lf 10671546515) (lf 10671546515)) (node (lf 1414164371814563866) (lf 1144026463994839116) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 630829) (lf 94561892663307)) (node (node (lf 1318945) (lf 819754096281436212) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 1103478675661520916) (lf 15369543875) (lf 15369543875)) (lf 2105533) (lf 1035927978913873974))) (node (node (node (lf 7158066364012550996100) (lf 1144034161180262490) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1035927976699134006) (lf 11745452195) (lf 11745452195)) (node (lf 119860928987282) (lf 7010429357724455305228) (lf 119860928987282) (lf 119860928987282)) (lf 3424565)) (node (node (lf 1695903) (lf 1026906483658801180) (lf 1695903) (lf 1695903)) (node (lf 3959840787) (lf 918839883542921280) (lf 3959840787) (lf 3959840787)) (node (lf 1892579) (lf 101166210678822) (lf 1892579) (lf 1892579)) (lf 3375481)) (node (node (lf 85232590831888008332066826) (lf 94566053527596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956079) (lf 1144040757645852756) (lf 69823350956079) (lf 69823350956079)) (lf 17248936145) (lf 94567329103916)) (node (node (lf 2617548835) (lf 864790090944610356) (lf 2617548835) (lf 2617548835)) (node (lf 1712327) (lf 134700241584150) (lf 1712327) (lf 1712327)) (lf 1153061708313116862) (lf 125351036928011))) (node (node (node (lf 188423) (lf 1144039658134208519) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1026920778652483638) (lf 97318390243469) (lf 97318390243469)) (node (lf 1558297154224209946) (lf 101164465848332) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440961)) (node (node (lf 14027071633) (lf 85768350105628) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 105561170034752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1099004218327990436) (lf 114361558171728) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 98965106622475)) (node (node (lf 1279038238836817932) (lf 918828890037256236) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9371810785588483047582) (lf 119854821277786) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2007251) (lf 98961818288139)) (node (node (lf 55528894275619) (lf 98964100251700) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 1103503965637296166) (lf 42336231399437) (lf 42336231399437)) (lf 3383707) (lf 1026926277217255488))) (node (node (node (lf 1269899) (lf 774704904257503260) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1026932871938015290) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 8191102047635353419796) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 46732801122323) (lf 1144000075715575836) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 1026932871938080844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1108016365720846502) (lf 981870486713761799)) (node (node (lf 2080595991) (lf 1035922479141093420) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1144039658134372452) (lf 5033730115) (lf 5033730115)) (lf 8523800679) (lf 1144013269854748679)) (node (node (lf 99517413499013) (lf 1144013269855109172) (lf 99517413499013) (lf 99517413499013)) (node (lf 6376005711) (lf 1103503967650562116) (lf 6376005711) (lf 6376005711)) (lf 3227925) (lf 9060401236)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647305891926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882275492) (lf 864791190456238134) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027432081) (lf 108863999754248) (lf 14027432081) (lf 14027432081)) (lf 3260711)) (node (node (lf 1187979) (lf 8043600157037493141532) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 126450683084858) (lf 12953460881) (lf 12953460881)) (node (lf 193520556818464) (lf 7010483408616565243930) (lf 193520556818464) (lf 193520556818464)) (lf 3457383)) (node (node (lf 819742003734659206) (lf 8043600165833586163756) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 8053768276) (lf 12953559197) (lf 12953559197)) (lf 1648378493358686254) (lf 918828891312324652)) (node (node (lf 35736342732817) (lf 98961684119604) (lf 35736342732817) (lf 35736342732817)) (node (lf 15369543813) (lf 1103503964429336596) (lf 15369543813) (lf 15369543813)) (lf 140753864720572) (lf 1144014369970962486))) (node (node (node (lf 4630585349) (lf 125351037239307) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1026920777310191670) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 693631315408535564) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3408183)) (node (node (lf 3288473613) (lf 864776895999770652) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 9371864829330008408128) (lf 12282388643) (lf 12282388643)) (node (lf 1876069) (lf 855785095679164458) (lf 1876069) (lf 1876069)) (lf 3473785)) (node (node (lf 120407194820755) (lf 864785692227010604) (lf 120407194820755) (lf 120407194820755)) (node (lf 96111964126363120197550110) (lf 119854821228630) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 17181819088) (lf 819754091852234763)) (node (node (lf 6644097059) (lf 9371810779537410097204) (lf 6644097059) (lf 6644097059)) (node (lf 12175202411205714526218) (lf 1103490770692259866) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2105537) (lf 126453166161978))) (node (node (node (lf 1368199) (lf 126451891093515) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 1144014369366933558) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610245066955) (lf 8781541968785162420236) (lf 122610245066955) (lf 122610245066955)) (lf 3195205)) (node (node (lf 1812111379) (lf 981870486714236956) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 981890279936835648) (lf 34638307680295) (lf 34638307680295)) (node (lf 57731273482311) (lf 999903577860980798) (lf 57731273482311) (lf 57731273482311)) (lf 9060401163)) (node (node (lf 103914386186381) (lf 94566053740588) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 9371972930014716657754) (lf 175926223028272) (lf 175926223028272)) (lf 2023603) (lf 98962489376775)) (node (node (lf 11611185315) (lf 1026919677798563892) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 1103490772168654896) (lf 114912724082885) (lf 114912724082885)) (lf 3260681) (lf 1035933474257109003))) (node (node (node (lf 81000833945388945089052676) (lf 9371720694350722990108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 119852807913530) (lf 12819226795) (lf 12819226795)) (node (lf 53332690034719) (lf 828747003898052630) (lf 53332690034719) (lf 53332690034719)) (lf 3408215)) (node (node (lf 10537312403) (lf 1035913684256079900) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719541) (lf 1026932871938097228) (lf 106115288719541) (lf 106115288719541)) (lf 66527500755045) (lf 1026906483658555399)) (node (node (lf 6375858207) (lf 9371972904725949218860) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 134700509380616) (lf 14161584323) (lf 14161584323)) (lf 7986798647) (lf 100064618299446)) (node (node (lf 8412526040113556504708) (lf 1035926878395613236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731143) (lf 134705073422430) (lf 7449731143) (lf 7449731143)) (lf 3277079) (lf 9060483156)))) (node (node (node (node (lf 1335429) (lf 1026940568519524363) (lf 1335429) (lf 1335429)) (node (lf 12349472934) (lf 918834385179476022) (lf 12349472934) (lf 12349472934)) (node (lf 6107603027) (lf 999903577189629960) (lf 6107603027) (lf 6107603027)) (lf 3260715)) (node (node (lf 1695889) (lf 819740902141902876) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 125352379449402) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 828753601639006240) (lf 1859683) (lf 1859683)) (lf 3342703)) (node (node (lf 1515671) (lf 9371765739143089799212) (lf 1515671) (lf 1515671)) (node (lf 864795044384964764) (lf 1144034160575987796) (lf 864795044384964764) (lf 864795044384964764)) (lf 1958063) (lf 981879286095626284)) (node (node (lf 10625756950164884652048) (lf 1026919677798334516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687948871) (lf 1103473178237517846) (lf 56630687948871) (lf 56630687948871)) (lf 1720444884563640382) (lf 112155286781963))) (node (node (node (lf 4630814725) (lf 9060679776) (lf 4630814725) (lf 4630814725)) (node (lf 3288703013) (lf 981884780768084022) (lf 3288703013) (lf 3288703013)) (node (lf 47834326425623) (lf 7305658327697637818380) (lf 47834326425623) (lf 47834326425623)) (lf 3391803)) (node (node (lf 5435957257) (lf 8412580074508629049372) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856932) (lf 1026926274868314176) (lf 169328347856932) (lf 169328347856932)) (node (lf 6778806309) (lf 999900284157935664) (lf 6778806309) (lf 6778806309)) (lf 3219847)) (node (node (lf 981871590588432522) (lf 8486367059599694495788) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117047) (lf 1035953265466703958) (lf 140200686117047) (lf 140200686117047)) (lf 17181573296) (lf 864790093561856052)) (node (node (lf 12013838499) (lf 918833286473154612) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 1103473178908606496) (lf 14698520779) (lf 14698520779)) (lf 3227907) (lf 139646432919563))) (node (node (node (lf 145136138895364) (lf 1144040758518464614) (lf 145136138895364) (lf 145136138895364)) (node (lf 4228259887) (lf 105559559241786) (lf 4228259887) (lf 4228259887)) (node (lf 999920078253867162) (lf 6124994653782087483412) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293511)) (node (node (lf 10134659219) (lf 1144000075715493916) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 8486529200181396406336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 57731273252903) (lf 810733703893778460)) (node (node (lf 8117414157133615939732) (lf 1035922479141011500) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197744825) (lf 1035953265466703968) (lf 141300197744825) (lf 141300197744825)) (lf 1108019663920054450) (lf 1026919677798285319)) (node (node (lf 125905692565667) (lf 981883681256456244) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724033677) (lf 134703329247300) (lf 114912724033677) (lf 114912724033677)) (lf 3244301) (lf 105562445381696))) (node (node (node (lf 112711552868493) (lf 7527082315773431414812) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 8053751866) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701903) (lf 8191075027137100775446) (lf 69825498701903) (lf 69825498701903)) (lf 3391835)) (node (node (lf 12147925125) (lf 7527082324569524437036) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 981896877006602316) (lf 12953526455) (lf 12953526455)) (lf 16040681643) (lf 1035913685531148316)) (node (node (lf 14966595743) (lf 819754092120686644) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 134701583253512) (lf 14161633475) (lf 14161633475)) (lf 16577781943) (lf 918834384642424843)) (node (node (lf 10846928735012479320070) (lf 918834384642457654) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040730831) (lf 101165136265224) (lf 16040730831) (lf 16040730831)) (lf 3293467) (lf 125353654517844)))) (node (node (node (node (lf 1335435) (lf 1035947770391609434) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 8486421108292781178934) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839151123) (lf 1071965570347876360) (lf 5839151123) (lf 5839151123)) (lf 3211569)) (node (node (lf 1302663) (lf 85767544586268) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 139646433427514) (lf 3557187603) (lf 3557187603)) (node (lf 15504023779) (lf 7305766425083811184672) (lf 15504023779) (lf 15504023779)) (lf 3424627)) (node (node (lf 101165808402580) (lf 94563771826220) (lf 101165808402580) (lf 101165808402580)) (node (lf 69823350956091) (lf 139646433230932) (lf 69823350956091) (lf 69823350956091)) (lf 17114718383) (lf 1026915282369413164)) (node (node (lf 12953329821) (lf 7527136372163099492404) (lf 12953329821) (lf 12953329821)) (node (lf 15503777987) (lf 1103486372377247766) (lf 15503777987) (lf 15503777987)) (lf 140203773386943) (lf 119852807700491))) (node (node (node (lf 13221666949) (lf 125352379449351) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1026920777310273590) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419007622332438) (lf 7305676342096147333132) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277119)) (node (node (lf 10805715085) (lf 8412634117704157593628) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 981890277923536960) (lf 103915996995749) (lf 103915996995749)) (node (lf 6778560549) (lf 104465953521726) (lf 6778560549) (lf 6778560549)) (lf 3408255)) (node (node (lf 15944730714125) (lf 918828887755554860) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 1144040757645852758) (lf 864796144030826654) (lf 864796144030826654)) (lf 679987) (lf 918833289358835764)) (node (node (lf 12013887651) (lf 9371864822732938641460) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 1103503965234642976) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3326211) (lf 105562176667712))) (node (node (node (lf 221195) (lf 774704901707366428) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 112155823800378) (lf 4228243495) (lf 4228243495)) (node (lf 14832853197) (lf 828750302298767380) (lf 14832853197) (lf 14832853197)) (lf 3211601)) (node (node (lf 12013756563) (lf 9371927859933582409756) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 9371981922920320254016) (lf 105015642841255) (lf 105015642841255)) (lf 108203214782563847118798886) (lf 85770967351324)) (node (node (lf 2214846491) (lf 8486484153190006341676) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 1144040757645852768) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8523817079) (lf 1035926879670681652)) (node (node (lf 15369347237) (lf 9371927873127721943092) (lf 15369347237) (lf 15369347237)) (node (lf 990904631520952460) (lf 16443179112) (lf 990904631520952460) (lf 990904631520952460)) (lf 3260687) (lf 1035940071326973963))) (node (node (node (lf 112711552966797) (lf 8412526031313100505116) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369129474381430800) (lf 125351037157434) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 140202699612319) (lf 855785094336987158) (lf 140202699612319) (lf 140202699612319)) (lf 3318163)) (node (node (lf 47832446984211) (lf 810742497369554988) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581241) (lf 112158239883340) (lf 1581241) (lf 1581241)) (lf 15168258218) (lf 1144000076588236828)) (node (node (lf 12819095703) (lf 8043600170231632674868) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 134703328296968) (lf 55531042086981) (lf 55531042086981)) (lf 25233924214) (lf 981884783385329718)) (node (node (lf 15503515811) (lf 100062001053750) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 82470351585288) (lf 16040714439) (lf 16040714439)) (lf 3490077) (lf 139647037456468))))))
set_option maxRecDepth 524288 in
private def p21900 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab434f46718d5a19c2318c6ad0c6117ee35c85fa8b6f1a942db46098d4a18222f3c6a50bcd193635a8dbe8b631ad42d8464b8c9a192a31ec64d0c7918ae326862a8c03193430046878d121a1a33dc6890cf519ce34486728cd31a2433445ff8d1217fa347c6990d1d16fe35e85be8c83190434b46618c82198233fc67f0d291a4633f86908c0f1a4c30345b58d6e16d2327c6b70c9d150635185408d371a842a045bf8d361502007c5bf001d16ee2dd800e8b7316e400745b78b6e003a2dac5b5001d16c62d8800e99ab034c0238d6c824b057c092461f80d2341a1dfc06b077d02160328084898b156426242c98ab60b22102c04f040908a60348228837701a40dd410f809a043a041c0650105020603280808993156426444c78ab2131a163c55b058d0b2e2ad82ca858b156c162413180ce04c209ac0670269185e0278cd48c2709dc6c546058c0a0652092c05f019e04ec09241558956009a0a9c1550b1a054a2f6c61f0c25088602f830104be06ac11086150d4a17b40b4c16900920b446d943a180a20e822fac5130b4f16ac2d343618c2e17d21acc3610b0e0d622f0c47312a507ee2f081fa9b9f03340814dcd80460e4a6e5c06702fa37222efc10901c507e602481f8811b177c0464dc9819216ce1fa80aa80e316cc038489b910e0c9444d465d8ca217222ecc08d0cba17626e3c283015500060008053808a014a32dc6b70cb5371603482650155370e14680aa9ae702346b981048c230b443084dc1805201c26dfc5d9011936f62f081f88d3b1ae434e85409af301146bc4dbb8166016602280589b73046c0ab4d79805a014a6b3c0b304aa184202ac04500a909fe1a6827e8c2301146bc867f0c2207dc00480031acd35e602285d10be235e231fc6930c7d35a6007808d1ad216d230cc67f0c31196632086588b6716cc04645db8bb602326dbcdab06a536d616c835e8baf17342eb4db381a6040a6d8c41b08d211126d7c46916b50876030821c9b5b0c7c1a746378d7218da30bc6930c2d182e03280c1048e182a6d5c6ab0c8d0446088835c8b87170c3344da999fe123a6d3c55f0af9369635f86778d7219da355c6ad0d55368e33986890d85199635c86649b430a6c15c4d9f85f20b92699c34f0c6b34cc31a4d9d9a960ada6cdc56908e616626ccc29b056d015601780549b2f18ac3268d958d66336a6c9c29106b53646315864d0d6615fa6c7c2a106560c1235dc6bd0d76350a6c6c29b060a18d435e86a70af9362e1fb80aa9b1310042434d838536360a307c0490bbe183c046850b03f5361e10f808d1ad2184a6c2c1830155173635285cc9b070adc68f83049b031af431a4d7d856e35366a5857c84fb184c30f827c8caf35342be460d817235ea305c039010117560308049035635f410f860d0d6e184a2dec0491af916ce2ec86b50ba9001630586110b6616f42e48657000917762ee808c800b001402a46538d4a194a6bfc62104f935f60d581f89af702342ec85b30c3a09f26bcc0530002040a30fc6b70c3d35de03583f3015535c66b8808c9aeb1a942f64d738bda1a942ee4d718bbe06e408146218b7a1882002c005073517a635a85e89abf011c01680b300a602346af85c89adf1a4c2fa4d639ac6182a6b6c167020535ae35a860a8be71adc2f946518d6a19426b4c6b70bb5180e30181968267019c09945ef8bde1a4c3074d678206014c6b2c5e91ac71ad42e445e58d6e17926b0c29106c51786308808d0b7a178209bc06701b604da6afc6b50bb13576670857a99cb019c09b43438abe33921a0c343014a0d02319c5ab0a32168a2e2c5c50c65347e68f86349ab710b46acc6690afe170e2e186b09aaf157c6a185c78b8e1aea6aac2911aa716bc29b4491860a14fc22243cd879a12426a8c1230285353e334829b0b8618a415c4d438abe16622e0c57b1a061aac2e086471a85345668a86349a9b0ae46a5c6a90c4b1ae43124d498d5215fa69ec55b1a79351e20880aa9a8b1aac2e08647069d19b633685c78b8e1a9c2bf4d43880614d46a0c279069d19762d9865d080d34fe20a842c9a7b0aa41634d3b83060d1405484889a7314fc15c4d378abe15fa69ac191091d34ce2e386429a63123c20a86851a5f199c2164d2d88ce348c324c6490b861a1c2474d2b8d0e170c32483509a53105c2224d278ad61662692c6430c5b1af43164d2383220d42313c62706a217043234d218d76347e35e86229a3b0a6415c4d1b88be163a34fc69f0a81346620785348ccf1ab43334d178cc619d635e86749a2b1af43534d13888a150433c86ad0d3d344635e866c9a1f17f4686c6ad0c4d342e14a828501553426187858e9a0f09bc1144d0588be0edc1ec4d038af634062468cff8d561ab434244c38ab2130a67ec56b064a0b4a67dc415085533be1b98cee99f3156c17d830b058933de13e860b0d6a187267ac5ad061a163a0dcc6930bdd06de0db81b90aad33ce048809f034533c607881d5004d33be03583f9077d33b62ad81e309911216035836d19d9120624280a7090133b61e783f3077d07b60f681d9004d33ae23183150b1d33a62a3830f19cf118c2c741bb837608a2346c6b90d1933962be8ce38b2e33863538cdf8d7a1aea66ec5630afd336e2b2857e99b315fc29d82b699af0a8418d830299ab06ec136820499a711a4668c41b0885) (ReplayFast.packedGroup 6 0x92a72dc06b00d214146af87a89b2f365c15c4e598f0a0cac4254e578d5218946cc47dd80d601a428287dc9cab105c2164e538c5219a469f4e51885a0ae4727c62b0cd5393603280690499392e2d685a49923048c6484c2d862230b2630c30d00ca01a463047dd9abe1f72724c06b00d236fa630c287049930b60ed824e984f309c6164c338aca3922613cc2718c204fc6194c8f8d3a125c27f4c2d985a323a722ce4505a9392616a8e478afe39162e286b28d2701ac03485051c89175e2368444805300a402985d70d2539166af87849c8701940338113022a054a720c01d0132043a71fc6890d81213e186884e98bb144c29a4c2d98ba05046164c27827604f46134c699922310c09f8c689c7b35940814e3b807602120dfc1bf0382155a71cc6770d06123a1cec4dd073938de2b38596818b031471ac175015538ce0628177015508ee132823b19b306d411446ab86a2191432386250d563362718cb630a0a25c235dc6bb0d4d36966f38cda8c833694222461b8c82186a717c46102b538b62da85ca9ae719141a845ed808e35ca13dc041004d0876129827b0bda087206dc17901b6043a715c2a906260b1a714c17b04de0cfa709c0c10109382e68686469bf7118c03f815c9bef0f0c2464b85882a2e126f6c4731b3634be2478b8d8d0e1b0a5c2cd9b085a215633386c0909f0a1c1b1483d81ea0b1a41ac1db0589207606c81308ff30e2c26146f58dea213a3efc07f04a11f3e06180848f5b0a643c4c62b056d1d76236848e8deb1e2442a86f50e431aa469b46f58cee37dc41e878910aa017c03185030fbe1bd422f8d2f10691bd631b8df7107a14143908ded0a061f7c33b8e0b00c601746fd881d1c261fe43d6858f0ab62e345c2875d00fe03a437a47ad8c6e1e2442a805f00c216bc3d687ce9bf7017c0318dfa9c4f1054332842a8f5b1eb4712c31f060d37de6fb8e0986f637026fbce090d52017c3fc86650c6e01846fb842a9c3b117c2af84a1076e115470e84f89c4716bc14885309c430a441ac4e1f88e6123a70ec50908ce165270dc299064a0b5270cc2a90591385e31c8d0d1b41384e2818e129c2b128427c4e13876e1f7a705c0e51c161fe2708c45f076e1152707c683091938362c3852e9a5f2074223c46d088d19e620b8d2f0cf1382e02f80611c121aa431b8665085a37de29f8df69c131e2469b88549ac316bc6b04e078706193c32f4e058b5e163a3c4c5ab0f11380e25284a3004d3806201848c9bff10b421580e506f605741f08187080612526fec5590b1d37b602f8061062237b23c4c7891069370e1408dc29bef0c243d64df18a3e02aa6f7c5630afe379e6d5835099eb1aac66d414781d2051a3c4ccf50f1218ec33d8def0dea01742ff805f028a061c6f387cf1be220f42c687ad1bee1c8414582ff06c537be02f806308c237f23c4c78900be01842898def0b4537f640e8dfb9bbe1fe26fac5130b4537c667a878900be018c28187df08be144c40e87f90b46377c33e863d1be133d63c4805f00c601846fa86f50f5a37ec41e85030a0a1f7c39085130b42168c2338319060e18ec2ff867b1bce111c3e7881d19ea0edc2a284f89bf71eb46fa86f500be01842ac858f1bee1c841888cf50eba1f3c14d8de7061237e66c085f89bef1e2402f806300c2141c3ef84a10a2613e42d08df70b4537d63d6878900be018c02e80611bea20f428185050fbe1c84289831500fe16842d1858f170a37de2338319076e0c1c40e863b0cf6111a6fac7f900be018c03085590b1e0c4c18a875d0e420a6c28383090fbe18ec25085130cf613e46ef83b7103937ce25084c49be3017c0308def86320c1c3d64ded8f5a1d746f5c29b061137a6143835a8bfb37842fe4de780be01746f2c19102891e2642785750aba1e226f1cdb11bc219e23c4c7890f5a017c03082a1061218e46f0c6ab0afd377e20b84488b67117c22d43c782ee031c2d940af805e02d40294071894e13e2018c0af078e00c40384ddd805e0e6e1cd865d00a535fe0bc80db026104ce0b582d102050386098813301c211522f8cd7f0be1055625681549bb712b427f4dd986260b126b1c4d700ae358c0fc416985a205a42f781f69baf172402b4dd58d1219e4221419788d2065a6e9c2a905890f2e026817f015501be01483cb00a6175c0374dd18a52163a6e7c5230b41370625084c29b7f144c27e452d8a5a163a6dec183067d36ce18a824e8c1309a40c18dc8839b06a410f86090399363625384fe9adb0d941cc4d678a2a02aa309c17f009a184a6afc4a109fd178e2f180ec9a0f0a6c1814c4b9896135c6284cf7837216e21abc3570b1d33c62c385368d7b33dc0fc45e38bd2178a301c64d0c051ae627f84a1095a07ba35bc36b07411ad620685368d5b0c3c0ab427d84a609f21ebc0c307ae021230ac2530c290dbe1b8836f0aad1a960298d6519a91a8e129822d0c2b06a413ec27d043d1826304861485d71a1c24642e385c6153c175407180ba01c2350c0491b79183e2b28d8c84c3098430740058096001234fc1611abd1a6607b8cf084ff095c13f469782c2373a34ac1611acd1a4e02e8dc08bab096c2ea4057808a015a0fbc04903ed087e030821e824f017c093439b80960e6a1d7c063075d0e660258398873b012c1ce4105808e0412081c047020501be02e806e8d13)) (q (ReplayFast.packedGroup 6 0x3e5e04b848899c7338c2bf4de38ac6378a707ce0f08853e561c384c29b7304746dc4f938a3a102c2974f9185320b52680cd010afd02fe0ab815b017e02122ebc4170bad3e3e0f284c89f1b07c47c5c2990aca0b4a7c4c55f0aca15845264f878aca158c4be49cb9396277c23489d4939711cc23689ca9f0b05d40ab4f1d9b4e3c727c1c06700ca056a7c0c57f1eff15942b18a0a9efb106c5164e899d12165a7bdc4731ab93de60e28d7c9eef04842244f75846e3d22796c46d1e593dce1928d9a9ee311ec2368b349edf11ec5984f6d9b5215fa7b5c4a503a613127b4c0b90d413d9e0c88e5a9a8b35142be4f5384f23d4a7b2c415165d1aae0c386aa9a930a6434e8d489ec710347494f6188e616527afc20d0a6d3d760e2837b1d5915be14c856f0b7d3d6e18c8d409eb32adc282892c9eaf125c0e284c49b3b367466d4f5585223b227a9c18706a5371e1498dc69ea310342974f4f8806142429a4f4d84f214ca7a5c1c91e930a6415b4c25984a14ba7a3c279080614da7a2c3fd01553d0e01c80829e730a6479c4f4187e235ea79fc27904913cf62778e6c9e7703a4787ce511e1d3ce60e282b69e6f09e479ac1911b6d3cce1f983fd0a6934e669c842e9a6311cc6984d9d85323672798c6db028e1e6a797cda105720a64500423d847a14d2784cf090afd33fe2478cff0af53cb62398b2a9c73064471c4f2b8abe3782794c1911e4f0c946d24f25863e2e12791c17b0689383e33b8e0e9e4304846f54f1f80fe0c546ff85809e3b39b44f84db79b6e15fa78dc28904a13c662b583250b2d3c5e0cc80aa9bff118c35486b10cca1a1c6ff4f1581d2352a68fcd1f1a0d3c4e18f8da71a2a341a6a5cda11a96369a1bcc37906da130a788cd210b2d3c3e2bf8ee18d5218943328ee09e1b334c68b8d3e9e1736742c04b0988da11cc5844f0989da1aa2783c4171cca345c2154f058cd6192c1a74b3388f62cca781ce0b06a53be620a8ef89ab710546ad4f019bd6347c6cc4eff863e2a5a77ec0e91a7d3ae607481911d7234fa77dc0fd08793be60748d5b8ac6356a77bc04107c13bd61c683e09ce339c469f4ea39d46336a6cbc29901d2365a779c40d07160eaa0b8c17101553bc61458ec89ddf135c6ae4eed863e360a775c495060e36043404ee983be1312773c0e91d5b3ab42184ee5874e13a2771c17103453b8669c842c9dbf157c2b2898882d3097c0b44ecf8ac63b3a735c45f1cd50e761f7839c818b09a406240b182ee1222037c0b100dd09fe05c827e9d8f05f4763483d862620f2749c4631d25213e2d7884e9dbb0c946934697808e1a5a76ac5ad1da9397e2838e5e9cdf03d4715426d8b5639ba0ddc26d03753b6e3d38ed980be01846f54ed7880209c405545c38b86337276ac3371ced3b4e2bb82e90aa613aa768c55505d135960c38492800b3594029400380060012767c415087d3b362b685630ad22da20fbc1a704be07da765c17d103935762af8d5d0b293b262d785349d8f0fec22884869d8b12ac1da84f89d8706cc1024ec180760202750c49909de3a8275fc46302b93af60b186ba9d77105c2154eb98cca1a0c24a4eb19d621ac22e3c5c70b293ade6a285809d6b16ac2d04eb385f21e2a758c68709293abe17c87808c2305b421c810482d705ac308466d88be0f7232dc5630cda10ea1d7c65b075d3ab6335862b05793aae0c8849480030fb4021816d08721b3c05a82550c9a17b42e480008b7b096c2de4ea98436335a35dc6bb1b4d3a9e2b28ea59a9a34726c8cd911b413a8e35486251a3906b60d781ad0b7d3a862bd85bf0d4d127e24f84c499cf156c6734e9f8df206443e9461184be1842276c625057913a6276854b09d13a762e18cfa9d3716ac6fe4e998abe165274bc3b709f13a562d78d089d2701fc1f046a1834e1a82742c5731d093a4618f8d428737189415b400d9c5a014a001c00d00060e6a747c187023d35e66bc85c903ea19326eec3651bb93a361928caa90a71f34192885285d7166417586c29d170c946938e89869e3a1e32586c49bf70c546fd4e8580a2013c28c84ec99cf0c4c6734e8388c2163a740c04f009a0aa41744e7f893e13aa350c2550d41001600281f89cfb11840ae4501894e140273dc5ab1b9d39e61b683be9cef15d42d14e759bce1602738c6670c8d18ee738863a9ce704841824d138542048c6894e718cf61112737c5190ae61682736c5610af5394629c853b1ca138ae1798e2a9c9715d419b8e4a9cd70edc1ef4e69893e130a733c58507620f72732c46d08850e3e18a807f04990e1e1c3838f004d373600a8dcc9cb70c941a84d8d80d601a46c646938d260194034828703b6092a65cc1db059508be6588c47045e32e2349c6931cb61c2272ccd1108791a4e34987279cb21c9a319c5730c65396603580691abe1414422483b80d6019c2308458905320ec4088473105120ee234847b1075323e67b869698bf1a6c334842a906314144184c5b8cd21a6a3eec46307b91c1628387dc8d271c1403580690e261a4c2b2857f0d4e337c2828e4909fa212c72c8c258a12165a38bc5110a611c4e03580691abd1c1638287130542159438b413d98be316c09e8c248e2f01ac034857f0d52397c3878c8f00d6019c20984170b661c5a731c70f1cbf01ac0348e5e9cc3364415c4e5f8a06357c38f4e5d83be) (q (ReplayFast.packedGroup 6 0x3082757c0e91a391b2e76c86ca9a1311846844e4781aa03342164c7985360c12635c0e90fcd1bf602687ff1a7e0394074811f033e1bf262cc6a90d4e1ac4332868719f6123c01780b300a617242d882a3093a16fa5ffc4e917e314242e3483989ba3bba41bcd5705a2396466e4833809a0b44641482d88e61da2413cd3f0cd618ac6d087b09007013407280e9023e067c37c44eb85fe13aa3f7c05518111f0e131848d091e0fa405d8163011a193430385c9032a04e407480fb17e201546354781a0c612323a8c2cf104e11cc23688008e33216423988088da71df4239878e859f200c02782cf17fe1d42167c71910660b3c3698780859f1c6441982cf0146027c028804f053213a4284882d107212243f782d10f8520b602787191066014429084e88fdf013c38c883300a213a42849071106d1f0e16787a105fe1f0c78c8fe119f91e86028804f194610e46524719906e158c3f7857d0d52199438c882d0942419a38cc8370ac61fbc3d0878118b21d4414c804f1afa07140e4821305121c6262cc04f17ff0bf410a81e303b620b428287188fdf20dc02784ef105a1fbc3a881e305fa08523f7c7a10f0220dc277882d0fde158c14c857f0d521a9c3329069092e16fa3f7c4150fdd1e8617c87a109d6013c02682e30632085c13c82890e322ffc282882c97ff1f0c78290688f43013c02685530a960ba2275c04f0522085a1b4c29b0b7d0b3e1b48e47106e158c2bf86a71a221fbc76784d710661b4c3c0804f00a213a42848415059e15cc41c8ce306561e82167c04f00a213a42848cdf09d6125c2df82cf1d0a165c41c46d380a2013c02682f91da50da672388370ac601342bd86a71a221fbc20a8ecf06d23abc642436997fe1fbc41b857b0d4e1b4c0268043190a0bf408e811b035a1d4463c8c591a9202cc01580e706d200325ffc04d17fd41c667188389c8f013c0268c7b106e158c17c82fd0f021d4414c8e4705ad41be2d58e76a0db0a8418d82d2a0d716bc1458530a0d3200c833c4c306f633ec3f7506588723052831c37b08060eaa830c5870a52094282fc31105520bcc16343df80fe0f7a7f6c3131fd93f261858fc89fab11847ea4d79809235e26b8c0471ae141760b090129e073c0c6d04835862220d282dcfab0c6541662618f6b070d415e0748da09c670c442c74d8b818e362a687cd0f1b41379e6f3857c9be314746f8426b84d638ca7cecf9d201d41562368d26a0a70c5403f81df1e354146033806b08b5413e173820905d9413608482e8a09715342a780e2a0930e447c7504785f20f5a822c2830a2e14ca821c5591d2941060a980db023d40fe1718207098a40f62a9854b05cd40ee0fe81c2a02317cc2e54ffb83060d1250dc90f0a0e286a252c4a503ae13127e9cf711ff62d1a570d01115c1399e2048e669d9b3b347e9503993823aec4eb4f11863e3c446cc5037843604841835035845a0d3a819c51109f540c629d8598a05f08b4683502d8b0e057280bc06b202d40ae2c38530920f0c9418f8906a0530c7c182502787ea1222812c31b13113f560968fd4a047122422c502184ca09ac27d501f8942127c288901d847613ea80dc2650451406618c8342a02f0db4013501588ce1aea809c0cd02093df67be8a3686ef0ddc1df46278c4e0ada70dc56b1c35404654f831b149d403e18f8350a01b34846cc500b9c1636627ddc4a11c2a13fc0da90009ecb3eec7b28b149ffb04ac22b4e458abe391469b4fe59fca3ff242ac8550861402654884731505401e8008e14a00b2aec18f8a76812b02540498344a00313fc28b822881e703cc01342ad85560ab40134fd7855e40021ebc04f01423f5a01dc03b07ad400e4b5896308d2256a800c2b1004d3ffe5ff84391839338e2af8ce2996f16542cd856715360c7c56e45c78abe171a64ecca5182232dc641869519393ff652e832b14293fe61748ff905c93fee2398b2e96172c245854ff984de05fc1a24ff7825606640ab48279072209c234880c93fb165c4fe859499cb05740ad819919c93fd62338d5c93fb3c6418f89ff08da27f27f9c19903093fc653c8d9913913fbe03f87dc9fdb03d416549fb863e0c944fd4feb863e0c0a585cb0b08f62c427f4c5790aad3f9e529832b14113f96192831f14093f8e5158a7919ae2af27f0c6310d813f062af8fc09e2f067478b43df88c60f7a68fcd99063e347a7efc29b053227fa7eec4a11dd13f6e3d084730f393f6672b8da69faf013404f834505c53f5621284569fa7158459f442f856a10ba7e8c0db02ad3f3e4b881c913dd3f360e2820e9f973e242bd4fc985f63582612c55f0d7e30927e3cfaf05893f16192834e957f105c20a8abe8f131e243354fc38ad2368c2ca4fc18ad215ac5194fbf9d0e165a7dec50512053eee20b841b161d3ee628289609f6f140c4da4fb58a0625226d1cda308793ece05d85d89f6310346aa4d938b5e364a795cd9b1e561b0272cce590d4d37de3428df69f5f07440f08026895315dc10184a9073e13aa7d6c2ff1ac13eae2d5851904da14c4304852e9a9315946a44fa9852610442994fa79a221a9a62dcc5b085d19062b4841b08f619042cc4fa5853215c43444fa38242055a697cd2f0b313e8624c869c8bc311b42f04f9f9dba34847a44f9d9c160ae27cdc025084d3e66234848e9ebf130c26283a91ebd) (ReplayFast.packedGroup 6 0x33dc09940ff90663292006c4eb0a960b3c0ca83210ec20cbc16e85750f160c9c3fd800d030e123c15c8682801b157416787d30ae621342ba878b0ff610541ca83970daa152c0278043001a06340c982b90c5e19bc198843d01fe07d2198c5750f16157483687b083eb0a640fa81f309b635a42a08c5f006e1eb215cc6250cca3d2467d837b038a12fc2638840801b105414c848f0d061a1434586250cca19c43258f49057233ec21e841f06a60d4401b82d118021a7405a800c864f0654190832f059e157402887fb082a10ec33786710cca1a143c042dd865e13ac0ca87d306421b54167855d0086216416e87fb082a10ec33786730ce21994361868519f616642ca848f091a0f24193832907d2064c2ec42dd865e0c840ca84eb0fa6028c04f8489066210cc2bb884d072e0b34027804d18fa21643b086d5059e1fec16e8319064e0ca4171811d02363264633819301ce35c216ecded170a32ac0c380e505ba047a219c8590142027c027878b068e3a32198c0a3065e027c2448321032a216427587d30ec21b54167855d014201343fd83310f160d1c1928e8b1f3e305c6438ded05d60954202c3e50d3d0cc620a86d50aba010c1668577109a0e5426e84db0b2a3f0c35f86c30cca1a743438d3f1c8e0a7424780eb191d0cbe0ca8808864306544048195059e1c642ba876109d61f4c2b9884d08d22084238847508ce1574190832f087210cc1ca878b05321b54167804f009a010c08e811b0ff60cc416b8c5718e22fd431780e701d6064c34e800d893a0032198c78b0daa013402181f303ea0cc45f98c5501ce03ac716805686631e2c36a80a1013e013402181930c9a1ec419f85c9063601645fc432f832a1e2c3b084eb0fa61b542ae82cf00a201343fd8331082a0cbc21f8bfb023a19bc63a8625032635e47a443318f16028404f8051009e1ec419f831b19510cbe0ca878b05a207d427581950ec215343fd86d5059e028404f8051023a046c19784610f620cfc22b8c9f182a048434f8d82865f014474f86f901d2318a190c78b0142027c028804f009a0c846408ca305a20cfc2024321809e013421c8c7b09ae32120cac4eb06421cdc0ca82cf0aba152c3df84730fb215d43b98d9d038a15fc35486651b3a1eec67d837b097e131c3e34321832a0b3c2ae854b065e15fc35486250cca0cc431f832108d21df47a481c50fce3aec1bd84bf098e2012190c331032a0b3c19787510ae618fc2ae857f0d66192c35486650c4a152c028804d008620043bf881b0da211d42388f49038a1fa467d837b0dae064c36683210c9a172402c8fff098e13bc40a46d7809e41cc1a9463f8aea1d42198c2cf06621614230845f0aba15fc359864b0d621a1c35486650c7e0644365c3531e8e125231fc54b0dbe1b743718cfb06f60dfc26186f086631574167832f0afe1aa431b819508ce13ac2a6845702420cc40b281930c7e1b2c3ce831b18f11b2e1678195065e13ac2a6846708ae0484198816503261b2c31f46cd838a013c83a46cb859e11c42ae857f0d5218947a48299059a18dc36586b30c961a9c31680a1013e014419f86cd1f160d3c61982550d3e4192366c55d059e0a64730804d08e611c42bf86a90c4a3d2401981c503260594332854b00a2010c190831b0c9a1ed42e4857300a641f43d58cfb06f63ffc26384ef0f4918fe167855d0afe1aa431b86cb0c4a010c366847108e61b5c31f876f0ef641e414d8c791b320c746f5841501ce03ac2ee81a90d3a126c2db46d78aea411a366c77d0d9a31e43ce4331832a0cc419746cda0c63c1231fc78f0ae61e1a198c55d059e15fc3588687092a15342338457024215742bf86b30c960d4418c84670bea15742bf86b30c960d441a9825702de0f9c05e80430d5218dc365808d0c7e18941988f2706361ed2198c25702de1a541988d990d4637aa34ac31f1fb50cbe0ca8467059e1534197872d19b61aa435986370c961d1423487490d2a0c6c39846958d2a11843988457054239ca34acd230dad1016028804d18fe10e465d432f8aea20b43a24195859e13ac2ae854b0146027c021857f0d521ac431286370cee1a1c8349071059a15dc2ba84890d2a1cdc36687cd0fb2355c2e3850904c6142c27d84f904360eb466987c1076e1ee4246848f080a058c04686070c7e06541978da1027637aa34ac2cd0aba15fc359864b009e013483f8351069e061c13c8c9d05ba32ac60b8695190d41fe027804d06320be417144938d66192c35886870326124c83bc0bd06a5107e066841f087941c6167855d0afe1ac434390690d52199483b90710e8141de167855d20d215fc35886870d52199402890770f021dea83bc2cf0aba41a42bf86b10d0e1aa433280510f02157483b857f0d5218947a481c50d66192c027907520fb0c6c3cc507b84f2083a83cc57f0d52199469f8e6105321dea83bd069059e13ac2ae87bb0afe1ac434386a90cca41c602887818f0233ea62cc6cd0d4e34443548665009e010c3dd8d3f082a33ec073843d08760d941688c59181141a627590690aba15fc359864b0d52189402787450f7e1df47a481c520e241d61a7907384f2084a838c31b0f3941a62758f050f7e419e6ab9063863e1e72782c57510193bbe31b8c7897ff01440278bfe9da714446d8c051009e13a2610c1231b61306e0288c1b09ba)))) (q (q (ReplayFast.packedGroup 6 0x1c3e1418201042d1c36135852e8dfb140c59c46f9882214da378c5890a8e027436ed05109051b5e25384fa8dab329c64282d1197d1486253852109f51b4e18d8cd7069e086c79f46d18b5a0c3419b8de88d9f16cc765845484d71004135407188020fec03846cd88da3a62365c56308d2340a364c5691b461662363c4150ad2366c2398da28cdf0cac15083028283129c819413f828204fc33746ad85e2374a355c51100e105060a0866e8d3f2b7c52d832b14251a5666b831b1a65084617a8203042119ce7438e5a8cdf30c409d8c2a827f04fc646465381a6041231fc4a1204237222e1c1bf045116de17a8e208a8306fc30f400389ae000a273c2a1060908760be8130835306a4116821c87f30fe41b983a085af094c7a04049808e012416b4475861a0a1c124441d9aea16dc20e901288670edc2d9427389ce251c13988f70e1a1c3c23a892b05220bfc10b8219038a15044a184ef086625122a0c29105fe086410b8e691c4615042cac2751d8511d64a384e704e623dc23a890b1b3a07142ca84c91285165649f89471282337423a890b0d4e337c7b989490e1a1c3c277905b128911d613988f7127e251c2738cdd0d5218942b1870d0e1e0be42ca894309de25141018215038a11d22cac2f909863e3c7b584c90aa6152c2518027038a042478482e701ca0c64355811e8a830be414885af1c4614dc10b832f04ea102c6a344e7928e24f41bd893f098f170c67d44b389763672254c4151a9212cc6ce4493833e0c3c7d644759b32246a238c3e3080d10ce1018d9d121509ce4a38433121609cc4a284ef1286078c67684c506f6154c238893c807f0bf401f447199b61aa4332843101ca0bf416442738866242c386870f04e624ac238905b129111c619289411e5624fa21fc2ad004e03c416342738e1a1c3c18582911f920bec6c9817504e6146428d834884e73ea4299840b015609cc10b4433928e10fc2198944887f0bc4154855b0e1a1c3c2bb820305ca0ba40bf84a9087e3ebc06e84a70aad10fe67c821105063eac1a2443389de250c202c1e31be50446179857505520c2c17785ad066e0444173403f83c63dac67684c505920dc401f80f1004d0fbe71f859887af19ac332864b0d061b2a1cec3fb077d0e5e25384e6868f3ccc28a84f88663103c6c2432f83360cd41ac4329877a1152193c5af05221c5a177c2ef1a790c86186828b0b5e0d7a175c2a11bca0c6c2fc8d8106090b76020901685733a7469b426389ba1354661402b8056033c09d80b3024e404402941c18452070427c41fb894213ea0fac5130a6106b67778644832b144c27d418d9ca63682099c467091d03fe6d48cdc81470c64021c5ab0b49004616780a3013e1224099801101fe1da466e86a719be366c23985c704c61b1c35886871a221aa43328563009e010c3a084151a7e33ec7b6848d087a10ec20f816101760f942ee8d710b9a20dc3f740ff802204cc051809f09120b3c07f818d035a046c08e82f90da606543c741ad859e0be4369878f17fe1e1a0cacbf1009e013423985c7032a31f464c8c09000a319a0cac051009a137460d8ca1191231b4002c0b30d2e00ac002418d8266004407f82cf19ba1a9c66f80a3013e12240c684731b363dcc2e385090ac60bfc62c8db110a50636099801101fe3374353862d0d52199431b86250ac61ffc20a8d3f01d60bfc3ec8f490f6a41b466b8d4904b608cc25b81cc81ff0b3c66e86a719be1aa433280a3013e12240c6819501fe1bf20cac18d059e337435486650146027c24486fd19ba1a9c66f8051009e01342398d9b0b8e330465283190a1220e417184e90f0d06361678cdd0d4e158c051809f09120144027804d00860f5c0c686d30d921e3c3b985c71aae320c6608ca50926098c1f78329086e20e40d681fa831b0b3c66e86a719be1aa43128563009e013414c80ff0fb23d2473081c501ca047c0c3907b1b6d03fe027847301fe366a00dc1c504290046099874500220394406855f1b221e72008c1330e8a004440687bf1a6e1acc32586cf059e0144027804d00861f9c78780e701d6419c23c847700360d44671834f032609642f685dd0ca617340298bf5073a2fea00dc6950f7d004609987450d9e203416780a3013e1224021801b00220d2c0ca818d0fce200469b85c71aae1aa435886650d0e3aec1bd87c2832b20343a8818d8fce34dc78786a918d618dc371818d08c2067c356418d824206343be8d8f0f39063604f804d00360bdc08f819f026104ce40480a3013e1224167804f009a04cc072811b032a21643b0818d0f160b8c18c8b850ff5063608d80e50ff621640c68b8503ea0b443d041958e320b3a099c0a3013e12241678195023a028404f8051009e013402188590e321b543b085690ff604cc0fa82ff02c21f4c0c982b91d660b341928f9f1d160d1c17582551996101460b42b98fa6013c2198c0918ce0b34015805301ce38f20fac4150ad20144027804d087a3f0c5fe8c7d191219bc1f784dd016619946ee8cfa826730146328c99194231dc01580e702650656051809f09120b3c026811f030e1c643b087fb031b21642b486d5009e01340218415091e1a0c34286810cca19c466f8cfb1a7e10f421d8d9b006a200c20f83190fa604cc1718432826710dc2b48473091e1a0c340866519be06b467d8d9b06ca) (q (ReplayFast.packedGroup 6 0x3e8a63bc3191ce931d618d84e702763692401c3f7100531c613a821698db048c18f8c0898d70c342d78de8828703a40a14c6785e610fc07b8d3c98cb059475e4c63957a03a445d45a988fe318c22c845502f615342d4447d815611f429180e118c7161432640e181c2116262cc4a10ff11c36386853698af01846c34c5585360aea621c13b1ca90f1620d83c50792110c68b8cfa98673494169428f83420a3a618c2a10d3910be332842f0d3930b64038551086530ae72b8d36983f0c7c6cd4c1b82aa13fa147c28f06c5305e2a982b1055e3e52061c4a1100e132473580390486030a60ac38b099130266a184918d7e18dc33b8490869b04c409a817d08a90c062898ed4835302e41a68301035130161f983be980300f401c815a97ff023c04c81a297fb1614148853683db109421181ec97f7156c156855697f327ec5054bf59fca293a5f9c5070a0625725f8caf70a0e25825a2cfd316c12cb6012822904e23b12570c3b71b7d2a7624081830c652a160ee8f1a8e3316ac1418718942741647b58e03070e3e3a4b5cf491a423c624a2c5af051614da4a1c5171acd242615482f301ee0b22483c31502ad216665f8cb10602324a42bc31103b61ab2429c06b009e09d47a2484d965a11cc5a2435d8b1a0d72425c54d0aaa0b9a3fbc04f0fed10c60748d4f086121062ad8e32907314240fd48378a062992419c503151920b61de84f8903f086c68f436186c2049a40dcd37064a1acc671864b0a123d341a748199fa2047a40ac50512d520360c18488900f0edc27f40c38102030c68242e58aa6152c172480583be127a401c2771c6920062c2902c8fff0f5471d47f7836609ea326c5a10a9613e230dc2d103ed138e05a80588743138c0bfc3ff0741043e0bf810e86df060c1b7416382c6095c326436f8b3e122213dc36f04f5097612e821f0c36143a3f7c10b05cd1f9618a807302b91f8614982188cbf138c1ff83a107f2197a3e8c503137d04fe2828fb4827b04fc09e47cb9dfe2b623d5cab7063e29ca3c2c75b0f0a14143d4469f8d3e2a7418d8a4c8f53292456d831b15311e16282875f8ebe28441958a588ebf0c9418f8a00803b1a7c192801c8eb71d6c4848919065624ea3adc907122e0c6c494474d817a09f2393cec304311c8e7f28ae08e3f336c52446f7941e0cac52b46f3957622e407489ac8ddb140c4a346e187ce101a336c4611ff9197e1ba84fe8c0f118c1ec45fd81721a8a0dec025037a13141c940ad822e2dea014c0ad00510ebe20383af0cbd11c61e18470832f1fbc127410582ce06e46b78607020a065c0934169834e05a21ccc11b16f50e5e28883968017002c1cc4487838213f2177c31f064a27fa125c4870f8202aa088ca2b14f20c6c55e40fb950a28d418d8ac8803f145c298401d863e280a009c7130e4e004c277801d00d214140a08722803b1c9c00984ef00d21eac20681410fa1004e032806901f61d6c08880130512092c0e287a91b32188c66f866c802703ec3ad8727022200740358065002601a400f81ef0e3e36fc0a084fd0a120bbc17c82190e0a14ac1ed83dd0fee0dec2318f3b0dc10bbe42587cb0136007c3c282051e32084c36287a904f2192c6d6411181f6004c00f8c6105fe0a440f7821881f71ea400e872701f60bbc3498fc901ca03d408881870de6212c6a8855f0bf903ee3d486ff0e3e0bf400e809b0132019403487cb01f61e1419f831b195e08d462140fb8f5239bc37981231c921f2c3d4884b063e1904403401d803a1bfc07d46eb81ea3e0a07dc0fb0ffd19b638986f681f71c9c034866d0dda1f8200ec6eb0ebe1f940338013003a03ec230806502b20c543a647eb8026007c0f787ef10011d7e08c86ea8e9b19b43ff46eb8ebe1bac33687ff0132023c63081a3062a01940338e2e8cdb01ac032840d0cd91bae3af86eb0132023c0358065081a3ec41ee846303451bae3a687270fd6200c79d86ea90071ffc40183151c9a1c4c3f7475f8ebe1f9639380690e261f8640c84ef0282207a3afc71300ca019c0a98069101a1d7c3f087271e761fda3f0cd8d0e4e13bc03580670e6215442d987d18a061f8237bc72700d601a46df814109fa2014284855f0dee165a3afc72700d21c4c0a0875b09de1d7a3d7ccdb1a2a335a177c30b05de1a4a37fc06500d230b237bc7270dee13bc3d4831f0f951bde3d7831f0fa11bb620687e48dc3142439386ed0dc21bdc75d85190cc61bfc66f86cc901b050437b48058e4e215c277884a900701940348db28fdf004c00f87ee90030c5472647ff8e0a397c13946f78e4e1bdc27786f28ce719cc76e47ef851207ba3f4c5ab1ea11f96035806507160f6a3e1c5510e611176035806900ce11742a884fe8f83027404c806b00ce408a3d5c2890f423932280c06b00d21402272c54f0aa61392393c727051239343d58587108a14dc20685030fc91eee17c82168f6b0a6c7ce47ad89ae307a3d5c06500d239723d2c30d1bd11e862c382890a6d08f62c38513047a065210ec1db1fd9030601184230b66087422a4083849e0304041478f863e3efc807478788ce38423c0c5830a6d0e6e346839b0a7a13023bfc5651a9a3d223b7c4c10a7a0ada3b4c2890d69197632e80568adf12642b74055816e01523a8c5651bcd1d262a2873180d201ac27f472d8a062c1238cc51f0a61) (ReplayFast.packedGroup 6 0x6e3f38563009a006c08f80e501ea1d046c8879880371f9c66e86b30c96061c00d87411cde1dec076879880371f9c66e86b30c96013c1598353001a09e400d877b1f9a367202ac7fb00a3098c02a80a30ec201bc050809f00a2013416780911cde03d408f8187067e202463f8cbb06a210e43244091859e098c02a806f009a33cc74f811f06a220240728e7080df013c026831905c61e2c18d87b080ab0b3c13180a3009a01540c38191023e01bc0728d5a80ab0134027805505c60c640518263012239bc740855d00023db2048cdef0e890156131805501223a143be857f0d66192c3ce80ed86360d42000c26300a2013c0268cf318e6326c64b8c03000236da048c05504c6028c0c3819100df01343a286e301ea047a02ac04d19ba10543548665085a0394747841519ba1aa4332842d19f600d407286b10d0e028c04f8091009a1cdc24a870b00aa172c2f2811f034604e403780ed019a033c614814b18dd028e131804d05661b5407282cf001a047c0c380110d16119c3b9801b1d0a15fc359864b01460d4200dc04f009a0b8c1748319052e006a3b9c2630daa0b3c02680e5023e061c3458467013e02440d1804f101211a441084610ee60b8c646831908ae06b43d8477384c61b5402680e5059e047c0c3868b08ce0acc008800d009e1e2c14c80430632006e00d86268d17013c026848f0d061a2c312864b06a20d4c18c827905c61cdc3c58fcd1e911cde7428f6c8e1701440268bf70872303a36acf0f104e2022131c2631da61f32131c6d50f22013c10b82890e16014402782628e171c2c3e9805109de1f1c77987b88dab1f4c3c8804f009a1f6418c82e30ee608540e286d509de1cdc3e346d586321b523ecc5091d0e144c3e983430fb13a1e3c887d300a2013c27782170f8e0a24779870b0f73141c3dc473783c6367439b46d5809e013436a47918f221f642d58e870f8e140c28287b90ed21c2a743c7910fb216ac2508f5e8f7f3a5c2a88e108f231efc7438773059e1f4c795832b0f213a1e2c882f300213a162b185650ef90a3e17f828e9cfb06841b14e7389f213fc13885c2997332e43764e6196b2140c57f4e5f8a06298a72eca670a0e249272cc5030a0a246a71ec29b0c4a36647ab869c91cf2364468847b11cd05c603381709397272c71e89d69caf16bc298444f889e0fec1bb464f96b22ce45908b8516cd17ae0918640868b02641a243838bd6193c1c14a358ac628d2729c41b1565393e2ab8423884a108c0134e47895a089427d4cb9862232e271fc42501c535960348ed69137226c6b288aa9c7b279c23d89cc99c33dbc5ad4ca799b6338478c415381de054a131ccc904c6329a3e1c7c320a109ae2d1826b0b49178e06685e319a904de09b81529c770fb432e41379cfa04da61fc06104a6177232ecd6d005e197231dc06100ba30fa0fac5ab03e9129631d84a5070d38e61ee8ec107b11bb63768b010a0e25b2376c5050dd938d6282850304e5340e18a85871a061da4461407180e2120a681c31511520c44441830d1172140c4758e351be607141208d029c6f07146cc4e35862a161c28188eb093e091438b4e3387fa39e2717c225095a40ea0d6c121035938b62ba8ca29c430eb47074df5895a070a681c4a103f606542848d029bd3140c3b48af69bbb159c23685989ba7140c57b4c3398660d426e4ce4f1ca936ce10d83069b63269443a81231315199e31c86671ca936ae2888f509b5329442818a589a5338e46944da3863e36326c7c46d19d906b60d683509b0b11b46c2421f84b606ac10f4d698cfa19ec31e86c31ad136361a88dab1b4d18ee31d84c28daf086c36b4d879af20af20a1c12301d2050a31dce0303d61322273c123082e18ec2734d85824630224bbc977110e03a44fc4d79933a22ac0748a789137359444d41dd839e07740134d659aca22ec19588889a9f353c72a4d75a04a26726b8c98b1b1e25e26b4d03120511bce3798da1135905ae059816a9acf0c6c2734d65863e0c6c44c4d518322403a6a6ccdf1c6d351e0c8878e9a67231479d8aea9a1f278443f81911351050e6878142998303a46604d2594e63abc4534d218c2e081413a81fa9a2f07147764d0391e223bc67cc5671e2110c621888b899ef04ec80742bb9c9e0aea676c31f1aad33060c887b4997f2c8c3d4cf3b11d91d7e3af87a88bdf0c7c63c43cd879a05222dec4e70606059c2f785bc869b0d3422d4cb7883611ec21d4cb18656366a657c32b1a4d32a62b1841b08d215ec7d3843a946b15942af8a3490073f042b88a4e82bf3f4c5aa40c7818e200a015c15f00550ece2b48f6081830ecc0604c9d993a18ca651c5ab1be9087617e821c8da30bd436846f181321bc2197c2f7065d04de0bc813699433a6465b4c9f8ac23a8264ece851f5532662af8ecc992711847fb47278b563e4a329c727042d059e0b38652991f066c1ac4c8d8a9a3b42644d00f1b5634da5c6c48d0886100c1d686068df310546ff4605863e37b22f3c63105a510f62398f73171a34d214ac5af052a1be220fc5191da902ee20a85630afe3db435486a70d62199468886871a7e33ec21e841f091a00d40b080ed0176179c30240cb80e6032a425c4131df6212a643c1910ce53216778832108063592640c569063e36b4743859898fb39642bd4445882e39542228c7b81ca))) (q (ReplayFast.packedGroup 6 0x13342df43ff85be12c40818ad1151a2d6c17c8b311632004c4708ef913c2215c4848a9d12ca0ffc636850716861f1457d43ff88ce33845a184231c220cb62838afa82070be4258865b059a0cb41ff810315322c8c59d89ed10ae24247378a9d11da178c2758b4e8bc725bc00985070f8a2c0a1ffc2cd05be12c432d832d020615841ff87ab13862c3473784730ee623221ffc2f90cb6158425883ff1cde265c4e7831f08e610543648b85126e34ba1ffc65b0ac212c416f82cd07fe1b1c7968847082e249418f8e9118da302435f88d30cca1b245c28cfb006a178a492ca7f114e2e343408d34908f2a2446d831f0ee51b1e42b890905f2196c2b084b10026211c18f8a9d084624945c286c71bda24de07280fd1d1d249618f88d312aa064469784671c22141c57748479212215c17c84b1002624942838a9d14ce1f16206895687ff265c4e78d0f0c09040e2b083ff153221244238b2316760a6c787841519ba03ac07386a90d4e1a74688810287ff24dc5398a7f08e610541ff8a12865b196c25882df0f922b6c52c87c5156e2b0c239832c92af108c708845f076e32ec71c49379a6e1acc32586a90c6e0c7c6158c891b5a341c0c986a28cb712c41cb8a9509620e5c16f8b6516ae2b5c18f8f2b166d12c6258839709de2c9c277839718062cfa258c397096234dc354866509de303c5408bf714e912c625884ef072e196c73789e31332274460f86bf0cca2fdc4e2465b89de0e5c32d89e310ae14144b347f788e61dce0c88d2e8cb713bc1cb865b0ee6220442b850510d51dce239855f09de064469a8d2f0d0612e418f866519f629d232dc9d110ae14144ab44b185be13bc1cb8a5b158a2ae42af84ef05be0e5c25885051356215c49b43ff89a6196a1adc06d04990b864808f3b12990b7e17b8e2300261dcc199833519360d6c1ff82911f621e0410b83ab04320b7c1708dcd0fed1dce711834d85220cbc17b870f00260d343b983588d3333845a1435b8b5e004c34c80ab19e239f21a6c5af19e20d6a06cc34d01b2116a65dc0931f2d32de288852e99370cd41998c8c992f0cf419d8c8d881610440554c7f9c4e1afa639c37b19f5032e3a080ab0dbe032a637cd33137d319e244817d08b5310e2af846d1a0130a62c28530983709e429843978aee080c1cb4c17881a14ca607c4bb185504d606c813498073374354866517ed2fee1fc83aa817711cc05d4bf7897233ea258c29b082a12c25c6c47b0ac6337c6888e9909a632da158c2b120992b866cc8e0b1b59133e0968e3e865b15842e38d571a023db415c850d0a160cb41e48fb2820710542b084cf093a126c767843b0b7205b40dc8102885b2b6c7958ac28577105407482bb08592a760fe81d1042913ae09184ea921307844844a1388e6171a342c47301fd0bce18882a920be0bcc34282c492870a647bc482784b21832248c32b20aa11b409184908fbf11b414c90550d761f7c35f48218bae310c3ae4329882e0ca2404c3150daf01fc23181588b7b1b5c68344a986560a842af857f1c8a1aa435386370c5a12a42de8f8a86ef118c1bb47a586321e92038c26d153a01c23fdc5130a5d055665185a102aa02823d2c2ff0f491f9e20d856e8fbf189425d82b68fb337ec7a98010849f0c5412747d382f63e123e6c289002100060008d6482e300040b847c78002393a211c001084509ae000826a83bb00040ee44a580021292063c001018d1ee60008c668e1b000438647b18002371a3cec00118351e660008c1683db00040f6479180022fea3c5c00112851df60008d7684f7000413d42dd80020b723bdc0011c05092e000824a8c7f000431f47738002362a01fc001007d10fe000843e8ec300046f847458002284a3a0c0011e2d1cde0009016855b0004156470b80023f5a1c3c001070d1b8e0008dc4818b000406246df8002370a1e3c001078d182600086088dab00046e546998002342a342c0010d3102ae00080aa804f000401345a98a96168223ecf990d0a158c6f0426f8932317a0e0c0e90319028e00085ab0a2639241db8ae1014602a42d482231b86346423e40a98a260edc5708e970382152c1378ca2814700040548097014e028a345c5130b5617d42d0854d0a9615d422b8e290329192614d839c896312c425c8c5e8bcb0d3c10d8279071d13ae2348d28889f153c2a982ab088b328c30f8194873b12fc25c8f0a868f3aec1bd8b8c8663000418a85ab19d60a24726838f0a8a150c2898ca3068e088c29a83310b410dde18a807f07be056c1d68f76867f086c27d4329986212d475d424f80fe093a0aac26f038205542a040a19b7e02840ca428d83ea0a3429742e98002144c2d5852f03ea392432684f90c12152c65142cf851207d2146c0010aea39dc30485a084c700847cd41558a9a0ddc2278dce826300042118329004d03ce000815481db00047e340a3877611f2050c4ab0739027e2898e228123117c1db8e1108b233a42128130811334ac24a406f800203e40794055800201fc0088281051a118c6fd815b02e210241d88fee800313ac000405388da1112028c5850a69003618d903519ad000600082f90019013e18a824880230c543ef400d80020bf400680110142027c19f8ca2809b0224029401b863217d2000c05104c6015416787e70ac63374358868700361b7c0c880011a69) (q (ReplayFast.packedGroup 6 0xb2415582208617156c13d82c8859714c463886528103103435a83e10526182c0408017044105fe1fc817f004a0dd427242c58a22050480d902a81eb00641888a748137026c195832514a1026e4fb831f140d008e80d820e8033026c00c82cb0dd6118c2aa401986d6026c7d480190046009476284ab09f2270c1de80f5106a076c144822306160b1207ac085203630a407a8ce486d7026c1b88373087e118c37582cb06d6339c29383d8887f026c21f82cb0aab1bfc382443f81360dc41b9802506ea0874272437380d60dcc1654371813610fc231855519ce149c1ee860700ca01ec165802500460dc427281db0d2614ac00845e7965a27422aac09b00d60b2c1da843e8a5b2a4c56a831b148910fe04d843f107a155410e85530ab6153c739443f8136087403582cb06da00641d587cf0a56104448982170332214a07dc43f01f512c62b585970bce1b0221fcbf9065627ec52a41e78f8a079a207ce551a7e2fcc57643db8962140c282893c878f231c53842c78d3223b454c8c91169d020e0418248858b0814107409b8136076c144821884cf12ac272411182223f9c18f832513f1088610c8267042904d62a584e4813714b416281e303c207440cd834101da13942a885530956129c163843f01ca03c41e3813500d2019404c809b002639044e18d89040a1424206822107b6057c414837b1f1229d4207880e8a5b0b140f081d10ab6299c255802309ca1cdc1de837307561194296858f042e149c0dd84fa94eb066c3c244e9837613a2533c43f0e0b1c1473142c5858a0aac10c82150506406c0a08204881f103c2cb413d827a226a00ec75f003a1c8a52dc0f30a223fa2518c78b138528be5b48b5d08e62cf21cfcb6916ba292c4778c8715b90ab61568b2d073d139680084f8873f154c4e882ac86170e7c27242fb9b5e2d3a0cdc30b05f6066c69e81191ac1066e17d819b04e927461da84fe938b2d9c2818b06909b141c5824221999e322c6568c95044232d23e2c84d16a611a459f41e7909a2d7a0afcfd3168a057c2348b4083ab14145a640f981f207540f387c4918f2c4464888c6818f031c42740ed80d60ed407647ad8f5a301c2698c0c938713ec27e806b01e5031e63080c68f5b13543d642d1997a320c1688ca492df2ce45a6847b16cd259e530846914c90306060870a808715d402148418bde33dc6d0480394123dfc444857b01d21aa43328a091a7e282a1bbca010a0627da194c66506510c8e72a8ebb01ca0dda0cbc06900ca065c12640cb991a032a16ac1c50da50406191810105a91dee18d8d6702761d423aec7b10a691b3e55f875c8d273a4c39b8fee8c7f1dec4f345198b56210220ec5ab0a69099e133820480ab0c5402a41bd8ac6200a082c1b30379030622f80c081ab035420e40d381a604121b7c40106dd058e05c8162837b005c0de43c788be1b3a19cc7130c7d07fe0ff821484db33ec48f419b8d260a447e482fd0616364c0cd851904da0ce41e3853292cb0e141c68790868b026c1a2475d9ca62ac2076c2fd055a03b206dc81908c6036a1bbc37b06ed049672a875d024a175a40cc30f05fe067c40c40db833e0c3c820811f010a036c1478585017d03b621f802101d9091e1238e1292af0a8418449559e76224a4a6c5630aca28ba4a2c6090b4124de54c86d315b50076277801c8d333cb434c4935935213bc4d541799b323d24500414d82f2053408f4925862a01e4542486b9e76289234fc86b19c516fe18685bf08e9007600e869e8f3315843cc484d909a11b459947ef807e1fba489c2fd01ea4102435c03f0ebe13bc00e4855807e29242778a4c908f36c46b847ef948213bc51f42758522086410b8ec304ea395a165c0f903c207443e240f98626376416580f905591f16189806f055a0b1a3ccc5630aca28c23b9c5bf0491196e2848c1a865b0cb44b2460d8abe165a28dcfd506a90d260b2860c83370d047e4819b0692146c71144eb89d6244a0f2cc8d0a6d040e1e38358807f0be401f81030ee607940e98575002616ac3cc865b02120ac41738207192e14da364c33d0fdd1b1e03b83dc81bb0374173451f807200f40ae44cf8e820572251c33b0a3e41ba1d0c10901de133a1abc1e30d590d560f281d3004d0d361aa8356807f040c17c803f0512077c10c403f8d8e040c1a681870d9232646e0837b0ee6071401f83a10afe128c35486b30c4a192c3dc8ff1201e24742838a5e8f732a84283892c8d8f0be408180130e8a042408f80e50d9232646e0837b0ee6071401f83a11e12128c36347ab875237023bdc995063e269a3b9cdf302050d3600982911c46354c64d834c8d93040c734857704060e9473f465b80260e1e1c3877b0985128e2bf86a90cca18942518cfb0a7e196a363c9b10a0e23e232dc2b71366141c47d44a39ab210aa1d0c0130e8a1fe4251854b081a305417c8ef30562081c1d085328bc721ac28388c0807f004c154803e8b7f3d0c1264389804e1dec1c484c2881f215458541d983b21ee2063d06b128a031c6354409881e102405544eb9a6e1acc32586a90c6e0c7c615902f1b5913364b78507160512c64a6850715cd0a3649a85071551040e08185ab0026144c14643ff8a0626ea16fc3f50a5d040e258810316322cc420a8b5b05be2b4432d8561151a0c7c1ff8e6f13c2337414d8ce30d4e) (ReplayFast.packedGroup 6 0x26ca1fbcaa71546026c79543c7943a281c44581910d0a28621d5c503002e14141fb840107560f1c2b2857d0d66192c28281f504f20a241a982930322218a200c39312560b3c55743f78726005c28183bd078e15942be86a90c4a3d24359864b0d4e18b466f8ea50532141425b869d07ee0c9476e8f191c363f143a88259086a02e42f8905c87ef0e4c4568f3b15410f1e1c98505143a281c44587791216064414489f71b46288c28985ab193a14d450f84031d623cf21dec99f12f626dc43b8565032215f43a886b10d660c94343864b003626fa1dcc979130221c44c28191193a25f4342898887570e4c4df8a23155e2314536856505320c6c3a8860f0276195a13ec1f304f90e7e00b837487270bfc148821884230a4410843758a0a140c47b431386261baa06dc5910d3d035617f80da808f011c06a414d9f06133a0a5c14b02990bf614585be82630bf4098437181d2199a13ac2ff04e90d5e17f8c8e868b23fc47d8de311f90c463668f4f18850c2e476824713d90bf6033806b08b10bc64e58e9085df27344c889a31aa221e2171c4a109fe38cc0fd42b198c626ba156c2f518d50aa62449027080214d2141c4612085091e0748e511dc215ea10ec51303f5081e18c8d06839b096c0e641e187ee38e20e8c8c50a0e21ba0e1c5030a0a242a0cdc56318f903de01c824681e30f1424640d984361eba04ac41b1f41023e5ac88eb03222b6200dcd350322119c00d835081072c741bf8afe802f005c0418e6f0559005e04182ad05e2215c00b8095011e005c04182ad10ae0aa417886ad0b1a03c407b81c2811f005c04182ad05e2215c0cd8e1903a20784047820701b1076e2d585131c9210243ae41358aea1b22041c0170033144c3f4401781060c4c17e8017026a006442b83570dd904d6041831305fa156c2d58e83043a113c09a8dd881070bf4041801910ae0ac204cc7cb16cd020e14180f705fa066c158885703b60c4441a854f0106088c2d585130132328a162ca59151a064445342c3967234fc59042b1802e10143764283802e101417e8cb882ab13fc27c852519b104d60aa81350a960652133c5130839089e27d84fd09560efa00bc01710ae0ab428c8513051230a2083c47f0cd903b64b38a62813336f42d04017880a0bf400b85110a0232741cb8018804710241ec401781320c2c00b802305fa02560f081d10336041c04782c301e203b40bf84e5068a0b92047ce6f1a7a1634047817f02120ac482582e30a9602540bd861f0f1613ea083c1e103a2066c10380d9058603c4076817f09ca0d14089903c81b334f42c386b481330bf4185809901b2142400b8107007e044c16240d9802e026408380f1004607840e882fd1386187c08982e28133008c103810701e20b0c072801703c20744185803f037602642c280d90f860dc204cce6f0ab6163c29b846506e20264813845c820f008c0f081d105fa089c083826705050b1609f901905c50a0e162821684cf37341c982dd04cd041e0118207002e0bf469e85870a6e07441138517045214242c681e1061600fc15481070f86108c1b88c8d025e177a113c0170552008c0f082fd1a7a161c298823b0505041e09f8d5d0d321414083413f827e1332011c0170d5a163417e8e190552376448480f10046070e04780f302fe07f40e1840d0b1a383427b87e11c71023e035808f081a38e20bfc0f30bce009a011c30b05fa156c0cd8017055238646ec86ad0b1a24240788c99004600fc072817e81b332640bf40238f8603cc177854d01b20ef41dd802703fa070c113837305c6042c01143739e463fec22b4371804e0ef43ce436b938601a4079882d004d0c2e00b82c98aea083e28985ab1c92328c2d0852f0c1207d209ac71919b1005e15682fd002e0ab40e8855b0a2616ac297820f0fd2055409a854b04ce06541dc8cd9014a120c30f85a6826b05546028134841f144c2d5852f1f5207d417487190efa08ec23f85a90329008e3d8820e802f144c01180170042270c0dd82148047144c18582c901ee03c44e181bb00450c2e2a7855308890bbe3e381fd1ff2070a168c49909bd0b2e2218cd1082e2c320ffcd6703fe335a163c503123505562d5851302a90afe2828914855b0bf400c42ab8a5a0bbc37b42938a0614144a041ff8436048461641e38a061414495417f8afa1aa4332840f07b5014602883d8820f1a642f0850312810416807878f0c8a142431b8ea903f503d623385090f7d020608880fb098e1c8a00cc01903c6127c1b94019803216340cd834106220c4c2c380f5020a0f0420686b51c1a0a4c2848e3900d60ff43d881ff01020dec1c683850ffe0ab427983b709ee0aac16181d1040e0b74083857902fe120408f8965030e3b8c20982bf02be32ac6678ccb09ae0e7a15fc3411f120afc240823510aa0b441638505200508d66248c19196608d401442bf984a165c33286c308561a1c1e38b0b091d0aae00c8e0d0ab60aac078842714b5041600c858703fe0b2c0cd83130622041416181d103c20afc11d83710af20a0c1628dcd06150a0e149852f09f613f44e1840b05061544255810706d60efa162c52b02fe0eaa082c2ab0442085407880f70c2e04144e1852b0cbe0eaa0ffc01906220b140e881fe85070a0c371852b0efa13f21b9cf6b04410dc67208bff023d0dae09780e28557))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc00983b9072600641c9840109de12bc068840d01c20edc08081cb0a2214cc51a827903fe087c0c883530976402a10fca45055628dc2f58a2c83ff3cd44ff41cb803a29345018a3b1b0a1fba080c9f5141a048c5078de31415038627786ab1e76289a068c889110e226444a8511094e3a5c4488d8f111d033e1c9801907261004040801309de0ee406784af01a213bc20680e1020214440a085330436272c13c86951d162672080c01d13e2276c4cc8d8513c503864d7898b134e12444d240d189de0edc20686ab13e2206c4d540cf90ea21cc43880190636221443c8f2b10f9025610d852081030e4c04080a30b56144c070822b00e21e6404a81ff0afa1aa435886b30c4a1a1c325832905de0a6468e877f0396071c00d857d0d4e18b402486a90c6e033c25b869d01a2106c21088a10dca16ec66b906d0c32087a067c8a3119e335c6b3906d0202087c067836085df0e4c05180710f32144c2d581ff0afa1acc32586b10d0e1a9c00d8887111a223c44a841b05dd0ca61c980a300e21e6421741ff8f3210047ef81ff0afa195c35486a70c6e0ca41e3877b150e29f43f38a8e878f236447187e711a10ca64ff8a411efa0bbe24c836883ff295c50788b515962b4c56081230932106c34d8d130cf6119c22483ad0c99025620080810726028c038879903fe0bbc2be86a90d621acc04a86870c96006a177c9a51b62378c4d141ff93ae260443e89a7132a1594091857d1a2a359a040c081080228d42be86a90c6e19940ff82ef0912119425584831d4e31d453c42ef880228d42be86b30c960ca417784051a460f1c7958c43119d0bbe51a82ab1fbe1aec32b8b0b01d2239a0ffc401146a15f435886870d5218dc4e5849f05de07fc4f3440582223cec44d43c79b4e1acc32586bb09160d42194cda70d521894200840506520f1c2368f3b11361aea1e3ca0f1d5e22d2194c111156a1f7c50442ef9dbe10042be86a90c6e127c3538cdf13fa1ac434382ef13ae27044c0832913290bbe17783c70b2634d2177c89b10e2415443d41ff9a6a2212040c40107260edc3558f890afa1acc32586a90cca18dc070845f0f82103403e8d0506f602040ff84cf083a1aec2a8878683ff0204177899d135e07fc4c442ef85de1aec15c84731381133e25584891d4e07fc6bc44ab957a0ac469f8ac8888b3c6407a8edc885f15f435386a908021b3c22288030efe12fc25b842e893f211c4d74445957215bc50444059566283475788b281c30e4c00c8445093e1004222857d0d66192c35886870d5219dc3328625072612bc28280e1080a133c2558eaf125a3d9c4a544cf90c2219c432885b064a1f7a255c8f51ece23fa070c40d08be0edc71c80930f0a405407044458abe1594222449f8afa1aa4312850512a221bc4828eaf122d122644c82471455120e12384659156233444c832911bd117622f83b71a36151c2a284550b663a5c0be85170f161024363409590e621c443d888110f20a8404a44458a0a245a20ec80707ee0894211407d80fa0e34735440590ba24444868821121d10067d8839287ef3a5c70885091fe90cfe284833e878f06446c643bd88e6233a1c9c01701b2071428183bd0726100400984ef1b3a287c1e383f6880303640e2877f11163cec50b43bd8726140c2008393077a15944a180d8877b0e4c28180d9064e071450f8561077a35f2200c0d909de07146ce8327143d0ef614d89f68727140c4bd873f0726267c1de84ef083a0c9420043bd8a060ef41c9c5030a0a23dc13a830b8a2241aa162c3ad1cc909ce23383190085036600b8df304e603641c9803f08ca0b14222840508ba158c77c857d0d621acc343864b0616006c58c445d84e637cc79d8b0c880b00fc47088d311da15d428985ab1946168418c8467080911161398df310fe111422e42c59b4e1a9c66f84830912110c1628a8d0d0a29fa244c997063e113a241c8e111a6307c4534465916e2b0c4d485630af61aa43328efd156d036600b80d888bb33744e744458d66192c35886870889113e4e78f2b13c111164f6801b13c1110e35486b30c4a18dc3258840887f1a9c3598cdf0c96165c32d834e81b30e4c6f98273087e2534221857f0d521a9c35886b319be1a1c32580d91e7621ac5868b191ee6006c59140d9929a238444988d311923dcc14c841511da1a742898497114e036427d430b86162c8a221c9e11306343c2b28f6d1b4a3c9c23383190bea27b221fc017072637cc13988b713523cec55b440f9a2a3cf2202c5630b8109ce00b84050a0609cc01f8393081e10fc699857519460c641238aa115ca064473a443f807e267c3e889b70aea064463b8ca2881f141401f88ad117a231444e88770aea16ac14d85131946160478585a106321aa435881c708ce3adc31b8687091a1d3468344058a0609cc01f83930a0a369c359864b0d5218dc3128405081e10fc4208f3b14bd10fe4db8d51131910d607482bd097e34e2207caa1133e3c5452844059b4e1acc32586a90c4a22b444e88771b5a403c7898d99017218521d5c44119dd09ce1c98503002e0eac00984ef04e610142b2840f083a34cc64e81f515fa3cdc460441d937632744df440f955e32745554405943e0fde64e8a2284e70e4c00b83c707ee0c9420082990a0a09cc144821303e233f4317862509763d22200c9b71e56) (ReplayFast.packedGroup 6 0x30ac5408f7b151d037e3d580d70a6614440e1855909e6131426184530af2037a097cee70a0e026c4df40d7852237cc06b81c31d8e0de4035851b025d05464ac8969129e05444ba415395d22c1c5828aff06ba2bca09ec9270a0e29aa097c2891be6035c226837900d604bc6bf881d0ab2005c18b8dd11f5208340d1811e821b11cc64040fb99f60bf455d40d789421314250837900d6035c2c3858d02a6089a06bc7ab0ab2085c6e88bfd01ad03de48f891d02a2248a06bc7ab042e14a41bc83fd196e156474181530a12130c1bd80f7038a09e40e1806b002e3ba41aa87b1041a035c0c2903f030e0434155811101f6054467d81fd07ae0ac208ccc6f160d04360c2811918d2074206bc10d02e6035c09e8c27046a096a0e8c24504b6074418f88a1113e0544452425b916222bc45d81511169091611a88b1117222ec79588b4846b0d3c32185e31a9a0742113c457084a0d5210bc4a12039054e00b87ab0a5e13cc2618451089637cc6fe836d00d61c3412280f706aa0a440a98316825f04bc1aa41b7847614c2001c3ed0005037e2ab81b701be0b720fec0fb02220aac0a88ead1aea26ba0f7c31f200a10c44d641c38b5617d428983fb1b8214bc2988e7908fe0ce20dac3c308e20d9c70340c98096018c1f585dc803f007c20683c718b2032201ec2fb0d322cea01cc40b03f9007e11d81bb042e007c2c28227019200f42c38c01024208ec0da822904e214cc20185af007220040c381f504360be40e187851dd607ba0e1c6ed1b521e1472e8e350ea2070a113cdc1075206d411d82350a6507be149832c803f06d4114823b003d03260da801703dd009628985ab1c920ba40fa805301920fcc0128227032a152c4a28ca2844f0994371847f0d16118466c80d8804b0ba402983f303ea144c6028227004a406a110ca4306c2028c527825b148e08841c4425b857e0d840518a4f112e290c1db86ab14961e3407a8a1517ea096c519436182720e342d78a1507060d821c6c1390f1a0e341b0c36112290e36681845c82ab0edc1ef8154871328a4519847307660544361837b0d0e38046824383912e0cc452780170512261c008838f038a207c50243618a0a3164523435d882a159c23983b302a23f0c35f86c10d86199433886871a7e10ec24780350d2e0e541c142218a120882001c0b504aa000a005c5e90ca210e41f6800b0c210bee34c82fa86b70f442c741e585ea07921a2c03f06850ca618c8c6a85fb2c945948b1d161e232c802825b8ace1fda0d5c1ab04b6315a177c46d0779037606e855682ab128426483b702a907962d78291065e1c3c0f242af9ed641241c4410181d219e4080423589ea13dc803410389460a4419b8e4b0206354a110c4a11d2d085647689ed01d22c8a0fec78b0a5d079e3628d9a83c30c7c2368101024635a20e7cb2501d223ba0dfc94f01d221b20d0ce931fde0dec1d68f068293068462a81c504a20924036821b029237e468341a18c4618a46c085ff1a0e052410d835a833b025c1d881e1090d06660498e3882570abc095407b871a01ec7354157855e07f40db81bf1be9054663f83b2829f10542b68c5e829716141ae412b839e38ba000ce111d2e201c2198cbb02fa0002094c3b1090d044e34985271d8903ce112813081c703bc0a640db867a1022067c84f03420bf205fc5ab0a26317465185a10306102203ac015025a03bc05f401d881a00740408289071e3fbc27b8532803b103400e4059876a0e1430340538b561fea014c6250c6e087a00ec081003a04740ce81990782411402c80130e820ec4200401d839600642578a350afe1acc32580290b0e38346788dab0a1209e402984ef003a036c1a780ce80a702042c38dab07d200642bc8e0d0a2a14246788a350afe1aa433286370782016408b807500ca014c3d8407583960d041e08081095e1f7427b87850469014e1bd81cb01020d042c5814f01c60f547f984ff1ce6119c10d84130b8e10ac7f140298396006451a857f0d5219dc3328637208a020400b8463095e014c00984ef0052046c6dc8ebf024201d425381410a223a5c10d850505de37ac1a2407580ea004c1dc84630af20fa41c283d5080204ac3e9817d0252079c213879d003a2f8c2e140298032118c01484a70a221aac74b8533076212043d880f302960f841d2836081e7118c0ab811306823fca014c3b900320f0425783e901e60edc1ea848103ce30446228505005103ce00b8151042a088430b8dda80a7006451a857f0d5219dc3328637208a020400b84630782016408d8db91d7e048407984a70282144474b821b00a6141419440f3810201d42318f8303960ee4257857907d20e141ea8401025604a43e980f3084e39cc3c28be488031e2c24343e997f6181a02ccc13198e02dc02c85d30cc2101c1f483e507c633246618cc50a220fe21e3c46300f63bda1dcc46300f63bd21c9c223071d05460f781b50d71038e25685530aa201ec0a7815101c605fa0cdc473033504c62308fd502610d8627484fa80a7160435486770cca0204231850511fe241447c805311f90ca66f582ef9242248c49480531239087e6d08c7b18f107fe282891c8397124c04041018246175a07ac5af061a1172070c34301ea1aea040c0170101034661d84dd1899033e00c8dab15bd020606780d109660202068c0810802)) (q (ReplayFast.packedGroup 6 0x34e212eca651be620ca12dc03f0f463cf46d38a8f193a2a4a127c50718b22992124c4c10a060dec7b18a64848b3ce46f9423998e629f211bca8d106e007454840d181a2314a11ac4390cb908a62b38e88836f06dc0fd4227a03e1c5a112c92712ea0c7c49c42218ad2105462d4217844228f20aac19320ee1252018c1231a6a06446f28ddf08d611bc1a88353063a08e401840c382aa030a103c31f01c1036e25185ab0a6a036c73b4023894641bc19e802281f740f407d82ec83df105c191415b88c60c5403f815b049d01360f78b19009a3f744a541ef963a07b400e850315c907b658e81ed156a29c40f7850903fa144c58f41fd863e0d120f7cb1d03da2ad4538804d12961fcc0f78b1f0aea005c4e081fd1632140c2518ae5051202fa0fec1fb043637cc0e28d990c4641bc6c0820683df00fc5388da3063e054c0b283451b4e1acc325834f0fda01341f887f1104d07b6538804d129607b41858b1a83db2c742b0803f0afa1aa40f686370c4a01344a5829b1b32071423a821b06060c64156404d8a0a2c64250804c83db005c4e0404d8a0e1fe45724035806a35b432a86590372174c026901282c709fc0b1861c83b3319c24041d1888239e20e7cb910b1d033e03f8e6b025a0edc74b8e4709fa15442a985450a96088c21980cf04f609420adc15b04363c820e1c3151b4e368c18f86a90d66061c31b864b0dae0d3c13c81211b660e3a0dfcda10c46360414d8315049e004410d827906123c0c09081870dad06ce18d817282a700fc35d412d825a109421940f3862a0944124807901e5054606184a1100e089470e8391084504be209845b1ec9033e2318fef0daa1152065cc5905c63702010ca9b16ba054c0a8846116a22c9420b80cf15ba04bc5b4801713de00840658a4b063605cc582850316c6144c59e8e1508d20f147104151819e2b740978b69002e27bc01081530196292c18d8173160a0c5474d815082a7033c56e80cb14960c6c00b89ef11de2d740c883510c8a18940a941ad84f2086c027417382e603946d086230c4a360432285e51a0d05ce231807f062a37ec0ad81870359032e0d9812f16d205cc19e833b0aea00840978b6910a216ac28983310b422c142818b631c2a0fec06541b382e60c640978b690aea033c56e88ef0b56144c5ae85a1032234b20b9c12f1c5a2da208cc6451a8100864b8811912e221340978b6910a20abc010871904520872097c173025d068e23b825c82e7068c6cc862502e5068e0678add063e068c683863702e719140b98b5c8347071410d823312e2068c58285030365068e159824f034505ce0678add1b5a354447781bf1a3e071411b8971062a05cc58285031be62d8a0dfc0cf15ba36b413c82b3043608c44b8831502e6092471b8b05019e2b7418f89ef0c4618946c086451a0e36b4118850312e206ce7ee8b628347033c56e89ef11de073c3da819116b905ce8078dad030e09e436b80110242345a067ca9b02e63f7424988ef164a068c5a8812302e6033c5258b5d09222da400b85ad13de0dc43d28c78834705cc5b1885101ea1cb20b9c12f164a05cc47780cf14960a6459e82bb05663f3c5b18185838a37ca0b9c971109a118c4b890430231033e067819f05ee0c3c6b041518a062d8a067c151160a033c2838970819f2a6c00b89ef0536054417b80cf18d6086c18c83030c7234340a9c1cf1b41054600b8a9b13de05445a88b25039e353a0a8c15110a203d20a8c0f71c6104be00b89ee823314145b1411185b2185a07dc01701f604444f682f9003a1f42088c2091be503ee00b82ff041203ec6f9803f022227a400e83fe8223005c6f98935007e13bc4c18325089d03ee00b82ff0416082417c855f0afa1a9c31681f101f626144d5906d133103ee6f9855f0afa1a9c31681f101f626a44c1906d132d03ee0f8855f0afa1abc3478617003a0b44284902b04920dd207bc71303c9037e0df890281bb007c26240d780ea35ca042c56b05a63f8469340758cca189421a406b863e13bc6d18f130a0a0d0c35d8d450172059416b40418c9618ac31e8840804f1eac1bc8027077e37046f983fd05c608ec299402786f21eac0e1806b0ab212bc06b85330a6e33c46a9850907fa13cc27b858509861314288837b0082071406f81b31a4208242118027059a1c2c00b8ee901ba15740428075024203da06fc1c30f56035c6a985330a120de429b84f30986144426281c519e2010407d806b01be05441bd85851dd2074c1aa842300ea115c23381110232171c2cd86bf0c4a04f46cc86f3130e220c64389e482330464097850712ea367448b412f8a0e2412088c1110eb604bc44d4151898a130c02081ed0af21e4207dc1c30f56035c29b8cf11aa614cc28483fd09e613dc261851101be1314020806b06f21c2c2c281d9059a131402081c506f602142a68d9e810b156425784570aae119c65d80b10aba03ec0ac8fdd010903ee3b981510b8e03ea0a8c1510a0e054a07bc0f701f7068c07d8185057903de07b81d103de26b44f28d47110503de0b980f70279037e06b87bb01bd07be671863f063e284c4d141d1931e266c15c899082e730ac0f78d8281ef03dc16685c70a0e05cc5328a5f06ba29820d1c9050a0e26fa0c2cd7901f63fc46cc89d5098e27ca07dc6290c5619a4359857f01f62d020b9ca2f007e) (q (ReplayFast.packedGroup 6 0x1edc1fb879685fb026c3b583f70e790bee04d81cb0c6e017c03082e30e66141418382f706521c02171c6370bf6017c02e8ed905c50a4e354801704890a1676d8758848b19dc31b805f00c60a0c1228ed905f5091633b86370f363b6414141458ab21aa433b85fb00be018c02e8245028a16bc11b80170e660a1436887b7088e1e7c6848f30850b005c3998df3033b1c1c33b862500be018c0e282b70a0e14fc3cb84491f760edc3cf4145802e1aa412285590602026c35486371db208742d786a71a2219dc2fd805f00c60174030876b0abe111c3a58d090db20514183818706320c8417b870106b2052c3a38507050a11cc39e819d10960a4a122c6370c4a017c0308017048a3b644ab872e848b005c122873285f7377c3cf428380be018c1414245848a1dc2171c1470db50a0e3a18ddf0e95061604d82e3030a1f2404a8017030a1f24141809a819f033c1db85270fb90a0e1cb86f5081e0a0a171c2fb0d52005c39c809b1b3a0b8a17dc637002e0a0a171c581007e1dd216ec0170e010b5676c877085071ce476c879284fb005c3b540f3802e008a04dc0f301361bea079c7b301e61f5400b876305aa1c9402f80611db209f4780863701ca071432287d90fc6140c14142d580be018400b87630f663c040e281c9050737cc42141e78306092a07ac63d03cd03ce3d9806300be03d441187fd1bbe19f431e8ed901e509f670b8ed881a31bd402e806101a209f461a8c3709ee134c61e40d18dea096c02e8061188213dc068427d80ba135426b8c4f09ee18ea12dc06300ba312c61c40f584b6210c282872501ea140c3f1425b81360a0c37d409b813603ce00b876281371ff402f805d028e17e46c08ed90f6502560e5809501363dfc7c086a9003a072c2818aa1140e10542638a51096a30c2076c0171341026e0e58095003a140c5514095803a025400984ef0a06026c5718af11432005c64e89b315ea096c530409b99ba1a9c66f86a90cca189400e809b097212ec67d8d99002e26c204dc01d09de004c4fb823714d23dcc64e8a6c812b140c00b801d0a0a160435486a70d621acc31686870c96026c076821d1f0e25ec4c6827d0f5e02544dd40ed81da00742c086a90cca12bc50b8a1906ee192467d40ed803a160435486a70c5a1ac434386b30c9603cc04083150cca18dc31282991e9207143698a5f01da2982079c01d0a0a2504485891b0aca1ebc13e85d520d903b61ce8cfa813700742c086a90d66192c28286a719be0b740408315146a18dc312801d03960b5404d83430d76379c1a7850908ce061c05c82791c8e03cc07689cb1fb21a8c78942d5944626fc53682d51e910b764a4894112163dcc49f427d8c6e0c6c8368cd702aa09f41a741318a12119c0c382791c8e03ce18a846101e6147c09842d988061ec4133422f818e0a4419b822f02050b5e4618aad03222bfa168c503169908be009806500d2019c42c822f0e110afe6da8362837b3f040de8b40857b239c23982bc84d7260c0748892818b031413542bd88d2237a15dcd99046d05468298150857334e40728055038a1dba158c53b055f00fc2be42ad807e1602155cd0d04890a4e1db81d91c2109ee2b1857b0d621a1c70f8f7b08e63194286850b1f661232138c66b0cca180434183cc84cb372468e425d8aca3e4207acc6101e9096e27784a8820b15ac08242518ad2105418f8c1f04830fbc35f84b51c4d08f601f8da6847718dc2de41b7836e37ca10ec023003e048e17f80c680e3199433b81ee8047008c4f1821d04762794038803f024501c625385111d2e01c2091c02313c608744f284a70a223a5c4eb81410436007c11b89a713ce18fc0e18da710fa1aa40918637060d08ee10e802313c6007c40289e1003a279210ec9b7003e008c4f18805047506ae64482368047008c00f89e509de0872011c4cb134e007c115874f0046279c2b389e51e3a1aa435386b30c6e337c316864b047a260478c8edd0a1608dc8078dad19ae41b40b280b9035508f6265802313ca3c74359864b0d4e337c4f38567134e007c115874f0ea618fc1a28d431bce0d3c285850d069108ee28189e08047007c01189b70a0608767ee89e081870a5c2ab402393ca15842be86a90d1a007c3aa80c320a60c54231807f13c20a241288499003a071401140c3934e27942b0801f0eaa15f4359864b04b627842508513043a030c11d823d09f2090424284c884b70204127c5750946328c7ad80be8047128c2ba84c106f6144c65180bf00460cf41d886de803f279447f825d04b6027c00f40c381860dec4e684c70099007e00f825b11fe0c5c127823b8ab216ac289821d1d3638541ad83d304ce08ec264401f84b623fc28289e1043a007c6f9425b91fe097412d8dc084bb14144f0425b91fe093c1bd89e70abe096c6ac903884b70edc7dd8df2849f141c4db42498656190211cc5590942037468480ca846f08e411b8df303be093c49142399522013400b8995007e08e4546850504b6248c354868d0c4a097403a81c5114a0adc29e8248847308e402687a3193a39a4549837b057229f211cc239124614141278a8c847300fc54785610afa1aa433286250d1a013400b899504ba071415e82b701d214f44528249151a08e46e0425d802e2654026825d182a1034546826500ea2292132c6650c4a015474980e506f6) (ReplayFast.packedGroup 6 0x18c59082450989018e2c8808b057a0ac400c8f650ae600842ba855d0a96017c41f82d5093a126c289819509f2185c1d683f91e1a03ac073818b1bae018a16acb0108d20a647d28c5f1bee375215ec2b100323d942b980210aba013457f82bd09320b3e02f8b58857b0a6462f837b06fe37045ac42bb8a96153474b859d1c210ac600b82b100be27aa158c017059e3ef2132c8e504ca2d1a065c0dd0195018e3d68062855f0af447382ef11ad0aae1a080271f750a0e2848cf881570a0c36e80aa83d705b40f542958ace0cfc788429385760872142c03f1aba087423689a503fa264a018c2ad0d66192c35886870d5219dc33286250bf601c47f88285043a26bc4ce88850ece00c475d42859b32361a134c257028d084678c8edd07e20c9414c864b0c5617141a783511e9233f405c816504210996074826481db0a1455b80ed04d2005c4d081c9125a0a243de8abb012a128c2ba8503017e2a82142c05f04d309a44968f590942130c1c58507154109a60268abd04d211cc5584269957609a455c8abd0ace01341448ab11426340428484030a6503b60768095157503b655d82ad0d5218945298d9901d909a63558511157609a455b8e69203e14cc1e788050f7109a61cb809481570a0c2d580ab0ec214c413485a2850716ac28e82df1cf509b6136891c84fb297c123889c84f720545ad426183fe29ca12dc8310e3509160ef894f0a0e3164574424183be253c2838ae8800f001c13d4163800e058a035c00700d508f60038602845f001c7b44047800e011a108c0070d4107ae00385ec83af001c2ec41b7800e16e2007c007001d067600385b48317001c2d8408d800e02320c2c0070bb5056e00385dc82a3001c1304147800e35ea0a2c13b01a5040e5b388eb16b2124454b40f586560a842b5841508e609046cd40d181ea341a045c071004a022c5a680191ba5022e393808b05d1009604f8019059e0092061c5031549028e5898f3b11b5026e0ad86350fb1022e2508dc10ff239e2043c50513b101c60388b4f010e258c2838c5915f1021e0388fdd169d01c658b8b5500e2140c57c4071810e005c0384087803a00fc5a4850512c6160418a807f0d5237fc34686250cca14e429f808713be0ae425f8d7c810f39bc00e4071962e237c4ef80e91e1e2d52031cc0b183a1374611406191862bcc57481c114d5017e28985ab036d0176072815a80b701c40d086831c0100ee2af818b08f23db2003c09b00b61aa4156809b00760174003805b0d521edc322805f069e0c642d585130c6606dc37a8f3d0f4d017e13c81f4800f00ec030805f0d2a09e400381f504f9001e030803b00be335c31c8d0d01361a5402d86a90aca18bc8368087000e022c0318f3d1e961af2031c0610076017c66b863905561a5413c81f51091017e00b872f00c2017c78081c51be6018c3c185030eed017604d872100b7005c02d81c500ba18dc17e405b80b6026c05186370c4a00ec02f81028147030c157405d81a237cc02e8637030a140c051405d80ba0912068c01701a20514283819c81a307146f980d10a0608420a2c05b0c4a026c3808f49056e0ac438141038206359c76c829482071ccc7a48770818718dc312805f00c214ec18482b70e65018e04d801d0f05016e31b81450d4e337c061819d00b618dc081867700ba018c00b828280c70acc122405d8c6e026c031805d076e005c142814705c6007403f803f18a1051e31b803b00be01843998e251ace0c1c3b5872f063238b202dc19d0c6e016c081c01701471cf476c879680b7018c02f86771bbe17ec02e905300b6040c0a386e880b7414c04d801700b6054405182e30ed506760688df30c6e005c62c873d1db20672068c0d10a0a0b7431b81d681a319dc31b803b00be018c03087f50fb6377c40b80a901a22122061c503018607aa108c5070e3907ae31b8507002e1c040ebced90e0d030e31b8185038a030a0c2cdf3002e0a12061c6370c4a030c00b81851e920b520c2c637007601843978cd70e65030e0c280170cee18dc01d805b00be01843ac82830ab212840f581d708461ccc712876b061215d40614185830a017c31b86250bf601741598ed9028e0adc14b828500b607ac0eb82450db60e841c341858c6e051600b82fc8207005c3a540d19c4a1e9a01dc0d1030a051404d805f00c200ec0e5823d06021edc780827c807700ec068805f00c2005c3ac8f010f4d034601d809b030a040c0e580d1013e2122068c1850076034400b82450d7e040c04d81cb102e388c28486cd105d040e108809b028a08f401f803b030a040c4244211838a061404d814504220a4a01dc0d1030a026c6aa8e231fba37cc117803f1b820c9c24283a300761bd42ca825a845f061402d81e5045d0a5600b872e85273cf437a422f828a026c0c28291064e07d47e540d1830a3ec40684103883e39b437a40d1828a061404d80d1007e08f41178103052637ca117c50505ea08bc06387288207016c42482f5020503460a281850136072c0688cdb0f0503462d78559052a37cc6848f431fba355471181d31b82128419383a309ca165406842938b5e017c031805d0ab20a546848f4318a2311c6178027089a0d320a2c1850d52051414980170c6e0a1417d82fd8f363b643a142fb8136072c31b8301007e16bc17d8d090a8e151428182fd1db2)))) (q (q (ReplayFast.packedGroup 6 0x11619282cd010214cc0228f2b1dca2cda022cee516ad00de1668081002e21fc79480f2805b3f1467a8646804b0b34192856501020094016801710fe00bc0f884d51d1225ac13c8035838a084a017c3251f1617146ca402581020c942b2857d0d761aa435386b30c4a337c325802f1ece11b446d8445004a005c43f402f8aca15f4359864b064a0d0c285850d11c2396c1a7818f031220ac2b2857d0d5218940798f75028d00b601580d9038a3c9c6ce819101e500ae206881a80273e2c258862f0a1208ea005c01304520d3c26a800a8027157c13c801304a600ac2588c33010a0fc405c8165028d00ae0f884d50426071478840139a0e347c31c81c50c623e34109400b8c8e18c47c5400599fe1b8424a40038a8600ac65185490b1600ac01b800307ea001402b85430b06409c058818106be0bb4005801316f900ae00180570b060dbc2984005800600dc015800502fa409a002c0370822015c2c1802f000a214c2984005805e00145b7802b00ae2de400185430a92162c2c18183030205dc5be8b7106be002c17382090a6213dc0168b72805f00ac01b800307ea16242a381d8805715143988c9d059200aa016c1a916ed00ae2a2802c800b000c2a2800500561bc464e802d8c2e0652015c005006e004e00183f500ae162c2c19027090202c4406817d08820d7c0058bbb175a00ac5c4811b0399002e2ac81c6800b00dc208800307ea015c2c485430a92162c2c18203040214c4002800b049606040bb904f057e000c0be818100ae160c2988509059a10342018467075200b4009803f17a62e9c5d980b50d49004e2ac8013091a1a0466f8ca11389004e2ac8e608017162400183f50822015c2c18531000a150c2a485470156060417c82e6800b167c13b81e68007024c0418045006e015c2c18411074e0ea4298800317a22f9c5f58bef016a00bc1b280af002617242e585d10b9a17a4310851100162e9408d811d171e2efc066800502c209fc82e819d059a2f8c2b88437034a0a8c13b8205191a2f1c0bd8255035e2ec40648dd50055002e02b8bd1012e2f8c13f8115177d000e02b85830a620ea41d381170236047405280b5006a138c00985cf0ba21884288800317462e2c5de827f17c209dc646817b028a2eba001c4e30ba218842e685c9016a01141f6800300162e5c5c9816504fe30fc5cf8111173100d62c4858b0b062fb45f48ba7006a073a052c057179a2f3c5cd8b87006b0fb421c8034812f0b6c72086128127020c01b809317ba025c5dc841100ae2f2c0228583074e14c45ef8bd900260fb4309816317a9025e08a809397ba2e7401b809308720e9c5ec4093806e020c1d383a917b238ec5eb4083970602b45b6816d006e0e9c1d48b8116fe10e41f68d6d0caa06e4809839916d500de02b8780805b00b45bf803716e500b6017802d1789015e3a480570b0600e605380970071015e3d882910b12150c2a48547014a015c17c810b026a2f7c173803f03060dcc0af8bdc80af0a44069820b041a015c031834080af16242ac858b0ab6024c02b8063146a02542bf86a90d4e1acc31286370c5a192c0598be31aae05f459189ed1b72020a059c5590ebd015e04985430b06059c06285a5030205f40b8805716e62e545da816b1781015e02b8b6d16de05a45ba4057805a015c2e48d6b01662e9c5cb825f034e07dc6b181f902ea2e8c26584bd0d6e2e82059c02d00ae17246b5861b176e2f245d480b30d4a12ec0bac559152e0c6c56c417196fa2f945dd8bc31b76174434884bb09e1059e2ac816702ee05f4240872308822df45f28bbb175a2f0c01584bb0c9d059e3918be28127024c05285890ab2150c2c1854708ce16940b384570cda05c40ba872317ca2eec5e184bb011d05d670880d882cf15640b340d38522150c2c180d302ea03140e640d38522034c03181cd8ab2071c5ea416782be025401e40d3812602941e5818301a60e9c1d48b7b173a2f745ec8bd707da08d2069c18302f616242a384570ab62dec5dc8b9d17ba2eac5ed80b31b76122c2e485cf043a01342f480d319aa059c09c8ef904c9071e39180950ebd016e236805a8137039404d41a388da105c1f741299b46061c094406b8abe0ab43538cdf0d52189401f8d991d223c4c0fe806b038e068a05ec257017a075a029cf0f00a610a415c418b882e11b41a3414f85020e4a094c31f043d041e10e8d0f1ed9020e0408f3b1e1e020c0bc8893116e00cc00640839a4a25da031c019041d0186291812880a700fc78f400d8f5e00340e6906c804b036479c88928033009400c82bb00a615d4510850300be291a029c053059e014c59a804d05620a642b980210932020c0a7405380a6152c574850316420904262405380c60ac414c854b00a6130c262837b038a1e2467d405380a60ac400c854b0a9a144c0ca84f907763ea40fa86e3020e140c030405380c60ac400c854b0a2613e41dd81950aea15cc2a682751f5207d40298ad90dc6100c75c810711d5018e579805f0df900661588573004215d42ae854b1eca00640318b0f14660a640c58c5f0932017c59c418b95e60dec1bf84c31671018e00c8f650aea018c5148a43147a2884122842b0cc619d40c58cd2848b0dec1bf8dc1148d018e00c80631ba615742b9802105623d9415e806309320a642348dd503170eb417440638a96) (q (ReplayFast.packedGroup 6 0x15c00b89eb15b221146518049152e0c640c180a10536086c1118303191a18dc08c8266811f0064590809f16b2015c580801713d62b640c880e90092119c13882c280af015c043c08911d6005c4f58b2101d22ce40c68a9680af002404f801713d62a5c02b88eb011e050c5904057952e002404f801713d62b6404380571641021e0048b59108a2c8400c8417194601240c18467010e36fc1d683fb05b2383a043c0191946021c131861e81270d2c5b38089152e2ce45ac808f0c09022604b8b670b56022418a8092812f2ce40528ad9002e27ac5ac8eff0146366c2398a470d7e0a643398637030e2a5c04b8304814b118404d40a396b23bfc59c8d9b0d8a192c35f86371cde27ac1a8818703262a5c2f7809700122ce420d8b591b361afc33b847319a22d6459c8d9b0d861a1c35f866508e61644590864f01d610ac0da848c81170c3c37684630115026e187808a812f2a5c3128da11b3211840728121120e25b431b829b04663fac5b3809381521bb2046c01713d5015e02b81c51b32188c31486750cd207ba01ac035158e024c561808d002e268c0318ac90a0a369c49786a90c4a18dc2818aa314aa01766cc8da1038a0172049cfdd125e141c62c8aa2806b22c400b89a3006a2b1a046c03f0129000e00181568117000c702408980063a0a043c0030a8102160018cea80e3000c2c7405388be0022025c10f029501262898eb4808f010c35386b319be18b401940458ebe366a019cea31b3a00cc14c85650092192c7938ca7064a355c72282111f8a33f41f8825902ca13640f980b902b6011c6a4400d80c61d7c02186a90d4e1acc31286370c5a192c0bc8f2f00660ad40068a4909d62802006c351069e02e4031856504ba3e2c024816104aa00345398a9900a6329c6ab83f10479010e69b871e8037117c1db809108b205ec1ab400b82b240dc12640098116006c025800b045601c45a1801b00860114004800b045601c40258acd14720c947958b2a80a70a641928f2b1e1e39147938ca71aae039c0c983f103d5002e025800b15123f74029400b80a6012c043800b1fba0212043c04b008a3f7456640538096006c038895c80170c7c021855f0036002c7ec8f131a8a004e0e281ac80170024025800b1fba28e2005c01300a6010c18f829b00963f74409800a80a7012c4af8fdd1695004e18f829b0096010c00484cb0282086c7f58d1f0c7a18dc0e286c50c8a37cc748860d1b5a403c51c83f102ca08bc009404b80120254021400980860ab4359864b0d4e337c357868f0d5218dc01f82cd0abe011400d813900a6021c49887151242368c6d681fd1d22059412c80b907e2012c0c28c570be600240d881272051021e02182ad00a6006c03885050d5218940228acd002e2a244ec80559b320a6c01b405380aa3f740438a89002e010c15686a90cca1894346803f0036264c11b805314dd021e02a8fdd1cbe2a2202acfdd00aa005c043404b863e3fac183853d054e0a9409385f71ade19fc0a8808d0a1e012c270405580360c5402182ad0d5218946cc8da1038a039402a80450086006c04480c31599022615686a90c6e189401f855f063e04a42c2843e810f3f74021803f008a006c4ec89a503863eda042c01713b1020e2d78238808b124c00d404380862bdc02282d080e312840654043808631645a640438006006c2318e951516010c567831f003614144b08173002e277202bc09b037d010e038801b066201c44b0805f03a900de359864b0d5218dc8078dad0bfa3faa00dc037002e006c4d288b3159e00d679d80ec8037006c5a388d9002e087479d804c8037006c54580350036228c79d8a6e806b006c00b89928037005c021887b13ba064402b8035055a00fc35886b31b461a1c325801b00e1015e00b805f00e2368c082803f12fd010e14d8057038a366431486250d0e191404188dd03223544313807106320c6c51e81330085020e6cc862b0d660ab401a805f185601c202bc0831b3218ac3598057055a37cc01a4057810636643128645053623740c88d510c4e01c418c831b00ae328a041c08311ba06440438b4d03922584042828903222094038850315ee144c13380db080628f418d8088810f2374043805f00e1021e0c880858c0a2cba041c0d9182a00d404186e711b61414031806b00e1020e15686b30c961ac434384431a6a348c139807080af15d451e403780ae00dc40881e480af00dc02b82ad0d52189404f8071002e02144e5808316110216042803700ae0ab43588687013e01c401f81531aba0c642848c84810b021402b809f00e200dc00b8087012617844a9815301fe0c640c385b6812700dc02b82ad0d621a1c3548637013e01c401f85051512236c595829b1a963f6470f813b04660c22043c08711f9021607b803681071644157847320ae29ea02bc057006e005c4ee88dd15160a2c18682f718d6213c18c8187162a03a40a44057806e3ee407b8b4c806f00dc02b8b4d0a0a25842d78de880af00dc01ac0350102028a01bc037008b31647ee8bf0806f00d462c80d9038a3f746ce8a1a806b005c4ee808113b2316400b8fdd11fa141c4da402f802e0b34040802f116e26a46cb80ec805f018c012c017004a1aa466d4025804a0b3404089ed0c4a085468e402d802e27b2012c025005a09e401b802f03e20114284803512d5) (ReplayFast.packedGroup 6 0x10341e082ad0d5219dc332803f00c6000417c801d1826331c1f48cc5016e0dec1f183af083210aa011c0070006018c016802309260092016c0010999008e156801f00450096000828c8047000472e401f8d52189402a40078006018c00b800100ae021c00780e90a0e1bbc47088bf003e0e5c47480070045007e00b800100a209aa007cf0f00070124016800f0002009400b890110fe1d5c69b850713723ec44d48003003d0096000800f002e009409189a8804b08ac00b8001001e1d5c024887f005a157c031834b004a260c01f82ad0d621acc343864b043a343c0838155007611dc1a982691ce901467d8802e801f3f740248c5901b2074c016855f1a6e1a9c66f800e805b018c000802d0942005c4e484c306f6131c4ea40498926005c03180010092265c7ee8005055a1a9c66f805100bf157c6f98f6b1fba31640074051802e2672024c01700c60004024802d1fba24142838c59137d012600b821d0272012407680bb1345012600b821d00020c7c7958ced1b1e119c004883b1faa1d144e7403180fe021418a80ce800f00fc003402391a603a4586401d875a0edc004803d0595004670f8aee801f3eec01383190c3e20e42cb40058942017c3fc80888003000404a40038d66192c3588687032234d4755835106a60f9c0b780bc8003005c15686a9003a071400886250002140c001899f1b322942001c001003a071415686a90a06018c3128003137e36645364003803a008c25780050fd6000a002c001003a071428182ad0d66192c3548625052600144c68d5110ed001615686a90c4a00fc6cc827c8007157c01f82ad0d52071428186b30c961ac434386770cca18940008003062a0a4c0aa80311b320adc1cd84ed0f2a0a5c14f829d07020df4072800f036e19846b78005024a061c00484610742324c0ae851f0fca090c5184031855a1acc325898d1b1e33b46d681fd201e04c40044023803a07140008503055a1aa431289b11b32297a00ec0490005004600182f5018d0006001802300ee019400880010566007415686a90c4a00fc206806107360dec682806900ce0adc29f800900c60ab43538cdf0d5219dc312829300621b3428482c500a101a611f828b00c6002415982ad0d4e337c35486770c4a0a4c01886cd056e142429f82c509f9018600180610039019e764832f0f1501860e2804985120be410c40238046000c2c287688047103400187a1003a00fc15686a9000210341f0837b0736071478d8002803703e4160806f20c2391a000c01b002e0074001812b00220a241cb804900c2008c03e83b708be0304211843308aa00046bf8d3b0a9603ea011c003003a0a2400b801b0092008c030c4a30aea02fa011c01b002e0044004801d00060a2415686a90cee008c03082850a12305a030c885133a30844ea4049855a1a9c66f806700d239243b687350e7630b41784011800601fc042831508c600740958017095e053c0cb8e6701c60a240088925010a044c0ee401b803a000c18682871c9a0bd42d78d93066a0ccc204828f0f163d52001c003013e072c15686a719be16bc030801705221414024801f065e140c47b831100120aa400d40498006072c156806105220bd400b85af0d621a1c3538cdf007e01d4038806b0622002422f83b701c20c6402483590a12061c74c849508ce100c0cc809080eb000c0e582ad0d52189472c8d99038a124c06c4071861e118c03840618a0a005c00181cb05ea0a4415686a90c4a027c48289291b32013e0e282188007005c0018081055a1aa4332862501161414027806110be10d44794061800602040458505055a1aa4031804f0c4a0184437905712090186001808101161414156804f0d66192c03088f51aa2216a030c00301020ab435486250a0a0a6c6cc8075006e2182001c06300061414163800303c60254156808d011e0e7a001c505012a0ab4359864b012601840018929049e2462030ce490e55000e0498505012a000c49d85ab0a26128c73b8061067a076a001c4af012a14140498097055a1acc325808d0cee093c04c80a100120edc3558973002e12642b0812d0a0a0ab4353890506d2104c001807b02fd0286737890505360e5c4b98c9f082e254204cc3c1007e15342a585770002256c4b9800908fa32a466986cb03260f941ca83ae812f0ab4359864b1266096c127827a8127141404a82ad0d66192c3588687011a19dc332840d0126025c49981fd1b5a14247a64097855a1ac43438093007e025c0048d8f031603b204bcd05040e00d41bd84c701d9024e2828237123a062c0048d0506f609b2047c625095e0a6c6cc8037027d023635482ad0129022e040801700d502261558df2810f32fc4f6406b8a0a0ab435486650c4a08740f6843510cd015e1708868809f03b403188f90e22254403581fe80832b440d58b5a80332d640438009009e2c8454b808d00822b6400c8b670202022c475404f810e00245ac801916ce2ce42398a9700822b640278a47049232c408181210d86067c4048687164203c4580404f810e00245ac8b2100822b6417b8a97011a00645b3810111d6067c4274049876e3a5c27e81bb05c90106046801901260d2c5b38a9701320a6c59c896f0ad232042cc82790d7e1b143128637008236647f588eb038a086c116804f12d9006602b86ed011e23ac0448019013e))) (q (ReplayFast.packedGroup 6 0x20400f800d094a37cc70a8d5f01de090c28a85170299001620b880500320082001c063000631640008505005a010c0248011008e11cc07a8023000a118c04d8045013e09445c2829b01ca38ac0074005805a00447d8804500ae1812001c123000600fc002801d00f200fc2b48073005608dc05281911a5e02b4698808f0156003a002c02b081a3fbc11b81a10071000e62c80010016002404880330036001402e8015000e03d4001401b881a118c042807f029e0c4c02c8e6700360532019c0090016048c62c800f006600dc01a807b0366001a01bc091000202c4002805d01ea0052019c0ed009606cc00140098246002c047840d18b200040048037009a03b4019843d009500de0518415007a00dc15080530076139a029c03900aa1aac1bd826f004100f62f58039014e015435582a106f6008424c822101d2013a004c123011e028c62c800100fa00f401a807700f607841508053007201a4355806d00420bac24c8121012a002423383ee8017048c206800b00fa021c01e803500ee016c0448007001e0784179838500a9016e7f7805b0071002e091809d009a00cc076808d0c0a307c086818703221afc13c8003012218dc231807f001502760918c590002027404880af001e0a6c058805d002a007c23982508163065c2068463010a01fc0a780590f9a399c07181dc815f048c737905f00ba005400f80e51e4902760e0804e8117347c1188ae0811301dc03c800700fa00f4660803480eb077c000406980a60f7202ac05300720f62012c07101d2017a006c063001a140c00084a108c600c42c284c5098600940e88ee91f750036231803102721614017807100ca0184020831f002e003414d80550002024c14487170042159c24c81a280ab118c017831f006201c420b80610b0a0064113802080a3140c28380011fba011a027c017001d00ee045803b08d200f2004c459001100e61db8008806311840044025813a00e2007c0250246003c28380690a0a3164000402580aa003410e819100c60094028860500e90036006808900c6009405780010a0a140c007806900620874004805b009d02be2508c5900d2141c774800e815b03a469840ab81ca417a02bc05703220112054c50300cd028603280a101ae017a009c08f008201a40308065005e019c03784731f3e043400980d08033159c6ee8e3d0d7d00060008018814f000410b40a580024022051c0010379028600082d6813f000411240998002037a04bc001027900860008020812b0004097409380021bb2048c0011a05023e0008722811b0004802408b80023dc2044c0010ec9021e000880a810300043eb407d80022c3a03dc001146501e60008a8280ef000459a40758002274a039c00114b901c60008ae880df0004510406b8002251a034c0011379019e0008af280cb0004556406180022bfa02fc0011185017600088e480af00044364055800226b2028c0011335013e00089c68097000451440498002253a023c00112d101160008938808700044ba404180022c1a01fc001153d00f60008b40807700045b040378002293a019c001165100be0008a6a805b0004493402b800229da012c00113e5008e0008914803f000445c401d800222a200ac00111e100460008958801f0004481400d8002220a003c00111a9001600088968007232c000c0051fba001c002800300c600040068315002a0ab435486250c6e003c072801100fe37ec02e8187033e010437c8a7e8023001c00a82ad0d52199431282f9000a000c008842b0a7e008c15b4011802a001c006800f01ca0be4002831500c60004008811f0212042c721813700f201cc00f8b030792007200fc005002a001c00780e500220be408f8001004a03f4214803f003e0f240cd8aee803f001400a801f004b0ab4354862505f2005c14980238512013a00fc00d002a0ab4358868700060004246847314fe124c00f8034803b0ab43588687000a018c0008b5b091a04ac3c5836b0079004600a800d055a1ac43438063030e067c00882ad0d621a1c031800107921254020401180022c0c0088afa802b001c0068015003a0714001806300023c3c02182b50d521a9c359863719be18b43258023005600cc0128ad08057001418a8063000224da012c00300c6000402280331585008e03180011422292401b8a00803b000c03180011b3a29246158a00802b124c006c00d02460012006c007000600040068015055a007445b801f114d007601f824700050056017800300022552006c00300c600043d44007800a048c0028fdd00022adc026800700c600040028fdd16460ab43538cdf161a307c539400780c600040028fdd1646000c0238a24800b001c0028df3038a36740014005800a003415686a90cca18940038003002a071415b853f1c1210aa00acdf3000d0036031800d12a2001c2838c5915d5003600382ad0d4e337c02f4005800e0014486850718b2285a002c00d000e020c002400d800e000c79d885d0a0e31644454007800e00040068ab700c62c8c00a8a2500560f6a00ac2ad000e00040068ab700c62c8c001801f04c100360038fb107b5001e007801d000e039400a80230272000c03180010ebe00342164015833e0bfc08f80d51032005402540238002018c02186a70c5a337c359800316b628fc019849315a1007600383970046) (q (ReplayFast.packedGroup 4 0x24c2508063008201ac00b800f000a020c262809700ca07140454005800600040498017001e009403884a11be63d7426140018006002c002800300c6001c0048df30001002600380050006018c0ef80018002140c0388041009e0c7c09c81230141001e0918003000d00160918003000a001e0038064800b00340018063000a37cc000850300e20104037805f00c2019c239825105360062002c00d0122000c03181c5000a017c00a85030012000400784a1100a347c14a8020800b001400180630062004c020806f00c2019c18f8c1f1bda1afc0c38029003339bc00740138a0601d2006c017059a000c03181231fba0004281801300bd00160918003000a002e003802e800b000c03180050082001e2818fdd000100160018007082e001403182cd068215ac19582a1001632bc2cb847b0032086c33786390c621a2416984d9004220140064019865615ac2cb8509195e11ec0fd800d81520002005c56b06560a8435f86c10c6e30c4318866f092e0b4c10d814109fe00841d584d109b63332003c00300e2023428180090002003c4028df3009a00840e2900d1bb90016001800500a20182002c005001e001c004c503000207a46f9400780ca01bc0f08e6f00bd0016236829b000a0004281806504a2019a002c1010122001418c831f004e) (ReplayFast.packedGroup 1 0x1700020014283800300c6024c007800701320124016818d0021001e02184a101060374262802d008a05040fd81c505060082002c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21900 : (runProg 6 (evenMask 217) (s21900,get4 s21900 0) p21900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21900 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4590 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),(R Z5425 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2023 71),(R Z6780 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3458⟩,⟨⟨Z294,Z4947,Z294,Z294⟩,⟨(R u120 Z1212 120),(R (R Z5554 u93 93) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7250 u28 28),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3758⟩,⟨⟨Z512,Z5202,Z512,Z512⟩,⟨Z1461,(R Z5741 u124 124),Z1461,Z1461⟩,(R (R u117 Z2771 117) u125 125),Z4191⟩,⟨⟨(R u71 Z749 71),(R Z5320 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R Z6002 u68 68),Z1732,Z1732⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4642 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u53 53),(R Z5462 u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2100 57),(R Z6882 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3550⟩,⟨⟨(R u71 Z328 71),(R (R Z4970 u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5598 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7471,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3840⟩,⟨⟨Z599,(R Z5227 u93 93),Z599,Z599⟩,⟨Z1558,(R (R Z5777 u106 106) u124 124),Z1558,Z1558⟩,(R u117 Z2862 117),Z4235⟩,⟨⟨(R u76 Z801 76),(R Z5342 u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1817 u107 107),Z6202,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z3258 u125 125),(R (R Z4394 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4686 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R Z5489 u112 112),Z1107,Z1107⟩,⟨Z2295,(R Z6980 u116 116),Z2295,Z2295⟩,Z3613⟩,⟨⟨(R u71 Z363 71),Z5007,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1328,(R (R Z5618 u107 107) u112 112),Z1328,Z1328⟩,⟨(R Z2584 u58 58),(R Z7751 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3883⟩,⟨⟨Z663,(R Z5261 u112 112),Z663,Z663⟩,⟨(R Z1601 u93 93),(R (R Z5816 u107 107) u124 124),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4274 u106 106)⟩,⟨⟨(R u65 Z856 65),(R (R Z5375 u106 106) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,Z3333,Z4438⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4924,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5533 u93 93) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2384 126),Z7073,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3696⟩,⟨⟨(R u65 Z431 65),(R Z5036 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z5652 u124 124),Z1385,Z1385⟩,Z2637,(R Z4084 u106 106)⟩,⟨⟨(R u7 Z710 7),(R Z5290 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,(R (R Z5852 u112 112) u124 124),Z1657,Z1657⟩,(R u57 Z3020 57),(R Z4306 u124 124)⟩,⟨⟨(R u84 Z904 84),(R Z5397 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1976 u118 118),Z6574,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3388,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4614 u107 107) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),(R Z5433 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u120 Z2059 120),(R Z6815 u68 68),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3491⟩,⟨⟨(R u7 Z304 7),Z4953,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5560 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7275,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3763⟩,⟨⟨(R u76 Z522 76),Z5209,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5753 u106 106) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2825,(R Z4200 u93 93)⟩,⟨⟨Z761,Z5326,Z761,Z761⟩,⟨Z1744,Z6134,Z1744,Z1744⟩,(R u126 Z3205 126),Z4351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4648,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u93 93),(R (R Z5471 u106 106) u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2145,(R Z6907 u28 28),Z2145,Z2145⟩,Z3569⟩,⟨⟨(R u71 Z332 71),(R (R Z4977 u93 93) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),Z5602,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2547 121),Z7598,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3859⟩,⟨⟨Z626,(R Z5234 u93 93),Z626,Z626⟩,⟨Z1563,(R (R Z5788 u106 106) u124 124),Z1563,Z1563⟩,(R u120 Z2913 120),Z4251⟩,⟨⟨(R u1 Z817 1),Z5346,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6242,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R Z3263 u125 125),(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u118 118),Z5498,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7007 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3618⟩,⟨⟨(R u71 Z370 71),(R Z5015 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1338,(R Z5624 u107 107),Z1338,Z1338⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7768 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3915⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5267,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1605 u93 93),(R Z5822 u112 112),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u121 Z2953 121),Z4282⟩,⟨⟨Z882,(R Z5381 u106 106),Z882,Z882⟩,⟨(R u54 Z1936 54),(R Z6442 u116 116),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3351,Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4931,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5537 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2402,(R Z7128 u28 28),Z2402,Z2402⟩,Z3713⟩,⟨⟨Z459,Z5042,Z459,Z459⟩,⟨Z1391,(R (R Z5715 u106 106) u124 124),Z1391,Z1391⟩,(R Z2662 u116 116),Z4091⟩,⟨⟨(R u7 Z719 7),(R (R Z5296 u112 112) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),(R Z5868 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3030 57),Z4310⟩,⟨⟨Z908,Z5403,Z908,Z908⟩,⟨(R u7 Z1987 7),(R Z6622 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3422,(R Z4558 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4624 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5437,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z6845 u28 28) u68 68),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3505⟩,⟨⟨(R u71 Z319 71),(R Z4959 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7353 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3799⟩,⟨⟨(R u76 Z573 76),(R Z5215 u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1544 126),(R (R Z5761 u106 106) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u120 (R u117 Z2852 117) 120),(R Z4213 u106 106)⟩,⟨⟨Z774,(R (R Z5331 u93 93) u107 107),Z774,Z774⟩,⟨Z1757,(R Z6162 u116 116),Z1757,Z1757⟩,Z3211,(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4652 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u54 Z1080 54),(R Z5476 u107 107),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6936 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3575⟩,⟨⟨(R u7 Z338 7),(R Z4982 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R Z5608 u106 106) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u54 Z2561 54),(R (R Z7650 u28 28) u116 116),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3863⟩,⟨⟨(R Z646 u93 93),Z5239,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1579,(R (R Z5796 u107 107) u112 112),Z1579,Z1579⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4258 u93 93)⟩,⟨⟨(R u1 Z828 1),(R Z5363 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1900 117),Z6282,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3317,(R (R Z4414 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4704 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5510 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2336,(R Z7025 u116 116),Z2336,Z2336⟩,Z3642⟩,⟨⟨(R u1 Z396 1),(R (R Z5022 u107 107) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,(R Z5632 u112 112),Z1358,Z1358⟩,Z2617,Z3943⟩,⟨⟨Z695,(R Z5276 u106 106),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5830 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2961 121),(R Z4286 u112 112)⟩,⟨⟨(R u84 Z892 84),(R Z5385 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1952,Z6522,Z1952,Z1952⟩,Z3357,Z4452⟩⟩,⟨⟨⟨Z270,Z4937,Z270,Z270⟩,⟨(R u71 Z1171 71),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2406,Z7189,Z2406,Z2406⟩,Z3719⟩,⟨⟨(R u76 Z469 76),(R Z5056 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1422 84),(R Z5720 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2692 u20 20) u36 36) u56 56),Z4098⟩,⟨⟨(R u71 Z733 71),(R Z5305 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R Z5970 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3034 57),(R Z4315 u93 93)⟩,⟨⟨Z917,Z5411,Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6745 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3428,(R (R Z4563 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4628,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5455 u107 107),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u57 Z2091 57),(R (R Z6854 u68 68) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3524⟩,⟨⟨(R u71 Z324 71),Z4965,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R Z5576 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2509 57),Z7420,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5222 u93 93),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1553,(R (R Z5768 u106 106) u112 112),Z1553,Z1553⟩,(R u120 Z2856 120),(R Z4226 u112 112)⟩,⟨⟨(R u76 Z785 76),(R Z5335 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1787 u36 36),Z6186,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4382 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4670 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1092 54),Z5482,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2207,Z6965,Z2207,Z2207⟩,Z3593⟩,⟨⟨(R u7 Z342 7),(R Z4989 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5612 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u54 Z2572 54),(R (R Z7695 u28 28) u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3875⟩,⟨⟨Z652,(R Z5245 u124 124),Z652,Z652⟩,⟨Z1588,(R (R Z5805 u107 107) u124 124),Z1588,Z1588⟩,(R u57 Z2940 57),Z4263⟩,⟨⟨(R u65 Z847 65),Z5367,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1909 117),(R Z6310 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3323,Z4426⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4730 u124 124),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1139 7),(R Z5515 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2345 u125 125),(R Z7051 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3651⟩,⟨⟨(R u65 Z418 65),(R Z5029 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z5641 u124 124),Z1372,Z1372⟩,Z2626,Z4059⟩,⟨⟨Z702,(R (R Z5283 u107 107) u124 124),Z702,Z702⟩,⟨Z1653,(R (R Z5841 u112 112) u124 124),Z1653,Z1653⟩,(R u126 (R u121 Z2996 121) 126),Z4291⟩,⟨⟨Z899,Z5391,Z899,Z899⟩,⟨(R Z1971 u118 118),(R Z6542 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3382,Z4466⟩⟩,⟨⟨⟨Z290,(R Z4943 u107 107),Z290,Z290⟩,⟨Z1182,(R (R Z5550 u93 93) u106 106),Z1182,Z1182⟩,⟨Z2411,(R Z7200 u116 116),Z2411,Z2411⟩,Z3737⟩,⟨⟨Z483,(R Z5198 u106 106),Z483,Z483⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5731,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4114 u124 124)⟩,⟨⟨(R u71 Z742 71),Z5314,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5986 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z3069 u107 107) u124 124),Z4328⟩,⟨⟨(R Z940 u20 20),(R (R Z5421 u93 93) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2016 71),(R Z6755 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3451,(R Z4571 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4594 u107 107) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R Z5426 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2030,(R (R Z6783 u28 28) u68 68),Z2030,Z2030⟩,Z3469⟩,⟨⟨Z295,(R Z4950 u124 124),Z295,Z295⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R (R Z5557 u93 93) u107 107) u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7254 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3759⟩,⟨⟨(R Z514 u12 12),(R Z5206 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5742,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u62 (R u54 Z2789 54) 62),Z4195⟩,⟨⟨(R u71 Z751 71),Z5321,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u36 36),(R Z6018 u68 68),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u126 Z3200 126),Z4347⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4643 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z5463,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),(R (R Z6883 u68 68) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3563⟩,⟨⟨(R u71 Z329 71),(R Z4971 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),(R Z5599 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2541 121),(R Z7590 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3841⟩,⟨⟨Z609,(R (R Z5228 u93 93) u112 112),Z609,Z609⟩,⟨Z1559,(R Z5778 u106 106),Z1559,Z1559⟩,(R u117 Z2865 117),Z4236⟩,⟨⟨(R Z808 u112 112),(R Z5343 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u100 Z1845 100),Z6206,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z3259 u125 125),(R (R Z4396 u93 93) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4687 u124 124),Z88,Z88⟩,⟨Z1108,(R (R Z5492 u112 112) u124 124),Z1108,Z1108⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6992 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3614⟩,⟨⟨(R u71 Z364 71),(R Z5010 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1331,(R Z5619 u107 107),Z1331,Z1331⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7752 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3885⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5262,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1602 u93 93),(R Z5817 u112 112),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u121 Z2949 121),(R Z4275 u106 106)⟩,⟨⟨Z859,(R Z5376 u106 106),Z859,Z859⟩,⟨Z1925,Z6366,Z1925,Z1925⟩,Z3337,(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4926,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5534 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2394 126),Z7075,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3707⟩,⟨⟨Z436,(R Z5037 u112 112),Z436,Z436⟩,⟨Z1388,(R (R Z5708 u106 106) u107 107),Z1388,Z1388⟩,Z2658,(R Z4086 u107 107)⟩,⟨⟨(R u7 Z713 7),Z5291,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,(R Z5855 u124 124),Z1658,Z1658⟩,(R u57 Z3021 57),(R Z4307 u124 124)⟩,⟨⟨(R u84 Z905 84),(R Z5398 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1981 7),Z6590,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3412,(R Z4547 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4616 u107 107) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),(R Z5434 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u120 (R u100 Z2062 100) 120),(R (R Z6816 u68 68) u116 116),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,Z3498⟩,⟨⟨(R u7 Z309 7),Z4955,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1223 120),(R (R Z5564 u93 93) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2463,(R Z7290 u116 116),Z2463,Z2463⟩,Z3764⟩,⟨⟨(R u76 Z525 76),Z5211,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1539 126),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2842,Z4202⟩,⟨⟨Z762,(R Z5327 u93 93),Z762,Z762⟩,⟨(R u100 Z1750 100),Z6142,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 Z3206 126),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4649 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5472 u106 106),Z1076,Z1076⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6922 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3570⟩,⟨⟨(R u71 Z333 71),(R Z4978 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1270 121),Z5603,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7602,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3860⟩,⟨⟨Z629,Z5236,Z629,Z629⟩,⟨Z1566,(R Z5790 u107 107),Z1566,Z1566⟩,(R u120 Z2914 120),Z4252⟩,⟨⟨(R u1 Z823 1),Z5347,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z6254 u28 28),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,(R u126 (R u120 Z3292 120) 126),(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4692,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5501 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2323,Z7016,Z2323,Z2323⟩,Z3619⟩,⟨⟨(R Z386 u68 68),(R (R Z5019 u106 106) u124 124),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1340,(R Z5625 u112 112),Z1340,Z1340⟩,⟨Z2613,Z7779,Z2613,Z2613⟩,(R Z3919 u93 93)⟩,⟨⟨Z680,(R (R Z5270 u106 106) u112 112),Z680,Z680⟩,⟨Z1606,Z5823,Z1606,Z1606⟩,(R u121 Z2955 121),Z4283⟩,⟨⟨Z884,(R Z5382 u107 107),Z884,Z884⟩,⟨Z1937,(R Z6494 u28 28),Z1937,Z1937⟩,Z3352,Z4448⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4932,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5540 u93 93) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2403,Z7149,Z2403,Z2403⟩,Z3715⟩,⟨⟨Z460,(R Z5045 u124 124),Z460,Z460⟩,⟨Z1392,(R Z5716 u106 106),Z1392,Z1392⟩,(R Z2663 u116 116),Z4092⟩,⟨⟨(R u7 Z722 7),(R Z5297 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5958 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3031 57),Z4311⟩,⟨⟨Z909,(R Z5406 u124 124),Z909,Z909⟩,⟨(R u7 Z1990 7),Z6642,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3424,(R Z4560 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4625,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5438,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z2083,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2083,Z2083⟩,Z3519⟩,⟨⟨(R u71 Z320 71),Z4960,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5571 u93 93) u112 112),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7360 u28 28) u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3823⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5216,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u126 Z1545 126),(R Z5762 u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u120 (R u117 Z2853 117) 120),(R Z4216 u106 106)⟩,⟨⟨Z778,(R Z5332 u93 93),Z778,Z778⟩,⟨(R Z1763 u106 106),Z6174,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z3231,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4654 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1083 54),(R (R Z5479 u107 107) u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2200,Z6937,Z2200,Z2200⟩,Z3579⟩,⟨⟨(R u7 Z339 7),Z4983,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,(R Z5609 u106 106),Z1288,Z1288⟩,⟨Z2564,(R Z7658 u116 116),Z2564,Z2564⟩,Z3864⟩,⟨⟨(R Z649 u93 93),(R Z5240 u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1584,(R (R Z5797 u107 107) u112 112),Z1584,Z1584⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z4259 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5364 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R Z6286 u116 116),Z1902,Z1902⟩,Z3318,(R (R Z4415 u93 93) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4706,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5511 u93 93) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2339,(R Z7036 u116 116),Z2339,Z2339⟩,Z3645⟩,⟨⟨(R u1 Z398 1),(R Z5023 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z5633 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2619,(R Z3947 u112 112)⟩,⟨⟨Z699,(R Z5277 u107 107),Z699,Z699⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5831,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2962 121),(R Z4287 u112 112)⟩,⟨⟨(R u84 Z894 84),(R (R Z5388 u107 107) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1955,(R Z6526 u116 116),Z1955,Z1955⟩,Z3359,(R Z4462 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4938 u93 93),Z287,Z287⟩,⟨(R u71 Z1172 71),(R (R Z5545 u93 93) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2407,(R Z7192 u28 28),Z2407,Z2407⟩,Z3722⟩,⟨⟨Z472,(R Z5194 u93 93),Z472,Z472⟩,⟨(R u76 Z1423 76),(R (R Z5723 u107 107) u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u117 Z2757 117),Z4100⟩,⟨⟨(R u71 Z736 71),Z5306,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5974 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3055 121),Z4318⟩,⟨⟨Z932,(R Z5417 u124 124),Z932,Z932⟩,⟨(R u71 Z2007 71),(R Z6749 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3443,(R (R Z4564 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4630,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5456,Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z6866 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3525⟩,⟨⟨(R u71 Z325 71),(R Z4966 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),(R (R Z5579 u93 93) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2521 57),(R Z7446 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3833⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5224 u93 93),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1554,(R (R Z5769 u106 106) u112 112),Z1554,Z1554⟩,(R u120 Z2858 120),(R Z4228 u112 112)⟩,⟨⟨(R u76 Z790 76),(R (R Z5338 u93 93) u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1788 u36 36),Z6190,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4672 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z5483,Z1103,Z1103⟩,⟨(R Z2210 u44 44),(R Z6969 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3595⟩,⟨⟨(R u7 Z343 7),Z4990,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5615 u106 106) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u54 Z2573 54),(R Z7734 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3880⟩,⟨⟨Z653,Z5246,Z653,Z653⟩,⟨Z1597,(R Z5806 u107 107),Z1597,Z1597⟩,(R u57 Z2941 57),Z4264⟩,⟨⟨(R u65 Z849 65),Z5368,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1911 117),Z6314,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3325,(R Z4430 u106 106)⟩⟩,⟨⟨⟨Z194,Z4921,Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5516 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2346 u125 125),(R Z7058 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3663⟩,⟨⟨(R u65 Z424 65),Z5030,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5642,Z1373,Z1373⟩,Z2629,(R Z4067 u93 93)⟩,⟨⟨Z703,(R Z5284 u107 107),Z703,Z703⟩,⟨Z1654,(R Z5842 u112 112),Z1654,Z1654⟩,(R u126 (R u121 Z2998 121) 126),Z4292⟩,⟨⟨(R u84 Z901 84),Z5392,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1973 u118 118),(R Z6550 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3384,Z4531⟩⟩,⟨⟨⟨Z291,Z4944,Z291,Z291⟩,⟨(R Z1203 u20 20),(R (R Z5551 u93 93) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2413,(R Z7217 u28 28),Z2413,Z2413⟩,Z3739⟩,⟨⟨(R Z491 u106 106),(R Z5199 u107 107),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u84 Z1431 84),(R Z5732 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4115 u124 124)⟩,⟨⟨(R u71 Z745 71),Z5316,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R (R Z5990 u28 28) u68 68),Z1712,Z1712⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4330 u106 106)⟩,⟨⟨Z943,(R (R Z5422 u93 93) u107 107),Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z6757 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3452,(R (R Z4582 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4598 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z5429 u93 93) u124 124),Z969,Z969⟩,⟨Z2045,(R Z6790 u68 68),Z2045,Z2045⟩,Z3471⟩,⟨⟨Z296,Z4951,Z296,Z296⟩,⟨(R u120 Z1217 120),(R (R Z5558 u93 93) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z7255 u28 28) u116 116),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3760⟩,⟨⟨(R Z515 u12 12),Z5207,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5745 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u62 (R u54 Z2790 54) 62),Z4196⟩,⟨⟨Z754,Z5322,Z754,Z754⟩,⟨(R u100 Z1739 100),Z6078,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z3202 126),Z4348⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4644 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z5467 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2128 121),(R Z6891 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3564⟩,⟨⟨(R u71 Z330 71),(R (R Z4972 u93 93) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1253 57),Z5600,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2542 121),(R Z7594 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩,⟨⟨Z620,(R Z5229 u93 93),Z620,Z620⟩,⟨Z1560,(R (R Z5781 u106 106) u124 124),Z1560,Z1560⟩,(R u117 Z2866 117),(R Z4247 u124 124)⟩,⟨⟨Z811,Z5344,Z811,Z811⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6222,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R Z3260 u125 125),(R Z4398 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4688 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,(R Z5493 u112 112),Z1113,Z1113⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6998 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3615⟩,⟨⟨(R u71 Z368 71),Z5011,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1336,(R Z5620 u107 107),Z1336,Z1336⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7757 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3886⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5263,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1603 u93 93),(R Z5818 u112 112),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u121 Z2951 121),(R Z4278 u107 107)⟩,⟨⟨Z864,(R Z5377 u106 106),Z864,Z864⟩,⟨(R u54 Z1927 54),Z6370,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3339,Z4445⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4929,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5535 u93 93) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7079,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3708⟩,⟨⟨Z440,(R (R Z5040 u112 112) u124 124),Z440,Z440⟩,⟨Z1389,(R (R Z5710 u106 106) u112 112),Z1389,Z1389⟩,(R Z2660 u116 116),(R Z4087 u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z5292 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z5856,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3022 57),(R Z4308 u124 124)⟩,⟨⟨(R u84 Z906 84),(R (R Z5401 u112 112) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1984 7),(R Z6594 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3413,(R Z4548 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4618 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z5435,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R Z6817 u68 68),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,Z3500⟩,⟨⟨(R u7 Z317 7),(R Z4957 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R (R Z5566 u93 93) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7297 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3776⟩,⟨⟨Z531,(R Z5212 u106 106),Z531,Z531⟩,⟨(R u126 Z1541 126),(R (R Z5755 u106 106) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2843,Z4210⟩,⟨⟨Z768,(R Z5329 u93 93),Z768,Z768⟩,⟨(R u100 Z1751 100),Z6146,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 Z3209 126),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4650 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5474 u107 107) u112 112),Z1077,Z1077⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6923,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3572⟩,⟨⟨(R u7 Z335 7),Z4980,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z5606 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7630 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3861⟩,⟨⟨Z632,(R Z5237 u106 106),Z632,Z632⟩,⟨Z1569,(R Z5791 u107 107),Z1569,Z1569⟩,(R u120 Z2924 120),Z4254⟩,⟨⟨(R u1 Z825 1),(R Z5350 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6258,Z1871,Z1871⟩,(R u126 Z3294 126),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4702 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),Z5502,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2330,(R Z7020 u116 116),Z2330,Z2330⟩,Z3620⟩,⟨⟨(R u1 Z389 1),(R Z5020 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5626,Z1341,Z1341⟩,⟨Z2614,(R Z7780 u116 116),Z2614,Z2614⟩,Z3923⟩,⟨⟨Z683,(R Z5271 u106 106),Z683,Z683⟩,⟨Z1614,(R Z5826 u124 124),Z1614,Z1614⟩,(R u121 Z2956 121),Z4284⟩,⟨⟨(R Z887 u20 20),(R (R Z5383 u107 107) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u54 Z1940 54),Z6502,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3353,Z4450⟩⟩,⟨⟨⟨Z247,(R Z4935 u124 124),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5541 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2404,Z7155,Z2404,Z2404⟩,Z3716⟩,⟨⟨(R Z461 u12 12),Z5046,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1393,(R Z5717 u107 107),Z1393,Z1393⟩,(R Z2664 u116 116),(R Z4096 u112 112)⟩,⟨⟨(R u7 Z723 7),(R Z5301 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5962 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3032 57),Z4312⟩,⟨⟨Z910,Z5407,Z910,Z910⟩,⟨(R u7 Z1995 7),(R Z6646 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3425,(R (R Z4561 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4626,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5441 u124 124),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u57 Z2086 57),(R Z6849 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3521⟩,⟨⟨(R u71 Z321 71),Z4961,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),(R Z5572 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7395 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3824⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5220 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u126 Z1546 126),(R (R Z5766 u106 106) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u120 (R u117 Z2854 117) 120),Z4221⟩,⟨⟨(R Z779 u12 12),(R (R Z5333 u93 93) u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1779,Z6178,Z1779,Z1779⟩,(R (R Z3232 u61 61) u64 64),(R Z4377 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4655 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u54 Z1086 54),(R Z5480 u107 107),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2202,Z6959,Z2202,Z2202⟩,Z3589⟩,⟨⟨(R u7 Z340 7),(R Z4984 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1296,(R (R Z5610 u106 106) u112 112),Z1296,Z1296⟩,⟨(R u54 Z2566 54),(R Z7685 u116 116),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3866⟩,⟨⟨(R Z650 u93 93),Z5241,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1585,(R (R (R Z5800 u107 107) u112 112) u124 124),Z1585,Z1585⟩,(R u120 (R Z2928 u118 118) 120),(R Z4260 u93 93)⟩,⟨⟨(R u65 Z843 65),Z5365,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),Z6294,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3319,(R Z4418 u93 93)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4707,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R (R Z5512 u93 93) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2342 u125 125),Z7038,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3647⟩,⟨⟨(R u1 Z402 1),(R (R Z5027 u107 107) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),(R Z5637 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2620,(R Z3967 u124 124)⟩,⟨⟨Z700,(R Z5279 u107 107),Z700,Z700⟩,⟨Z1633,(R Z5837 u124 124),Z1633,Z1633⟩,(R u121 Z2963 121),(R Z4288 u112 112)⟩,⟨⟨Z895,(R Z5389 u107 107),Z895,Z895⟩,⟨Z1957,(R Z6534 u28 28),Z1957,Z1957⟩,Z3372,(R Z4463 u124 124)⟩⟩,⟨⟨⟨Z288,Z4939,Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R Z5546 u93 93) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2408,Z7195,Z2408,Z2408⟩,Z3733⟩,⟨⟨(R u76 Z478 76),Z5195,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1425 84),(R Z5724 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u117 Z2758 117),Z4103⟩,⟨⟨(R u71 Z739 71),(R Z5312 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R Z5978 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3057 121),Z4319⟩,⟨⟨Z935,(R Z5418 u93 93),Z935,Z935⟩,⟨(R u71 Z2012 71),(R Z6751 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3446,(R Z4567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4631,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5457 u112 112),Z1044,Z1044⟩,⟨(R u57 Z2097 57),(R (R Z6867 u68 68) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3545⟩,⟨⟨(R u71 Z326 71),(R Z4968 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1244 57),(R Z5580 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2522 57),(R Z7450 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3835⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5225 u93 93) u106 106),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1555,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1555,Z1555⟩,(R u120 Z2859 120),Z4231⟩,⟨⟨(R u76 Z795 76),(R Z5339 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1790 u36 36),(R Z6194 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z3254,(R (R Z4386 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z5486 u124 124),Z1104,Z1104⟩,⟨(R Z2212 u44 44),Z6970,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3596⟩,⟨⟨(R u7 Z344 7),(R Z5005 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5616 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2576,(R Z7738 u28 28),Z2576,Z2576⟩,Z3881⟩,⟨⟨Z654,(R Z5258 u106 106),Z654,Z654⟩,⟨Z1598,(R (R Z5809 u107 107) u124 124),Z1598,Z1598⟩,(R u57 Z2946 57),Z4271⟩,⟨⟨(R u65 Z853 65),(R Z5371 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1914 117),Z6322,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3326,(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4922,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5519 u93 93) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2347 u125 125),Z7059,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3689⟩,⟨⟨(R u65 Z428 65),(R Z5034 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R Z5645 u124 124),Z1374,Z1374⟩,Z2632,Z4078⟩,⟨⟨Z704,Z5286,Z704,Z704⟩,⟨Z1655,(R (R Z5845 u112 112) u124 124),Z1655,Z1655⟩,Z3018,Z4295⟩,⟨⟨(R u84 Z902 84),(R Z5395 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1974 u118 118),(R Z6558 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3385,Z4532⟩⟩,⟨⟨⟨Z292,(R Z4945 u112 112),Z292,Z292⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5552 u93 93) u107 107) u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2441,Z7224,Z2441,Z2441⟩,Z3741⟩,⟨⟨Z493,Z5200,Z493,Z493⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5733 u112 112),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4118⟩,⟨⟨(R u71 Z746 71),(R Z5318 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,(R Z5994 u68 68),Z1720,Z1720⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4334 u107 107)⟩,⟨⟨(R u84 Z945 84),(R Z5423 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2019 71),(R Z6761 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3454,(R (R Z4583 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4600 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),Z5432,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6811 u68 68),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3472⟩,⟨⟨(R u7 Z302 7),(R Z4952 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1219 84),(R (R Z5559 u93 93) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2451 u112 112),Z7262,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3762⟩,⟨⟨(R u76 Z520 76),(R Z5208 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5752 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4199 u93 93)⟩,⟨⟨Z758,(R Z5325 u124 124),Z758,Z758⟩,⟨(R u100 Z1741 100),Z6126,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z3203 126),Z4350⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4646,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z5468 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6892,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3566⟩,⟨⟨(R u71 Z331 71),(R Z4973 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1254 57),(R Z5601 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7595 u28 28) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3858⟩,⟨⟨Z621,(R (R Z5233 u93 93) u124 124),Z621,Z621⟩,⟨Z1562,(R Z5782 u106 106),Z1562,Z1562⟩,(R u120 Z2912 120),(R Z4248 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5345 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6226 u116 116),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R Z3261 u125 125),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5497 u124 124),Z1114,Z1114⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6999 u28 28) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3616⟩,⟨⟨(R u71 Z369 71),(R (R Z5014 u106 106) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1337,(R (R Z5623 u107 107) u124 124),Z1337,Z1337⟩,⟨(R Z2611 u118 118),(R (R Z7761 u28 28) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3911⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5266 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1604,(R (R Z5821 u112 112) u124 124),Z1604,Z1604⟩,(R u121 Z2952 121),(R Z4279 u107 107)⟩,⟨⟨Z873,(R (R Z5380 u106 106) u124 124),Z873,Z873⟩,⟨Z1931,Z6438,Z1931,Z1931⟩,Z3341,Z4446⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4930 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5536 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,Z7104,Z2401,Z2401⟩,Z3710⟩,⟨⟨Z450,(R Z5041 u112 112),Z450,Z450⟩,⟨Z1390,(R Z5711 u106 106),Z1390,Z1390⟩,(R Z2661 u116 116),Z4089⟩,⟨⟨(R u7 Z716 7),(R Z5293 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5862 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3029 57),Z4309⟩,⟨⟨Z907,(R Z5402 u112 112),Z907,Z907⟩,⟨(R u7 Z1986 7),Z6618,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3415,(R (R Z4554 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4620 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5436 u112 112),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u120 Z2072 120),(R (R Z6841 u28 28) u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3503⟩,⟨⟨(R u71 Z318 71),Z4958,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1225 84),(R (R Z5567 u93 93) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7298,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3789⟩,⟨⟨(R Z545 u107 107),Z5214,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2848 u53 53) u56 56),Z4212⟩,⟨⟨Z772,(R (R Z5330 u93 93) u106 106),Z772,Z772⟩,⟨(R u100 Z1754 100),Z6158,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4366⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4651 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5475 u107 107),Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6930 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3574⟩,⟨⟨(R u7 Z337 7),(R Z4981 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5607,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2560,(R Z7643 u28 28),Z2560,Z2560⟩,Z3862⟩,⟨⟨Z638,(R Z5238 u107 107),Z638,Z638⟩,⟨Z1574,(R (R Z5794 u107 107) u124 124),Z1574,Z1574⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),Z4255⟩,⟨⟨(R u1 Z827 1),Z5351,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u53 53),Z6266,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u126 (R u120 Z3305 120) 126),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4703 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5508 u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2332,Z7021,Z2332,Z2332⟩,Z3633⟩,⟨⟨(R u1 Z392 1),(R Z5021 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R Z5630 u124 124),Z1352,Z1352⟩,⟨Z2616,(R Z7794 u116 116),Z2616,Z2616⟩,(R Z3939 u107 107)⟩,⟨⟨Z686,(R (R Z5275 u106 106) u124 124),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5827,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),(R Z4285 u112 112)⟩,⟨⟨(R u84 Z891 84),(R Z5384 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1951,Z6506,Z1951,Z1951⟩,Z3355,Z4451⟩⟩,⟨⟨⟨Z269,Z4936,Z269,Z269⟩,⟨(R u71 Z1169 71),(R (R Z5543 u93 93) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2405,(R Z7178 u28 28),Z2405,Z2405⟩,Z3718⟩,⟨⟨(R u76 Z467 76),(R Z5049 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1421,(R Z5719 u107 107),Z1421,Z1421⟩,Z2668,Z4097⟩,⟨⟨(R u7 Z725 7),Z5302,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5966 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3033 57),(R Z4314 u93 93)⟩,⟨⟨Z915,(R Z5410 u124 124),Z915,Z915⟩,⟨(R u7 Z1996 7),(R Z6702 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3427,(R (R Z4562 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4627,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5454 u106 106),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u57 Z2089 57),(R Z6853 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3522⟩,⟨⟨(R u71 Z322 71),(R Z4964 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R (R Z5575 u93 93) u124 124),Z1235,Z1235⟩,⟨Z2507,(R Z7413 u28 28),Z2507,Z2507⟩,Z3825⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5221,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1547 u93 93),(R Z5767 u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u120 (R u117 Z2855 117) 120),Z4224⟩,⟨⟨(R Z780 u12 12),(R Z5334 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1782,Z6182,Z1782,Z1782⟩,(R (R Z3233 u61 61) u64 64),(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4666 u112 112) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u54 Z1089 54),(R Z5481 u112 112),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2204,Z6964,Z2204,Z2204⟩,Z3591⟩,⟨⟨(R u7 Z341 7),Z4985,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5611 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u54 Z2567 54),(R Z7694 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3868⟩,⟨⟨(R Z651 u93 93),Z5242,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1586,(R Z5802 u107 107),Z1586,Z1586⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),Z4262⟩,⟨⟨(R u65 Z845 65),(R Z5366 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z6298,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3321,(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4708,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1137 7),(R (R Z5514 u93 93) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2344 u125 125),Z7040,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3649⟩,⟨⟨(R u65 Z415 65),(R Z5028 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),Z5638,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2623,Z4058⟩,⟨⟨Z701,(R Z5280 u107 107),Z701,Z701⟩,⟨Z1639,(R Z5838 u112 112),Z1639,Z1639⟩,(R (R u121 Z2964 121) u125 125),Z4289⟩,⟨⟨Z897,(R Z5390 u112 112),Z897,Z897⟩,⟨Z1963,(R Z6538 u28 28),Z1963,Z1963⟩,Z3375,(R Z4464 u124 124)⟩⟩,⟨⟨⟨Z289,Z4941,Z289,Z289⟩,⟨(R u71 Z1175 71),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2409,Z7199,Z2409,Z2409⟩,Z3735⟩,⟨⟨(R u76 Z480 76),Z5197,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1426 76),(R Z5730 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u117 Z2761 117),Z4104⟩,⟨⟨(R u71 Z740 71),(R Z5313 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5982 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z3059 121),Z4327⟩,⟨⟨(R Z938 u20 20),(R Z5420 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2013 71),(R (R Z6754 u28 28) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3447,(R Z4568 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u53 53),Z5459,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2099 57),(R Z6868 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3546⟩,⟨⟨(R u71 Z327 71),(R (R Z4969 u93 93) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R (R Z5586 u93 93) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2535 121),Z7454,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3837⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5226 u93 93) u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1557,(R (R Z5773 u106 106) u112 112),Z1557,Z1557⟩,(R u120 Z2860 120),Z4232⟩,⟨⟨(R u76 Z796 76),Z5341,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1794 100),Z6198,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z3257,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4685 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5488 u112 112),Z1105,Z1105⟩,⟨(R Z2213 u44 44),Z6975,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3610⟩,⟨⟨(R u71 Z362 71),Z5006,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1319,(R Z5617 u107 107),Z1319,Z1319⟩,⟨(R u54 Z2579 54),(R (R Z7739 u28 28) u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3882⟩,⟨⟨Z657,(R Z5259 u107 107),Z657,Z657⟩,⟨(R Z1600 u93 93),(R Z5810 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z2947 57),Z4272⟩,⟨⟨(R u65 Z854 65),Z5372,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z6338,Z1919,Z1919⟩,Z3327,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4923 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5532 u93 93) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2382 126),(R Z7072 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3690⟩,⟨⟨(R u65 Z430 65),Z5035,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,Z5646,Z1378,Z1378⟩,Z2635,(R Z4082 u106 106)⟩,⟨⟨(R u7 Z707 7),Z5287,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,(R Z5846 u112 112),Z1656,Z1656⟩,(R u57 Z3019 57),Z4296⟩,⟨⟨(R u84 Z903 84),Z5396,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1975 u118 118),(R (R Z6562 u28 28) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3386,Z4535⟩⟩,⟨⟨⟨Z293,Z4946,Z293,Z293⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5553 u93 93) u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2443,(R Z7248 u28 28),Z2443,Z2443⟩,Z3756⟩,⟨⟨Z509,(R Z5201 u112 112),Z509,Z509⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5736 u112 112) u124 124),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4120⟩,⟨⟨(R u71 Z748 71),Z5319,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5998 u68 68),Z1729,Z1729⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4338⟩,⟨⟨(R u84 Z947 84),(R (R Z5424 u93 93) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2022 71),(R (R Z6762 u68 68) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3456,(R Z4586 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21900 ok21900)
