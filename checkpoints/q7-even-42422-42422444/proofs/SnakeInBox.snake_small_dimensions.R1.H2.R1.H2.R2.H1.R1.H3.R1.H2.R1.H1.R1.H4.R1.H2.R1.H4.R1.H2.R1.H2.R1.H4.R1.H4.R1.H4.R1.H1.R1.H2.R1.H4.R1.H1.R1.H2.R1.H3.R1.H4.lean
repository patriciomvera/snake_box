import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s32455 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 85837127663781805736280084) (lf 7896044216647034552344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17181425840) (lf 7969660047360073564168) (lf 17181425840) (lf 17181425840)) (node (lf 53332690034775) (lf 8781695118660283990078) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1269899) (lf 3506545) (lf 1269899) (lf 1269899)) (node (lf 12013854883) (lf 1008892084881145884) (lf 12013854883) (lf 12013854883)) (node (lf 15638143185) (lf 8191020978444014092300) (lf 15638143185) (lf 15638143185)) (lf 128108608413863)) (node (node (lf 11879587985) (lf 1116978477548142603) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292621) (lf 963869282344288308) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 8191237155624174780436) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1085498367650955440)) (node (node (lf 7895918115861830975622) (lf 117656804606038) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309015) (lf 9150621000632472748108) (lf 4228309015) (lf 4228309015)) (node (lf 135804116066455) (lf 8560036935707285307424) (lf 135804116066455) (lf 135804116066455)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 2214846491) (lf 9150539907251877609496) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 6493974564656153624584) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 8560289163674697580624) (lf 1843297) (lf 1843297))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6912663591) (lf 9150395803058917769260) (lf 6912663591) (lf 6912663591)) (node (lf 13758980291) (lf 7305631306099873546252) (lf 13758980291) (lf 13758980291)) (lf 16712016103)) (node (node (lf 14161207443) (lf 963869285364187188) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 9150422830154240180278) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8191075027137100775446) (lf 1728595) (lf 1728595)) (lf 8121147495)) (node (node (lf 48930482233365) (lf 1080987064931844192) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107989974220062870) (lf 1117010363385856086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426865689) (lf 7674593222366639472676) (lf 66526426865689) (lf 66526426865689)) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 8191102041038283653128) (lf 14295801989) (lf 14295801989)) (lf 141302345490641)) (node (node (lf 1187975) (lf 819738704125280280) (lf 1187975) (lf 1187975)) (node (lf 319497) (lf 8265105209906579554348) (lf 319497) (lf 319497)) (node (lf 990906280989769924) (lf 8560262104693537964044) (lf 990906280989769924) (lf 990906280989769924)) (lf 1957999)) (node (node (lf 86321931657349) (lf 963870381587218443) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124826914795126800) (lf 8855401025763917086774) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400518164) (lf 8191246163922941165590) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2039929)) (node (node (lf 119307817394313) (lf 702645110793535512) (lf 119307817394313) (lf 119307817394313)) (node (lf 11584834534455804051498) (lf 747672312786239496) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16711885013) (lf 8560145025396877279270) (lf 16711885013) (lf 16711885013)) (lf 3391773))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (node (lf 10805813393) (lf 8486322014807327686684) (lf 10805813393) (lf 10805813393)) (node (lf 14027382981) (lf 8191327221019652587528) (lf 14027382981) (lf 14027382981)) (lf 15570862244)) (node (node (lf 2214731789) (lf 1035911486239457304) (lf 2214731789) (lf 2214731789)) (node (lf 10994466657705893576714) (lf 7822257255745224917044) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 6125039689778361270292) (lf 14027448523) (lf 14027448523)) (lf 62129856946225)) (node (node (lf 47832447000599) (lf 1035930175722176523) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 9150548933142830039098) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 8560009910810986151962) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7449862207)) (node (node (lf 102815008776339) (lf 810731501850624024) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 999890384593862694) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 8560226092389193351210) (lf 6241869901) (lf 6241869901)) (lf 3309867)))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 88521223397525) (lf 7822338305145354944536) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 5903633718300100444168) (lf 1597507) (lf 1597507)) (node (lf 6510338127) (lf 7969903275824812474438) (lf 6510338127) (lf 6510338127))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557138469) (lf 8855473069064303984668) (lf 3557138469) (lf 3557138469)) (node (lf 1044953874766020804) (lf 6493929530858903093260) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1108016365787996358)) (node (node (lf 1204243) (lf 918828891312324652) (lf 1204243) (lf 1204243)) (node (lf 96768634470540) (lf 9150548929844295155764) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448525) (lf 7674755343157132083220) (lf 14027448525) (lf 14027448525)) (lf 811059)) (node (node (lf 1253401) (lf 1035945571099918422) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 8855401042256591503444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 8560145022098342395936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 2080595991) (lf 8855401009271242670104) (lf 2080595991) (lf 2080595991)) (node (lf 1614019) (lf 8560009900915381501960) (lf 1614019) (lf 1614019)) (node (lf 53332689952801) (lf 8781695132953935151192) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 139275) (lf 3359103) (lf 139275) (lf 139275)) (node (lf 127005875364007) (lf 7896026213243641315372) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 7969741114352389636108) (lf 44535388921925) (lf 44535388921925)) (lf 16712081641)) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 8265060179407863906358) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 7969741119849947774998) (lf 5839151171) (lf 5839151171)) (lf 974935)) (node (node (lf 48930482233353) (lf 1117019160485757030) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120623157) (lf 8855473100950141190230) (lf 8120623157) (lf 8120623157)) (node (lf 123709622509781) (lf 7969786163542802956324) (lf 123709622509781) (lf 123709622509781)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3277145) (lf 11074084997) (lf 11074084997)) (node (lf 1318945) (lf 6715425576528734748700) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 7969786148149640167432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9445746397716005191888)) (node (node (lf 1302667) (lf 837753102634795032) (lf 1302667) (lf 1302667)) (node (lf 3288637449) (lf 8855473077860397006892) (lf 3288637449) (lf 3288637449)) (node (lf 990906280989720716) (lf 6493929535256949604372) (lf 990906280989720716) (lf 990906280989720716)) (lf 13503521126143398363182)) (node (node (lf 117108257235077) (lf 100064886997046) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686381) (lf 1080963973643976758) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217476) (lf 7969930271034297679894) (lf 990910679573217476) (lf 990910679573217476)) (lf 136905775456473)) (node (node (lf 972861642219094152) (lf 9150287705672744402968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276699) (lf 738667312554737676) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 8191246172719034187814) (lf 15101272217) (lf 15101272217)) (lf 3178785))) (node (node (node (lf 1630343) (lf 3228003) (lf 1630343) (lf 1630343)) (node (lf 123705863905425) (lf 7822338307344378200092) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564335815) (lf 5682263784414951669772) (lf 14564335815) (lf 14564335815)) (lf 61029942616135)) (node (node (lf 3288473609) (lf 1116976279532273688) (lf 3288473609) (lf 3288473609)) (node (lf 11611234467) (lf 9150422829054728552500) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 7969714097152671875092) (lf 13893198023) (lf 13893198023)) (lf 62129722499121)) (node (node (lf 84023517438318590189256710) (lf 1117004866834595916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 9150666026733141884986) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 8560081968405024210970) (lf 119311441748167) (lf 119311441748167)) (lf 210014103650366)) (node (node (lf 837755303000948874) (lf 9150395792063801491480) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732412989545260630046) (lf 999910175803162698) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321693) (lf 7969885249331675054128) (lf 6510321693) (lf 6510321693)) (lf 3522861)))) (node (node (node (node (lf 548899) (lf 3227973) (lf 548899) (lf 548899)) (node (lf 121506840682645) (lf 8486421091800106762264) (lf 121506840682645) (lf 121506840682645)) (node (lf 6644359235) (lf 7969669054559328321544) (lf 6644359235) (lf 6644359235)) (node (lf 123710025162959) (lf 8191327255104513048646) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 81000834017453136398098442) (lf 3449251) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 99517413499013) (lf 6862999537914772619308) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874766020744) (lf 6051225687487578062860) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1108016365720617126)) (node (node (lf 3422740499) (lf 1116987273641295883) (lf 3422740499) (lf 3422740499)) (node (lf 3288719403) (lf 1116991671688183860) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 8191327227616722354196) (lf 15101206733) (lf 15101206733)) (lf 2023603)) (node (node (lf 18143619768329) (lf 1117010363385823243) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 8486511196778003169364) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 7674755349754201849888) (lf 53332287348821) (lf 53332287348821)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6375596055) (lf 1116976278525394968) (lf 6375596055) (lf 6375596055)) (node (lf 14295867589) (lf 7969732104954111623176) (lf 14295867589) (lf 14295867589)) (lf 12986944728738600452128)) (node (node (lf 253963) (lf 3473791) (lf 253963) (lf 253963)) (node (lf 1035927981531652230) (lf 8855256905078282829868) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 8560081960708442816524) (lf 44535388872717) (lf 44535388872717)) (lf 16040681643)) (node (node (lf 46732801187861) (lf 1116991671687872523) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 7896161326730020814902) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8560054944608236683286) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 84122774184073) (lf 1117024658043895920) (lf 84122774184073) (lf 84122774184073)) (node (lf 434201) (lf 1080987063388209242) (lf 434201) (lf 434201)) (node (lf 136904298930391) (lf 7010555472807673069606) (lf 136904298930391) (lf 136904298930391)) (lf 3277079))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 10625473221738958618640) (lf 810733700873879580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13893165251) (lf 8191237149027105013768) (lf 13893165251) (lf 13893165251)) (lf 9445746397715736690848)) (node (node (lf 1433735) (lf 954846689523597323) (lf 1433735) (lf 1433735)) (node (lf 7046733833) (lf 7527091336166825705524) (lf 7046733833) (lf 7046733833)) (node (lf 6376005711) (lf 8559964871516177481748) (lf 6376005711) (lf 6376005711)) (lf 132507192058063)) (node (node (lf 117110136283269) (lf 1035927976698888203) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 9150620988537844842550) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573102740) (lf 8560262110191096102934) (lf 990910679573102740) (lf 990910679573102740)) (lf 136905708339416)) (node (node (lf 50031738724379) (lf 8264916047727113371672) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 999876090942701580) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232909840411) (lf 8781587019075087368230) (lf 52232909840411) (lf 52232909840411)) (lf 3326241))) (node (node (node (lf 10268844169) (lf 3244399) (lf 10268844169) (lf 10268844169)) (node (lf 1335331) (lf 7896161312436369653788) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 6272559594774731063308) (lf 14564253833) (lf 14564253833)) (lf 61029808136231)) (node (node (lf 5436219409) (lf 810733703893778460) (lf 5436219409) (lf 5436219409)) (node (lf 6862972516324592599178) (lf 8855355988668131672116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 8560054943508725055508) (lf 16040714439) (lf 16040714439)) (lf 13577312605488510795824)) (node (node (lf 100615582834835) (lf 963886877818667092) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025196665124454420) (lf 8486457149184428113996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 7674755346455666966554) (lf 135804250415303) (lf 135804250415303)) (lf 17248952545)) (node (node (lf 18143888236557) (lf 7896026202248525037592) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 5460866824533992112136) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 8191291214212866113584) (lf 15101305045) (lf 15101305045)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 990879889489084556) (lf 954846689926742040) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 5903651732698609958920) (lf 13624729795) (lf 13624729795)) (node (lf 123160269340830) (lf 8781695123058330501190) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 810742502000967812) (lf 810742496966901804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175202411205714526218) (lf 7674539165976971395084) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 8121032807)) (node (node (lf 12013707411) (lf 819754091852234763) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 8855473082258443518004) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 8559982887014198624278) (lf 15101206673) (lf 15101206673)) (lf 958549)) (node (node (lf 48929945346057) (lf 136347495645195) (lf 48929945346057) (lf 48929945346057)) (node (lf 855784546461073558) (lf 9150621005030519259220) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348761) (lf 8560262115688654241824) (lf 53332287348761) (lf 53332287348761)) (lf 3162383))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 12819112095) (lf 8855473066865280729112) (lf 12819112095) (lf 12819112095)) (node (lf 1613957) (lf 7010510420318724866056) (lf 1613957) (lf 1613957)) (lf 123710025212113)) (node (node (lf 647199) (lf 136348502523915) (lf 647199) (lf 647199)) (node (lf 2617548809) (lf 9150503889449974857772) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939107644646129676) (lf 8560181039900245147660) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15973564586)) (node (node (lf 117108257235091) (lf 918834388602028086) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 8855392018564662329398) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 7969849206241004863510) (lf 48933972254741) (lf 48933972254741)) (lf 16577781975)) (node (node (lf 119307280507017) (lf 6641530511643681980440) (lf 119307280507017) (lf 119307280507017)) (node (lf 1405189058061565976) (lf 8855473106447699329120) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 136903762043033) (lf 8560081975002093977638) (lf 136903762043033) (lf 136903762043033)) (lf 3244315))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 10805829789) (lf 9150395794262824747036) (lf 10805829789) (lf 10805829789)) (node (lf 15503843527) (lf 8560181037701221892104) (lf 15503843527) (lf 15503843527)) (lf 1594330349826490402)) (node (node (lf 1695919) (lf 83568923705355) (lf 1695919) (lf 1695919)) (node (lf 860169) (lf 8264961099116549947444) (lf 860169) (lf 860169)) (node (lf 7449731147) (lf 7674539170375017906196) (lf 7449731147) (lf 7449731147)) (lf 1080995317645164718)) (node (node (lf 7822230218758660702340) (lf 1116992772206690358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 7896161328929044070458) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 7305631313796454940698) (lf 52232775720983) (lf 52232775720983)) (lf 761917)) (node (node (lf 85232590957989897410068490) (lf 6862999526919656341528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094124061) (lf 936833392740794394) (lf 4094124061) (lf 4094124061)) (node (lf 12765561280206010400794) (lf 8781650069469870669862) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3309863))) (node (node (node (lf 221195) (lf 3408241) (lf 221195) (lf 221195)) (node (lf 11208532131) (lf 8855392004271011168284) (lf 11208532131) (lf 11208532131)) (node (lf 14027366537) (lf 7305577262904345001996) (lf 14027366537) (lf 14027366537)) (lf 135805726957799)) (node (node (lf 14026940557) (lf 85770967400476) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238059478307651620) (lf 8265096207105371308084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192783) (lf 7231979442191768993812) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625)) (node (node (lf 118209782161559) (lf 1035944471588290644) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517749035156) (lf 1008918473160212556) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631447) (lf 8560262112390119358490) (lf 122609976631447) (lf 122609976631447)) (lf 3195139)) (node (node (lf 33537319477269) (lf 8855256894083166552088) (lf 33537319477269) (lf 33537319477269)) (node (lf 17248542897) (lf 5534689829625983565832) (lf 17248542897) (lf 17248542897)) (node (lf 14832803997) (lf 8560289146082511536176) (lf 14832803997) (lf 14832803997)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 155653) (lf 155653)) (node (lf 85837127663781805736280076) (lf 8486340027006813945880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17181425824) (lf 8191020976244990836744) (lf 17181425824) (lf 17181425824)) (node (lf 53332690034767) (lf 7674737355146901635140) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1400971) (lf 3359091) (lf 1400971) (lf 1400971)) (node (lf 12013887651) (lf 1035913683048022044) (lf 12013887651) (lf 12013887651)) (node (lf 14564335753) (lf 8559955859918876213260) (lf 14564335753) (lf 14564335753)) (lf 135805726941351)) (node (node (lf 14027071633) (lf 810742494416699399) (lf 14027071633) (lf 14027071633)) (node (lf 95119232770189) (lf 8265105214304626065460) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 7453376399873705295892) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1153054011328954544)) (node (node (lf 7896026202252887867526) (lf 1008923973335646294) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691307031) (lf 9150666036628746534988) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571270) (lf 8781397864592202580000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3482023))) (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 2214846487) (lf 963853889181499416) (lf 2214846487) (lf 2214846487)) (node (lf 1459208065340948484) (lf 7674566185375712411656) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 53332690051153) (lf 8781650092559614853200) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88859811120685952352403462) (lf 6863008545114027376684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198019) (lf 7969714092754625363980) (lf 13893198019) (lf 13893198019)) (lf 1908967)) (node (node (lf 12013756563) (lf 963869282075574283) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 7822338321638029361206) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 8560009908611962896406) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 1677893641) (lf 1117015861950873696) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 8486511197877514797142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769369) (lf 7969741127546529169444) (lf 66526963769369) (lf 66526963769369)) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 12819095703) (lf 6862963500321660567580) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8560036922513145774088) (lf 1630279) (lf 1630279)) (lf 123710025113761)) (node (node (lf 1302673) (lf 819738698689216523) (lf 1302673) (lf 1302673)) (node (lf 860199) (lf 9150548925446248644652) (lf 860199) (lf 860199)) (node (lf 936861435992506508) (lf 8560289126291302236172) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584211047)) (node (node (lf 99516339658901) (lf 100061598367751) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 9150548930943806783542) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785989) (lf 8560181045397803286550) (lf 121510330785989) (lf 121510330785989)) (lf 8121147481)) (node (node (lf 720660063086346376) (lf 8264843990133075312664) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11584834534455804051482) (lf 999873891919446024) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368537) (lf 8781505954281794551846) (lf 14564368537) (lf 14564368537)) (lf 3440925))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 123705863938193) (lf 8855256896282189807644) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253893) (lf 8560262102494514708488) (lf 14564253893) (lf 14564253893)) (lf 1605796)) (node (node (lf 3288473613) (lf 1035911484024225803) (lf 3288473613) (lf 3288473613)) (node (lf 10994520702001000833034) (lf 837768492777685044) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14027448519) (lf 7305631310497920057364) (lf 14027448519) (lf 14027448519)) (lf 62129856913489)) (node (node (lf 47830836371475) (lf 1116994971229945914) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388643) (lf 1116994970223067194) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 8191102050933888303130) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640652382)) (node (node (lf 6862900449933387776138) (lf 8264952076524132401176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 1044926380867649574) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 8560262121186212380714) (lf 6241869853) (lf 6241869853)) (lf 3375405)))) (node (node (node (node (lf 548875) (lf 3547567) (lf 548875) (lf 548875)) (node (lf 88521223397517) (lf 7896125281440327368728) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 6124994647185017716744) (lf 4765294659) (lf 4765294659)) (node (lf 6510338079) (lf 8560199086184591867974) (lf 6510338079) (lf 6510338079))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413499043) (lf 9150620974244193681436) (lf 99517413499043) (lf 99517413499043)) (node (lf 972891882010476680) (lf 7674521151578461880332) (lf 972891882010476680) (lf 972891882010476680)) (lf 1108016365787996326)) (node (node (lf 1543675923) (lf 1035922479140667403) (lf 1543675923) (lf 1543675923)) (node (lf 95119165653132) (lf 1008905279020679220) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206735) (lf 7969930269934786052116) (lf 15101206735) (lf 15101206735)) (lf 679987)) (node (node (lf 18143619768341) (lf 1035945568885194763) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 9150548947436481200212) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061472918) (lf 7453376406470775062560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 4228112411) (lf 9150548914451132366872) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 6125057697579801018376) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 8781695136252470034526) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 819750800901554310) (lf 819749696221659180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 8191102043237306908684) (lf 44535388921869) (lf 44535388921869)) (lf 1974505)) (node (node (lf 29139004497941) (lf 1035926877187244043) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 8486421108292781178934) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 8191102048734865047574) (lf 5839151123) (lf 5839151123)) (lf 974903)) (node (node (lf 5972959257) (lf 1117019159478976523) (lf 5972959257) (lf 5972959257)) (node (lf 450585) (lf 9150621006130030886998) (lf 450585) (lf 450585)) (node (lf 14564384981) (lf 8560081973902582349860) (lf 14564384981) (lf 14564384981)) (lf 3162391))) (node (node (node (lf 13221568645) (lf 3342681) (lf 13221568645) (lf 13221568645)) (node (lf 53328528793629) (lf 6862999529118679597084) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736550504384708614) (lf 8191147077034557440008) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8302034753247350751392)) (node (node (lf 1433739) (lf 837753097467133963) (lf 1433739) (lf 1433739)) (node (lf 7046832165) (lf 9150620983040286703660) (lf 7046832165) (lf 7046832165)) (node (lf 1695823) (lf 7674521155976508391444) (lf 1695823) (lf 1695823)) (lf 16175194343)) (node (node (lf 117110136316053) (lf 1008906381149601846) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 1116992771199811638) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573217428) (lf 8191291199919214952470) (lf 990910679573217428) (lf 990910679573217428)) (lf 1153058410315186392)) (node (node (lf 972865490711134344) (lf 6641602569237720039448) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911211163) (lf 747674511809495052) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930329) (lf 8781541983078813581350) (lf 136904298930329) (lf 136904298930329)) (lf 3211553))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (node (lf 15100813465) (lf 918820091930968092) (lf 15100813465) (lf 15100813465)) (node (lf 15638077639) (lf 5903624713299868942348) (lf 15638077639) (lf 15638077639)) (lf 61029942616103)) (node (node (lf 5435957257) (lf 1116976278524854283) (lf 5435957257) (lf 5435957257)) (node (lf 12550774955) (lf 7822338320538517733428) (lf 12550774955) (lf 12550774955)) (node (lf 14966972619) (lf 8191075026037589147668) (lf 14966972619) (lf 14966972619)) (lf 62129454063665)) (node (node (lf 84023517546404981246148614) (lf 1117004865827602443) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 7896161338824648720460) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 7674737332057157451802) (lf 119311441748119) (lf 119311441748119)) (lf 17249018097)) (node (node (lf 837756402512576650) (lf 6863008534118911098904) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325111) (lf 999913474338046032) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 8560181059691454447664) (lf 6241820749) (lf 6241820749)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506840682637) (lf 8855355973274968883224) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 8191029983444245594120) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 8560262136579375169606) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148121765) (lf 7527082324569524437036) (lf 12148121765) (lf 12148121765)) (node (lf 1044953874766004360) (lf 6125012663782550487052) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1908841)) (node (node (lf 82814444134824463330082835) (lf 1116987274916986924) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719399) (lf 8486511179185817124916) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 8560262109091584475156) (lf 16174948557) (lf 16174948557)) (lf 1728691)) (node (node (lf 2214797335) (lf 126450683035659) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322663) (lf 8855446078252865290324) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 7969930276531855818784) (lf 66526426882133) (lf 66526426882133)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 6375858207) (lf 8486511163792654336024) (lf 6375858207) (lf 6375858207)) (node (lf 1679557) (lf 8191093033839028895752) (lf 1679557) (lf 1679557)) (lf 12986944728738332016672)) (node (node (lf 385035) (lf 3506559) (lf 385035) (lf 385035)) (node (lf 8486322024707295297670) (lf 9150404810258172526636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 8560145011103226118156) (lf 59928820162573) (lf 59928820162573)) (lf 1949898)) (node (node (lf 83417800140907063963435012) (lf 1116991672963498036) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 954863182601158710) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 7453277321781414592534) (lf 14430134467) (lf 14430134467)) (lf 16712130791)) (node (node (lf 119307280507029) (lf 1117024657037197323) (lf 119307280507029) (lf 119307280507029)) (node (lf 991285) (lf 1117015860944044122) (lf 991285) (lf 991285)) (node (lf 123709622509721) (lf 7674638259462424887334) (lf 123709622509721) (lf 123709622509721)) (lf 3293463))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 87046200935750735069642768) (lf 8264952078723155656732) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430036163) (lf 7674737322161552801800) (lf 14430036163) (lf 14430036163)) (lf 9445746396616225063072)) (node (node (lf 1695879) (lf 963853892201398296) (lf 1695879) (lf 1695879)) (node (lf 401417) (lf 7822239241346715402292) (lf 401417) (lf 401417)) (node (lf 7449747535) (lf 6051225691885624573972) (lf 7449747535) (lf 7449747535)) (lf 132507192058031)) (node (node (lf 6641530511650192507012) (lf 1080963975187660854) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 9150666024534118629430) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 8560289131788860375062) (lf 1761367) (lf 1761367)) (lf 140754200363224)) (node (node (lf 50031738740763) (lf 8855211858086892765208) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816283967642) (lf 1044912087216488460) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765570287955625001034) (lf 8191327237512327004198) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211559))) (node (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2885984291) (lf 954848888949997596) (lf 2885984291) (lf 2885984291)) (node (lf 15637995657) (lf 6493920523659648335884) (lf 15637995657) (lf 15637995657)) (lf 108203214782563847118798918)) (node (node (lf 9731940489) (lf 819740903148535836) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 9150503893848021368884) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8191147083631627206676) (lf 16040845519) (lf 16040845519)) (lf 13577312604388730732592)) (node (node (lf 118207768879251) (lf 116554273030151) (lf 118207768879251) (lf 118207768879251)) (node (lf 99517816152213) (lf 9150539935839179931724) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 8191291202118238208026) (lf 119311441649815) (lf 119311441649815)) (lf 2105585)) (node (node (lf 33537319477275) (lf 819738701105381400) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819292319) (lf 5682227753418909384712) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 8560226095687728234544) (lf 15101305037) (lf 15101305037)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 990878240020267148) (lf 8265096191712208519192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 8191047997842755108872) (lf 14161600707) (lf 14161600707)) (node (lf 123160269275294) (lf 8560226109981379395658) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368103) (lf 8264952087519248678956) (lf 1368103) (lf 1368103)) (node (lf 12175256455500821782538) (lf 7969687071156861091852) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 8121098345)) (node (node (lf 14161191059) (lf 819754097556504628) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 9150620987438333214772) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 6493974572352735019030) (lf 16174948497) (lf 16174948497)) (lf 958517)) (node (node (lf 5972893719) (lf 136348770959450) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974220161190) (lf 9150666041026793046100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882073) (lf 8560289137286418513952) (lf 66526426882073) (lf 66526426882073)) (lf 3211535))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 14966595743) (lf 9150620972045170425880) (lf 14966595743) (lf 14966595743)) (node (lf 14295867589) (lf 7305658325498614562824) (lf 14295867589) (lf 14295867589)) (lf 123710025179345)) (node (node (lf 647215) (lf 702645113813434392) (lf 647215) (lf 647215)) (node (lf 401447) (lf 7896161321232462676012) (lf 401447) (lf 401447)) (node (lf 100344827939109294114897932) (lf 8191291194421656813580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7584194637)) (node (node (lf 99516339626131) (lf 954863185621057590) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703087) (lf 9150539923744552026166) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400632900) (lf 8191210135125922136086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781943)) (node (node (lf 88520954912905) (lf 6715317487938654404632) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 9150621011627589025888) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 8781442903887011250214) (lf 15101272277) (lf 15101272277)) (lf 3277083))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (node (lf 10805829785) (lf 7822239228152575868956) (lf 10805829785) (lf 10805829785)) (node (lf 15503909063) (lf 8781541966586139164680) (lf 15503909063) (lf 15503909063)) (lf 15637979301)) (node (node (lf 7600842271574581133446) (lf 1008889888475185176) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10920940892388130586632) (lf 8486322028001467220020) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 6375989319) (lf 7969687075554907602964) (lf 6375989319) (lf 6375989319)) (lf 1974385)) (node (node (lf 7822230220957683957892) (lf 1116992771199516683) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 8265096210403906191418) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 7674566195271317061658) (lf 48934106488855) (lf 48934106488855)) (lf 1711431637323710524)) (node (node (lf 87421711769747) (lf 7527082313574408159256) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094074925) (lf 792721503199559712) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 8781695105466144456742) (lf 1810525) (lf 1810525)) (lf 3408169))) (node (node (node (lf 352267) (lf 3441009) (lf 352267) (lf 352267)) (node (lf 11476967587) (lf 9150539909450900865052) (lf 11476967587) (lf 11476967587)) (node (lf 15638143173) (lf 7453151215494289850380) (lf 15638143173) (lf 15638143173)) (lf 131407277777095)) (node (node (lf 10805715081) (lf 1008892087498440732) (lf 10805715081) (lf 10805715081)) (node (lf 90673421184014633310388236) (lf 8486457135990288580660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192781) (lf 7305766418486741418004) (lf 62128917192781) (lf 62128917192781)) (lf 141303419117745)) (node (node (lf 118209782145171) (lf 1035944469373550603) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148048020) (lf 1117004865827717196) (lf 12148048020) (lf 12148048020)) (node (lf 135804653068487) (lf 8560289133987883630618) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 33537319477261) (lf 9150404799263056248856) (lf 33537319477261) (lf 33537319477261)) (node (lf 17248542881) (lf 5682263782215928414216) (lf 17248542881) (lf 17248542881)) (node (lf 14832738461) (lf 8560181067388035842110) (lf 14832738461) (lf 14832738461)) (lf 3391803))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 548869) (lf 548869)) (node (lf 85837127663780156267462668) (lf 8855274908481676066840) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750240481440) (lf 8559955857719852957704) (lf 140750240481440) (lf 140750240481440)) (node (lf 6510338139) (lf 8191327254005001420868) (lf 6510338139) (lf 6510338139))) (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 801734203301724323) (lf 1116978477548650524) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 15638077577) (lf 8781316788803793485836) (lf 15638077577) (lf 15638077577)) (lf 131407143297191)) (node (node (lf 14027202705) (lf 810742494416699403) (lf 14027202705) (lf 14027202705)) (node (lf 97318390243469) (lf 8486466143189543338036) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771728) (lf 7674737328758622568468) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974931)) (node (node (lf 7896026205551489900678) (lf 1008923970718318603) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 8265105231896812109908) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 8191147090228696973344) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3514795))) (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 4228128799) (lf 8265105198911463276568) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 7969714090555602108424) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 8781695128555888640080) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005338427555) (lf 7527091331768779194412) (lf 127005338427555) (lf 127005338427555)) (node (lf 927853687049044106) (lf 8560009903114404757516) (lf 927853687049044106) (lf 927853687049044106)) (lf 16175145191)) (node (node (lf 14161240211) (lf 98965106933812) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 7896125297933001785398) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8560027923010472411158) (lf 6107603027) (lf 6107603027)) (lf 8121147447)) (node (node (lf 5972893717) (lf 1117015860944044043) (lf 5972893717) (lf 5972893717)) (node (lf 450613) (lf 8855446079352376918102) (lf 450613) (lf 450613)) (node (lf 12691792317210438565912) (lf 8191102056431446442020) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3424531))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 14966579351) (lf 7822194192156302082076) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 8781397851398063046664) (lf 56630687883331) (lf 56630687883331)) (lf 123709890961569)) (node (node (lf 1433745) (lf 819738704393715736) (lf 1433745) (lf 1433745)) (node (lf 7046750217) (lf 1116987273641672748) (lf 7046750217) (lf 7046750217)) (node (lf 990906280989769868) (lf 5682272796012252938260) (lf 990906280989769868) (lf 990906280989769868)) (lf 7584211023)) (node (node (lf 117108525703317) (lf 100064618561590) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686383) (lf 1008906378532306998) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 7674755344256643710998) (lf 117112149942421) (lf 117112149942421)) (lf 8121032793)) (node (node (lf 7969714099905612644488) (lf 8486204919017992585240) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11584834534455803985946) (lf 1044909888193232904) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136903762026649) (lf 8191237165519779430438) (lf 136903762026649) (lf 136903762026649)) (lf 3490077))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 15100813469) (lf 9150404801462079504412) (lf 15100813469) (lf 15100813469)) (node (lf 15637995717) (lf 8560289124092278980616) (lf 15637995717) (lf 15637995717)) (lf 15570862244)) (node (node (lf 5435957261) (lf 1080947482513244184) (lf 5435957261) (lf 5435957261)) (node (lf 10994520702000933650442) (lf 8264979113515059462196) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 7453205263087864905748) (lf 14966989007) (lf 14966989007)) (lf 62129856716849)) (node (node (lf 47832447049751) (lf 1116994970222805003) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 9150593969139103825978) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 8560036932408750424090) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 210014640652350)) (node (node (lf 711654513434574986) (lf 8486313005409049673752) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4228341791) (lf 999895882152001584) (lf 4228341791) (lf 4228341791)) (node (lf 6510321749) (lf 8560145030894435418160) (lf 6510321749) (lf 6510321749)) (lf 3391789)))) (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (node (lf 121506840682651) (lf 918817892907712536) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 6493929528659879837704) (lf 5033730115) (lf 5033730115)) (node (lf 6376087639) (lf 8191291226307494019142) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185315) (lf 9150666010240467468316) (lf 11611185315) (lf 11611185315)) (node (lf 1044949476048404616) (lf 7969669056758351577100) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1071984270166769830)) (node (node (lf 1812111379) (lf 1116987273641295879) (lf 1812111379) (lf 1812111379)) (node (lf 96768634421388) (lf 1035926877187555380) (lf 96768634421388) (lf 96768634421388)) (node (lf 16174948559) (lf 8191291198819703324692) (lf 16174948559) (lf 16174948559)) (lf 13651122103079349665842)) (node (node (lf 1677910037) (lf 1080981567373705302) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841239) (lf 1008922871206723668) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 7674737335355692335136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 6375596059) (lf 1008889885857890328) (lf 6375596059) (lf 6375596059)) (node (lf 13758931139) (lf 6493992579054663139336) (lf 13758931139) (lf 13758931139)) (lf 12986944728738600517712)) (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (node (lf 1035923583015338118) (lf 8264961094718503436332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 8560036924712169029644) (lf 42336231399437) (lf 42336231399437)) (lf 2040041)) (node (node (lf 46731190542357) (lf 1116991671687872519) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 8855355989767643299894) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 8560036930209727168534) (lf 14430150867) (lf 14430150867)) (lf 7986798679)) (node (node (lf 5972893705) (lf 1117019160754192486) (lf 5972893705) (lf 5972893705)) (node (lf 991287) (lf 9150666042126304673878) (lf 991287) (lf 991287)) (node (lf 119311441764505) (lf 8560145024297365651492) (lf 119311441764505) (lf 119311441764505)) (lf 3211543))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 53328528777241) (lf 7527082315773431414812) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511622) (lf 8560081958509419560968) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9445746397716005191840)) (node (node (lf 1695883) (lf 918817891967762443) (lf 1695883) (lf 1695883)) (node (lf 303113) (lf 9150666019036560490540) (lf 303113) (lf 303113)) (node (lf 5436465227) (lf 7969669061156398088212) (lf 5436465227) (lf 5436465227)) (lf 16175194319)) (node (node (lf 99516339626117) (lf 1008906378532012043) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328720) (lf 8855446061760190873654) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 972894631594852500) (lf 8560226081394077073430) (lf 972894631594852500) (lf 972894631594852500)) (lf 140754200477928)) (node (node (lf 972865490711117960) (lf 6715389545532692463640) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155454634) (lf 792710508083281932) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711884953) (lf 8191291208715307974694) (lf 16711884953) (lf 16711884953)) (lf 3244321))) (node (node (node (lf 9739988966106397196292) (lf 3457383) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15100813457) (lf 8265060165114212745244) (lf 15100813457) (lf 15100813457)) (node (lf 14027382921) (lf 6051198665889813790732) (lf 14027382921) (lf 14027382921)) (lf 57731273252903)) (node (node (lf 3288604689) (lf 1116976279800709144) (lf 3288604689) (lf 3288604689)) (node (lf 12550791339) (lf 918833286070501428) (lf 12550791339) (lf 12550791339)) (node (lf 16040714443) (lf 8560009907512451268628) (lf 16040714443) (lf 16040714443)) (lf 13577312605488510992464)) (node (node (lf 84023517546408279848181766) (lf 1117004867103031372) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187605) (lf 954875277229064268) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881991) (lf 8191246166121964421146) (lf 122610110881991) (lf 122610110881991)) (lf 17249018081)) (node (node (lf 1286173) (lf 7527091320773662916632) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 1071971068376105040) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 7969903263730184568880) (lf 6241820701) (lf 6241820701)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 720662262378037388) (lf 9150503878454858579992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 8559964864919107715080) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340878) (lf 8560289158177139441734) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185285) (lf 7822230229749414133804) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 6272586616372495335436) (lf 1663051) (lf 1663051)) (lf 66528037642343)) (node (node (lf 10134659219) (lf 819754091852234759) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 8855446060660679245876) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 6493947550754970746902) (lf 14027432081) (lf 14027432081)) (lf 16510501042)) (node (node (lf 48930482233367) (lf 136347495645191) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322647) (lf 9150593983432754987092) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 8560226086891635212320) (lf 48934106603545) (lf 48934106603545)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 10805829787) (lf 8855446045267516456984) (lf 10805829787) (lf 10805829787)) (node (lf 1745093) (lf 8560027915313891016712) (lf 1745093) (lf 1745093)) (lf 12986944727638820388896)) (node (node (lf 647179) (lf 3539327) (lf 647179) (lf 647179)) (node (lf 3288653861) (lf 8264979109117012951084) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114947140) (lf 7453376395475658784780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1949866)) (node (node (lf 86321931657363) (lf 837769595309211702) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 8265096208204882935862) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 8191147084731138834454) (lf 14430134419) (lf 14430134419)) (lf 16712130775)) (node (node (lf 88520954929289) (lf 1117024658312331376) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120606745) (lf 1117019159478976602) (lf 8120606745) (lf 8120606745)) (node (lf 16711885015) (lf 7969786164642314584102) (lf 16711885015) (lf 16711885015)) (lf 3326231))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 10625756950164884619280) (lf 8486313007608072929308) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503777987) (lf 7969885227341442498568) (lf 15503777987) (lf 15503777987)) (lf 6913024067)) (node (node (lf 1433759) (lf 963853888912556043) (lf 1433759) (lf 1433759)) (node (lf 860209) (lf 7896026217641687826484) (lf 860209) (lf 860209)) (node (lf 5302214727) (lf 6125012668180596998164) (lf 5302214727) (lf 5302214727)) (lf 16040911055)) (node (node (lf 7822122132367603810436) (lf 1080963973643681803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 918836584605384762) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587207) (lf 6051252716781923729434) (lf 48934106587207) (lf 48934106587207)) (lf 893021)) (node (node (lf 85231410240267290920763402) (lf 9150359763266782461976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124085) (lf 936830094205911060) (lf 4094124085) (lf 4094124085)) (node (lf 12765570287955625000986) (lf 8560262118987189125158) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227943))) (node (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 2886000675) (lf 8265096193911231774748) (lf 2886000675) (lf 2886000675)) (node (lf 14564335813) (lf 7010429357724455305228) (lf 14564335813) (lf 14564335813)) (lf 108203214782563847118798886)) (node (node (lf 10805715085) (lf 918820095219302428) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 7896161325630509187124) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 8560081965106489327636) (lf 1712209) (lf 1712209)) (lf 132507192074417)) (node (node (lf 100615985504407) (lf 1008922873824018516) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148162724) (lf 8265105227498765598796) (lf 12148162724) (lf 12148162724)) (node (lf 135804250415255) (lf 8560226083593100328986) (lf 135804250415255) (lf 135804250415255)) (lf 2105569)) (node (node (lf 15944730714125) (lf 8264961083723387158552) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 5903588682303826657288) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101304989) (lf 8191327243009885143088) (lf 15101304989) (lf 15101304989)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 990879889489035404) (lf 8486457120597125791768) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161633475) (lf 8559982879317617229832) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 8560262138778398425162) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691372583) (lf 8486313016404165951532) (lf 3691372583) (lf 3691372583)) (node (lf 12175256455500754599946) (lf 6051252709085342334988) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1621361844068098150)) (node (node (lf 10403111059) (lf 837768495797583924) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 9150666023434607001652) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 7674566193072293806102) (lf 132506252353681) (lf 132506252353681)) (lf 2023543)) (node (node (lf 18143619751945) (lf 1035951068658057312) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161174) (lf 1035945568885227606) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769429) (lf 8781695102167609573408) (lf 66526963769429) (lf 66526963769429)) (lf 3244303))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 10671579287) (lf 9150666008041444212760) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 7674593206973476683784) (lf 117111747289221) (lf 117111747289221)) (lf 141302345490649)) (node (node (lf 81605370723245044590002182) (lf 702645106632753163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288653833) (lf 8265096202707324796972) (lf 3288653833) (lf 3288653833)) (node (lf 121509793849541) (lf 8560226075896518934540) (lf 121509793849541) (lf 121509793849541)) (lf 7584194605)) (node (node (lf 117108525670547) (lf 954863182198259723) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703085) (lf 963870381855916086) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632852) (lf 8560145016600784257046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577650871)) (node (node (lf 119307817394325) (lf 7822122132363240767512) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576115739) (lf 9150666047623862812768) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 7969849215037097885734) (lf 136904298930389) (lf 136904298930389)) (lf 3326235))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (node (lf 15100813471) (lf 7896026204447548293148) (lf 15100813471) (lf 15100813471)) (node (lf 127008023044291) (lf 8191291192222633558024) (lf 127008023044291) (lf 127008023044291)) (lf 1900740)) (node (node (lf 1187857) (lf 1008889885857349643) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 8855256909476329340980) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8559982885914686996500) (lf 7449731143) (lf 7449731143)) (lf 62129856946281)) (node (node (lf 7822230220957885309060) (lf 1116992772475125814) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 9150539925943575281722) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 7969714100451206758426) (lf 47834326425623) (lf 47834326425623)) (lf 2105565)) (node (node (lf 102815008792731) (lf 7822230218754297856024) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074909) (lf 999887086058979360) (lf 4094074909) (lf 4094074909)) (node (lf 6510321755) (lf 8560081977201117233194) (lf 6510321755) (lf 6510321755)) (lf 3424553))) (node (node (node (lf 614411) (lf 3457393) (lf 614411) (lf 614411)) (node (lf 12013838499) (lf 8265105201110486532124) (lf 12013838499) (lf 12013838499)) (node (lf 14564237449) (lf 7674512144379207122956) (lf 14564237449) (lf 14564237449)) (lf 131407277777063)) (node (node (lf 11879456905) (lf 1035913683047514123) (lf 11879456905) (lf 11879456905)) (node (lf 90673421238059478307602444) (lf 8855392017465150701620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395921) (lf 7674701299961603538964) (lf 53331750395921) (lf 53331750395921)) (lf 1153054011731804368)) (node (node (lf 118209782210711) (lf 1117009264881107028) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 9150593979034708475980) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 6494001599448057430048) (lf 122609976533143) (lf 122609976533143)) (lf 3260675)) (node (node (lf 51129505521677) (lf 7527109335172172431384) (lf 51129505521677) (lf 51129505521677)) (node (lf 17248428193) (lf 5903624711100845686792) (lf 17248428193) (lf 17248428193)) (node (lf 1008927826794610844) (lf 8560226103384309628990) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3440955))))) (node (node (node (node (node (lf 155659) (lf 3309887) (lf 155659) (lf 155659)) (node (lf 85837127663781805736230924) (lf 9150422813661565763608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17181311136) (lf 8781316786604770230280) (lf 17181311136) (lf 17181311136)) (node (lf 6510338135) (lf 7674755370644922777670) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932933) (lf 3424627) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 15638143113) (lf 6124994649384040972300) (lf 15638143113) (lf 15638143113)) (lf 135805189808295)) (node (node (lf 7674638256168252833928) (lf 819749693805658123) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470564) (lf 8855401024664405458996) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396716473473078755344) (lf 8560181044298291658772) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 1008923973604081750) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 8486466160781729382484) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 8560081971703559094304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761))) (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 6375612447) (lf 8486466127796380549144) (lf 6375612447) (lf 6375612447)) (node (lf 14295802051) (lf 8191075019440519381000) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 8560289168072744091736) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 127005875298467) (lf 7822239236948668891180) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 8560027917512914272268) (lf 1679437) (lf 1679437)) (lf 16712016103)) (node (node (lf 7748434236364146507923) (lf 1008905281637974068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 918834385582129206) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 6494001593950499291158) (lf 6107619411) (lf 6107619411)) (lf 974951)) (node (node (lf 2214797321) (lf 1080990361923141643) (lf 2214797321) (lf 2214797321)) (node (lf 3691421721) (lf 9150593984532266614870) (lf 3691421721) (lf 3691421721)) (node (lf 12691900407449987498008) (lf 8560036937906308562980) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 14966841503) (lf 9150359765465805717532) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 8560054936911655288840) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 123709890896033)) (node (node (lf 1695889) (lf 837753097467133959) (lf 1695889) (lf 1695889)) (node (lf 401445) (lf 9150593961442522431532) (lf 401445) (lf 401445)) (node (lf 990904631520952460) (lf 5903633724897170210836) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584210991)) (node (node (lf 99516071190661) (lf 100061598367755) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686289) (lf 1035927976699183158) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 8560199059796312801302) (lf 121510330671253) (lf 121510330671253)) (lf 13872496543863466164312)) (node (node (lf 972865490711134356) (lf 8855139800492854706200) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11584825526706189451290) (lf 720652914045222924) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711950553) (lf 8560172046994641551398) (lf 16711950553) (lf 16711950553)) (lf 3522845))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (node (lf 10805780625) (lf 9150422815860589019164) (lf 10805780625) (lf 10805780625)) (node (lf 13356277897) (lf 5534689831825006821388) (lf 13356277897) (lf 13356277897)) (lf 1892455)) (node (node (lf 2214731785) (lf 1080947480969019403) (lf 2214731785) (lf 2214731785)) (node (lf 11745468587) (lf 8855274923874838855732) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 7674566191972782178324) (lf 16040730831) (lf 16040730831)) (lf 62129722695761)) (node (node (lf 84022336846697872777953286) (lf 1035940071326973963) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 9150620990736868098106) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 8560054946807259938842) (lf 122610110882003) (lf 122610110882003)) (lf 210014640521278)) (node (node (lf 837756402579759242) (lf 8855247886883911794712) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228309039) (lf 999907976779907142) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 8191237171017337569328) (lf 6510321741) (lf 6510321741)) (lf 3457325)))) (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (node (lf 88521223348365) (lf 8265060162915189489688) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 7674521149379438624776) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 8560226107782356140102) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148056227) (lf 6715425585324827770924) (lf 12148056227) (lf 12148056227)) (node (lf 1044953874094915720) (lf 8559964867118130970636) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1108013067185733798)) (node (node (lf 1812127763) (lf 1116987274648551468) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 1080962874132348980) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 8560226080294565445652) (lf 132506252353743) (lf 132506252353743)) (lf 2023635)) (node (node (lf 48929945346069) (lf 1117010364392734806) (lf 48929945346069) (lf 48929945346069)) (node (lf 100617327796375) (lf 1117009263874228308) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 8560181050895361425440) (lf 1777753) (lf 1777753)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 4228112407) (lf 1035911484024766488) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 7674584199774221926408) (lf 14295802051) (lf 14295802051)) (lf 12986944728738600517664)) (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (node (lf 1035927981061849222) (lf 8486322023603420708908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 8191147079233580695564) (lf 59928820162629) (lf 59928820162629)) (lf 16712081641)) (node (node (lf 46732801155093) (lf 1116991672695062580) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 9150503894947532996662) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8781397859094644441110) (lf 14295916739) (lf 14295916739)) (lf 7986798647)) (node (node (lf 88520954929301) (lf 1117024657037197319) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120623129) (lf 1035951066443415642) (lf 8120623129) (lf 8120623129)) (node (lf 15101272279) (lf 8560054953404329705510) (lf 15101272279) (lf 15101272279)) (lf 3227927))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 53328528777233) (lf 7822230220953321111580) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821735768159698950) (lf 8560145008904202862600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9445746397716005126304)) (node (node (lf 1302663) (lf 954846692946640920) (lf 1302663) (lf 1302663)) (node (lf 860197) (lf 6863008549512073887796) (lf 860197) (lf 860197)) (node (lf 5436465223) (lf 8191029990041315360788) (lf 5436465223) (lf 5436465223)) (lf 16175194287)) (node (node (lf 117110136348821) (lf 1035927978913873974) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 9150593966940080570422) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 8191327228716233981974) (lf 990909030104334484) (lf 990909030104334484)) (lf 140754200477912)) (node (node (lf 1269787) (lf 7822194189957278826520) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 936825696159399948) (lf 104466155454618) (lf 104466155454618)) (node (lf 9150593986187843240088) (lf 8560226090190170095654) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3277089))) (node (node (node (lf 10268778629) (lf 3309929) (lf 10268778629) (lf 10268778629)) (node (lf 8264866511433774596240) (lf 9150503880653881835548) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15638143175) (lf 6124985642184786214924) (lf 15638143175) (lf 15638143175)) (lf 61029808365639)) (node (node (lf 5436088337) (lf 774704907143184412) (lf 5436088337) (lf 5436088337)) (node (lf 12550758563) (lf 8265060178308352278580) (lf 12550758563) (lf 12550758563)) (node (lf 14966972615) (lf 8560036929110215540756) (lf 14966972615) (lf 14966972615)) (lf 13577312605488510992432)) (node (node (lf 84023517546408279781031942) (lf 963886877550231636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074901) (lf 8265096220299510841420) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881943) (lf 8560181047596826542106) (lf 122610110881943) (lf 122610110881943)) (lf 2105593)) (node (node (lf 18143888236565) (lf 7822239225953552613400) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 1071978764957499486) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 8560199074089963962416) (lf 6241755165) (lf 6241755165)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 990879889489084564) (lf 7896161310237346398232) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 8781325793804024987656) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 8781650087062056714310) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056197) (lf 7896017206044386557996) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 7305604284502109274124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7584161895)) (node (node (lf 10403094675) (lf 819754097288069172) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 9150593965840568942644) (lf 7449485359) (lf 7449485359)) (node (lf 16175079633) (lf 7674539171474529533974) (lf 16175079633) (lf 16175079633)) (lf 991349)) (node (node (lf 1677910025) (lf 136348502523994) (lf 1677910025) (lf 1677910025)) (node (lf 135801968320663) (lf 8855473099850629562452) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 8191327234213792120864) (lf 66526963769431) (lf 66526963769431)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 10805829783) (lf 9150593950447406153752) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 6494001586253917896712) (lf 14295801989) (lf 14295801989)) (lf 123710025212121)) (node (node (lf 385055) (lf 117656804573195) (lf 385055) (lf 385055)) (node (lf 319525) (lf 9150422824656682041388) (lf 319525) (lf 319525)) (node (lf 100344827939109294114947084) (lf 7674737324360576057356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1654954)) (node (node (lf 99516071190675) (lf 837769590141796363) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 8486457137089800208438) (lf 16040583343) (lf 16040583343)) (node (lf 963886882651390098) (lf 8560081966206000955414) (lf 963886882651390098) (lf 963886882651390098)) (lf 16712130743)) (node (node (lf 119307817394327) (lf 6346382606463792283672) (lf 119307817394327) (lf 119307817394327)) (node (lf 991257) (lf 1117024657037197402) (lf 991257) (lf 991257)) (node (lf 14564384921) (lf 8191147093527231856678) (lf 14564384921) (lf 14564384921)) (lf 3162395))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 10625756950164750401552) (lf 8855247889082935050268) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14430101703) (lf 8191246156226359771144) (lf 14430101703) (lf 14430101703)) (lf 6913024035)) (node (node (lf 1695903) (lf 83571944144920) (lf 1695903) (lf 1695903)) (node (lf 7046832137) (lf 819754094268170292) (lf 7046832137) (lf 7046832137)) (node (lf 6375989323) (lf 7305604288900155785236) (lf 6375989323) (lf 6375989323)) (lf 16040911023)) (node (node (lf 7822230220957885309074) (lf 1116992771199516679) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959840787) (lf 9150503897146556252218) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 6125039693076896153626) (lf 52232775721031) (lf 52232775721031)) (lf 892989)) (node (node (lf 85232590831888008332066826) (lf 6715425574329711493144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124077) (lf 999880488989212692) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955624935450) (lf 8560289140584953397286) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3260711))) (node (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 3422871587) (lf 8486457122796149047324) (lf 3422871587) (lf 3422871587)) (node (lf 15638077637) (lf 7231790286609372577804) (lf 15638077637) (lf 15638077637)) (lf 108203214782563847118569510)) (node (node (lf 11879456909) (lf 963856091224653852) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 954862083089530932) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 8781442893991406600212) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809)) (node (node (lf 118208171548823) (lf 1008922874092453972) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148162708) (lf 9150548943038434689100) (lf 12148162708) (lf 12148162708)) (node (lf 122609976631495) (lf 8191327230915257237530) (lf 122609976631495) (lf 122609976631495)) (lf 3162371)) (node (node (lf 18143888187405) (lf 8486322012608304431128) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819243169) (lf 8559919828922833928200) (lf 12819243169) (lf 12819243169)) (node (lf 14832804045) (lf 8560262124484747264048) (lf 14832804045) (lf 14832804045)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 8855392002071987912728) (lf 1302559) (lf 1302559)) (node (lf 945866985711370435) (lf 6125039683181291503624) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 122609909481630) (lf 8560262142076933308496) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6912598055) (lf 8855247897879028072492) (lf 6912598055) (lf 6912598055)) (node (lf 13893214411) (lf 6125039685380314759180) (lf 13893214411) (lf 13893214411)) (lf 16175145191)) (node (node (lf 12013723795) (lf 954862086109429812) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 8264979114614571089974) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 7969714098252183502870) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 991351)) (node (node (lf 2214797333) (lf 1035951066443415563) (lf 2214797333) (lf 2214797333)) (node (lf 1107986125593821334) (lf 1080981565830021206) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287332377) (lf 6494001601647080685604) (lf 53332287332377) (lf 53332287332377)) (lf 3260687))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 13758931077) (lf 7969741112153366380552) (lf 13758931077) (lf 13758931077)) (lf 123710025179297)) (node (node (lf 1187979) (lf 810731504870522904) (lf 1187979) (lf 1187979)) (node (lf 7046832167) (lf 9150539918246993887276) (lf 7046832167) (lf 7046832167)) (node (lf 112713566560397) (lf 8191327223218675843084) (lf 112713566560397) (lf 112713566560397)) (lf 7315497005)) (node (node (lf 117110136283283) (lf 963870384875814966) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703057) (lf 8265105215404137693238) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726246480931749908) (lf 7674737329858134196246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1117028512710705334)) (node (node (lf 119307280490633) (lf 7895909108658213191704) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576050203) (lf 9150666050922397696102) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 8191210143922015158310) (lf 123709622493337) (lf 123709622493337)) (lf 3375389))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 10805813401) (lf 8264961085922410414108) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 8560226073697495678984) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1900708)) (node (node (lf 1140957193) (lf 1008889888743620632) (lf 1140957193) (lf 1140957193)) (node (lf 90067113590792198824411146) (lf 9150404814656219037748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 6051252713483388846100) (lf 7449862223) (lf 7449862223)) (lf 62129856946257)) (node (node (lf 1237015) (lf 963872583899070522) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 8265105217603160948794) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 8191075029336124031002) (lf 52232641372183) (lf 52232641372183)) (lf 2097372)) (node (node (lf 102814874558611) (lf 7896017195049270280216) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009373) (lf 792723702222815268) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 8560181056392919564330) (lf 6241869909) (lf 6241869909)) (lf 3195179))) (node (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 11476983971) (lf 9150548916650155622428) (lf 11476983971) (lf 11476983971)) (node (lf 15637979273) (lf 7969660049559096819724) (lf 15637979273) (lf 15637979273)) (lf 135805324288167)) (node (node (lf 14026940553) (lf 1116978478555529244) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292645) (lf 9150539922645040398388) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 8560145015501272629268) (lf 62128917192721) (lf 62128917192721)) (lf 1153054011731804336)) (node (node (lf 6715326495144419672198) (lf 1117009263874179083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309031) (lf 8855473095452583051340) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068439) (lf 8191102054232423186464) (lf 135804653068439) (lf 135804653068439)) (lf 3318163)) (node (node (lf 85837127537679366701088780) (lf 7822257240352062128152) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12752126112) (lf 7674512142180183867400) (lf 12752126112) (lf 12752126112)) (node (lf 1826911) (lf 8560262132181328658494) (lf 1826911) (lf 1826911)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p32455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79604081e483c702040f141e9810207a27d7c3371e653eb6179836b05311f5e11b8065035e1f5a3f3c87f0fcd3eae2da87350e953e3e0328237036a3e3a7d4cf4904a101ce03180729e5b01140318f2c88bf01a422f480790b2201a7d3c75d0801208e40488229d0701247414f8d808e3e32039c18900e51ede44b87b69f4b042c0c581669f4702041208f949f4308dc06d4f9f82e2049a7cec45b0b111f7e3ef82e29f371f7c17247eb835609523cfc05f0fd502f63cf80bc9f3317243294f97820a138c06d4f95820a3e4e27280da9f23145c3294f8f82fe006477e4f8d836201ca7c5c6e50a053e2603d8f229f0f204c3c34f8580b601f43c08f0a9f073d2412a4f81881e12727bfc105102d3df640a881f9132207a40bc083064a036a3f5c37f05451e76080826e8f3302f43f5816880db02f43cc879d112e22243c3881700da00142234f7b80ce0c9c06d4f75845601e47ba4f798c4214127bbc4e50c3d3dd608783871e453dce28a80da9ee300d40474f0b899a016c7854f6f80b611227b6c05b000a01b23d1c7a301793dae02d819102d13da63148e529ecf1e2c4174f658abe136c7b1c78108993d2e0c88f4a9ec31e6405e4885913e22143864f5f80b601b27aec05b007601b27adc6290a09201643988048df31be41a64ef1817a3bc412a4ef9802602f477c87788fc321643f04f5980ca09142b7818090232224408481d901220727abc27b05311e6e3cd80bc9ca702f42828e530f311e9e19586fc806f00dc02d80e703de01b43d381329eab014c7a9c27905313d4602d80df011601b47a7c78b0f293d362ee85270c02175276ec0671db90b7e03d82de8ff7227c3fd4f4b80b6039c111825102ce3d263d787cc9e3701fc07b83051e353d1e12484029e8b0c9c1554f438eb6223444f889c9e0b030c0678f048f0b1e1441e4edd864e3b727a0c8ad109f227c427488f9122223a3d0c7a101793cfe1f084029e7b211c43288b2906f227c41b4f3b87aa0d441e14f398e52181c3b34f37847e0fd279ac35307c60f0a454c8ab11523af23d3c7a711321e2277ec0fb1df93cce27380da9e6313cc30d4f1581e63c52797c2e10fbf02f477c87de9e5b03cc0394f2b8c761622794c2750ce20a8a3eac8890fa93c9e3e6878b91121e2a792c19104a13c8e02e80bd0fd605ba3fcc8ab0ff13c8606b83f48f2722643c94e438e1a1d6c72188829e3f1d9c78ec75b1c8622a278dc04f013d3c6644c87de9e2f09942034f1580fe011404f4781903a02f43c087a29e271e7405e4f1188163c3e05e84490f3a3c3644488168fb31f6442c881a9e17103c2244f09881e157c2274f07821e1dfa1a0c34101793c1602380729e07021427080da9e031fac05e477f8efe02f23d7c8890f5d1fae3d788890f391dfe3cf8e7902cd0d063d083410efe1faa3d5c8970f553b8e05e8ee30f0d1eee43987ba9dff08a40b34efd836a01ca77dc06300e5204e44b88129df322643cd4ef781da3bd61288ef3817a3bc677187c883cf02040f34eef87ea0ca420347d7822a05fa3d8c7b110e61f5a776c7ab112e1e1a775c25102661f2c44c87a691df07c44774ee98efe1f62773c333073d3b96077825083d7020408e81ea9dc7225c3cc4ee1818603141fa4edf80ce0ccc76ec27905553b6e033833304f20ab276cc8b110fb1bbc3c1c78310f93b5e38f87651dab38dc3a34ed3803a00bc14c4ed181fa0d32767c08103d53b36277861e9d971cf40bc836307393b262188ec78bee15223f6c7ed0ff13b1614087149d2f17ec74b47858f0a2252761c5e9049a18ba760c179073d025604a84c89d7f07441004ebd8e3e1d9a3f7c89f0fdd3aee0a18eb986b20dda756c75b0c623ab444e4eb78e6e3a9275ace6f00613ace31787190a46218441c853c9d631cac3b34eaf8c5a20dc756c89f10bd39c629685ad0bf205142a547ed91561fb23f8c75b1ce21fc2755c35b1d53052c1bb4ea78e6a16d4752c76f0e9d221e443870c8f871f0c41cc89110713a8e08184069d4320d4426c8ab10993a7e42688ab11153a7641a88419156210274dc8910fe13a661a5834501b53a5e130809504313a56398859902c2158a749c32f05e13a462fb843b09813a3e3b186ed1d1b22a445588769d171d1c744c62d1d0f223c44888609d0b15f42bb81269d07018c07e80729d030dcc08c81528b1710642c54e7f835e04540a94803912e200a73ec0c701ae09ba73dc8191cf321cc3d84e7786b60dd273ac23b0c3539ce06680d3006139c644888a09cdf09f438a4e6d8e6a1852735c6fd0e060cac734c4f301b5399e08d85369ccb1dbc3a94e638e661d42730c6050c61397e07d8237036a09ba72ec1af1cb704540aa4e598be6132272bc5c70ea539564098e53912e20aa728c137051600c2727c32b0db1162e04284e9094916162c5870f0b09190632086390ebd186623085848c2b186406b86148c8708ec32184e50c35393629985350e260dd4725c297051e00c22b3c5790ace071a724c5fb0ebd391e2e98e458eb62134721c8ab1135390613f82f09c7f0be471ec75b0fce21fc4514e3b8bba175271cc50b0a32036a71bc88b1c6b22ac4544e33824a0792718c70f0d1e1a2419a82aa972738c45c98593174938c62cb859d171138be2978531006138b62ee86010a4e174a25ac6bb0bce12d23a3c7170e8d) (ReplayFast.packedGroup 6 0x1dc0ff899f208a1d5c3df820520a223f2826c73d02f20e723dfc7bf109a07fc4cf902d2039411682690451216415447e83dd07b224ac4b09057852639da82ac1ff20a7267c828c5f5203941364c981290e2e01e403e807710d2226c42687c520360814825d04d12f541161ef83db11fa24ac4c98129029e050c4bd88e30b4240fa821c2eb07a541063ba8265080507fe09481ff208225ea819c7c5113507fe81981ff0a5a41144c9898b109e18142cb85d790be18b20ffd033025201e403e807703fe412c47e824d11c6052c49583dd040a1efc3e3884d10ce410c31385d71325410e31683a90bfe181c4a8898b0e7a05e42d6858683ff40cc094807900ee07fc3e388671cc2264a819d04312f640cc2c78597131614b4764896709f6269c827c6ab207710d432e5033a08625ec38f903b0e8e223444a87c110c6413c819904ca09f410c4bd87c1025201e403b862903ff07fc826d04b11f940ee81d8992a097053c0a2892b076a238a819c12900f201dc1028ec307ba40ca81dc07900fa18142eb8855109e22cc42f903b0c5d41264c990478c0a175a822c07900fa14842ec8992a08704a4820c59d132640fe03c807d20361494428903d907214f281dc2490e3e1d8c3b386e307c23fd44d350398ee61d7a81bc4fb0d7612da80dc5df203540d60988204a067238c0a5892aa06316ec324502d80f201f42ed85f1205940be1a48406a05b264c80d897aa0570bac35a4f439e861d1a814c2eb0799409e1ef83dd121624ac175902586b60f32811c351078d407e03e8077203d40860a7837aa03f13ec25b501d8eea1d7a80dc5250bb13cde19783cb1e6d406603f80f501b5405e00c8298a02b01440504e338f262052131c4ef046a15dc71982630c2d135e02e855f09ae39ec0b74791807a0174070901311121eac3c8501383ee022a808c315201f1e8440383e8a01b17d410e500b807611247c3cf871ebd402602280a0a00f08f408e81e2a00b1b8c33486c8a0070e040b346518b92192e328875d0c954006117838702cd3ffe0bf81870ade0732047c0e5007e12c40474ffd8bf21d7a20dc41b0e293e6e03d831b077e3e6a7fdc483038d3fe61ac83749fef0d347fac77308053fce277845e8fe31fc41b84ff180ca090c06d4fef806a12c47af8fed9e9e02327f5c8330a093fa6122817e9fcf0ff43af4fe580323bea7f1c32b0dea0d327f0c487038d3e860328fa09fbf09443e6878b1ebd1bee37d875e9fbb037c01a8f5e9fb70c747894fd98bee1d7a0eac3bf045607527ebc3ef01b53ca6794808a9fab0ca41238f949fa7011407e8f1b060a028c1fc8e489fa3091c3d44fcf87f21d7a7e6c15502ba04641ba4fcb8b5614b47644fc98c5614027e3c40b088d3f1636680da9f8704540c34faf848601947d74fc1802211227dfc4f31f4939a61ca838d0e291ea619b8e688267022c09987a90f293ef607d8efa9f770d441e04fb9896202327dbc62b04a5004e73c80129f6b189c2ac82531e9205a27d9c55f02dd3e9619b86d89f0b00ac00c8f849f2f0eec1fa4f8d8aa6199c22f4f85823e0ddc14c4f818cda3dd620584489ee3138c22f4f6f84863dae08a817e9ec3145c3814f5b886619727a8c2211e531e5c3e78250882f105c38a4f0987f61d7a0ddc0fb0376011c77d4e519136218c31648ab9052226a453c0491df522960c88efe8743060439e839a87330e6438883a08fb31f6422448a389aa3e12450c1471ca1227e2688f5a913b01f47c04899863e3dd244bc0611e51135e26b8f08806f043401b489180ee3d42444c2231f49221e0348f969107088c7b5487f899e3dba43ac0771ee1075603c81d4811f01dc04742e180f60b820ebc07903ad076603c81d888970184225444980c21122045c0770115126603e8498888f0184223444f80c2113a226c06108990a8e02f82a282df01740b7416980ba05a20b5c05d02d505b602e816c82cf01740b3449780fa125a24dc07d0935023603b808c812301dc04844b589f612d21b8c71b06e1150638c85408a7f1c6429f453d8e3214f2172c07b05c9127603e849c8a771c6429d42e380f60b8a439c0651f1921b6448888682272244089486b912221aa422c89110891fd644887f48fbb22443ee4865913e220a412c89f10491f9644f87e48f83227c3e04659911219623bdc8890ef51ea644487a89017225c7b04777912e1dda400c80b10011fce40587f28fd3202c3f447c790161f1a431c86510c521564328854908f2194423483d90ca20f2414c86510511f1643287c490b721fc436482790fe209a386c8ab0e192026404885a909720244254833901220ca42cc85910e921be42c886e909321cc42447cf90e61f3a3bcc8990ef1203e44c880e8eb7229c3ad489b914a1d6a441c89d0eb521a644d875a8f4b228c3ad477d91421d6a386c8830e191966434865882271e9408940138efa004a3bdc77b00251de63bc80128eef1ddc0094fb1877e08ac18d83e89dff043c02e8efe9e8b019c7a24efd80c63bf2749c0831d253a060298e80894b021425240a780fe029a051c07f01450aae03382aa8567019c15942af80ce0aba156c06705590ac603382b085e3020c1784e41810639020bfc06502fd06160328184830f01940c340a180fe028204fc07f013d029603f80a4830701940c1418180ca0602719c0811c65)) (q (ReplayFast.packedGroup 6 0xd641cf4c2380ca018c8b78c0f0326308a8b7c1a7032e34728b6c06900ce1a3a8b5c06722d60b4c1668d9ea2d7019c0318c37058e30aa8b4c84110b9459e77d801b05553db63c688191eda111a410c6b10d1120464088820a2cb1a0486551638daa1a228b0c4bf22bf10542524ef5844a3bd28aec31701c63c4a8adcec5055507662e881d8a2b308a4087816ea2af08bc085818d200545560d78180a2a70c641515151845e05ba8a7c44100a6198a8a6c219201a045c767514b80ca060401280daa293019c156802701b5451e3908746a28b14b48a1c73d0e293dc62478f71092545062fa864ea27f08e484b48e38bca238a89cc3df227144f610c8217009a028a89dc2e70d6944e635f80890f4a209c25d51378e7a160a262c75d093e131289ac35f027e0de2899c5dd0c0a174a455c5e7115612d2898c09d061144be2148439006144b602880a6a2571ccc894c76f0e99449e03f8083224b0a4c1855123906a44864208562a23f09ac201511d8bda04b487a511b810a01fc2fb8431098d4466351865ca22f0f8c69dcd3b070636fa88ac76f08053be62078ef8a227058469081a71825444627d8e50a21f0d34203510da13218ba838c5b520e1004e0098888a21709ac20351098a22194a883c6c10ec9441638f8746a20701fc0418349061143ee03f808121f5440639c8f9ca1ff17c42d4904aa1fb337c0f88c6ca1f717d41328218a1f3167c87bc5250a7933166628c6703e2331a87ac5230b2a14f2879c5ed0e6205842ca812d0ac63a7429e50f18fe620fa877c4f521db1e943c186eca1d71a4c875487d90fa1e92875c4f5092143a678e8764a1cf1d743eb84029e9f18142ea4875806a3d7c7a78874a1cb021404186b6a1c7097c20147858f0a14f2870c1f703de326286fc0cb017e0d3286ec7830f4940f681e877ca1b741cc29d4f438e2e3d0a86cc7350b723a92651c1f51945435e196827f0559397677681668a87040486a82791e8a1cec193834d05321a7c32e83f706b23f9c38a8377073a150c1088e5ca1ab0c9c86550d380a2028a141c2830e29434642790cf90be18ba866c07b06221e82865c2790559432630e80c30a3d3df67be849ca18f18fc30e50c5820a147a861c671089943060878798a17f0a440a3837aa17b08fc1e581e2a1771c9c3b250b9820242de11c80daa16b0404859c23b01b542c619282ff215f09ec17850ad805a423c7178154989b42b462682c11b71229e07d88a6a15b0b5415d82d3188522a6454888aa157114c01850a380ca428a854c4ab095231da853c78311253e1e7c38446833331fc0cc8c66a14b3d042ea50a380d21612850c10301ea31f284fc4ab011942760298158a1371a14159509990c6226a84bc083065e036a84ac10b021e31a2849c1231d9d1e6602e8798a123015c018508f8e761c5204bc347012e0c22846c31104e60bd4170508b89ba19a42245089847a04740c34f0184463c040b6508387963a4a83fc327069941f607b80a2a0f3100c108875ea0a70fac1b083cc9c6f38dc3b350498bf6027410e502d86520fd24c5c98b080d409e2798e4e9e8f1a5c3774f3f8b22374a759c7591256181c41a8d299c6a1d8a4d5c5cd1cc9269e3ac860711c625ec4cfc3e11e8d264e13585f120f1262e7ea865292f71d642c88eb292cf0e0469449618d861bba495c5230b2214f2471c52311c5242e31788fd90c622ca471c5911e7214f441c88ae90cf050c1bb47578be240723a9c5f10a9116f639b84b78d521dac3a6415d822e078a0abc15d0032055a0ffc1ff13561d4c48584b70eda219c4cf44b78ea612dc49587c500ee414c47e80790406092442a85bd10ce267c81689510ca6269c28886bb12cd16f649585bc896f1d4c42a88290f8a24ac82988fd00f201f403b820304921d5c433899f205a194c27a8511096e259a433c0791256215403e90488eaf24ac3a985bd8f8a01dc82988fd00f2081403e88550b7a41244cf45bda0a623f40ff89ab0b7a172c4bd812d11c51d4e495908312f61c643a9890b11351d4e841897b116607fc4d5875710ce1d4c3b589a70d763d6c4b3475383fe1d4c4d5486783fe1ab44d547578eae24ac82988fd03fe26ac03c80770b1e219c4cf85cb0b62238c4c5812d0a4608143e1853c90cf1d5c495905311fa07fc4d5807900ee219c1028203025a09243b788e30b723cfa433d05311fa07fc4d58867049a41fa433c7c710ce163c49581ff20fa26aa495d05311fa178c4c9490ba0a623f41ef83dd07b2242c4958961204e0d6c175837707de0f4c843c11703c9414e829899303fe26ac03c807d0bba411c42888531072209c841897b0a4a1ab4843876b134e19742108433096a259a843c1ff13561ab47d5898b0b22421632e84210a75420e0ff89ab210310d4356865c9e7f262c79f8f38a0ff1734471507d8c5e16d4303898aa0f71dbc3af50798ca619342038fd5080541de3d287830de541d607c80a2a0e720f444d50718e6a1d3a837c60520db1774317506b84d61dd4329506986b60f4a833c29306f14196355865ca0c70d6c1bb50618e7a163282fc3592099417639e839ca0b710d482cc52d0a99415621a85509f231dd432449518ee23e420ffc1ff07660eb44958eb912a1412e296854a83ff07fc4c950458b7615223dfc43b0cc507fe0ff85e30bbe412a0ffc12900f2) (ReplayFast.packedGroup 6 0xda490ec5350e29486629292192035486e1d68ad8a4333a8429d52178c1a2e8a90ac115073d484e426885c9d373a6c4285211909a406a8f8c77323e1470e8e181caa0470f54811520f876e278a906c83d112a4412905cff1038d482621f9207852a198a902ca8d02622e6a901c7170e322bfa900c6a30cbd47fe36190baa3fb10cc3314f0180ba3c028fdc66d1da947e61d689d6a3ef071c23e81c2a3eb09241ff51f3875a23ca8f8c349080147be24084690d1947b608b815aa3d70e6439f51e98b2e285a8f3c59d0b222c228f2c59d0b3e27a28a6c5f5229944e62f791389fff09147ff4fb5844e3ed27cdc22b1f351e0626d87809edb03ac7b6515d80ee4572759c7291d65432627290c889af08c426b500589ba4012451c0eb11451ea603f87a89d7f0f6475f51af846a46ba404c05f1011459e1939166a1f3177c87c41d9845a0762861c4dd21853ee60728fb8a1730ca485c50f38a4643ca863c23b218d1be608286f8a02700f480950478bba411a80fc6bb203d3d863b88f609fdf03947f7489f81de227a8f1c4d51139225e18e8896806f067401b4891806a2242730c5dd1cc141162f89044a3c309048d951df848207925fdc5fb17f540be3b9902ea2ab08dc8aa507f81fa41fa84dc335213524ae2f2892aa07f177c81f488980ba222272bc76d1cad476e1ea91daa3bb09048014e41865a39028edc07900f6408a8ecc4fb0c59475e1329140a3ab0d841cd51d3825e43d28e8c5ab0a91473e2db8584a39b0c9c158406d80da00040058f86a39709e415751c9873225628e3c713073d3d4e0248f52a38b0d6c1e7444b8816112a8e1c1851f8607328e0c0f9014946fe27982470c35454e13a91529abb014c0ad4ca387ba0f7c5504c9b9936328c6ae4c01998e30440c68c00a37b17c42a54bf997f2177c2f58a0c97f328642f189bc834b06945fc51bb820a040432551b98e761a22766c5771d991ea603180f30f5146de31585049f53064c08781f101c23ea2804c0f320113afe2f18ebe9dab1c7c76a8762a36b17942ce8f42a00704947674fa984463ea480151b389d6186a8d8c4a10d6546be10681e4a35b0e5c1c78714a3571a3434483970e72061a8d4c2eb060d469e19382ac9ca70c5407886eb1ca533366008197199946962ca85990b362e523c0c07900c2155c11687811f8d25be8d289750b2e25ba8d2c59d0b26260a8d1c8db00d201942c8859d11a623a42c285ff042146862fd821ca33f17dc2a7519d841602828cdc5df0a4a14ea84cd0990c69466631d8616a32f088c0768798a19b0b7c3f090cca32b07dc794c0e11e51464e29b8714993707dc0f78c9aa307157c469517d8abe05a2045c793011543de181809e901301ec13a87788c1f183c40487b4a1831c4c388858c9ab3065411182549943177c87b4c9790323c3473c8f13000e05a260ccc191ab207d46504c1983ee07bc64b4bfd8e3e1d8a5fdc09d09912fd611490c097e72fcc5fe8bf103e22fea5f9cbf317ea07d460c4bf383ee07bc5f948c990c624ac31781290c6709240e1421184221dbc8c186ad22ee1d34399917d232a23248c98632a32b1734460519380ce0b0416c8dd68c67019c031863318811e2601d8f5f0846203c3c44e1780ca018c70b4e9d87622482715c5dd1e3d0846356876f2306084427a806900c645dc2da85c1091a10848c1858f00ca1d3438e873322fa464c71586331d3a19b40cb8d529d3b253c4bc899d1312179429181611d3918ce0328063182631941c18632a32701a4032806318ae065c6a051918e6a44a28c7c12f0a814636291853aa317019c0318c6123130b046e951878e6e45ba8c2c6ad1cc9460e10884f500d2018c3568490a017102c8055181856a0ae4624517f80d201942968588a2fb034c06787350c3945e64a582a113393766034806500c63184609855b18ad0846108806900ce019403191130b0a37646308c131882315c1c1855b1d6e24fa6ecc2111bb23a928bac2d31b6d376610891131cca1ccc03280690b0a034c06880670d5e1b641608dd31b9234ac6ec855b13121b0c4c6511381a6033c30d4e238336302270bccc71c2e067c710c19317f1385e0328cc700c63836604818d17f9331e0d381a3032e331a37bc2a30f6205ba319c66d129d0846710876b0c66170406780d30b6a18747158e230b1e01a48bb91790e9a1c448898e0d1c2e1bdc2038189019e0304137875f04220ddc8b85113819e034c30e806500c6444a710c633019e034c2da861d1c4617042c7806500c638848bb91792227253c4ce89791312444c291824922e938ae033806500c631040cb8d2a9c43034c068806900ce199c36c8e171bae37243348dd89c2f388470a866b1c2d388633686711c55383603480671c4238343368dcc9c47019403184811a96065c62e463381a60344067863322fa199c35785b50902173436c88e50c3a1b0c711517d8c66173435388e08c671734319517b9a5221728bcc06900ce1ccc34748c980d2019c0328d4107063722319c58f01a6033c46d917711821dbc89487110e6a234c30e863307c23ac445988630c5a177446b463391b6019c0328d3b07c623241e78403039e0924319885f11ae213c7a651778e6e44a28bac63322d23a5274ec5631d3a14ea8b9c2930cc545c68b883ab074a22fa8b8c8c10762245a8b7c06700ca))) (q (q (ReplayFast.packedGroup 6 0x76c10a537d8e7a14d41b28714a6f717e47178031027a152a9bcc14306f54dde89b873d26eb1c4c1cd5331a66228b43068a2480db018403653738fea22ba626cc4d05b20b541618c36a47f17d491f53718232046c38a52a7839e4a9a9b7cb1b0d2e2c729acc71f26b14db610c81bd04354dae2fd84c6a4931a644ce494f929e1a644ac516d848a0e627cdc2751f35082e2f092488127024c10c402380460bac35b86b509da4dac9b68711010a482489884a126764b1472786a322d9008e17586b70d6a13b49b58085094a008c7eb83d103ba036c1a1830904160ffa7ebc3ed1fad4db604283d3079a07741f680db0046129472483f922614dae049834706114da62cd8a1ea6cf14942ef9300a6cb20cc28153638b123fa42c15361828a071a9afc7271755441e38f888d115a441c3a3535d8e761a2a4a8c5c912a144262d79108a6034c04434535b8e523cf43b153598e521cac5a153578e661db42e386a70e954296394860d0a4e42943b15355818e187a9a9c8ad0ec94d469a885df0bc22dca9a8cb8f0bd62dea7ccc5111f314d3e292852717154d362ef8b44a6970eb41db89f4a69318349144f3d9e7a158a9a3c52524532234445884f1c6a48a42ea4abb8b2e167455d5345a56e2782890d12111154d0e95b92a290db16ac825434f869e1cac436534188b61222760c73d1d814cfe299908e9e8317943028f4f1e823ac299ec60514614cee3b98e48a19b0c4486653398b42164c5125337908a158a952c527254a17528d0c7290a4e183485287668137026c8d053358d5e26aa485c90b0ecd16e62dc8750a66717742cc90d11c59426627d9098a2f745ec3174b9f8c0a181c5cf53318c0a181c511532f8366085a996c5e50bba2bda995c2a10ce94ca6228841ea56f10c495b52a5a54a158a7b9c5091ee54c9e0178536a5f74bec5c652a78a4e18049538f4ca64b106c22f532388424192990c217043201340ac531f866a456a98ec65d00ae0a6298dc52322454c66063861ca62f0cf46dc53158a66392a989c0d70a3d4c469528e2ca61f14cc229841ea61b062c317530b86b6219a933c85f115a499a984c33d0ddd4c1e2998714a60b073c8e2530390724bf429e5301909a175297fc14d052e0de297ec12906ed4bee42888392335499e394860724cd4be630392249103218c4404e958a4e180474a52f78866130297ac5e70bca2baa979c865115a1d8a8a3d2b5214e451a978c3ad15a14bbe09790f8a5db1ce493d5251a4a2203619a82aa8eef1ddc4068422a5d7116c92852e98e26160a93dc45b0d1d2db693d8b6ca5cf209c41d4b8d8a4a38ea5b7c217043603d40514b6d96de179c2ee8b6c96df2dbc2f08b8c9e9f14947a752e5867a0be2971c7390c3615dc27986908c331f5c30c52e18bca177c5d952df80c601940e552198bbe486296ed2c507994b6e1d488c0a5b317745c752d780ca018c0e445d78bba3d3430085d6a5ab1c943918ad49603181c3028b00a5a74b4c4f1859b16054b4e2d1859713bd4b461d68adca59f0ce41ff52cd864a03dc1a652cb8bce177457652c9879e0f4404192c4a58f020404183d0a58b0d9c1b48030a587020403f821aa223179c88852c1874e23a295fc3670e29474629685f923a14af629691d0a57718042eb8e2c9e0f017478352b98c0e165c9238bfca56f17e40a285c30aa14a160a29284a3ab0fac8ea52b58d861a5437652b3886a4a52958c6070b2e3b52957c6a722554ab62e68e62a5573c542464ec38c0e3b0a954c3eb08054a9e42888451d2934a643487270d86181c69452a5908a2142951d2a30bc217745be52a39766179c5bd52a187b6291a94fc04d01ee027a94ec60d0c0a2e9a94dd29b1766178c543529b8bba17a4542529995de17845855297a52e294c2f18b0aa52f17742f48a50a52b1a7c32e52938e721c52948cb170bd22962914d2291d794a3e1f783cca51b2ccc2ee8b34a5174a2c2ee85e314e94a2e5c685e914e53a267449104a5131494943c52317414a062f69280812b17ec04a5223a4461d1a942c25f04394a0e097853ca4cf1d8c933862ca503177c2f28a809c870fdc1e7436d86da390a93fc0ef1de949f62ef85e5161549ee2ef85eb0bca2de293cc089040d49de07a809ea2cf03f48b352758a2e1942939c6070ec549c60448a58a4df17ac3d2526d8e422b6a3d3c7a70e0549ae39d839ea1b71c6486d52698e32226c41e91d28a27144c35286fca4cf13d436086fca4cb013c05352638ee61bf2930c76b0d521bf292fc69f24aa1a3438091b91db9441e34991070df9497628b86fca4b70d841f583ce8973022444d882909714966355865e94d3496492d8a690bce29d292dc5e90bde2dba92cc5eb0bca17b45365257809e028292ac69f0cbd494e897865ca0e741cc2a052518e721a22927c60722194936244804b092129f62c98a7ca447488c446524b8e721a42924c7290c1a3c7a923c8fd0c593a1e3178e870e8d49164d086071319175e42785d6a4871a9c346524188662fea91fc76d0ebd48f62998030a47705e48e75239882a197291bc5350061451e34a9146a46b10cc88c52338d861a5476b5231873a48be11e811d03c948b62109118a45738b4750892aa4530f840e783cea44f1a8432e52258e4e1b0c3b15223909e38b2910c52522653a7e29291330b3a3a7c882521f8062) (ReplayFast.packedGroup 6 0xe6249cc5e723b123e60e88f4c875f17742f488f880b30ebc1d980588e43254c27d89388abb148c2b043af8b7a1c8449080d3019e187430389830b7a1c84490860701a6033c30e80590b2e019c0328063075e374c6208d2b0aba22a448fc3e111f60e6448b455d924215742cb87410d26247c708c197117d247e49086070b86428c48f43af8e3a019470889290e76245c4d885230aba247c6a785c3075d384633891fa936323ec75e83831e79016639085bd00b224bc49088c98c0e084245cc0e71fbd01662de89b11cea1c844d180d3019e18744be85e5131e4dac034806700ca01646e98d4f1c2222e445688c9106e474c47448b98e3a1d9c3b183870ce2256439d89a880b316f44d88e750e42268c06980cf0c3a263c4be852326d622e438e806500c6016400f80150b9e0624851847b11921d9c3b1917f10be20dc4958129026223fc12f81c2a2ff0c8c2f2862d0c5e134c0778225017a202c3e7878704a207b4098815b18063d7468048c98bca019403188ad116620dc46450a38bca01a403190a3115a22cc41b88630a76502431650a38e3a01a403380650ece1d8c1f086c10d1a47aa73ac7211b9708446e4c5bd0c0e18144c04c578c0e234a4d8c7210e361c7438785bd00ce019462b8211131e0e944ac839907c20fac79c8963115e22cc1ea884510c626c44b48ec90b1e170c47489970a4e17742b181930c5d26c638e85e71e3e1aec82789b098af268c39b83a512e9268e303898e9343181c4c1c06900ce018c62b82c11b9125d6303893e91f7019c03288db87020dfc695472181a6019403187350e7a1c8446d892f12b20e9c47d88e891b71c8439e88db01a6019403183a9076a230447dc5ad039639d485148db875a245a1d7c3af117d1c8639a85bd00ca018c00f801511f61c84497891f0b3a236c45f81591999236e0328063003e005446d472191f625d44c1873d00ca018c39081cb25b51c8639e806500c6007c00a872125b526760ad81c893070ed44bac8fb0e7a1cd44ac897525ae4b024bac06500c6007c00a815b02b2249e12f81ca91f71cf439a88fb125e25641d385b711d123ee39e88fb124e245a4a5c605268d249e1d785b7117d23ee39e83a9076a16dc46048db83961c8639081c88f0b16ac8bf472184be056a2dec721134626842de894b07564cd446d45bd8e42268c2de89a08e4300846e5899d24921c841d983b7075a249c46d894b06b23aec7548377274623ec4ba8129130625bc2f685230f0a1d1a921c77306921bfa8bcc8372319372e1d983ad1b96249a4d0c9a1124e0ecc1d283b11346252c46d8c458b9a3ada4d0cc45134244ac4d183ad1b97252c62dc73b22dd26864d08c450cf245bc4a583ad0d4e268a622c9a101a6034436c49a19342019c0328c4513460ecc1db83ad124e236c4a583591d520e64760916f12de0f8439d923313393116921821100d2019c0328063133a1b0c62d8c451a5e372c0cb855f11b643644c14c5b842217fc034806700ca018c8bc82c10e6e0e7c60b8c5b0e26157c8308982a48701a40339242a813108427a848ca80f10d488c536b8aa625bc4be859113454a2e34293809edb062c7b645b18e6a16c2940c09d26d5475e3ba91d6a2ab4a0494547a9848e1ea2809c0e12025407e2f3901ea15b04548aa5011805e42b23bfc05d0efd264e3ba89929f0f08948084c9780ba325a7b6c2232761220e0c88f6d1cf2220c00780031f0d2fd603c8bf4a80b012475a54038c5a23f43b3540188b616dc248474b868e0d0c06d45b18b621d2a9ffc5bb0c994ff61af83768f87178c292812d0a7a1f0c75f50b5865642d2454c8a922094fee1db83b313b94fe63028eb0a7ef4f1c1a653f582f60e7a9f9d38524394fc60b8839ea7df1c3c3888126a59703cc0515299a5964a629f6c42f0cb94fae39e8588a6bf1c7c9af53e98d061c529f3c5250a7d4f96146865ea7c7087410c811721394dfe02a8158a53b4a749bf8bb2a7c300c40ef92c8a7bf14cc20f53dd86c23b02983c73d260d4f6e57c919b161539463038e50a72b0a5c9ca53d985324f5e13c8ec0a577177495d53d5885e14bc2a753d38d961ad29e8c08101060f4a5becb7d172a179c5b94b7d8bca17ac5be4415810a10529e7c61b23c24f3612383cea797139430e53c98bca18d29e3c325278b0cac35a53c3864a0bc29e0c23d03014e3632f938d277f015c32e4fb9807e3ee298ec27d26394ef61d593bb87622b7a666cccd0346063460853b987562d3a9dbc23d023a05fa9dac23f1d9d405e0159016882b10540184ab587b60f5455a53b382d2001c40553b1821605a27ddc3d51f754ebe38f8f42a75b107425253ab80ca090c090923d030d4ea63898376a74f09e49d2c39f0736090c0c05315a286487498a535581864d52901c71b24054d7e394935ea74705e4760905d27430ccc156534f8abe2fd28a1c35922850e861d08398a50f4d3c9438b8ea72b392c9c59394a73f1cec9c28714a73b1afc17e5393a7261aca9cdc39f2733048438a5397a70a0e6a9cac13b06ed487639e921ca7271adc9c8c6cf05e14e3e09d8030a71b1adc7ab865ea7170d741af80309c6f1c7c88283e11c6d4e161b19384a71315ac38a41c582e207129c3cac70c0a2b129c2c36500614e0e60a855f18b14e0619a82aca6ff181c5d05135a26a0de41ae803083b7)) (q (ReplayFast.packedGroup 6 0x5286205908aa93f13c49458685005e117aa4ec2230ab605b28dbc4cf236d526e085877ea1fb01ec87e4da789a6369a43ac0df10e95266254876d105b1264416549786fa225a02ac05502b51db6254876c9ecf05c40e44da781d614147b38f5e9a77435c86a830a94ef1e6464b800f088d295652a8da705b230aa52ac2cd059e310a46dc8db1a7527164e28a77025e2952a4ac12303c5524e9e394918d9e1bfa706c1d12149331e6638e211c194b0e6ba8dfd1a9a36547d48cbca52714b4949509988c219724c3c14f0bf24b0a4bbc5e7213125c64b885930b3a261a4b8c9710b2e25daa47c4fb0c6952361ed80890262081aa45c5230b2614f266dc8150933207c24c4c9b9936336aa44c4352579521e2f885bb20a943f618d877e9aab1c4434447518b9a1cdc3a84cdf80fe020c1844cd3a1fa334a64ecc9d1aaa07d466f4ef989aa3be264fc1f5193d335e3b987029833306466b54858e221a3a129c1f104a5520e7868448a0d3020c0409068a90329ec2f28a86a8ff0bac815947d8d6e51ee27684a4a8f3110490351a985d646a4a3bc30b01ee0282a3ac28d0f7d51ce86b86b4a8e30f7c2f48864a8df18a41138254a8db3a0c203546b946e13ec50a546987622882a33c1b7073951961d68b08a8c711bc2c6546187662b6a90dc3b32435517e22b8588a8bb042c0b54f279ebe3c9c12b545b84ca1932a2cc22f2761515e02281cca8ab25bc4c7545389e61a22a28ca7b025e2962a27c51b0e0551361d28b50a8971b4c37f43a38e760e8a995c72f265551269b88030a88b1c543488ec52889511e09f8376a88b0ccc1c582aaa8870134053544186ba0dd2a1fc2930cbd4fce9f98030a16b13cc85a543d89e613ac35953cd84824f32116c229045a354aa1dc229044208b46904f3d8a5a1cf40bc858897fb18145fe4e8b8e46180474547678e523cf43b354398a461ca479c86070b223cf2965c5f503c93a962fc8ea49023103424c88110845011602292caa0eb013c83a5437a1fe17c42d4943580aa15221e0c3e306a60f02a19c3cd02460792a18c5f90a9d50be36586b2992707dc0f78c92a6eb1c3c9ba542d80f601e46b3542b84f20e44a14c33305553db62ad8f6c9b57089407787a299d333a416a82cf0586367a674cce9056e0b1c6dc4ce99b560aec6d34ce38bee1542670c7190bda219266bccd718f1335666a8c6e99b731fc66d81f119d1335e67181f119ad335666a81f119c1509e01c8f5ea84b064c0d381ab1821508e087816885070a0c17853ff8be24ffaa10c67d0559507e20784d5089147d61f091f4a37b16ec8de541d8242061aa0dc08913a9506612281849c43067c1248cc71c41505e1c883fea82b134c26e8cb6a823088ca0854138446064ca08cf8302cd503e4f1860713bd3ede0778fb6a81b09fc19682aaa8170454782817ea813249402480c51df54f0608e93c0a7af13a420c845ea68f0d640298376a5cf435433146c98d7a1b2296dc4df09a618b2960c6c50c121d8a924c1150305483619a82b0a3f71ce422d8690a3d705e40e5506d8c0241b23b6c4cd0a0516c63b685b0a3b34e2c018813706ed47262918593241a14f28c4c35927ae4e8a8bfc14b0b861532851c14f1d713e4e27584a4939f3e4c4e8859d139d3ece55f8ac70b3e27527c9c5a30b422af27c5c71106e93cee1f884009d7b37ec6f58cb91d260bdc6ef4ea59c5e152274ec25b07e60ffa42dc85b1161384619783f49bb3097c1ff4c5787b22192202c3490ee610124d8c0570829268642f88ad0c5a1b8c3b149818bd6164425a92e72319084e109875e92bf03c47c549299d8a0aba493c29920c63a4a492c2790555247e267855b1f8d247607f8063048e3e4a48bc083065a036a478c4d5081e111a464c11d23bd21761188fb287531e347af421190ba08441d4858f01a6033c30e80590b7a0ecc30388c900ce019448f48c98c0e01a403388a90d261a3c34c892890bb08441d98920842308444c783a910ba1734469485d9d3a0846108885d115723242de485d876224ba108c3a901a6033c30e80590b7a019c03288ab10ba04a44788211125e245c4ac8399073e0f841b08f3911c6258c456897d0ff6051479d88ff03a2265a48bc129122e170c4be491791f6238a478c8ab075216f42e689a290bb22ac1d4858f01a6033c30e85bd00ce019403181c3049223c44d1825f11fe17a4317885d1c6a3ce41f088fb239123c62e683a8915724742de43a981a6033c30e80590b7a019403183a9039222ac4788917123b23a462b8210922f166466648f19d4a263a455c06500c6072445588d30b463332455c06500c607240338597199a315c8c48dd88f831aec45543a9803e00541d4815902b601940318926875301646e4821111e224844c789810252019c032806307520ed449f88d3073247540a281cb07c2257c47b82491d7a3afc3e088ac91e3372410880d3019e187402c85bd00ce019400f8dd911e2265c48b88e9028a23fc0f289a1123a156c6e98d77070607444ac91d512c524760328dd900ce0b0469549178b32065c6a748f18766376439482110b7a019c032892f124a165c2938dd31a9e26c448b891d11e20514708491d924a033c00f81ed03ca35dc0e8925b1239408e1f083989fbf01a4032893f239e230273ac10b0a56158a4c1c6b505ba408a4a9c06700ca) (q (ReplayFast.packedGroup 6 0x1b6437a8c82a96f018c07e80daa01b0df41c894b718cd232680688c8a9a701e4059800118d20fa445c94d1877607b40f1403381ba0304a138f5f058231b40198c6f04f21052a67c06b0202070c8b38179039a06240828c7d01ba533c2318c791e160b6440e8c830f1e509c32d8c6ca99f041463e810118d6037406380c318ee42a47ae878f1066140431086290c2e3202a66c225062a202aa59c39118ea0cd48b3817102ea01940c4837d010a13b406d80dd296631fc0db8c6b2992532e3588c70a993089403d831b017a3bd440281ed1f620fa463483bb03c5531e03d831b1e2552ce035858f039a0404a10c2d318e5459e0ba806509963e5c5f894b32842531c63c84d509ba459c63d8c8518de021419a80daa98f01940bc8f972966073433d8c7d17e211aca60c2d9190519ee26784cd09a2134c63c8c7b1902321404293d7216a19ec63954b39f2e2fc40bc94b318fa133c26684d318f231ec64293d70d0a52ee1608c6ea967132c0bc817508d231e426d919919013e5e0dc8f96a72f0b146414f7f86260c646398f7f18e1452e27391989f2f06d47cb914b18f93e5e0bc8065099e13342698c7918f63214042841927ae3e5c39d868500de4e5aa10c179284201c40e65421a142040426784cd09a631cc63c8c7b190a19ec9eb514ba29603fc0e6514ba29607328b3c4cb09aa137463d8c85010a036c19582bd18e5452e0ba8065099611b463c84d509ba31ec642808501b6424619a832b18de3f2615d8c729f2f021426884d3190232140388fd09063105c848481b81de092403084cd00fa206c639908d1f2e20bc7898225044e088c1108c751902319c634811d106246dc63f81b91eb120c63728c85245e40348df481b81de103c266806301fa11fc854881b1902452c41882250446088463a8c6718d206e40408c7f1fa23f24642882f1e1a23c422485530ce242241c88c6e9063452c0c4847f21521a7407784cd0c563f2441887cf04a9452e40d8c8108fe42a463b80fd01de13342438efb18fe00647e4882f1e1a23c448f855318ce09140c0481b88fe42a407784cd0c5214044178f0d103623c27cbcf0d11e2154c7cb82250446088463a8c6718d242241c884a89f2f4234030807d099a03bc405882b090e03bc2668c7f1f2e3f22846c30f06220c4c18b8c7118de321413f94209f2f11fc8544e5384f231b44afc2cf190524762698c84922f31b4165c2cb18e521be07e8c7308e60b2c641484989b652cc640457985ea12a615d8c6e85eb0ad464283350cfa432c16fc2c718d90ad643786c10af2319c4248c73056a062415d8c6f062e137407d847f18ee3f1c40a88191e1a3c6473c882f09520df41c0940d18ea31c411c83331dbe0aac636827105ea3e5c16f44a980c605ac0b69095043e08bc118808118ea3204199891d01b631f427584a912bd212643784dd08fe31dc7e388191cf221240c489170702531248bc16d045e5312424c47f18ee1374437848718fe3f1c40c8e791d0631b4424916706fa0fdc63a819b045e05b2424c2b718dd0ad607d8efb01f611fc63b886f09ba018c0248c6d056a31bc2438c7f090a3f1c63e88151e1a1b940788f19105e140c28284b10c4a320411d84eb122e42346384579a96a32140da88491ca631cc7418f8f18da1cf41fb8c75056e31bc1c787150af23f963b08c809ca7321426e886f08fe31dc20584471e1a20bc27a823729761b94078895f18fe141425886210c4a46cc640486f8aa621bc6338849846e2122437c55b0d39212607d81b51fca060240dc5570d3b121c63f407380e631fc0e082d518e63a0c244c2cf18d901ce03984430b1e1a4c27a848880e7439407d8063099e0184025869d0016103c63d881b00e613b4437866d088a31bc19a8fa101b6319c10f823b0472320463a86251ca631cc42487b50e8a066c845c84b0b4d21be267886e9037012c2678c850cd2206c437c44d0ab63bf4633481b85aa31cc34e800f01f6206473c82c3059e3bec77e8c6f18da06246338edd0ab60df40b5469da2963214334908b0dc6206c43787450d39452e07d84cf00e61124223866d0aa6156c2ab8c6f18ce320419a8237036a13cc8a54073a1ca03ec03184cf10323c3473c882f00e6212463994c12985212607d8063065642d485c80db1f42320463a823518ce42541c0885c80e7206442480fb09e632042ab86250e8a01cc2d354c587ee31d2a61c0f10dd61412a60c625190208eca5fc0db066a52f615f8c6ea9770b54a5cc487190552de0c98efea0070df41f983f707d631ac8018223032642540b350bd823a42f2a5ac48518f952ce26a84cf18f631f4042891ca96331ac08382251fa231d233dc6850cf631bca57c2bf190552b61698bf0a82b435c6384fb3859231b2711c7c901de3a0c0c481b918fe18ac12a425784ae1f661618c8284af11fc63b8473090a31e4a0a867108161f6403d83210ce2225c26e837d1f1e31ac23f8c770816017c1d58485090e31f463f84490c5603bc40c8f0d0f9e3c4c12b8227044207b464088c918d115ee33c87148ae326f44e1859d139115a62b885690e2915de2bb857b1d8930967118c25032e347a711c1ad1c453c960738f24939f273c7d954ab8b021c5282ed38520b952a60be94a78e7a161aa52c5fb098112c62548d09095a31f2254c4b1095231eaa51c19102d9) (ReplayFast.packedGroup 6 0x32026d5c6810559247e0cb8bf085eb064c6354027804e319c121824518ea320448f82f52a264dda48fc02718ce08dc63580c30312247c5f88efb009231b40d582cf297231fa48fd507004f009c48f8bf1032e0bd24afc7b5103a1132013c0c301aa0aac00d802703123beca858bf0804f5034638807b01aa0aac158805d01860bd400b8c6b12be11cc342847108da009c6418c8518fe31f463a831d09a61b8c077862b1fd636aa4afc0d5055609e463682b12a2231e406a82ab05ea5034638807b04f231b410f8c8509ba0c744af801718d6121c2428c7f18fa156c0778a76923f247c333801718d6545c33e8681190a31e490581950d39482e23f8c7706fa005c63594b509ba102c077920b089231d440c823f048e39e484a885d1901545e153815f1906120ca7c491f8186035486582ad056231b400d837d1df6062448f895e9ff71374642491f802e31ac243847f08e6121463f8c7718f231f4a4e8e7b123d0bd606a8bf105ea432ca6142f58ef2320c33e8c851ff6319c121824505e93fee3bc8c830cfa32143408c7909ba546ca8b8c8104763feaa8dcbf101aa0aac13c94c29ff73fec635551798f2157c333821f06fa545aa8cce7b02d9545e0b695158f6a2074a82551381aa54540ba89252a260ac2a8ac0c301aa3bec00d8049055a544e63695118cfa257aa87c237035631aaa86cc7f033206a411b8c6aaa17069c63582372a13065c633550798ce08dc0d38c6aaa0b157c2265503870231d27fdcbf11ff6530a905c21f06461374905855f19020904634909500f21dfa905cc971e0201ec0058c71089e199c86b4ffb8ef2320c5f880e701aa45948658c790cce19f464284dd2016196c63b477985b22fc22b3c2d717e10bd67f28c7484ff0bfc1a641639dba0ffa013c6850d02009c6418bf104f20b4463640278666009c00d80171df6058c63c847108b2482a0b1c01b002e31ac77d827f18e2321418e807b054e09e4199802b0cce110c26e8163089a0bd463382432356540433f84851d8a31f42b380ef1902089c7b142f58312005c635815f0446325c0778ffb18f9058e01585532a02319c0b1855f048e3202140c27f18e201ec13c8c6705020ccc2af8c81048e154c333935502c731b4633855b18fe157c6408271004e008406d84e509d631f463d816305ea2fc20b1c40f00c200e478588a3102a058c3bc428184fe31c413c8c6d0aa600bc0138021063a32141408fd11902157c63c8685273313c422f4281863a32141888c7327320a02a80c243030d539e13f940d29ce120aa7dc4eb1901514e11794c68907319c00b8c6b29d203f419390e506fa0ab4333873b29f63bec0c481c723ee120c2388c7718fa31e420584cf0892206473c8eff02da31a42af8c810482514ca5b54fd81de52748db88330f6953eea7e8c82a9cf320c8728e5329fa0c9c1568397020a11b477d8175296e139c3444805a96a11fc63b8397071e1c5400b8c6b072231d4a74837d01de201400b8c6b01de0e5c1c7871502420e4463a837d01fa0c9c86b82ad18e2006c23994e71df631e40c4817500c25322402c6670d0219f463c8c8500c2133c20583230892206478688051e260fa403c8761077631a48ee8c80a9ef4354a61c2cd18d93e860808fa0a8df03ac0d3946e8a6f019c1c78715082e048471785368ef71b043718c830d0251ca021c043081603bc2678061105e20cc786891f1f8e112463385530aae199c64090d7048a31c403d8273063a1dec3d1810929d2061a801cc830c52530a244c39307161c5423f8c7708160ccc4248449103239e480142f5859e52e20dac40f089101ce1c08c66802f06d463c82b5002e320c16782d518da31cc86a807318fa11e488c41b5836a0ad417a80171906439403182cf05aa31b4639804921aa3b74343839d08aa4e120dac017190606d44538488a6ef1d8464245798ec231d2225c47118f10ad663787d9002f03ec2398c79056a53ec6428c750af231cc23f832b1fc6121c63b8c7f2a0231bc1bf80171f1e319c2ad822f29ee1ed440e844b1f8e132ca6a401780c60e6411b81b51dfa005c00c90b526ee0602a80c67d1a7553fe23f8c76a9f70fdc2bc8c7285eb53ec641847318f20bd41fb8c72a9fb012424454fb87ee53e616a8c72a9ef156c0cd816ca9eb11c463f54f3866a321406c80d50ec2187c64054f1845e01741c386f71e263c8c3ea800d05451bde00380090ded53aea7580f100f60c3c7b1c5530cce116c63c80611ec553be1878327065231bc63a8275070e53b615187b122b153ae64284dd08b631e2a74c223044a319c1c88c74a73319f464180c70186031405f939917e252dc16553998cfa0b446414f79823e4e622b4c0fd059a2fc2140c0fd17e2041463e80c5058231bc14094e705590a0607e8bf1058231bc062856918f20a041564569820231ac07e8bf10322088c03d805b020a31f406e80c70186220c2af94270aa632043c3878f0f16202c41994c7063a31d46428fbf0db63de430e428181ba03f45f8810518fa040463582c118de0a040178191018e117c2b48c7f284e18ac3c687cf1ab1539e26684cf09a231ec63c8c810aee4f5a7b4c4d11ed1539623594e397e2538616b8c82a9bf091c30f54dd81fa31cc23994db85aa320aa6cc7710e054ece417882b0f5e4ecaa6bc473103631e2a6ac6670cda))))) (q (q (q (ReplayFast.packedGroup 6 0x320c2438c7f0c96155c363876105c61e0463a807b130a31a46388585079607aa18dcc7718f2102c2678061010a3da401384eb063632146d38c6b1e16018c07e94b71ef6205c1948c6f18e231d433882252906531a785c08509d60c6c6428da718d631e463b8bf11e16199c338947318dd3c2e2678f69034e402a6d3c027002e04046d38bf0863713ac63c8c7709ea009c19594b717e21234245831b18d604046d3cf7b29750c6e37a802709d60caca5b8bf1099e3da418d8667201606240c88c6700ca15bc7ac9419003200b4404c121273d0c6e01d840b099e01847b486b11f7e31c463a807b044a0c6c789879b0f163d740c4819118ce53dc7ac8c6f021220223f5c81d18ee18ac7b4850718f2018426791b708163f1c36d86e50892155c642866719021ac47df8c7118ea01ec11294cd0f921faa283c62b1ed2141c64084d12a0d141e63b862b0a0e11cc7858bf1190a00ec0d486e51b4d141e3158f6919061baca6585069e1718ac1248f6909ea01a419c847308ca2fc463b81a91eba1e343c787cf1066325c04294b104a9325e7b484f518f612c42668500914713c4013832b21ca52da415c32b1e6519fe07381a91ebd08ce26e8061063a01ec33f823304e231d233fc4dd063a01ec33f88a30ce220aa451c07b063a137433f80611ed21e8477487a3103a202c3c3802710fe5414226800518ce154c7af94f7031231bca4b81848cff01847b487a3103a202c3c380270cce21fca82844d000a319c2a98f5f031206040c283650b4f048484742e39ed2018400b847f18d631dc1138f1084e33da41fb8c6b044e3bcca3741d3864e0d3417986c1088613ac2d38c7b1e16205478c881f04e219fc4258c71063a478c45182e307760f940e98c7518d24774a22484b85fe530a138d0d7055a31c413887d9863a0b822d3c6670b4e2fc43ec882ba9ee31ba3eccf830b4f009c00b8c6b21ca206c63d84eb1ef652dc637832b0ce23212225cc97088d0ad626982b48477009c187831704750ad6111805d1ed218ac37193b30a0908eea5b8c72846b3ba48a940278fb231f47b4823518f2009c63782b509a232041228247048208ec6338c7518d231ac1c3844b17e2064445282c51cf2320c3c694b88b4b3d7463b444b846a31e4a7a802718de1f6463e82b509a232041238c75048a319c1c3823b18d6090484a8f690c560654a0842b58fb231f47b4802718de087c41582b518d6544c5f8950b2a1e31d4121823f048e319c6349095190218a40c9844b18fe15647da879902d207cc19087b51066212c44f85010b4e169435d8ce10e3e4d4a225d51317e208d4225550f8fb231f47b4882b2a262fc4a8582b518d608d463c802718de017c10f831f017a1f3ca8b8c67048a3204314825508e2543c63f5517804e31bc02f87d918fa3da4a85821f063e3c4c3ea823518f20e1c151800d08e21dfca86c19518fd542e3ec8c7d1ed208d463c802718de01e40598c69047a08fc1208c6718ea3204a78855929e952e67ae846518ed0ad60138c6f056a3e0e1608bf09ed303ac077917c905708d463c87d918fa009c6378f6917e2005c635847308ce11c46418c7718fe19ac3158c8517ea08d463c87d918fa009c637805f043e3e0ca5c880b1056541e28094cb894e162aa5cc02718de0c64a654f838fb231f463d84b1081a20b42804f699ed2009c14f8c6e9ed308d463c802718de3da47c18feb98ee11949cb4f83aa1a009c637805f043e3d743c382a10f56202c03c800718d2059c11e8c669ed308d463c802718de11bc9cb4bf580f601f463886b118f508d63ec8c7d004e31bc02f821f01ae0354267823518ce090c11e8245046e31d46348c8118d60c7c03c80ef1e263c347c18bf11ed21b6c5fa855718fe3fac64294b90cce1b62a5cc449058a102c641847b18ed3fae3ec8c7d1f062fc40138c6f00be08d4633823718d603bc267823d18d201e410f824318ea0c7c789878b1e1a542c3388f5f000a11225fac02718de08d4633824318ea0c7c10f823d18d201e43ec8c7d046e31ac07782451902017c7b486db099e3c4c78680d701aa2fd27c1c7d918fa133c11a8c67047a31a403c821f004e31bc02f823718d603bc1218c75063e3c4c78682451902035c06a8f690db63e0463f855717eb113486186670db2321211ac7d918fa133c0138c6f00be087c7c18c7f046a31ac0778bf50abe3204123824118ea31a484a831f070e01e4789877f1e1a06445f88f81890e11f46418f8118ed2fd63ec8c7d046a31ac07784cf1fd631d411f8c692972064c5fa54b9a9721f6463e823518d63fac63a8247190218a426780ef11062fc47c18c7f004e31bc1908319190a31c423e844d18ee3c3441785010d6212c2a5ccfeb18ea08fc6348079048e32043ec8c7d046a31ac26780ef004e31bc0c9829f269d3fae3ec8c7d046a31ac26780ef11062fc47c18c7f004e31bc18f94f10cda52e211ac7d918fa133c0138c6f056a08d411d823917e231a46408c7501d6157c44c4f838fb231f4267802718de156c7c18c6b056a08d411c8bf118d231d407588989f071f6463e821f01de18ac0ca8f831fd51f660138c6f2a2e1f627f5c195004e31bca4e8feb2a0d545ea89848517e1544e01394baaa230b146375507870e31d2905c0ed01d245f6635801717e13fae10f8243047e091c633909522fa) (ReplayFast.packedGroup 6 0xb946358c73002e2fc41e5833303b11f4e0088c670212059c1d4891e8cf700446338109003e08bc8a881670aa60ea45f88199032211a42378c6b18fa320c33d82e50f630b5c63943a9802e11c4a868c6a85cb0044633805d016e042401683a906560c9c1948325190a31bc63a8c71045e01ec1728f131ed231f4234846b190619ac8a98ee908da1ecc5f8819920011e7e3d891528753004463380b70212007c012802701b652dc06e810117e231ac0c8822302ce1dfc131ce7900020ea20ecc025003e009c06d801118ce00ac1188223045232046358c6904c6048c0ec82ac877f321434282ac80e7004403942e58f5e1f540b78f8d22a5004600882e521223212172c0110f3e31cc1948325064e31d46388c6f05ca1f4c1df866706fe454a1dfc2e50fa600443cf8c73064e31bc1948c75064a31c41df8c7906fe225a1dfc0110f3e31cc08e832918ea047c06c802d08be3a147f242e5823a31a4008879f18e60ca463a832518e20efc1938c6f04ea02dc78c82e48f3f52b400882bb18de0ccc00b92ce87970af46374011804a009c00883cb18de0aec6398271a96e3e0a008c271002231d41e5811d030a1e7c5f880e901ce31cc403c3f718d51e7e6348f6918fa138463d84e5190217442718c85002e08543cf84850d191e7e00b8c6b18de3da463e84e318f219c4541824f0a162eba138c3cb18de04746348271044215ee63580171f0509c6265801118ea0f2c637805f023a31a403c80b70f423c4c3d188591e1a208c1158c850af613a427584e118f2320463e86710f3e102c63b82bb18e64014641847f04e22fc23cfc4cb089115ee08e8c6900f202dc26583cb18de017c3d18823045631ec64284cb00f202dc02f87a310463c4c786857b0ba232042778c790ce206d22bdc4cb093a103c2068c7918ee119c232939717e108ae26584f109e613b463c8c810f3e31ea008c3cb18de017c08e8c6900f202dc1158011030a15ec26584f109e613b43d18c79190231ec411879f8ba222722bdc011079631bc090811f004a1e7c2bd8c83057f009c15f82c518e652dc5f8479f8f3e047c09080270e2a15fc30f479f8022061408e8c6900f202dc11583cb18de017c016811f0242009400f802701b61e7c3d188231902201c63d85d10e2a12742078c790b024e62403cc6900be1ac47cd8c708f3f1e7c64084db18f252ac9cc479f804e1e7c63c84cf18fa1b6428e87150afe18723cfc57d27311dee63984d9857a2fc20c2c01f004a009c06e8f6901b6139c63e4011803e00940138c85002203747b480db18fa13947f24011990a0474634822b079631bc02f8079016e061426c87a11e263ba4786877b0aa6201c63c8671089e00443cf48078afa3f923bdcfe5079631bc02f811d18d201e405b822b09b23c4c78687a11dd200b47f98c790ce20dfc26fcfc10545136608f811d09be137426c8c8118f231ec74293d6830b32141e58c6f00be047400f8025004e3de439c873b030a1dec26584df09a6320463e8e390c391dee6428c69045601e405b80bd0f9e1d84640943d031208ac00f8025004e036c30e862104d2095463543cb8242047c1e583970e291a1e3d088071f6107663438714816f0c3c01581d9016e0aaa31fc02710ba059c0b78c810aa6156c30e8c7f0c7e0bd22b3cc7d020a03fc2b38c72816f02dc642877b18f2076405d8109004e0df41b288870cce1b549f4921d0242319c30f8c812a2a2172443c1d9061e122601582ac816f0764187802b05560c5c639832318ea1b043bd8c7903b202ec05b80ad061e0424015837d07220e4c63382ad0cce1a24443848917e1221e0cb900b02ce31dc73c865b0f1a509c636477b83b21ee464283230ef631d23dcc02d0056426c34283651d251dee18781d900560aac012830f004e0c5c639888718fa1ee463d84e9003e42e411d81d9017602dc056810906fa0e446338cc702ce162c3da877b094e4d92749d21d27311ee60ec84950056126c9458c8489371b0435943cb80560aaa190c16f1cf623c218fc67d29810766637831918e20c7c63a8e93079600b4012801f00324b14788802b03b23204a6f8535243e15fc09341d998de0c646388321190a1ac463d831f18ea3a4c1e58c6907760c4c6398027004a0c3c78894b717e2007c85c8c6b1e1631f405d81090ba207643dc87bd0f16208c24e849b000a103c8548c7908c619fc63f4e9398de0c4c6398027004a0c3c788831f18ea007c06d831918e200ac1a38e929e23007c6378f0b18fa0c4c639831f18ea0c8464280ad061e042401384f319023c441fa83f706fa0d94635862927360e54a098c669e230c8464284ed18f613c463c840f09e6320418c8c71063e31d405d810907760f2c63485d103b21ef4411849c9e170c84642802709ce3dfa6d3cc7708ca5382416c4d309ea31ec2588c97081a20b243fc3210abe19c4a76478189a6137426c8c7d18f231ec0428886801f08bc02e8f6903221e044c287870f16204c3d594a302ce154c003800f05c63214a4f8c79099e21fca638667282926167b48f5e8f0308bc02e8f6900020014001803902ce31b43da87af21aa2074333887f18f21a1464282e389a60c8c789404398f20b8c33386690ce2320c637848721aa31fc63680430d86227a171c629049217fc63c840b099e3da427a802708923c34417889f0dc6)) (q (ReplayFast.packedGroup 6 0x31e4084801118ce01cc118855f016e3c8c5fa937681d303a415d8c73015e31e40c28c850ce2098c0088c670462157c05b810905ca1bdc7914263815e31e40088c6702120c941948c7118ea0e1c3cf885c830b0aec639801118ce08c40578c790abe02dc084832b030a2fd47918263070e53146354263857631cc19581850022319c11880af18f2157c05b81090457064c3cc41d99f0231fa05ec0af18f20044633805d016e01e4114827118e60efc9058667017a3d9464040bd845631d41388c73056a02f463780af18f2118c1158c75004a09c463982b5003e009c905846501b600440e7802d003207641be83f5258a098a0ecc27118e6482c0ec422b84e208ac63942718752321405e8c6f004a009c195818504e211961d48c850022319c1148079015e31e402e80b7099613b427987a318f6320440e840f0abe111a1dfc01118ce02f4637838318e60ad405e8c6f015e31e41158c75077e118e42484d8877f31cc1158c7524160ea4642801118ce08a403c80af18f202dc084801f004a009c79185530abe156c6408c7f09e63f447df914b0c3a431c083863d090e1c0a115c2b524160ea464280bd18de0044633822900f202bc63c805d016e007c0128027077e1e6c44c881f0aa6157c640822b07974d5406d43bf815e31e400f8025004e132c26780db18fa03fc26c42b5a4160ea464280bd18de00440e793ef18ce02bc63c802701b20cdc1988c7518e20e1c15a84db099e320463e861f1e6214d479543a9817a31bc7e483cb01b202bc63c80bd18de19c40088c67004e0c941948c7118ea09d4a77838710fe154c2ad83bf190231fc7b483a8879702bc63c80bd18de19c40088c6707960e0c17243cb8022319c05e8c6f07060efe0578c7909ba00446338229016e01e402e87a3103a1e8477480bd18de19c426f42e5815e31e40088c670212007c012802701ba3da406d8c7d09ca138464084d718f502f601580bd05ca482c8d38c7285cb073c05e82e50022319c1df832d066631c463a838105690efe05e848885cb02bc63c8011003e009401580270996137426d8c8519020cd415980db06ca098e093853526a902f60e780af18f2004400f80250056009c131833305ca02f463982ab06fa0d94093853503b2132c26d80db26aa32020ecc01118ce08a403c80b702121dfc169819322f902f60158f4500f200446338229016e098c19982e500ba02bc63c81d918fa133c05e8e79201a201a0ecc1cf04c60ccc1728079015e31e40088c67016e007c0128027020a3f5441580db19020764265934f090a0fdc66342e58cce02bc63c801118ce042400f80250056009c06e8f692416036c63e8c7309ca13847a28c8118f60df426b42638022073c9f7802b04c6482c17242638022073c9f7802b04c60b966398f4506ca0e72131c01118ce31d41318c830cfa321403980af18f2137411480b700f20424791855329e6156c63f855f190200ac15a8c7105ca0eec17882f3287a02bc63c84dd0022319c114807900ba02dc01383410dca0ea630e863b18f90b960088c6700f208a405b805d201d0ad60088c6700f208a405b805d0d0d098e63a81cf015e31e4008801f004a009c34981d9066a098c26584cf0ace036a131c011015e073c34981d9066a0614633822900f231e402e80b7021202f473c807310ba3204279863e83b34fbc34440e980220e0c63340af83b2004463382e501d22fc405781d906fa00ac3408f450f62320a074c1d90022319ca8180af003e0094013845908e6537464180db06520ccca5e8c7281730044633801f004a009c1df40af8022319c084802d08c6117c2a982b518fa11a42368bf1033203a405c80af02d23bb41e540e988c60ad463e846d17e200442358c8318ce007c012802707523204118826301ba03a406d8c73064e54421d4c2b518fa118c0ec801118ce007c0128027075231cc1dfcfd5020a31d47bd838718dd0ea615a8c7d08da539215ac02d08c6117c0088c67003e009427a8f690b4a32042b682b517e206641d480b9044608bc6358c75217231cca71846518ee3d743c78833077e140c253858b09610efe36d86e51f7e32121d4c02d08c6117c2d28c810ada004415a8bf103323da42a98c67021205a41318e790f1a0efc7ae8feb18dd0ad6016846308be1694640856d18fe154c0088c67016e042400b847308ce0ea46358c8318ee088c31582b502d232143da88a3106631cc2838c968b4b3da427a802d08c6117c29a85530022319c02e80b7021217fc11884d104c62fc400b847308e20ea46358c8318fe161c32587992766227c313873503fe1a544d24263805a118c22f85530022319c05b81090b4a05a413187988b4b0044a84446383b20df40088c670056036415982e5870631ba0ecc01118ce017405b810903b2132c27784e909c613c46408c7b18fa3214118807d1ed21e8c79188330ab231fc231846f18ee320c371876c83b300440ec8e790f1a19ec5f885a518de0b946398461033211bca704461a4163d746d343cb88d211841e543bf89a61ee464242e58056009c17283270f020efa2d2c67b17e2076473c878d057a169463980af05c919ee0ec87b51066005c236846708e231ac63e8c7718fe18ac64b87eb18e60b94451891c8b4b00441628c8308de11941e5c1990b4907660088c670cf631d43e980b90446) (ReplayFast.packedGroup 6 0x112440e8061002e31ac86b8c71063a095ca7487a3241631cc86a819884af076464191cd2396245a11dc23518f213740ec804318fa11e463b840b08923c3403086c1002e31ac00880270d1a08ec34491ab0e76319c76e940d1dbe088c6398c7118ea482ca63423b8d82076411a868d1906010c63e8c6d0332539c165419983b2320c0218c7d08f231b411a8c7909ba31dc2058449102a3c6407f90e5004e31c448b82731ef60c9c286834d05e61f62021c23b18fe08d463c81d919060b5463986e31ed2005c635847d18ee06640218f0d190220bc18d8256847709c40ff823518f2076464186e31ed2137403090e5002e31ac8db882f10663c34224844d081e154c2ab855b18f63204633826309d608ec3d14271846a31e40ec8c8305aa31cc07e86e31ed2137436090e5002e31ac013868d1ef609c463b847d18fe46dc4178f0d08921134207855729f631ea138c23518f21b040ec868d1906439401382d518e603f47bd86e31ed2005c635819900863c34640882f09d6095e3b68c7a846b08d422c823503b2320c2718c7d0dc6005c63584ef190218a412b8bb908e2192a12bc23503b2138c3609262846b076464194f921ca08ec00b8c6b00c6009c07e8817296e3dec638832918de01ec13a825718ea017c633822508da0e1c63e82a31ed21f5417141d9846a09c4639908d03b2319c2428c7d002e31ac7b4869d0457133c11181950ab608ac0058a76845706541154271a1ca0ad41388c84856b121463e801718d6009c45182b318f2206c63d427188fe31dc2428c7d002e31ac2398c790086206c640831b18f50766a5a827103b231cc23f82df056a32042be831a85bf005c63594d718f50ad60ec8c7321ca009c1598c8508e60764639847f18ee005c0218c6a856713b419594b684e3005c6358011004e061c0c08f97037231fc239848518f231f440d8c7b04c60764639847f100a31dc637840b04e232042ab8447056e204c7118c6c84e3121463e801708e631e4635881b18f60764639847f0635098e6358027044e08846408c6909d6232430b41d983b208d62398c7883b353fc24384a9211a005c6358c7f103631ec20584cf1ed206ac1158c6703b20b7a115c2230ab6112a0ecc01100c6021402482790062107400b8c6b004e50ac8d68c7523962494a068187044a19f4a758c708333133c7ba4185802e31ac26784ed09e631ec640881b200505b6a7b818509de31cc0ec845f0aa615f42bb8c67033211843c387ab055e0ab41be833302da08bc63a41d99ed200bc2048413083231dc63d84cd270232143729498830b11bc64194f70f61048e0d380e706fa016c0088027024631cc19394c90f0205be64282d9059a320c636867d21a9048e19c91f481d33ffc64040bda9d2095205cc0390cfe31ac164810118e502de19a867d229102be19382ab0722319c0cb80af18f20ab43338027063e32143c0900b01ce201a057c32705560e446d58c8309061de2055c105105501ce5f880ab21ca009c039832b1f2902ae03394ba80e752b46394011805a02bc63c80bd18d2004426584db09aa133c6408c7b18fa129428891e0802302f4634801118ce02dc084801f004a009c0398c81024602ac05c8c8517ea13cc06d80e918fa42847d180ff18d631cc5f88191232d03a605c8c85030a31bc0398c81003e00940748c6b002e42d43bd40e9815602e46428bf500e632040748123030a31bc0578c790022319c02e80b70212088c44187991e262fc40ca8f0d03b102e60398c81015603a409180bd18d202bc63c801118ce02dc0848019003e009401380b918e63e8c63e816f18d6088c4418bf1296e03f42758efb18f6062403e879882df02ac0398c81017231cc091801118ce061463780e9016e02bc63c867129e2531205cc185095102ae091818518de02bc63c801118ce02dc055822b190a19c4a788c7506523f22055c0d9024606146378073190202bc63c801118ce04240558f69241631f463980b906560c940b78c8518e21ecc33882348457048c0c28c6f0022319c05b8109066e0cc463a8c71045e0e1c7c4412380e632040578c790022319c01385530ab631fc0918f6901d231f406c919882470044633818518de048c111857a82470044633818518de0e0c0578c790022319c2ad8c7f0aa601cc64080b7021208ac6428bf502460bd43bf422b8456061463780af18f20044633805d016e19c41318f131e1a1f5426f426380e6320400f8025004e01f463d84eb079508ae0398c81004e036430f418584c606141968c7100f602dc1938c7324160044633833318ea08bc7b194f2830b01cc6408263065a31c403d80b7064e31cc905801118ce0ccc63a822f01b20424013818518d608ac2a9861e830b098c0088c6701b201cc64080af18f209c42a9818484e3098c1938c7324160044633833318ea08bc1968c7100f602dc084802b1e460df41574263817a31a4092802d0032007c012802b05564e7c15641858ab6431c63f412389e6431a074c01f004a009c06e8f6901b6139463e4073805603a463780730666048c1be82aa824703a46378073066600446338231015e31e42af80bd18d2049409180b7021200ac42e87b5103a0614791800b089e199c15983930e290616015826280e703a4637802b18ea01cc0c2920b18e60c9c131c2e50cce0ab20c2cc75015e))) (q (q (ReplayFast.packedGroup 6 0x2f61eb8ae4816f091c30e40af85d61ada046d4810bda17a45ca4073a5c24b645ca406d81f2027a01cc71926cd00ce94e8762804f33340cd81ad0349005e19b90b6800b134407284ab0ba2075c3de87bb10461e5c24b8005011900463ae821c801f0c9c76e827921aa0d3494a80571d720a62003c6d909da1ada001c4bf21a5000600b8bf12976000400b8bf1000631d418a832302de31ca001c0010176005c5f88003000e530a000c01118e6005c5f882bd18de00446398001002e2fc40078fb28023000405b801717e2041463e94bb002231e400b8bf109a2134c6408c850d0a05b2008c017099e137426d8c7d190a01cc640400f84f202dc062801717e20ab40078c7305ae320c8b2867d1ff631e2007c0b7018a009c082878118fa3214267868518f1001e05b80c504f20ab439d80c1017e005c5f88011071620c41698c77015e31ca000c0b7018202fc00b8bf1002200040ec8c6f00060e2c1c982d3059a31cc6368279017202bc63b40038066319c05b80dd018a005c5f882ab05623b7c63682c905a231cc641810502021a0463e8c6b18f20a0444140018066319c05b80dd002e2fc402d8c75045e001c639810118d606440008c6f070e0b1415c8c83000631b2000c00718e6000463a801717e23b746368039016e00cc633810118d606440828c7d045e037402d940d18e2531c3c58984800f000400b8bf105920af40038c6d04f231ba003c0b7018a005c5f882bd055631ba000cc7500da31bc007800700020df40198c67045e02dc06e801717e20334639810118d6064472e8f5e801f0df40198c67045e02dc06e801717e2016c4058f130f921ebc007803318ce08bc05b80dd002e2fc402d8011004e31f4850810518d631cc4528f8718d25344792400f802e2fc40079420817309e4418400f816e005c5f8803318ce0df4080800f18d5000e05c880b0efe1e1c0018f5e817302dc0198c6701ba005c5f8800702ce196c73c8c770f1a3d72036c03305360e62019c0b7002e2fc40cc810118d6069c11a803300da0df405c8803016e06640808c6b020a005c5f894f707220e3ca748c75017a0eec1f48323190a1a149f4867d0ad6124205ec01717e202dc0cc810118d601b41c88c75024631c4a7b82a7068e4f0a036c06d035231ba036c027002205fc05b8199020200cc00b80bd0172204c05b8199020231ac0828c7d0066154c06e801717e2004426790c311e2321463d86b118e20c64036822701d106a605b81991dba15a463640bd839a15cc63c40b9833200cc00b8bf103b231bca7b8739017231fc2b58ec51e8a02dc0cc810518fa04046358033017231fc2b78c810c52076463787c901ba005c5f881a7017902e601980b7002e2fc40cc81d918de53dc39c8787020231ac06e80c1017e00440d480b91eba31b463b8edd04f20e3c4184199819a31ca019c01717e250840088027030e005c5f8803318ea0e44a5d4033816e066463c8011004e061c0c091670312031c062803318de074c33894d51909074e05b80dd002e2fc415c8c6d20160b1463b865b190500ce05b810118d608940cc8c79002e2fc40828c7d0022009c0c3818122ce06241be80dd00b653dc333900b299e31dc63d803329661e1c3c58c851006534c1714199802e2fc40cc846f298106660088027030202dc00b8199214207320ccc011004e060405b801703a6066463941d3802e13d40088027030202dc19c8267020d066608081cc830b06dc0c040b7816e033600b94ac816f005c5f88c73030a320c05b81d918de1a04a7b40b7819a009c05b8c710106066205bc01717e252ec16e81d3019a06146418027016e1ae211dc7d522a508ce192827e83a70334013808503333dec11a40cd98f208d41318349030a066426580d901a6033464180271a7619f464281d318fa3e54640823318d60fdc2bc4233802e2fc407381a7201608ea0e9c263030a320c00b8bf103a63204119884b18e1098e0c280d919060d3400b8bf103b231bca61869f21a908ee23b8c768333066411acc6f03b3005c7c141998cce005ca7b8bf0830b005c3bc40439d8a0ab200bc0170cce08d4021823b18e5010e11a8043190a076464190e500c6009c0c28c7d09ce52fa0c2c235002e199c0cc8c79008632148728063004e133c131833501b613b40c28c7b105e095e2079482846b076464180fd29f1005e0ec8c8321ca08d46378017018a031c15f4017833231e40ec8c83046a31bc3368043190a439400b8c6b00c6009c12b826318e602ac19582b318fa036c63d84cf09e6103c64084491caa227a131cc6f03b252ba12bc19918f20764641823518de19b40218c8521ca005c0318027047631cc3758c7d09ce036c19b83fe8477066463c8043190a439400b8c6b00c6009c055832b056631f406d8c7b1ed2133c279840f19021124113862910323c343e7882f04aa14040c490a90097012c77d4235808632140ec8e53270106660ec8043190a228ca6d8c728087076464190e500c60044021866b0cd231bc63c846d18fa3da426986e3033231b4024827900621024209841918ee526463d419983b2320c021866918f221bc0ec8c83008619a463c846d18fa19ac63790e5002e31ac013846708e231dc63f862b105a13a47bd82ca808707646418043058631ba021c23b03fe08d463c84dd008631f423c8c770816) (ReplayFast.packedGroup 6 0x4f94929446b88d64262451d08b0f69227e06593850e7a3b9c82e42c5858a286409889e08ea714b43a9412b913e5144096812b15fd227e51089c9026227a244ec5e514a522661b29252912f1c442c44371a1e20dc2443c11f2a01220e293860d0ac121fe1f18eb0827304e40a4803084a70884129468782061a1a100c3dd040112c639c84b090df136ca82422b81de08aa42ec1952939216e3949272901717b440546e38b861b8a34ac7750d290b9628c82e490b3133c7e3430186024b321c3c739070d061611b8184909706c4a0548498b5a3cf2417c5ab20b508f6296943683d708f40f5402980524042416c063280920ae27593ce903f0d949cd481b8b7e264a1a7c71b069d204e2c791a290170f7481a48078be63e62402c5f32211200e2f390368fe3177c7a7460f8c1e4ec23f5c0f520291f6607a919c8fab014c75a425381c2094a3e9c22928451ef615782ad06fa0c3c3bf47bb84b60ffa3d0c05d045e1e823dcc0530062054c84e842f1d491ece0bc83970a6d1ec611f90968f3f06547da479b8e1e471a368c50d0da2116492f47978be6144497b47878bf205142e190548ba718b42e984f5092a529229dc521264614ea31ec63d078d1e062f3948e8eef181ca0146578cae1dda3bdc69329091de686a865e8edb1dcc1a586ab289d1da630383e31e3d1c1e30294028def31740d18d0c8ddb154c30a46e3829210dc2a644618d761182370c71920791b3e3ba85f513164102353c4270a911a8689087468d3f178c0e893008d3b4f8c18642df8e320b7a34ac5f528b51a1e27380168c3318643a9468584da194a340c6a7255919f635091768cf71af49724201826217b410046718e721622336d1d9028e3ae2335c3df011217bc71e82fc8c9b10cc83246498d6e1acc19886d88c7b01ec797463b818e03149f486d88c33192430c864c8b731cd42dc460b8d8647fc42d867486670d441ea837080870e741cf833300851756389852f0a62392c331854506f113e636185d4888f0d6498a431b8d5a0c6a192c3eb06c2413218dc31b0b3a188431e431b8d460c6c550832506362a8455f8591158618844e7858f0d26111c27c4325874a2aca18dcabf0b222b0c31089cf06361b6c31d8ab30d462b2c30586c305421ad4a068dbb064a0d3413381050cd3360c3158dd08c1718844e78abf0b222b0c31d86a306361b6c5658ab3241a0a8430586d9018e13cc273834d1b6e18946d9460b866e0cc419590251b620cee1f18ab686371884334859d0b221ab44878913139e2b0c19d8ab30c16417c7fc8eb906360d641d483f1026e432c13c933f0061182e33486ad0b3a2a842c78621139e1644561833b1566111c34986a309f318844e7859d0b222b0c565860b27ba13e2305c59d1596435c82984f9956e0f54335433f82f20cfa223c1791226243c35d8ab908661a8c331863f067f3b4c18f938527b10cee334859d0d5a0df431085911586273c2f283390b1e1a4c36d872b06761aec37486e1157210cc35186631596472c1509387244a22bc45987f510d6218c33b932b0c62110c384824907fe0f841c4815f0396473c2428fbf1ba10cee2f2859d0d5a164419d833f088e13e2304d40d0d6913e62ce86a31595111e395890d12221a4c15086c30c12489474788ad115e13ec27c884f10d619dc99584110e0e2b142238cdb0ba5182636182a10e56182c30486250f461bb440e887b10d619dc9958411088d19ae36185e50e32219487688ad0c4a4892334c6ad0c422afc31ec9cf0c7a2aea31fd1891ff118f61d983ad152a2a9c31dcff90d464622237c267080d04be38d85e50b3e04bc237871b0bca04bc3f8446f8e1640f2234c46f08d1185e2f58f1e8bab1bbc43b8e350ed1169628c86528afb06847db456f8ade50622bdc36506c6494a2bcc67d241915dea53913702f642aa2b6c3df07b22ada2b4c71920e5159e14d896f11d1155e00d802b02a9151e4e28547025a04c44f24547943a04ac57d450781ea0292281c2ff009242c48318f5689cb162c24584e10949137e029804f0435136603e8ef8897f046c91e44b987b240cc75f404d809a02820d2c1a50cc512c62db8f9c895318148bd449796f61afc56244898c5e484c2e944838bba181486885d488e31adc18584ed22c111be1618a5488d3295416082b71869119601782f1066246c2231c2eb0615118627d86ec889f31043148c3c882730a43148c6487d350bc9e9858b10410d263b983490e050f2e3678fc4877f10f48cf43a9a68e3fe21c3c45d0d110c7e029804903910c6e1ac8ec085eb17c432942e584d2194216fc5ed025a40f2168c02d003a054a165c2cb025a04bc52b42cb94f204ac57e42c5857e29cc0958af6857f04b40978a5085732b3456384fb15710a6e8d2829b0b42168c5c242b5810a13ac85942b38c024cca158c3b116110a6e8d2829b174d0a8e2888e58853746942cf8b8a85032e743038bae84ff2e7c5d8427584ea28dc5108591145509d613a9339143509d62ce91e884e709cc6908197184d09ce0d38193182509c61d989e684c71c3c389839c846b035415641d9a8d22bfa0ebc7371d6e0e749c493c083a7509461241a98b5a412a0d2c42f0882151c89a419986be04ec833419187be1afc25c416f8862338a0b6c6c10d69048e293934881d344bc88c40e585de494a066c1352091)) (q (ReplayFast.packedGroup 6 0x18c33382a9015a133c0b587b5103a094c437844d0ab6366471380fb056905ae1be8003012211f4024827900c6095c0b588a703120b8ca2e855b017635e2171c0bb19b905ae6768d990216063c2ad816a84af3bfc8ac81890ab6229c6cc40ad8196000c048847d08ce012413c80631b1e384c68380fb085210cc056947c817710a4040912f024a4e7a056c429031e1cec0af80830d622264897939f1c160e7409284cd1fa235bc1168e150ab21744312860e8007024423e846708f2088c056800306fa02ec86b86670196095c44487b50f5e20743e682e31c2615f40f681f719720c0c78a42e38cce1ac412942579a26341c267885d0457156c4af40bb88fa09240af80910176071c74140bb88f2119c23e80ad0006024405d8eb91ea502ee23e824902be0244024822b0175094e26788ee845703cc18440cb88ce46e205dc1c71df5000e077822300ba09e4a068edd05563b7c8e580c5061e0cd4333832d0176384c6f18dff1c52133c03d86e505c60d0478682f305ee23bc0018cc0817703bc111805d0c5608ac6ef8e1900f6134c7798d58815b088c048847d08ce11e413c8d0f1c3e383c0c5810b0ab602b4a068edd055637846f9830f066a01ec076879909ba3892056c47908ce383c23e8e1f0ab602446878f6d0f6a20744788e1b0492057c024837d038e3a0c77d8f2d018a32f486587910e76208453c409188f209e40dd8c7718f2095c0af809106ca045c0c980ad017604d463f93a10866402496140bb82360d940248efb018a423c86540ad8122045c0848c7704ae088c63c837d08fa119c0b387af0f9a02b47098d6f0c563edc12981ed197203cc219804c815b042411180ef022e0d9413c84cf18fe435ca1687bc8123018c13c89b104ae31e41be8c7708fa119c23c8049062a3bec0c4912f0102032c8658667071602447078e1b09aa2062048c0ad00fe01d404080491df6062412b8c7906fa31dc23e846701de0e4c1cb82f3012102b606590cb0cce01fc04080491df6062412b8c7906fa31dc23e846708f202b405d88191c1e20c41798392903323bc40c8e7910ba3bfc6bc48ef889a06d42ad8e1c906302b4048ccb91c1635bc25581f11ea202421c9c0cb219602040248efb0312095c63c837d18ee11f42338f53069a48d40a186db072653f43158d6f021e50421c9c07f0102330470e8d79095607c447a438b80c6012413c8c79062a0e2c89780cb219601d404180811df606244d88c7704ae088c0af837d08fa119c23c839306b2050c834839d07c20a4c91a8831121203bc1cb88ef062237dc6f78d690ab6043c19048ef91de3772484c07f1d7a32e470584ab121123be0768d671bc6043c3159410906301fc041808114f232f44778d74872f088c267822b0efe043c6bc439399be0a621c5cc7900c609e439d82ad019644ba196cc7d1bd50c5613c80630659095e63c8c7708fa119c13c8063062a095c4398115065b02fc8974257865a089423c827900c635346a18baf1a6e133c0778e8321aa0624333873b26e226c412a8d4704ae1f32196c47904f2018c1968d4d1a8634f45d78d37099e4e841c9838b1d063f4c3338189191e31fc4d888311a8e02040da8d1910321f3c129431598f231dc233847904f2018c18a832d1a9a350c69e84cf27420e4c1c58667072e31fe08d908e872f018407689b11062351c0408083036a34646988f0d0442273a196c06306590c5663c8063062a0cb64398115071e0e5c05f80b8862b119c6a184791a9a31dc18a822501da31e423e827900c60184267832d18fe1cec8654c8183620454782818098ff08940768d51175e4dc40d5912f04aa01d4a6687c8865b0124062832d1df621cc6988189175e01ec7784c79837631e263ecdf3045637da63bc1bb18ee31e676e8edf07fd31de23e81bb1b32119c6c78c770362348c2ad818908f23654267827900c631e463dd1a727420ffa63cc37d0cce113440c8e7922b205ac6b08109010244ba63bc4670376363c23c8d95099e11f46cc804904f2018c74194091df63cb46c3837d017e031406e8ca5219601dc897810906ca045408b811b1a4635849f4855b0452367418b8f228a87156c19040e99ea609e4031854307fe06ec75c837721ca472c1af80e88a87012483f85431fe931d63568f5a919323243244c739aba01543314c71815e13b48154c6f87b20f5452c426984d2041a636cb93177a2eb42c88b9a98d70ba435a4c698b264da2633c6a323712166a0690d70e762082047c8591c66023a612c5590fa52fd611f83c929292fc67d3840704ce005a5d8c60d16052ebe6a8862b1a992e9e02e805f1a592e761c18d3c970b018c023944894870f545214ae58596271c09889e695072a0c57289fb0b2627c2572c5950b422d0a541c9ef1662166c59d4a799bc232f417b8df294e703540618243046e3fda099c10d03ea04ca52bc1eb0429294e9da8214939f01ec1888f12938b1aac452499d8e221a2a4c9c4ed22bd262e2988152930b0d947cf47fd8b8605ba142c2e905090f0e3fd884f07861c2c71d42018ffa1ffc41c87c510aa32841008627171925be27d86f2921b16dc0bc81c7121a00ac29a811909624e8a289c6cb0a25247e2ce8ca0923b184ca54491788f247aa489c02d003a056a487c015003e018c4ce490d82f2071c8f5804702b5232636b86b2914b) (q (ReplayFast.packedGroup 6 0x112e032806311a6248447b84238286070a20ac06900ce01943cd90608817053c9d49430872f16d42e382108727007c00a923f02a90e3e031916b056e0e2e15d8c2c86830e041bf8d2c866b17c48184331973a3702196c6550cad0c862c9918c85930b2461f409384c2024a18ac7230e4a24fa187c3d707b2291a171cdaf0582311a15ac7110e261a3c98f8d548123170c0a592d721ca3aa438982b501210a0e35986b706620a0a048c6e323b2109c04842b586ba3aa2155c43b0cb90a6e95f921e84eb4dc42a287d484af09e432f425595762b042c98abc84a7334c64e81f703de3242118cb0117622c2a117c089000108b6118855f2a3221ba115ccb71c0e12b470141f594ee002c22541d580f23c1a0dac4eb2759068611986b4807f00fc79441958e7a16243898126831f1eb4407842282c738bc2a74133881603c2093d30727e503ee14d827481e3018426e8f0e8007000c056c0ad0cb9032e09c854c8177079c09340b986b20e72056c2790d4605aa048ce2f22fd022e2588533246d005e01e8132800b1d742034003809209e403190e5002e502477d80c521961cec04580b926e202b400b940900923bec06290cb0e7611fc00190e500c609e404584671d0602e40848f2d114e11f423c809101e2398c1ce8435237202ec9be822f042a4d5435b89271d720d240028d4f199e1d1409540058c96032c11382d50009032e68d80cb1a3d00166448d351a6634540028cc8815b11fc02480171df60314865846708fa000c031827921ca5024045873b02c6024405c810906fa3cb445386890e2a4df41178531024a4d5408580ad01f5042e0af8223287608c46af40fb88f211f40248efb26aa192c23f8e631e5a08543338e8308ce03ec16a810b1bd237b426b8df482170a6c2b840fb9936306408580fa82c750240248efb018a432c39d90e500c64dc405c40fb81f6156c0ca832119c9042e0c780fa815b13342678d03196a38246c581f70afa3d24444408b86ca44ba00bd0e5009209e403180ad002e472c9d08429225e4e1408581bb01160e72085c279002e31ea065c6eb18d9005e23f80cb00c6439403880ad0e76012423391b908524e14085839d0daa005a085c063009209e406590e508524e1489780ad08fa31fc0e340fb8456059a002c1ef0009032e233827908fe018c155833521ca10cc8978689015a01c413c8049011604dc09a8299009a032a045c08b27dd02b687282790092018c77e942b015a058a079d373071102b60b8912e8123119c23e808b0122012423c88a71e5a439407880ad02163bec06e94090e760df4344822f01e6356c6c98d8d1b2208a42a140f3844622240c587af0f9a438412840ad84f2345c6a48c8b1a3a08840d080ac81e3502439d8063071e169c05c4091914e3cb410a940906fa3a0c23c82790092018c66c8ce7000207c40489417199502461108d051a16057c087855b032a0c844df8d090ce214d420a408ba1ca012413c8063085244bc092808b28123bec062939f2195022e13c8063009210cc048808b08fa071c3ec80cb0176469c074d0d70611032ea068edd061102467a98eb91dbe03a2045d0e504f2018c078400388fa11e413c804900c60244001808b1a1e387c6a68efd1b2a06840658d75010203c608e912e819711e40248efd1b2a50ac6fe82251a1e09e40f780ad197a01fc0798f2d01961edc3e4825101da37cc182800e819707bc08681d51bc21ecca0640ad83de0434070803d1dd63eb4794408b81960cd449282792702199c34180fb04a6119c23e8091000602b4267804900c610cc0458083225e4df405d853719a2351c69b8d19036a03c440a879303ea323c181804483eb00f40fa909e811709e406593810cce03ec129846708fa024400180ad099e08b4040807f04aa33446a38d371a62346464781b501e200f417b81f50116205212ac049066a249477e9416845b10a40658335124a09e49c080fb04a6119c23e8091000602b40248063225e202489793810cce133c0308d471a6e34c49be80bb00fa06d407883111a323c34789821f045a13cc30f40cb819603ec0488279281a502476f91cb08ce35540248377053210cc1848dd92011094e11786090197032ca39422f8866264a07dd0d51dba032c214843328f6012423e8003045e094c76e80911d0610d4219842901fa003c86a8751060a119c03180fb04d60fdc77e8263191e351c9cf8671095625c44b642539b323bf46a8422f8122092407dcedd04f23a0c281806323ee05c44d886b6815b11e40248e0f1c26341c6a18efd2856363c6fd80ef034218ac11282550f961f443c98833015a03f4007830505e6404c65c40ad9b1e03bca0b82791dba0aac6f583351c32134c37285048007024423e846708f209e4031815f0006503476e82ab28123b7c8e58e31066a062433880ad1c1e341c70c8deb1bbe37ec08584d301e208bc1c090fc815b1c04333805d04a6133c07d82570ab6113478682b519e233d40568cfe856b5174a2c8e011bca1b9473183ad1759095e68991571bfd03ee26787b50f5e207407d855b0899094e6878e1f1bfa38942ad945909ba257a001c09108fa119c23c837d0006343c70f8e0f031e156ca2e87b5086620744788e1b10b2264c35a400384f2000c0b5d0d727021ad207dc05d1bee378c6ff80ad81e2514a001c00308fa) (ReplayFast.packedGroup 6 0x542ed80a10b7a01a4033806500c6070c1bb82491d0e1dec2d340d180b216dc01084ad0142135c4ac85bd01a60344067806700ca187430381d30252418c1fa911712c5074e30388fb013d016601084ad014201a4032805909ba08b202cc0a101a6033c02c84ab0a05027e26a897c80b3008496b812900c601940e58249095a02842de805912fa027c4c7892b106e217c8368996813f0084256805912fa256496b812900c601940e58249002a176c05085bd00d2473c2ff862f10be20dc29e85210e0a12c44d482a10ba1016601092d70252018c03281cb049212b421180150bb602842de806900b2473c2ff862f10be20dc1d6893b0a7a148438284b10b4d0166124806900c60eb449d893f125620f441b889510be0c6487586348043028401081890422027c8b840218142016410887850042199a04fc0d3019e186c20a402180ca16dc226825f121d007e1d58656802b40e4050801f086a52240fa85bd01a6034406780c100ce0194031801500420d341c78c4d05321a4c35184ad081609bc04f861d07fe0f840e9858f090213241718c2304e6491427d83b712d10b8e47488e5246623820e9c06900ca018c0e9848b11d2234c46b83af09ea165c74541f5a2e608420b0c53106f1007e0fa82d90142183c00f80c1019e058413781f501a60344034806700c600843af877307fa0b8c1088c4d0a861a8c32d86d9099a147c24581bd20c60bc435a44cd80ce007c3af80a10c1e01941fd8399099a16f22a1c60f014208440fa829305c513362af806300ce007c3af83fd189a01941fd83990c1e028406780d30c3a0584124822d0b7a462c23d84810982150c24a85e90c5e217c430884f111e0c644c78e2d132d0c6618a8746803f07d4050860f02c2007c00a821105c61d7c18c81550b9e3ae42664319819e0284069861d0ee608442de80c100ce019400f92df05a60b0418c8f1b07f208cc1cc902503c6157c6558d631afe34ac7d48dbe8abf25d41d689a28633019c0318c4d1afa36dc24086291b650b8e06980cf00ce18746e4829f859a0b046d241f58c1e028406980cf00ce018c0fa861d1b92310415b8c3283eb1d7c30780a1053e033c069861d0ee60b8c0b085bd063207d4033806500c613d43148c1318820e0c15d82c31896104c7e78f1b08f60e6426487208633019c03280631812307c6138383057625d46108fcf12a50b8e30780a101a6033c03380631fce18746e48c410576312a14fc0a10c1e08b40b080d3019e01a403280631822315414f855f0c3a318214fc22d019e03040328063003e005414f826f02aa3004469429f80c6019c61f806518224b7c15d8383189224fc1fb8952845b4daca2a41f58c1e028406980cf0c3a058412480a10c1e159c96f81890b7a01a403380630ce218dc4c788f7049e1a0c0fa8c3b187a0eb42408647045907d63418637116e089c033806303ea12041718c4d0d361bec4c641f580d2018c62984db075a07d414f822c85c70304034806700c61204626846918b21bec11983ad05c6136c18c8f008d07019c03280630d0518de033806500c618dc341cc0b181e0b0c2408c148ce3019c0318c4118ba0b0c2408c648c6f01a4033806500c6157c6298c3b09020b0c9c1456780d20194031801f002a05542b385cf1802304462a918318c1183e0b0806900ca007c00a860f239e055420a91710c6e0dda323c699188518de0348065218112ae03380650f3612aa307c0a122251746033806512ce242a2d3c3ad11e624ec4a785e90b3a3a1a2a1d1f311fd140e30e8dc9231505860b0825f049202842de85030b4e233c40985d10bfe181c2a183ad1fbd174638f85e500ce01941d6890b2046195a2d3c3b70a05150e2ff84151b91140e4be816104be23a405085bd00ce01941d583b112b224bc3cd83991d720f848a1812909ab238c4c7444b875a195a0b0c01f002a112c26a850302b2385c0b0450381421354226821089ab108c22586570756183a266c06500c6074c0b0c16111d1112e0f680a10b7a019c0328063099a0dac75d8eb922de04a41cc873d07c2150c0e9844b11c6233a266c0a10a06005400f81591c2e199a050c5a70142145c35583488143169c26a8517003e0054010901d0be217d426681550b5e191431b85d105323ae40508e1702c30eb446040a192b223a44c7816101411746355806700c611a22d3c5d10c8e169c00f8015203a17c42fa815511763ae434146478c8e169c33886b111d20ecc14988be8d6319c42d3864703da0a4c341c01500ca018c00f8153198e009c322901c8ba3169c2e886568ce3169c0f685d1071e019c0328063003e005432b83991ff20fdc0a98cc70ccf23a41d988be8caf25641db88c08c8f0344060834d071e0344060834d0eea1d7c3ba806900ce018c62684070cb61914323848a871f0e3c160916a814325f40c48775019e0304032801f002a475c32788ff02aa4b2c2f9812d014233122e8c3ab0ba21724307c3ad11d117461d68545075623a22e5c5c71d6d169e2e4854488470194031825f084516263e282068afb172c2a2c06500c609ac0e545438b9e053c10845318e26153a282c09d0619140e03480650422137688991ce89af17342db898e89ab172428b84cd80d2018c3558490864317b419044ad8b86052c96b44ab80d201942db93ea889b019403185b70395)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c28680c708ae208439e8349202e3b4c474856b1059254e9cc86fc92a305ec021482da1ca1a4c737882d0ace1232474c69321ca15ec474493f8d26197a49dc9511276165c49f49518b3a164c34c8ba2929f16dca2f4945855a4e0489d493f8d322e4249dc699170d24d6497843511ee249a42ec3f310b924be349865c9243439488c92550852248432388f72566249e2fe903891570fcc45549218d261b44872857b0eda22941f989210d96490a490d1190872495439d829904ae0e6a487cb590b2e2d6a484c13503891b4e39d86d305521a2a1cfc46700061a3a0e4c171073e000c9b881c891ff29f453a43a3a23210e436892550d2643942bd876d11e2229414c83f302ea095c1d148fb9d72045447448f78d263d6a47ad257061123ce7fc8eb9027e113245bc39b055a4e041a288b691e323c4817466d851e19b2478d0e50d2623be92183490d0e47c2474c39f073a095c9d048e5a702435445b4493a746095c7604045a25a011424948e191c22e1c2cd8a1c91c316842c98a2691af48bc8e248d387ba04c437046338a46181c2f2876711c6242c094815f0c65183e213860e919f4f041cc48c1a45e0e621c9cbf9144e0e4c50e446f8a2e1a4c13588bb08de19442798638917f006405148bb84d6254245bc7730dfd0bd62df826b05e911be3b990e5099a11bc06d48ab84b2100a452c77321ca1a4c266944b01b5228699883b50461227e06180c70c352276061931891330fcc1f88880912f000c24648818a1a146c06d486fa2f222b20b3c5e50c0e1c5c434889b1e3e443471a8841107a089442d948b0a46463473a85610ac6059c73d94a090bb05d41cc48599cce30049984029803a00a2418c48d26fe331a28ec5170a3a2086248924d1df5207e7d08398813f027c1ce46398ee218e437e480f82a2203a21ec5f7087a152c2a4842b027110f62fb852f082a04e421e8550903b50d42a5451d8ee246ec28e870290371d7437f4819903227742cd8af49033164c2d089de902f3fc40e548158bda2272344c45b0e7a05e4258923b04c646fc344468588461a1406d439786c20fac1cb925a9027045c0f4481182f60652335c6bf0cd5203e09f803085bf148c16f47d987e20aa43ec83fe90134d5417247d98e760cac34547d586ca4fc23e8c40f01e11f262e486ce8dbb181c38b86dc8f7b1aec4bb47b98e760d841f5923124b51b764d086dd10c91b9e40f93a48dbb1b9c36e92b886e3148c09883710a791ede08b815487870f641f193f90c0a07441e188ac8c3314b42f886188ea716a43a94619a1fe16a430c47b5813a17ec10c47b38c0a38aa3d8c1ef1e691e660e885e30f311eb63ba910a8f3321a43fc8f348d9f099487d86cf0d291b5e36a86d701b51e4e36a916309d21aca3c8cc63032e35423c2c5dd1d1509d607b80a4802b005413a4163802a058a0cac0150329049e00a812681970054065408b802a022a3bdc01517e10a6e00a829a8273005409c4751802a27123a7c015113d1d2e00a88a48e8b005444c45d5802a175219fc015067d1a1e00a86868e4300543d8466d802a19b2367c0150d9d1c1600a87b881cb0054072457b802a15ea25fc015097d15de00a8576834b00540d243cb802a0f2a37dc0151e0502ae00a80aa8dd700549cf46e5802a3a92358c01525b91a0e00a874a8ce300548ec4667802a42d232bc01527c1191e00a9394888f00542234637802a3f5a307c01526f5180e00a938a8be7005489a45d1802a4e122dec0151ee5169e00a92c48afb00549644567802a44ba2afc015227d151600a8816805300540144543802a425a298c0152171140e00a881a89bb005480c44d7802a3f4226ac0151f29133600a8e98895b005473544ab802a2282226c0151c95112e00a8e4c81b7005406d4423802a38e2018c0150061105600a8e2e875f09241034397a7820e721c9c5230b264c0a1c7c5fb20f50c6616e86b4862b180c408430b813a0c2a171c02b264d08b62ff91d6814f029c8968211809e198a0fac36906b6054a0e9c88108c106f62158ec681a70434076822103de067c77540d1802a05349c740cf8ee24972060c2a726b9028608a8180813f3de40c04015802a027c75b9187072d027e04f80150ede41c4050893f0756234a04fc015115600542e3809e8143005486c857d1b95027e00a876f0e9e1c442a28eb722e200543b783770ebe17c41c94069982a069c6914067832e064c61440658a461b82031c775223d01662f9901c80431c4c44b401f8eea3c5a00ac02100b223a400a801e8043005402c844a802b0164010806700ca1e6c8a18015131e0edc4694015819e028401080d300ca019c3cd91430c3a0e641f08eb90252016400a85bd0182018c03488e9013e181c2fc826f04e501a6032802100ce0e641f08c5b00b202842de85970c0e0edc454869911c1016601080150eba02842de84ad00b2163c2db80691d72254c7fc8c5b025206f41f083eb080e027c85880d10c0e238c454869912f103464c4869902da3b5a034c0590b6e008425680150eba02842de80d100d2418c09481bd08060f840e983ad11c624ea034c0d100d20eb449a406980b216dc06880a10b7a074c2af806883a70eb449f406981a200842568423014216f40348129075a24ec479892b106a251442688f880d301642db80d1062a163c01084ad0846) (ReplayFast.packedGroup 6 0x1ad2030c06109b112262ee8488832317bc0c844a98bba12a2072c08301c929de2f7948c8bab43942ea46b18d5615ea323d2c70d610536323814c94e3178c57648ff91fe16742cb8a7094eb49249fe81828b37166c2c985a11401166e4ff859b16b110de21b9044877f0d7440783bf0c05292e94685e52699261e36090ee8817261c2054437886e109c4078415237928fe1eb83db15cd28e6453946c929705142fc82168eb31d644a5486d8bf221b2514d2ed101a4baa513ca090b362daa50ed0e5086a521c822866d027e14bc2264a1390ce0d741af88e493a7091c81649c7860a41f24e2c3ad076e27e234fc5270c1a1a7a4dfd1c30486072a4d8d0e50d260ad422a86029353172483548078eea09ac40349a398d22e242d08a289037206c51f83d71495254e4a9859d0b4627ba4b4c9a312d22cd24d1c59d0b2e2cc24cbcb4d0b3a2ce24c7c59d15a526362ee8a6c931316742c98b0292fb0ecc968479987b21e624bcc52f208925de22d93e524a24bb24bac1cd022a072a4b8c4350cc925b621b80530aa11a9e2e1854b0b861a9c09c49698b262cfa4b1c46d00061a324afccd51926327c6ab4959851e2392392c72524d9254e4fa85a116690a061408605242d24ee1ae835f126b159c832486d829e21b247ad3d72555234e1d680370d3251820aecbf5047e05741bb440b829e102c1bb8437084e180a45bc8b707ae0f5454748b795460f6c56748a5a5ea2be42f58aee912f1c4c1af9362829b0dd41bd814d0c05216612382430b09076e147844d01a2076a418c5a114e9206e1ef83d915211a1e40d8fa70d0e1c0a022d1c1008920b647a830681eb03d418448158c2618623b2c71f0ec91e9e2d986ce8e8b17b446946dda3362c3a1b8c3dd06e11a3e1ef83db149514de216865c891b435c246446f82420e72235c815149e17a457c44058bd21b721d1c69305550e4e2f38f1d10b503062b3866081730f7c2b44037817200dc23588b7018100de34d80b901821a4c32f865d085248d401b943f050e1c5c87282d5076e191c4e98a130cd6271a01bc0c10d263fe4147873b006e19742e488e5073e04dc7b340c181721a6c34c840501720e4c34980c10cbd07261f88398818300dc2e490e5223210a402b85d10e761a4c06081c90e95030688c842900ae48d4349829901820e8a235c69b0d321d1201bc03708d6439434993ed11e5059e0d8879a806f11bc2358293006e02e434d869915922e5c5dc868f0a6e2ea40b38745876e28e20b3c71f06fa062475d8a8907be059c35f892f08662dfa278c02f09e11a3e34d8699177216745cb451d8a3a0e62336c6930cc1193e06a863b81860d3229bd0e5088d1476856840289e300b4472448d855a0c9c183446f9ff211ae05c80370d361a64202c3b316310e4e34d8231876e09c20e2c0c501b2147a01bc69320761cec349892f072600dc0e2823121ca24bc21c84290ba21cec3738037038a1d0411885cf0d261244a4f92350b161aca1c9c39f0cbd08c6872892f08521cec3498393127e11ac20293e5046111ae3ea844c880b1a4c39d8393125e10a43478459246a0e8e252938c87270a9c118c73b125e10e421490e500624dc4375923502e247dc1318f0904be17f20e2c73b21ca1a4c22d868f054e07149be8566838b225c33040c18e76095c06084f10d1d00de39d80b90e8243943498231006e4f9432e8479246a1d2ca03846b0e8a10a423a90c50a3e46e434780c3020618ec798937d023604840e280fb10b237d416b8c60806f02e43a080368463138c27391b8824b4314751851e806f48d439d90e50d26197c32e940708d60e7c21c842908ea46e434785d109ce0a9c28f88e505324df4081889d0c7614dc1b5866d26e203ec42c81251aee365c688803718c102e634982310172145c1a442c585fe1ada05cc2c50d2608c406786c11ec243942bd903b1d723fe414788e5026e045409d80b90ef210141cc864d07c21c7c3b288af0d320edc1c940b99d723fe414788e5022a1db439d86d1114a0fcc05c42c5927e1a4c11880cf0a2e1db47ad83a3126a13cc27887710f4e035c237851d1ec21de42468efb0c9e19142ed858f23ae43942bd903b202e1974210882d03024fec41883a107c2441c41b8541231a466c16289be891b1a4c7b085170872493492c848d0b923a0a49ac6931243197c9c68ed309490e8e3b686931ec243942bd903b22321cec92a86d1114a0e8c80b83f326fe003c1cd464f9fce193a48ec52d0b522472343c687080d22662ce859316e908c6349889921ca4fb4479823091f732fc6bb81f11b2d2396872869311ed22663a0892104624394349876d1d723fe414788e5080a22dc2e7889911ef159c32e48998ee64394349802d022a23c444c8398916f3fe487286930cda124e214865c880b3fe414783a90eda1a4c872857b0e7a18fc47d88b71df611342b3889908a61232118d04f046224fc49a89210e8223dc34990e50af6124c2e786930cba10a487287730eda524c47888990a1a22048af8259080a4e32478c953104123a6366915e89271cf487286930cba4df43a5871508724e347ab93ad09da1ad2118c9350eda1dcc49f892111ee1a4c872857b21c6097c24988f1125e4aa444c83f3080e405c8698435095a4354529893b11d206fc1d982c30462374a474c3b305b20b0c1188c40905b)) (q (ReplayFast.packedGroup 6 0x1b2c49f871f0e8e0ecc36e4271990643941f5905305de2912028c663086a0c8482887750cc6439432f84770d9624fc92c827100a240743f585db067211c4351856726fa334c40c89a30b3623841ea86c310fa1aec5138c3f0b26282a138d01d0642496482886630d9648042ed84210e2e134461087ad1f4e26dc1f0874327f61684138854721d214fc3618525145d151e1d989b88a7f1df487488390d86151c29f43218cc610d482886630842439432f84770d9624fc4c7901d0bb611c42b3937d19a60afe9fd9105111a20dc8cd8541057e0c824c7d20108ee49644c786630cbe134406c8b971c822bc24c7c775131e40723f5c30d0fd6101a4c7c3eb25522e747d344b588f6319223bc9c1075a11dc365893f0cc649648288421131e0ecc82884b4931f1b2c90d83b3131d12d656e910515a212d456c4a9395262cb2522c4390852195a36ec88d106e4f6c52284b50db92bc6268847b08fe30841644661886a198236ec6dd15f902f605e8a9a896b224c3c1888d104a12d24dcc9b9153e1afc5784477a4b211da611c421197911de365897d07661b2c4e086630cbe0eb45f88ad1076e275c6698ad909f611dc23f8c2299a709ac4bac47f08f607344ba805495271af435d8aa4948b2bac8cd8aec8197170c06549b98d761af454949b788c616844db83dd07b629124dbca9507be293a231c46307ba0f6c4db446393960f7c4dc4051a352014423144b5896a1184668c49509351a5634a848123ad19863518660882f1cfc20b4ccfa1ae2e5a365d0e50d9533362cc8ec2999309ac3d680631992274c93a4cc98eea09ac31d46cb86ea0d7c1ae85670cc5162e36593d3285e50342c5868c998b030c989447185d211c2350c7230d4133062de84c8997b1aac33240d581aa028265cc6ab1ec132de2d69058996b127c06d42fb867a0bea5b0cb6516ba16445b04b6f89be2dba4e3cbbb0d2e2ef2208c41101e120c6433814304be0dec1af84070806294c2d1c04f138d15c62b885a3106132ae1d58a3a965b2ac435f8b2c994b0eac51e487d8e2e21f2157c2af23965102329c4230ca5327e2de84c2993b401c6b2472f8e5e2d0c3968b508e5f1cbc3988baa99370eb44f84c97837651b2649c28f1269270621a86628b4b06ec2d28efa8f031a5c63f43219446286419089c08b0f161c55c86bb1599074e0e987809923105c3314c89974224ac5d945e397162e3c47c8b948973178c25c4c8598c628f2641c6b901b2134263fcbab173216445dd45878d7e1af45c144bf806212fc08a8586882f105c8c94c7d919e0f3a63dc4650061226644c8b7096bf13cc324406d80da130255dcabb0981243e48785930b3a2d7a63cc9c90bd228da216c42d0061225e388845b112d31de195800698d34f5c9cc802f2725319623b8652886f054421b441b883639cc9924c638d8628ea232c465184d316e06280c70db1106620c84510c913166a3b8306886f105421b4c55a1ca1052625cbbb0c0e2eaa5bcc5e916f1312694486e088bf117c2454c47a1622e5a35cc2f1172d13a627486b88923036c2118459092130fe2d08a26891f114c2474c3b94762e642cf8bba98630fbc8e24c2f8e221c4ca318586985b37cc15d8dce984f128435b46878756286a2b6c7730d0d0c3e187856d14cd308e61182cd058236820bfca7302fd2fce5f982c112bd308e61782b718790c9e193915a8c27192c30984ac98430364063834c821b04347754c1987be3046044939c89a3457c32441a589b613446294161834a058220fc4a3083d1e4663181a70f2242b46cc4c018f2206b40cd8c1497f308e41fa48ef91de40ba5f8d40d0af21ad25dccedb21aa10025d8ca2b0c1a28c25d7cec7223610525d4c5f7098d2e9661f819b18152e8e63282c11bad2e7e15b8c40973b04049fb4b97800e1ad25c8cf8b22510b26164918118620af46d442c99b6a0b246d148efa20623ba5c4d50121cd2e1e0708ef096ff2dfc15d82c118912dfe61f82d31b69259e4b3838306fe34e24b3c9671b7901a6033806896eb0fdc4df4b6b8d7a46d234fc3d90d3d2d6e76e8edf08010076016801d02a909be06280d504dd2d661608dda969b0b4c16682c11b3d2c66270841e960303640638e7d221d09fe5cf8ba50c1a09fa577c0d91e412b9e12380b701b20fd2081c1030a3d25e61ba837700a6396a479c43512f223ca540c523134e1b8231dc407080640b4194863a94e317448a245e18bce17842f78a80949b29342f78a7094db178c2f08a6c95cb1c8c2cb8f4295930f8c8ff4ac18b3a4f2218bc4fb0d7611843c089390de64b6c18b82271ded28a63df843b28ea0a540b1443f852610fa2f9c6a3145110fe1ba835f06ba198c216843f006105869ea8161088217ca528c5c9246a10cc3cb851105464f5c78a848a949b29342f08a509313262457a859715f1180e149912722e60dd421484390c052af688d947508792aee9eb848a95470f4c9479086952314dc226865e94f329e44dc4a89886a45ca53ec9dd0b3a278a50fc60306e925de351897685972b941658a1e8ea31c4444b84530c05066689381990ea129e62f189e0931b263453543bf8e260efa4b1c48512c5220e39488828f0b165c3c249718d464baa48ec6ab12e1205648e8814910f1a8c976468f87ae1a3a17ac77505e9174e1c6888689b317742e9447188e2) (ReplayFast.packedGroup 6 0x22ee2d087ac916b193c74e46398eea09ac28b88bb24ea536431c84030696135a2dfc53f0b7e0bd23edc88107970f2c37e4795916a3ce233dc5e903a2429447c86c110ae20044c1423b90f21f6c19e867b0de60bf47dc8fef0f2a08ec16d4ae199464a82527cabf0262291a50bd34325350c1e1f587b9060d152e2f285230e52181c2a546e18bca1b840cf910c93c310c45fd928109ea278227fc4ff1de90e5e1b0839720a60fac39d90d718f926f658e83b11479267e58b83b1146d25ee4bd8a1907622bda4bdc97b0762293c570869f15e925ee4ff89bd0d3e285a40ec3231de9152e2a5819f0326448c495454b8a4618bc4bd8861031a4cda1cdd1690ac50d963038729249e267c78f43638e260d8c1b2881d0a96183c0a942358aae08d49d09215274908d61ce839b046a0282348c5c11d6d05f61f9817d073113a614f8c3287171b5c06d84e90d210b1e1638b4d071630aa163c2c7056e0b3461b456b8ad639a266ecca315c60fac82092a114b1336e5238ebf158933660e88b1085bf27a452c82df1611335657f833316b9334e1998a06999f185465a4cbd86ca4fd265ad29d1a2131466288de7057a37120ebc36107d6075c92d4c03834e067c6014c9f8db21acc252802f0d7112a639384a8884f128c213932899072eec2f38b808b5316a4367823c98e31ca430685df25e531be250928098cb28dc2f28a20987f0f6c1b78acb158e2b0c56686c31d652ebe1b083eb28ce4aa25d4cc6f15d20f745334ae395c62a841eb8ae895c70f6c1ea8ab6953304c4199409b84be026a437c86f10b529e636190ec93c3125495d436d8a460db403249d9962e479c57f48498eba100a036c5f700da2ea22f0c5e11091048e1b08122845b00dc00f904107c20fc41f9850f045a22a24e5c3b314f10e8601b83a1220a4ebc4468895106e218c4e583d713b20d840ee875927f5272e54a89cb153127665708ae3139743e40cf906e874300dc4ee89e1074244142928605175d0e864e589d907ae4eba0eec3b713c1027e1b083eb20a6496c0ee81df0742435c39d9293013d2fcea0789e31272276a5bcc3b3252d22fe58a8ae5160d212645f884916f1143e08280db0a1e0d32045c1790962022c153879a828b4adc0a24baf86c248a228ad26b022a4e9222fc0c70a2a117a5c9c425184e128418182e7193d2d7e4508ed494af0edc1d989e4901f00dc9d741679d8e059c2a846e581b61a0c79d402986b200a440746d5876e276a235c3b308d5026604c814100de295c0e144c78d6a1adc36a93ac885717dc613842b09420c0c263460f8c1e1b920b7cec9131605ba596c4150d4d2c4e5af86b295f312840184af1a4fa4cb457c4ab58942109498740958a2a025253ec135276929b624f84e72949290e77784028833115420c4a2783d6086204dc1410135282e1d98988904b1ad435982ed1969195e1ea8864862f225443188930f062234412901f062d191e3238656937307443f8464785de191a4dbc2ef154526c65fe8cd12265025e175902918e2025c31b49a38d820c624c7c3b7075a27b21d7c66b11360ce43e283af080d263619c866a83cb0d6c175904328fe4a3c01681e4922f2a9c1ef8a5a921f0b7435b42e58b661614172817701b523fe35288ee91d30ecc907481987664bc240ac5ff25e51a161d98b128b7f16fc48b8752897f0ecc40c4463876e118a11ec5bb0be21dd439e8753102a08f4825842702a600ac0128115097e1d3c308868491c34b543a348c9808e11a2460c3b3076e47e2114c351045120c69858830817b2ad405e48bf8bc22632452c43b175d22661ac89b090931774536481b8aa64d620dec52f037918ce3948632880b1ca4202477b8d7644423b4c7290ed1076e06481da85bf165416f439f8eba1dea1b8c47f073d08a62f6837083ab08a40ea480981b22322100c13104011dde39487768fd70cf433546e386f60dd40a389b0828b170c0a240438a5a1cf40bc88490dc6010c3a1c4530ba11466a0683d089670cf44b742698a3201c413442078966081a36ec6b711d21ad20dacfbf036a1aca347c25f080d194e2dd865288ef0ecc969432188ee0c822fac66308fe197a2d0c8090699166e3ba84028b27198c23d865e8a7f09ac4864145828a097ca2b853e8ae33e9c7c8453f8bf24a1223bd3b5117e0152190c2650bea44f2186c3b70766272a138c81b0d1e0f74521405584ca4532028c663086a014433190e50cbe11dc36587410642163c02a925904e24f1c23f9201061a03ec12f890909a22e5c2b382e918410b8e1d988a484e31d04365805524b20c842c780510cc6439432f8477240211fc21c84290ba209c42388567024e03ec12f890884e3163c3a08271061a03ec171825f1bb239a40e5430d8b1e07a412ad3fb0b420ecc53e41e984be47aa02ac32100a2198c872865f08ee1b2c3a08055278e1aac9008439085217442fe8fcf1fce25d407d873d199e0e6a02ac6630cbe496402a830d202a031c35184d080ab1b2c23b80510642496453486630842197c49f8717240211fc21c84290a7e095487285d10a7e029c9be81e900aa1cf42fe874109a203645cb8e4107363b047848bf30ae114fe1f58307a0a6496c86b88c084ab23fc4878b9304aa0cf41ec86bd10fa1b04359849503221b0c44c42c9860e435c16443218cc6197c35580510842))) (q (q (ReplayFast.packedGroup 6 0x1af405691b51e864fec21a81252232295a092d2b50c464892056c30d08ee00dc882889510c6224c3c183db013e295c91a83b717e5027e35e84e88117027c4b080ad011604940a2899e824b02b4045809f024a05162db833f24b10496056808b013e1cf44b08ced0d560494326814515e608bc571905326fa0392117c6bf15fe47944f492031622149430286e0828b33b4a3481450d7e0ec450a414587b61c6c355889b10aa05145189221092a4e32052ca1502ae04ac052822f1391051638d889b107a04bc2cf918f050e308a092c91d0a5a20bc2d590171cde1c12056c09f12c202b4092899e815b176c04f89610bca0514056948915fd051604f8961024b4a6c0a281df16f902b6a4494688117027c4b0808b162e2b1c5de899f0e360f6c1448d030d261a244e3408b92c2027c0458aa1163a08ec19e82b915e613ec056832515c60ee46849202815b2c7457984fb15420cf411d873d024a480c1dc8ae31946414c1f591d514b20bbc52280ad0cc50ee683b87a50d2e1e0c58d84590de104965798aa1086a522441791d10eba0c1c5889443102629645808ae903a202240928c9885732584550809f0e7a3f2c91a920316361a5c361930910f22194571905321ae4752045c961013e1c6c1dc8587087a117c0c483250b6e0cfc673889b0eb61e943e287f30f06022c15c85f503d10ae6144871b121a092415c84d914ee2a3449f84b289b329bc54c8b5685732e6c5b987eb14f5022e4b0809f077210f422f871b0312339c2c3832511361f143ad87f30b6e05e456682b9156e136412f81e9038e01bc094808b06662b2c1678a7889b32434527824919b5117e4b083b90b0e1c6c04f8ced07b626f41d8833d28d61e9483b87830d2e1bc451d84598d8225c221ec9610772161c38d809f086a20bc8e8830702522b84a0380430eb633b43f982890762334a1dcc961013e077c3dc8961013e077c67683db246a1c6c3d28783137a0ec419e8c631e8e28ea17cc3db0e361d6c71f87f305ba0ccc8298a0683bf10cc2db833f0cc506f678a85071305059e2e184350f7e1ff491a81bd1eaa059a04fc1df013e2584326904f16f9077e04f81df045308a4154c76d0d561b4492a9295202e1b4c2b380db054e2172114c76d0d561dcc92c8c03292621743ed41df813e1dcc4b082b11896267c355904f240603ec933883710ca33b435f8f5b250e2dcc50a928315e5027e0ef809f12c2285c03941df92c2077c58b8ac7177a1c6c1ed82891a061a4c4e3873b246a19749c6879322bd077e4b0809f03be161c91a84330cc6197494e8ed31806059c154822904772a8435e8b1c8453198c143865d0b0e08a4636823a8553026c04a8f570d6a1adc7f184ed1f4a376211dcbb7060e26e45b44229a50e1af45618acb06362b1436192f9214a22b445981cf109e218c92d84d90451059e2e185f70a9210f40b393750f3609ec35a845f1f5e2aea0efc23b12c2501c90192350d460aa458e8b0913b22bcc303877b15c6328c92d905303be2962154c961013e501c90186a3116a0aa45718d0b15c10aa691a81890eb621a43d287e91c6a1e0c15489af13662e6c5d68c6d1706148c79c885b249e39443a284f709fa2072154d23505522b0c5bb8289067a0be427d82dd06db05b437842a9a46a1a8c39d86071e72216c1f086c118ce1a2c22c82a901b6099c1ff833906da0a2418c82f886db2ae455f85910ef508ee4b0809f03120df4632920304762a8458e8b0907722c6c57f89d9067a181c3fb86970d8634a4759852309f21eac8ab935a84774d7c61f889b10d2211c71a823b177e2e6c5d68c6d06da181c42d866f0ab908ee3d2878304762b0c5d5869709d108ee432935f0c0e34a45658b9918fe0a2429180650262268411d4c658f0e0c1c5718c65163a2c2458d8b1114b22ba43618e0c98cb4d7c21a929d0f0e0c1c38d92f31e3e198c36083e118061ad49ba827b21623e9c353409f92c21ee44cf809f0bca338c63283b115fd338e4b087b9133e027c67192352545338e4b0899f0f72027c2f382b1137a33b467183b116362bcc1d18ce499c7318c51d885b0d2e338a3dcc9bd0d7a33b204fcc4b013e1ee2625c39715c51ee607d92030562181c43287b9246a26f43bd8c4a85630ac45154c4b95e62dcc50a926916ed1ee69af8d0d137a1a5c62589a0813f027c21a892f1a1d027e571836120a60fac63e809f0f72435a687d4071a1b26f4676833d1a1a2c2458d86c31db24be2686c71b076228ac6948a3a9a17496c82981df83be039258ac3b3162928fe51f83b3153d34264e085ad067d094e5628253150932d60958157196926e65cd8a8d240a26e47508ca084532afc5618a4704522ada578cb7915e24d1494c4d078c0a3a22682c3b115e5340e19e86bd19e338fc43282dd10f205b49844ced95420ec44ea4755806e441485380370eaa1b0c91986ef07c20ce46ec4ceb91423a22673cae307b60c944ea4c3f87b630fc55f4c378d7a1a5c3618c3699cb1b0c97c8ce39d1a4c22640c6c3188f1af461bd0dd261130ce3038c2b8c5a23f49124c0384f205aa5cfc65d0cbe015c093423b90ca1d6c86d87e90475094e144825292c31ab48bb44e9867a258214fc4e9053e2e7a5a6cc0319d52bde640839895eb4f1c62345158e76145231fc3a9011618fa08dc01d02361baa4c1d4430399) (ReplayFast.packedGroup 6 0x127c0b742b9801e10cc132808b0cc60a540188171128a0e62046c46b01190aa65dc848c85474f9401882950cbd032e07d85cf0c2a32d401b82be8117258402180fb011600dc1188a570d862d7a021c00f0196501c296882f086a0994903804305a21cf42e88951006105ee0bd81670e9e0ab2134c3fb07fa0e6486b80f48197501c065416b98ba373415e8df08217100c20383f30d05032e00780cb02d500fe6a78d97197e23ec702810b007d09961468662847b51e420a40cb886a198ca3c828d18062cb420a80cb10ba1d74213868302df101c12d82670dc905aea03800f02d608f40b74255886a41542a4914f131505bea3c843502de198c1468c550a9215343ae82d1192e101c27282c4847b420411e822d0c2a05ac21a858f001e19743319479090e1204146841504aa098e1a1822884ab19743498663045e101c1ff875d07c20fc47348b9704e60c0c26488a90562094e51e946b0eed05ae840822f280e05aa117c8e9133d05ae007816b045d03d607a882c845f09bc73e86d9086a1acc635866328f24f5c45288a70206122a0b5d081047a003c116822f04de39f436c82490b1e242c0b583e128e6207a0b5c4350b1e08b4117826f1cfa1b640b5423d96f24a6a0b5c24918d651e40b58c55047a1d741fd854f1cfe0e6211ec4011fb20f842f0890a845f1c7c39482b0845b228494e422985fe2e5a108c6051d5e32820c0cae52562165c36f8e8882cf1cf465e41458e4e182a091c46f0e2902f627d8c32814b1b0c0e9408b81f6055c2e7812b199d007e66688fd25f1003e007808b017a003c04581810f92201c2e481bd04d61dd40b3400f803e022c00786cf0b1e08b2007c01f014a022c0a2805108c60c3401b8123042208a42c7823d0d56145c65c876d02ae003c410817d08ae1332114c71f1e860ecc35f86d48423048c01b904f0d5612fc15f8153884219720a2c64d014b007c0528051202e0c3411886bd0e3e00dc38b808b060e09c40918f430b1e054c1088a57028a116c4c38c6684231c7c7a1858f0e2e219445686c314f248948ff887d09ea17fc1f083390ae1054e2c78051097e17c4a43896d02a5048e52683b51395029602c808a80ab148c3068c7119a2391a00fc08b0eea0294132801f208222ac95483f10a1e4504091861100aa03dc06d4123811602943ba88ab2082099495481230c9a1db4190412381161dd405288ab20820fc400f850f04ca4504610861e814b022c052812304d6084435182a90fb222ea108c26b0b7d077e5668a8d0cd62e0a091c0a50116048c2d792350d4605142858920828b221c15386a308b64d0492688110acd048e052873b0246495494a90170d624e9c2b34123814a022c0918cdd028a17c4a4385bb06c619847aa8514824b3c2413140a5811602940928d090a7d0496052808b024a06063558638824b022c3ba80a504d604942e481bd02cf059c3d6834d07e2100a0b3c0c50b4209a2092c08b14a202960458775024a059c05285af0d56145c3b68612814b022c2d48157024604ac676826d0c9a141c0528001076249c45794167811604943ba816725520604203840318420fc464f41818eea20120b3c1230f72022c09285a90256480c124826d02ce029418383b114b22ba425c8b1082cf10cc151821124ed0496091808b19ba1dd4092812b02ae05140b392a90c9a32e41a58275014a1aac28b80cf0ef231a441081df08060fcc0f3818103f311f451c866483030ac46638b4d0302183480b82531621077e26b916d0959059e091808b19ba04940a2825d04da32e41a28fe70a1e191418386ab104231a40674145825633b43dc814513d228f451089c905120cf42f682f8828b0ec416f8afe824b049404587750b360fc41f985f10ca50496045825d0eea04941f88435290e16ec211904503760cd4766848a824b097421a9487208a028413141238b96022a05ec26b0b661b3c2df40ada46a02b2052c0a513a902b62888797086623d472c408b815a051405e85e50246022c2ce873d006e1ac4882888d106e14ec38a40bd817a022c09293fa828b022c09288e8824702b405e808b024604962db81df067e0142091c037061a095411886bd275e0f6c1d040bd81163f2ca44882f00a234242fc82d100a629c2056c0ad045202b40458125162a02f40918a0b08d61d54342923505c5048e3c38b78817b022c0928b15028a282c01b83b315362c0c88286bd275e02f40918b0a828b022c0928b15015a00dc38b81670f0e501c2a383070d0a02f44328879076613a454d4125824a1774056818901160ecc5784125811604945058037028a151c91a871f0e8e2234445884f1c6a0ecc0fc86bd160e2bf429189b1161d07e654b8a9f25f22a720a2c08b024a282c0568189006e05141d9910503f2224c3c1822f15fa28fc1b08759161d08be01b93090966027c36086b3092a08bc74f8aed246a2c32117caeb246a2bea0fcd105111638d454b8a951206241454f87232562181c79c91c925821b1c7448e8703f213fa0a2ca0b101d049604580ad006e1c5c0b38787280e0c1c2a3827110ca2b9443c8125076622fc04f8b04824b0ecc54b40ad811600dc4b088e908ee44144468837015a08c43b986ab0d621db4326904f00a24fec2e78ed30bca14ec84788f109ea33aa056c477006e44144458e3511261e0c38f88e9061a)) (q (ReplayFast.packedGroup 6 0x6e00780010116258404c86a30cc6028414a826523a21aac349822f0e7a2db4065817d02ce47540188ecf0a66114c987808f092a006c8d985768037163c2b5829502b203a43ae932104360924181816d003618d4430888f220a033200dc01b01f64fec74f83b503b903ee4de84fb1a09006e00d93fb1d3e0ecc0ee40e995ea1002066c01b1a0a074c4de40cb801e02643518265128902868e8809d0bf649049f1850904b2330434182e722610266351800f0116024e32d8471091a059c2b3408f8a664f7c8d9858c8117003c000808b04be023c88c86a301261d2a047c0010116097c007808f27ca19742b38093826a05c48fb408f8002022c12f800f011e11fc04983eb0bea02840b881b10132294c3ae8fd30d1d0286007808f011601bc23f82650002024c9d0807107e20fcc06d847304be0be43cd8135083e00c204cc1b10195024e132825f21c63764331875d234e0c1457b821c811f003c000808b04be40bc3c3808f07d6024c04c890903960e541c68af51921026600780010116023c049825f07e240bc114859281270004045825f001e023c1f58099205e101c3ae80a11212072c1ca8391071a39a4163828d0cb600c420d841d276a122c94080930a3e139c35940a1801e0004045825f080e1d7404783f1205e11ec33180cd0141032e0f5821681430fac12f936d14fa0872047c00f0002022c12f902f21c637643ae8343011e072c05082ff060a414c51340a1800207340a08909001e198c21485670ba203a469d8284811f11ec33192e7060a0e640d9821c81172584007800103da0df4117808f0e76480488c86a3280e48d43a5828d052a10a41b8857b0b9e03ec08481230e2a022c1f0822d0c2a2db409082b11a9e31843948f4b1215023e4b08001011e028481d85cf01f6032c796865f14721d749f140cb845a185471382d918c10286047800f00020284796848708fe0994331829514723a0c307875d0d390286349800f011e40bc4b0822f000202842e780fb01960f8408383f91f9e39242ed822d0c2a365c4548c610562069c1294125a8d628f2083c00f0002258404780a101960fc407d85cf020e09941568b7e820f003c05089610b9e03ec32d82c8819740bc1ff8343019603a61808b968197100c3ae83ff043234ec46740a1811e003c00085f9086a198ca3c82650c1e058c11e8481027a00c40508fcf07e240bc06580cd86062e5a065c5f90432041c18484270e4102861ff92e7060a0e649e08218811f003c4b08001011e40ec05088a70cbd023e04788a708fe198a047c00f0002258404780a181960fdc05040cb8b9e03ec0f682f301420ff41099079045a18546308d11197e068c44840a181f6173c116861518c20b4c6fa408f8002096400785f9086a51e413281631ffa083c05083fb07fa03a41cc408d8a6e03341514043a1ae4e841e64001801e000401fc6ab11dd006e51d84a9146100060078001007e000400d800f2402446414a8429011900060078001051a11c413240018196006c39e8043001e0af40be800102f224343cd826904ce253c37240018036003c06582bd02ce159c0218a691d4e1cf48ea8663052a00c4987849508a614cc32e88e5045e055c0be855305e62bd4251861b0aee16342c78481090e15ac1ff824904de137436c8127000205ac1db812a8003055c9018125025605bc67e8cf90002023c67d416f97521d8488686f706423402093c157024e05ac165812b03a64fec74f8a0c82d733dc1698c06824f3214092c2310d86295a065c01b0196003a07ac7430329032e219826524122ad4046c5d1024d00fe1469200803700fc021801b0cfa023439d800f0d46480488c857b0e960dc421083070bfa032c0b8839d07e6079c9b88171038604944c2408b806e17440188123045a38da01fd2350037010c007808b188a006c017802d0852244c472865d0cc600fc15e80f505f2057c0b782ff06060ffc1f090bd1cd206d413f816b02ea257c15d8caf1b0a07dc6794175950e29eca1c8a7e82df0b4400d9053085203d43318af507fd03d601f804305be003c00d8429005e00fc15e808b04ce03d442e937505ce106420f80da81eb217416280f507324dd434181b71cbe114458c848a807f003c00d84290cc619740218913011600fc17c8175172500fe007801b0852198c045825b1725006e021808b188a0234007818902de006c15e82bf07c20fac14082e30cba1a4c18982dd0cc60a5417f8303006205c43ea871d05f204a48f6803f04fe05ae50588a8807f198c14382f3175200fc4ec8b611f761fb4199403fa50e4a7430a8663050e480c01f8487090205ac19a93530fde20dc29e8cd4866b4a1c36086b318a212541908c491c8e2e3a190c4af0dbe2e0a189c00f011605bc00d82d1057d0c3609482f99fc2070a140c00f011605bc0218c4500360afc1f082bd03120df421c856702e20b44171897523ee197c8f682ff0606185426884cb04fe0be401b82810f0231b2140cc4d05aa11f46fa427fa53a09fc1408a0b24650be66bd8cc31b36375c6a98df901c20c4c0ea42e3801e010c045816f00360afc16fc5fd1e110b461f88b96858b0fdc07a401b80360a341748c58857f0af41cc81710062159c90342bda1ae0ab406282b9868620b20b7c08b001e10cc15c83f107e6198c2de8b9705fe0c0c66084c30eba) (q (ReplayFast.packedGroup 6 0x2e6439581bd177e1af454585e90e32226c42a8201176906f60ee8bbb029e2c6c5cc871901362a2c2f48acb07be00045a889ad0ee606f43268b8103d60784143893b06e907ae35f872b0e320f7c094853920c644e45b3862507c603a20dec77303ba2eec5cc871901362a2c2f48acb07be19345c081bd0d7e022451d889b025a09342c441bd829e2c6c00082af03ba2eec5cc871901362a2c2f48acb07be2e0435f808901260d943f38bab0b6e06f465482bb056e0bf20eec1eb00022d440ee8cc9195507761ad906306ea0774143835b01362a2c565805917021fac5df80cf154507764d6871917320a3c21b409b83ba2c6c0008b51013601643ba88311955077604d800116a21f240ee42018c0a488466892f28137026c0f5cb1b029f0004a26409b80022d44395809b19062e045dd8acb03d62d9c9858a3b029e2e6461d8bb506b608040e791c507a60f840c7870709f62efa100c60525f61fc4210884f20ca217c49c8bbe829f17e40a7902110da2dbc5d592a7176907ae0008b5117021afc1eb83e30e56102c5cc871910d243a43fc86c106320f0204dcbbb159600045a8933b177e1af404d820116ce0f5c0f5871908162e62100c9ad03d30d6c04ad2ff009e10cc250849f012a18dc323409b959607a499d8bbf0d7a2c6c1ed871b177600045a889ad0e5607ac4348b671c6a2ed49fc860507c24bcc36091b10c8e026c0ee41eb8e560f8c3d98bb483d32eec2ee8bb483c3022435f83ae83bb0e9c51d41db8e36195a0ecc0e71e4d075e5328131167500f601a803d1809074e303924710b507261d98ad483870e94a3241b58b2a16444f141b180f63f6a0d1c341066106563e687af0dda1f4a0c7c0d124b105f699e8a3682f72b846518a5882eb1fd41c441718d7a4c2204bd20905d6309c2d3809682df1cdc0eb876f175e3ada06bc6ab01ad04f657983a5165d035e042813d2472129406380d70ee60f2a0b6c295051a00c20b5c2c305b230e20b3c541107e20dc3e3885f02c615a44c7934b0d7e2b041038a4082c729945599279165d015602a89531676167c5a7415795b22b4c56a809913ad04be38d8393025e2cc20aacb25165221bc591414186762aca09ec65d09c2457a09ad0b10dfd04ae44f85848217115415a40cf8d561dc413d808302163d8406786cd126a13340f08c30824f1a941f4873b0b15048e90887e281a31934068411b976a0a845a540d18d5609ec041865d00ae10a406890750a36143408d82ed148a22042af81db0531046e355877302150346355865d04f6020c0688a4521624e4438040d18d56020c13d865d0852015c84192630d9a40e43ae87030b4614c410a80d10531042e13d82f121625242083c597244503ee35e83df0176268c71f40cb87ba0d440e880cb0402125448783c681eb0a342fb842b027228a2074c7190c2d035635b8809215d03365ed85071799032e09881d106663a6c80d40bb87be311a027c4330cc6193491a86490d6e1acc063850914da130c02790f68143148c39385e50c0e164442d886f26b622b445788b3106e2114431892b0ac218bc0208889088a063a04cc5910c0e1794291885b26b622b4459883710c64c3487a40938e3249ba047c52d085e110414d408b874a2d3a02ac95313f5010e1e49092805310542a6401b89ce1b62000d0e50002006c2238ff88037000400d8eb9005204dc7fc828f008500a600d800106b23ae428a82a7005204ec021c6a311ed00a6000801b1d720ea4014811b02a900a61ac8eb90a2a0a9c014401b8086000400d8eb91ff204ec64940438002006c75d8ff91d72022c14780430131006e02a80370036000404780930eda1dcc3558c93177200b409b851d07c20fc41f988810dfa23c4360858f1dad015604980a100360004047805506fa1db43b986ab19262ee428e802d021204dc08a83f107e6325c44084ad19ae23c41fb85cf0c4202ec16182d9183e302c61e80ef282502ee5d180691761024e000808f00360a3c045830701261ae457a90ad07e20ffa021c35907d6010c63e40a18002023c147801b027e324c045814b060e026604980d50d71024e35c8c030391023e7fc800081170a4c7fc40558002006c39b908106b2311411a401b9d720002007c265047a4112000c0010036003c3ba826b02161724285943d0c95006e007801b0142003c000801b0b5e1dd4351805504ca0aa40b38663052a28e4018853308a615dc320848a80ab1a8c00d8093001d006e0009051001e000400d93e50af6015488c9235087210a42b3873b0eea1e4c37581230216131c136855e80ab006c32e800f00021dd400d93e5055215ec477808b02ae0e5c2b3865f0dce1c3c02a83f3072a02ea00dc0010b96022c1cb801b0cc6003c00087750b960e5c045801b013228e404783f107e6108c24586a327ae1aac20c93990d65023e35186ab0eea0156131840080371aac901865b0866014400d89bd011e0ac49a88ba903b2165435d80551461026635186ab08f640743ba86450806101c1f882290cc5022e2f885bb04a9006e90184210cb601444de808f250e4d445d486bb21b625ea000c00f0116006c000868901310006045801b02f2003c00086a30b6e032c132866327460a5407a40cb8b6e11fc0f4401b8116003c00d80a1a7ca15ec5cf4099a7ca197421c842902f6159a047cd051429) (ReplayFast.packedGroup 6 0x55c35f812e815b39942c79191210244ac7ad8053003a000406080d9034e064c0cf812d000202f40b184fb168202b456e416380022b440568b24825b2ffc9248c0e81b3000406c80bd0a960ec456a40bd96462ce459b80bd1661036600080d907622b443de8adc81b31c6438d8ad2818339943b781f8815b167c303872923a602b441b8193219d02b698d91d280a7000c03985e90bba014c05685c11cc902b62ee80011695014e00e8741076a084c000840b15ad007681d80011186000c4fa807313de007402989fb232227c403386070a461644056862d10be20dc84240ad8b2202b44378421095e489c05089f6815b13d436086df24c227e2033c7290c0e148c2c88719249e0194728889b25e63c7c11280ef108e134c191949b0ac5014e3a08207000200744f7800313ea180c4e6871f00a61dcc4fc869b16d5014e000871f0c062734365801d13de000c4fa8b5b00ce221c4fb869900a646d2033c0010c06273400189f513de167400e871900e627c41b280538d7a1afc4e2864d13d9007600089ef000627d400e89d706de03644fd8ea70ede269c4f8401d8002231430189cd07be26ec249814c8007000400a801d0006395c4fd4003803a005482880031cae2722001ce570006007400a80591429000e00a80031cae50fc1034003803a00540018e5713a9000e0018287074a395c00e801513d223b41ba835d06be0302001c089094e000c828800100a6019c13a8bd317920b0c16c8edd1d062f02033cbcd24ca2f7a029c2d505a62f4c8048bc48007022425390510cd60ce416a82d30576014c001900924ca30d2001cca700062fda029cc4d1e5a32b200ec3ad000200743ba90510d962d6c51c828700b2263ca1f8717002a26ec4e6898d189900763a08207002b00542d8801d008b000446093bc803b00542d885af0eea414400083b70756257400e804506ea1c4c388835d112e24a421b81ac808b00542d887750b5e00041db83ab12ba00748288a3916b63a0402281ab1801011600081150fae25e47f493fe803b00041bb837b06be1d4444b8a3923960a44013817f1899005600087751cae00541db80ad14ea0eac00e906306ee0dec3888a3916b61a2c6638c4d04ba09b4858895d06560e2a00ed0511cae084c1db800107562d0c0cd8b3b223a20d442080450b1e1dd42ab801d025a065c0c98163035a28e40298c4d0f6e08541fb80670586307a10ac58f000215f459087c3169506b64648fcc82c700047a29429080104b60008b3b0a46206c10c4045815a180c8288e5704260edc00083ab1686066c59d911d107e1f1c09685ed150602b453a80590426000455983df008a2cbc0b18089032632320cdc0ad000229d400a87750be216ec10a81510b4a066c3c8889906ea2d6c0d5c2c305b22e920cdc2150b7606ac0cd81ad1812305412e826d21ca12441618437054a302a056c3ab076e395c00093ba802b0eac72b8001002a23049dd4015802a066c05685f10b761dd482a8a1d02a216943c840ad802a064c0c68e5720a20eac1098001076e2d0c59d85ed223a20fc3e3860315660f7c0568162802b0edc72b83ab00021dd4828873f21ca005454182130e5e2d0c59d8523223a20d442082198ac618345a54015802a08569d491bc802b17c42dd8151086e16940178f71002a287a109c3ab00020edc532420f80020ec45474207800223044f483a513f5038e07080e31b0d06c626981b0840300044be41078e4610ec4978785020e13d424a8e9082db000446089e881b3000446040c7888a195433940bf94c61b0c530404980022cd41d68b950d5a0122045c6bd0e360a24678404993561a1a012c65f04f2009400085f2804b300c32f40078cbe43940038025126a1974326827b0db900ae0458b16800f439432e80250ace001c13d86b4800f1974012856704f6000c443802b066e001a015c0250cba159c13e827b079a000c21a919108521134901802b086605b42338479084216dc44380bf0b0e2b8c04d827b0d820124003872701b24f1c1cf83ff20d63bf403988150b0902fe13e827b079a3b2c901897d1032001c06c93c710120e7c1ff849520d6097c90d82710f8100ae32e802500923bec05f80c50006221c2b3827b172d009632e80250866000c443802b00923bec06384d0809732945a9402b88ce05cc8e7802d1f262c4a012c65d08f200b4012802b00921db41a4804b0ce2405a0f5c02d004a00ac33841e180b63b8c33f403b80b6039c771803b0cfd0776226815a837b3f7406f8fec81b726244ec409d84ae2032039cb6d22aa000452583ad071e01ca046c5fb013a1d7c8729039087e06f4155865f011a48d49f18fe704c2096489882e701b6127c262801b0d6506f690490e5037a41243da811703ba0c2c33182e908590776872865b18de05b20dec5fb1fce098412c85052262196c17392810df62fea046c25f0119053e355864d0dba1972066c2eb172d026e04d814f0c062c6a04dc09b209e06f204dc00116a207ac5df81dd177607845c084fb1596026c5458089037a17a40488a3b067a093421a8201019a193c13a879d178d080619e86bd07be1fac83b82870cd907ae1d28b1a83c306f421d8acb177e077404d8a8b177617a44d6865d0cc61a4c143833d01f6013c38d84a1163611341df9446837b026c54581dd17762b2c1ef800116a2))))) (q (q (q (ReplayFast.packedGroup 6 0x55e0ab8163162e0eac4f181678d5a26aa0b1c00124350566214911882af000456c411987c64682047c35b02321c44389875d18e6023c8a785490b5a07d20aac18f029d054e00083a516a5052e000815302962d920a9c6ad00cb26ac032414b875a2c7a09cc5490aa21c4c29789b7027104969888e948067413c01940698c0e1ca44348f1f0d3e21341f08a07260a3d32019c5c300d217042dd8a37147a00cc2d58a2b0b1e28c409289e113aa177420583a3025e022e1ed833d011504962e180690b8200cc0a58a07146217e42dd8a370b5628ac2c781252576175c24a81cf015e10d420586630d6e137c7ab414b80d217042e1814b092a28c405280330b76170c2e08069146e28f42d58a2b0b1e149c2ee92bb024a27844ea86bd07ae391c38d8152829701a42e085c3014a00cc2dd8a37147a163c51885dd0296285435d893910be076c0a9c40b025d052e01985f908621304240865c814b01a42e185c10b5628ac2dd8607146d00ce03485c10b8602942dd85c30b8201a451b85ab145628c4300843518f2272451e858f22e618544ea86bd07be0cf4019884f10ca052c7a68be517ae07bc327879d17b900ce5158729146e28c4300885f115a24e40198a15246a318a0a5c601109e21947a68be5253e193c3ce8bd103e22f72034c5c300d2413c09ac001138901a62dd85c10b8601a421a858f0e3e1a6c3a3888b1c6a04d42d585c30cba1a8c0008c9b25f228440838a2e826b16ec2d585c30b1e1a6c27d85e726623a22097c045210205b409a812f02771ab472b41359d4e05b2097c07313ba278c4ef81b5025e01143b586af13be499c41b8153231904be09786ad02d904be4f38f5b13ba277c0da940f00e6278c4ed8bf309f6217c615883713ca0366916918c81af179c18b40cf874a2c4205ed3bf0cbd02e60eb8ade808b011410340a5802a081a025c64d009632e202aca1528362722025c0d70d6e1acc37a865f05fe033c9c64025826a1ad200fc001002a27ec56f86031566007c1ad8e7720c63aac433828f026e2cec532871907be17b4559895d126a159c88c88e516a6320404d401f8002180c00f837706ea219c0a3814b026e0a1c1478b3b0e3225745328ab318f62cbc3f5893516a5007e000860315662c841eb895d0e261c440488cc9167624ec5a7801f0e322d4c35e889b0506215424a92211695007e0008b4f00e617a42058a64802b062402286030002007c00a86ab0d46012c04d86c303120054349877500020eac5598b4b0d7a05c443c88771c6a48942ff860d0d2a2d0c109861907be338459d401f80024ee40c48045003e17a402a8072803f062400080a50096007c35d84fb07560624000801d0d261a8c04d87270d863a3c3028b4a803f062400080a500960114012871907560624000801d165e2cec351840b1f96026c109801f168500960c48001014a012c01283ab003a1a4c35180b90d86026a05cc189008a000430190e515662cbc05d83d7042607a4590402583120004052804b008a180c01286930d46026c36183ab188e2aca012c189004902960c486ab0049026679b830880cb00740018065075601a6000934b146d019600e83a500ae007400183ab13c5015e00e80030002009489591290ede39945c88ea714ea0abc51987110b1e170451c8a2506ee01cc50d8c4d0252148c19c853d107620d43f38e3500ae28d434b834123fd015e14388df11de27447ad8c93141e04ec60c89c2804b0eac00ec0030002009402b801d169d015e000934a803b000c732801d0b8201ca00ec003000200948948735167e1c443b7912b003a015c0328aad07b60f7c1eb8ad914be2c7c5c88a7506ee0abc51c8b450c2a313430682730412390a032c00100c9015e0018001004a007402b8065a87e019202bc0030002009400e8aad00ae01961d88ad880af00048948735167e39942c7871106ee1704094804900ca1afc7ad8b2880ab102c10940538ee6144c2c540278dae40aa012cf5b0132015c00090e5003a000c05e8027000e009432f8887051e40ec02a80d900a624ec1b98e2100d1014e02b8099017a009c000800321ca40ec02a865f051e0094443801d06ee014c124812f00d300041db809b16a61a5c052405380ae026405e8027000e197c14780d9003a01a41bb805302762392029c05701320ddc00e800300a650fc000903b0252084c12680b90cb904be81c8935025b04ec2fe40d9a87e000406c83771ed63dbc3eb8a7307fd036687280c186be23da05cc421076e01545598b3b07be059a056c65f051e001c2b3848f0899009e04c8057000250fc029801d000629d481d80ad000201542e780b9025206340cf837b004e347c14b8fbc817b00044c78b2e81730edc0008ab316761afc2a58064815b00041db8b428133015c000943f21ca014c00e8003225644a43b78e65210246445c887110b1e0a1c147837702523d6c0569039126a41942b6813b084211d419c92610d82055404c8aa91662297435f80b88133499c04c87e514b6245c6088aa6815b00045498129017a2a045928b4109f604a40008a93017a2a041088b3c80af015c0568e6508ea1972056c0450039015e00e80451eb6014c00e800300021dbc73290812322163c05688ef24b241949308703050e015c210842908fa1b0480b820f02b2060c6638fe707ee46bc2be88b702aa) (ReplayFast.packedGroup 6 0x44c4cc85dd00f201f403b904710ae1f1c08c8991024a25fc07f886d122224041ef824d040504960c08113023226444cc807900fa411c42a88b310a220e430281890bba01dc292859f0a7a1224094818b033a3ae44ad93f910fe1cac1f089650ec640948e286c1281a4edc09282a123f607fa092cc871e5a302a08cc1810226266403c807d208e213c42f8851108a18142cc8527024a1ca41598ccd0ac6256c480818b214640fc4bf4113a30a163c0c18ea7255e258409985c10b9a07fc08980730232052c39681990756251a0ccc60700f201f4293812509064a9449e818b207d046603c88d911aa04644614183a30a059c0c18199022217044684199833204bc8c2807d0b6a258449181251231066603e80792036214c4138851107246142c79219084240fc3b7807725de04c445e8e49119a200c83288e68307059c08888d8830326948c289610b9a25341d588dc82df46142e6812e826705bc8c28ea70b82418c09481330296060403383ab127906061d5894c82970eac4a04133a30a17342e08ea711a2235403388dc822724dc1d588ca82230eac0c4804502131ab400e409981320ffa081ccd915d103fe2d5918501422a2402240a1a09e0282017c02f01fd028621a92bd0eba39c47e5800112ee198c06382e7014103fe17480f8810b021457c40f9a8fa1ad2078c19902a903662f68c46814303345cb90b1080e2fe420040878bb615240394067925620dc42f85e50b22181c471862f07c2092488a40618f5a018c19485a080bb017415d82c11819017660582d31a4d00ee69782c1182d00de1ec85e90c0e1ca40a58037094e1aec27d80670d861b1436380a10ef61a7c78f8c5710d2226c3b48ead0b2216641f288431052093c80f803b077a07c40ea80f9100614a424e88230f4625cc4ca8691128500ee30385e9006e1aec27d872907b2129c03386c50d8e02843bd8f1f0ed23ab42cc83e5113620a4127901f0d861f1462b88430b22163c34f803b100612ec102842102661034094949b0aca127429088230a9a25cc3d1403b8c0e17a401b86bb09f6188439483d9094e019c36286c701421dec78f87691d5a16641f288690ff2226c414824f203e1b6c36187c500ba00ec62b88430efa07b41dd8087011246540f080d901e2018407c855501fe401c60d846d1ad903fe6a0846d182503e62b284110e19018630386c70d861ca438583550aca04cc03087c081e314ac1ab811280770f640f683bb007602240f88d73200e352c06cc7a10efe1f84006811105c20f1a01dc4a7097632ec01d900918b9017625381ed0776154c864889d00ba187427584ef01b207c425d8421007604cc115900918a5036606c80f1200e35c43e88d6a81e335143e88d3e81b3156c3bf8d6b0212078a02ec4a707b2090412280d91a2e0174a4d877f040a003408880890c7903660f681ef03e20754665804d1915028631085530c2a0f6401b84a70d7613ec03386c70d8a1b0c31086070bd21b6c5f580a117ba18c4081885f09c613844278be717d223e42078f7d283d0286310824d049e092c05084e309c22f9c5f4840f00fa03c2050c51f218a03fc07c8be517862f4402d8fdd0f164572033c6db0bd2181c39485530c42216c9798e8f116222cc3c188630de218c40338bef17d6139c28f80ff05ae2f0a033c1ed219222745f684f30c3a09045ec81ef03e22f540268bce806f019c63a803680cf00dc91a843307b2052c2a9862101361b0c97c88ad116222cc3fd8837109e1e0c43188f9199a028432e8a310bc61a4c0198abd02e22b1201bc0370c0e06b4033908116e21ab44d58961142243cc5954067806e17a40c0859100ce036442f8ccd0d0223320c0d08103023ce44598863199a1a045044181a1020f8c4b08b22806f0f640a5896b035a026c033803716e5019e1ec85e90c0e1ca42c880d910be22b4666862d0ec61b7c43f806681b320dc06c414b8bd2181c0c18180806f06b41ec85e903da0eec01b88f910a2223c0a59407013500de30381ab16f600dc0c041ad87b24be445688af109e223c47c814b16f61b0c97c88ad0ff620dc45988630142333484081ac81430f642f486070b22148c050853d0f6218ba0d6c167141106ae3038b2716aa29ac43f83d9115e22cc4478863199a28340a5816716f5052e394859703061d1a063c6b5172e316c15c4025800207245a14013804a06b40da81ab00261ccc3a487350e6e280c4f5814b1402181c0de82a1055e375c573856f0345004e00992af0355004e0d58a03002612dc5024013836a06b40a581ab0026181c2da8a0080271b0c39381b50b1e06b40a580250356232c4639225115a22bc45888b3106e2114435878310c6118401985b513fe01cc5008719125618bc291918d018e39d4020935b065a221433a8277070a004a0dec3a5025d06d68c281aa835b06ac3568002804b06ac84086930cba108432f89ff035606b4502876b009600940a580730d823eac500859110dd06b6349865d084227fc0d5869714063a9c63a9357140227f40a5807309f626042c88cd103a506ae5038001075a27aa0d3c1dd143d031e39680c6833f00d40de409d8af20272007c435001d066e000898e832f04545c441938bbe4f9a0c7c2011639010e11f8042831b01dc5c341838b2e10120bfc6bb096505b635d896e82d705ac62782c11b81)) (q (ReplayFast.packedGroup 6 0x1544ae811307c2042433d8b208227059c000895d0bba01548d081d1022601f2077c0fb074a019c0b38055000200ac08b800902ce00044ab895d0c021774844815f0a4e062430a881b1aee158c3b3884526b60f8443092db06460424837862d164203bc0e88ef4822f0024000895700aa18042ee815f0a4e062459d881b0ac61d9c421884526b620dc43092db064624ac837862d026249fa07dc167003e019c02a800100561804844815f0a4e185407d80db022e01f41e180c114b1045e0b389330002044e08483ef1f86507421a854c8213000484483cf0e260d9c1b486a7030e096c42440fb803e00043b383e106fe0f8c6e9851915d103c6123806281ab1cc40ab94030c5a0e041cd40c184be252a033c0c7074a0eac1d680670182059c04340c1818e0e941d583ad00ce00040b3872b1336180c56280c10b6e006405686930d561a8c5db809b02361b0c19e86bd0dde21ec43b886b1c6a19dc56491ff244a110c5b183e10bfe473c98588d6803300640f540c18c06035407880c100960182078c1671742180c0488b8f00021aac351806102360abc5d9929d0c2a3cfa06ac16701224a1c5d08b8f0b1e17245d9929d01821aac3518487176e026c31986c307024d6a060c16701222e3c9708603158a1c644cd80c10252050c09b8c89150a2a4441e83df092e226a060c16713360dec1bb828f0181019e009812f0ede461475380330b8e1ab45118a19145a1d34033871125f90346485943911c609240af830c818f00040638b4b019f059c08440c78002031c5a4894907660edc34d8ad713e60244365860316660a5c1478aab03d6159c32e86a3168e1b0c0b8887b10ee223c71a91050eca16741f080631689031e0008949018e2d2c1d983b715ae27cc3658c93052e07aa063c6af266a0072005c76b0d52002a05ac73902e605e401893ab08ba0e1c26b858281673ae48318ee081533e9419b80cd15dd029e00e83ad0025020e19780830abe205a052c65b091502563c1817e812747f402840878002033c5a5407d80022c841d28ae880f3000409e407782a6063a034c3ad074a4dba02ac1c3004900a6a1981e6802b439400a8151027e0154297844d143d005621a8161052e0a3c01480150065015621a917f002a004a022d3d311fe3d5a009c04500f2285403b801311da180c4ea86bf07ae01f451e80950136321434b817110ee1e0c71a80931592489451089fb014a102c21a89c10baa23cc0538447010e272402a8068812b1a8c32f86a30c06275403e8a3d067a01dc00983d700f2285435f8287280e288438c85eb1c7e0b7435a80d51326197203ec6ab0c06275403c8a1500ee4964147904f01e24e4c32e8a21139212542108719032101e603c860313a901e63268a3d246a026c34b8c8500ee004c03c89c907b21af40b8887919c2288401985d51d9101e603b88ed011a11940a6407780ee193482b80770d5601e44e4865f01a2053a03cc077009601e40f6892680d328dc99e8a31145618545e8806880f3413c03bc07720ae275203bc079142a28f403b9201050e01f203bca3d067a01e450a807706b623b404d8c850d2e1bbc43b8e3521760f8481283cf05de025414383790cc6045c2b340958d2e0cf4377887910ee1f9471a8c19244a2724828817c80fb23b4a0381591442053438c87eb139101e651e88ed012e275403c89c9067a0d6c02c8001146e31e48fe804f1eb648d44fd8bf1050e1a4c04d933d105603ec1508be080f30d6c476809480ef28f447686bd0d76275404b8a1480eb2bcc52c80891541002603b800900ea000405a80b30d960a3c14b86ab126a07ac1d6801c80ef00040548947001201e403e80b50c061b2c1db8907050e230c35e809100ee048c49e40b580120eb4004800107662462059c009075a2552058c04b209e19342fe40a9875a002203dc2eb012e031a03bc07700f60bea01cc8010f29002e7c5874c8013002409d80391222002402c896b0d7e002c48085ef07be01e403e901d0be226644bf901b0e32391201cc00b00121d5c4bf80390ffe02a44b28059120201e403e80771332406c42b87c71016079449840a980162404004877500f201dc03d83bb07b2476c1e283c712620f841a9895b1ff23ae440984011e360bfc64a403980f201f442a901b1331002e82880098302044c0a58965026601f403c8999024a25fc80d88551166046447580a913220c944ad93f907c20024498930b06b640948e29063281a48bc84393cd11b5002603e80790302044c4cc812512fe406c42a88b302660464475814b12ca02a44c8832512b61cac3b186c110a214941a780b12056002c0048911007219644384039816a02cc03c83db0d9200e2058c181022601dc03c807d133204944bf901b10ae1f1c4058901023223ac0a5896501522644192895b10aa22cc099872b0ec61b0491289b320560552054c1810226052c4b2813300fa01e44cc812512fe406c427885f10ae1f1c42888450a4a04642ee80a9001602d405880770b224294394922b20da220c952812920c624c440582510f9a3c343d78449111219bc1a7414b826601f403c818102262664092897f2036215445988571002214441c811911d601d48ed893110fe256c75c863f025224ac4c841338302044c3028998824b0604089811911d602444988001074a256a08cc1110302) (ReplayFast.packedGroup 6 0x30f466280ab23dd007e00783ad14aa000c1d58013003b00644ac400382ce44a439a8c4d07ee307c005800f0756008c097800300ae50fc7ad8c21218a02dc2274011a53a236a005c04b001e0eb41d580230ee60044009812f0c9a002c8c284b721ca324c2e087110ebe04b41bb4011801e0eb401186ab02ce23bc008904f2406055452c8023001e0eb455086ab271a197432684950842064403c40118d5600648728c930cbd003e007801121ca1b2c14b86ab192607ac00e40118072003c36582970c06009400f814304be20c400885a3014602cc1ff401f801e1b2c14790e5004a00642b3865d0046033c00f800f006e00043018a4114c61b2c14790e5004a00642b3892f0d46298405f817110ee38d403391ff17fa0f840318a5e8073003c365828f052e439401280390ce100de0128023019e007c00780010122006401b807321ca1b2c301844d051e0a1c214892f00722a4c01f8aa715622a9455684fb0b3a451c7448aaf0c0e17cc554403f8e3e01cc38b83df1e86265c4b487eb186e17cc59540398942013a01bc023019e007c00780250f5a201c02880630652172400c90e50c0611340308c210c9e114c05694b705ca135405240258046033c00f83b70e2e003c0008135014e1a6c36586030d460a1c4e689f7067a1af436186ef10f221ec4479105004a26ec3f59471033601644fa40258b1e000420586cf12a5003e0118001022204bc007816715bd003e0008023004a292438b8741006e063c01c805110320a1c00787eb151d003e063800f00461d0401b818f000200e440c86bb004a29242f780510d361c5c088812f123600fc13580630f5a0ce41a38233008a194426b86b4808b246c27a850b20ee18dc1ec8ace807f2b4c52485ef02ae13ec2ce8d06801f00e40288287000220640118741006e063c38b802514920444097891b00661fac54780ff001e030201cc00100460444097880700722b4c0198fcb00a500e60008023004a2924088812f100e055c2f492350e4a129c3a08037031e1a6c48d859d0e8e223441b884f00721af45478067012e14948cd891f159e01040e885d9062a38ea01cc001004600945248111025e201c0ab85e90e2e246c62b8acf28e2025c54740378002008c0128a490d56012c82788ef02ae01cc5698a8f0b3a19341ef871f0002014440c86bf1e86234c4978439008900960118111025e097c012902f02a90096011802502ae00040158adf022204bc3c38ad30b3a07b448a818f0d3600e491a86a3103200dc06b85b711c100e6011800100562b7c34d802502ae0444097878715a616740f689150e4a2b6c3a3889301ae1e0c40c808d013e2a3a01bc69b0046055c0888001246a024c40c84fb01ae387c3a381c50e3a4b54492927a8057008c088816e80470ecc011402582221f24097402380460e94067402386d6000401180b90055008e1b583a5007e01dc043800101162acc01180370d6e125432e940712ee48d42108b3b004a2604597403786d600fc03b83a50002022c559808700460ec44fd82dd281a0bac9768b21004a00dc532825f00720f841ff90b10cbd00e601c8fba804700fc0114087807e1a8c011c3a50002022c559802306d601dc1d889fb017200ac0438b2f0d7603ba043c00112ba0dac04b808d23fa2c845328087050e03d40658b3a80470dac00083dd07aa2994011807c81df0dac03b809b0d861c9c05c80ef000200ac1d2871b25e6181406340ef86d6000401583a501dd02c636b80271c221ad201fc3a50002022c01f8ab2811700041d2808b16a60bcc0aa8001074a022c5a9877301621d7a045c001074a0dac05c802b011603be2ee80c681170dac00080b900560cf435e828907b60e9438d88651c7e21e416e808b0d2e026c91a8b2f09f60db205cc3a5000203bc5328107167617b41b580b9009601dc1ee83b113f61c6c4038b2f0d7633843be88ad1072018c04383e10326108488c91ff0135041e1d2800112ba0ec428189fa81df00041d283b10f9227ea036c5c52309014e033816700aa0004060802b0c02014c00f80ef01b6041c52c861507862ba403683e111b650341e883cd00521c4c38883270f7501b60b3810700aa01b4827818e80db019c300801f1d6222b44278e2d092a22cc43185dd00da18c427a84fb1d222bca036d1a114b209240f981f1038e072c0a48071086a01b403c804d0d762f44105406d957a01b2077c16700aa030400f873100ce000401586010bba014c293818901de063c0848aff022607b412f81c7025232849158835106e210442f85610ac618bc3168939099e103c0b28ee509321f2a089c055003e1cc40338001005618042ee8a590c2a353c1c091a1121607bc471410982ce03bc0c780c11266007c0338055000200ac30085dd00a6149c0838a5901aa0f0c27d8ae915e610c42fb8138820f097c9b040efa09e059c07740fb8c2a374a077c0010d5623bc32692590cba049c80b931d082d0306029816700aa019c00083b325aa058c060818f0d5623bc32680511da60c7c7ab80f8818318042ee8597075a0ecc000869b0f0a1d1c74384fb111a092440c8837038e041c0948ca115a5014e033816700aa149c000815f01820ecc0b185970c021a8434988d30d36014c0c740c1800242240b3805500ce00ac07d83a501de164459d810901822992084c1670002))) (q (q (ReplayFast.packedGroup 6 0xb0c1608383182a007c04d82bb1a6e0fdc691829d00be0eac000867108aa350c15a868d06ee135c0df8d531aa2089c26d862703190036007800307060a8416082c300160eb41d58023025e003460a8167013624cc97680550056055c30386151aa50036006800f0756008c097800305420aec16183ad0002006c62687ad03723e3c0ab91851bee361c04d862b0c4e0c246168df90f52258a00dc00d0486003c1d58023025e000400d91290b7240b4388908907a5006e006800f00060a841d6809b0486000497690890ba60f4c816400d801e0eac011812f00060dfc15d82c3075a00040d1816b1bca3e3c42581b9060a21246c48cff230a32cc10e802c8007002c00783ab00460004001806b05b22954626800d0346006c6c08101046e1f5c1198cef003a0bcc1828fe7195a037c00b8d65041a00a200ec00305b201ac626800b00362e746c0401b800601ac006816b001e0b640d18c4d14aa0eb41d58249044a006c06280f7068e32b401a8025003a409445c81ed03e2327200ec00f07560eb4001806b14aa31340068249003603141a38025018605ac16c81a3004600040979017030e16e41f1801d15d1009685784030ede004c01280bd1ead009600c80e48037000c0358c4d14aa0b640058233004a0bcc182801b19590096005800300d6313452a8233004a0d32018d017030d0096001806b278a313200ed025263a0f3200dc003006a01ac006816b044a092400782d903460eac00091951e5233bc0f681f11aca02048449007079a023c201400d800601ac6268a5505b2002c00783ab07ee0ca46c0800d225201940128dcf020a0d34179801b060a32b401a801c8037002400182d9001601ac6268329001a44ac0008a55225201940128dcf00362d6408282331b5e0c741a682f30c421cd438883f71b02039c1fc805b14864f2c1dd93d10c6e375c26582270fbd009631083f71b0218a47368dd6801b000c16c806b189a0fdc6c0832907f2002c00783ad07560004009800d0032009431d834d261603dc0828cad1b9e3f743c687cf28de375c0188a8d03e2477c6b24031801e0eac1d6800b00060f8416c806b189a0fdc6c08013001a024401283f9000218ec9858329069a03dc65681051b9e3f743c687cf28de00c43c788330f16039c5f182cd05a6016c019803503b213ec0cf40338d7a07f40fd8089017638fc26981b104961402018cacd148e2afc43a872b0d7607ec0744025801a000c035829314a9003600182d900d631341fb8d8114aa003c1d683ab00460004499800d05e60d1c1828025195a00d4058801d843e08fc79481f11ac90036001806b189a2954769938d0cba02f47e78f57097a03e2001c0031886003c1d683ab0002007400f8013007e3604006837b06ea39dc9bc8ce9109606fc0d18d2d1baa2fd44e98d651bae156431388a31849003601f801d0006310c00783ad0756007c0098071000200e43ba80310252050c42581bf03462e9c69683411baa0fe4006807f009a3c541818c27095500366c08db901da088c00783ad0756004c0488001195a00cc6b280810132057479b83bb0c6e36bc265831105ee273c0c68abf219a1ebc471800d02d100ce111810f03e21e7c12881951bad00c601f80390eba000c6c0800f075a0eac621801d003e002c011906319de00c4656821d01c207dc5468a6707c637041fc9317006500c600e837706ba00fc01c80031886003c1d683ab003e004c037801900fe00c402083ff0a6e168a020c01d001e0eb41d580031886007c009801900de0ddc1ae807f00621d7401f802307f236e40218cef1b02359410b80d3201201042128dc6807f00740018c43001e0eb41d5801f002601bc038800104b606ec77e906303462bbc1fa8543066e1ad201cc01d0006310c00783ad0756007c00980710016100c203832904663f4c892834c80670ddc6778bf5002e359200fc76f003d00b60fb8a58803b003c1d58023025e000c62183ad02ce01c400e809b0066001c01640338016008c0c7800f075a2a8419e8db9069a0cac3618dda805b003c1d58023025e059c1d6801d001624cc0018c4300e2000401681a31b823e3c439908907c6212410b807b15d100b600783ab004604bc0b3801d0006009600783ad0136002c011818f00021b0c0548dda803b000c621801d050e17d200ec8870006310c00783ab004604bc1d681671266002c0c7802d067a2a84a03802b0cba036c23e8dd48007002c00790e5059e0b540018025003a01a4016c00f075a3d6c03c92ed0016008c0c783ab002600b40ab85e709f600e401980528073015400783ad0046055c3038aff01b6148c06a402d9eb617243678a59201200ac5508075179619aa015c0711eb61d2c32f87ad005a08cc07c401d804a003c1d683ab00260b5416790e50016024400c801d17361c64a1f8a131522077a00ec00f075a0eac012801300021a5c04d801d0dc500963b7802b003f2e440b38a388007003c000800302d60e04605801f22521cd4015816714e9007e00783ad0756004c001816b0702302c62690e5003e006401285b7015900dea00845b01561a32012c00f0702302c00081870c0629ca00fc00b001e0eb4011800100d20f8c9768ae909e2422405e857c80073134872800b001e0eb41d580230002000c009801f031e01a4976923516ea01e42e4815709f6) (ReplayFast.packedGroup 6 0x5400980110012097c3d3801d07fe003404d82a10b6e072c4b380fd08fe12143318025046631da006c00f075a0eac00a80130012097c0118003000e007449983ff00221e9c39c85b722020be422d81cb0a6647ec095847f090a2e147f18bfb005d0026008800f075a0eac00a8013000e000c00580230012007c01085b722020be40e5852d0a6a14cc8fd804701fa056c7f190e500190086424809b054216dc0e5896701fa1214239906b0b0a0084813802503420dd2012c18f02ae1b0c334401f8012004400783ad0756005400980070006002c12d8267003e1c4c38885b7185e44044a790270a8a1ad200fc00b001e0eb400a83ab0026099c12d80090022007c22d84570a8a393c35a401f801e0eb41d58015002600442db801f0012001c0018585004a0dd432180a4804b004400a80070016003c1d68023031e24cc333924b01360a84361803b0702370a00fc023001e0eb400a83ab002609ac12480090022001c001806b038206ec23f801f196e24cc52c81572522480c2398585004217fc333924b00490026008800f075a0eac00a8013000e000c01187bb1f4e0ffc004824904d601ac0e081bb08fe06a4039801f14b2055c90184730b0a17fc010802525c612c2012c00f075a008c005818f0d26026c33182a1244a0a1c45688af116600943ee886300fa0b6c31886e918ad007e1bb847300410026003800f00ba0e0c1c08008803b050c12f82f88023003c00383ad002a0eac0088012802f181c5d68b8b14fe005c561401b80e62a1c5de8049158e005e361871901750046031801100c6185200ac6ad0005001e00b8007222a3a9c0c29184801b42fc50f828b0ce1002661c82d31b61001e00480170006001c005800f075a005430183ab00260004872801b030e112c00681470286069c38a842906e6198a006c0010016003c1d683ab0026006c0c3844b00c60dec32d844d02ee16dc98784532366160a003c009002e000c38880070e7219e400783ad0756004c0009089238a061c1ba87bb21621ad2003c009001e0eb41d580130e22219c00b80030016000439f86030b0215d400a8007136a0ddc1ba8063109606bc0a3865b03ba0a3c24583ff27be1be404281c4800f0024001800f075a005404d82a10c0600041d580130e22219c38e815f0d261b0c003801f001a2d74187814114ce1c6406c400d8e22219c46b4009802e057c00186930016003c1d683ab004604bc00487110e3a00340c7801d0e72026c15086c3000e2ba40318157004a1d8c3028066804b003c1d680230016063c36188b10f0605c48148aa0803f1b0c85d8145115e1c240ba401d801e0eac011812f001600040c382370f76193c031801c8013008c00783ab025e002403180170002007c0c38237003b212400090890046055c00783ab025e014c997801c803f003c1d68023075604bc0b3800b031e00240318157002e000c349817700ce181400e825f07fe0ce41a38343003e01f4767887f0f6a22c403c878302d9007e011800f075a24cc00580270199007600783ad00460eac097816700ce48bc52c83c315d20bac1e84009801e0eac011812f00160eb400e802521b2007c11d83391842002400783ad00460eac09790d90e56002c0c7892d039e05dc001869300ce48bc0f68e7104be1e9c57f81570c3618145c68f4110a621541bf83e70f0622cc6bf86f3258249fa012c023001e0eb40058003075604bc00e90d91542007c610802500531a8c0014025a1b21cac0c786930136393c15086c30b6e370c0b883e310f621dc574886b1c6a19dc91283cf088617fc974401f801e0eb401183ab025e4364005818f154200047d383ff0fae09ac12f81b7209605ec9489203186e221c04d401d801e0eac011812f002e002c00081870037193c3dd4017822a048408f8003001e0eac0118377025e05cc38a8001001a1a8c39f400d8e924612003cac906a60f8c07940038016003c1d6800100060b0c15d82b705420dfc0068017000e068c0b58de5109603f4741864f069a059c195809b133a4bb41bb8030800f002c00182c3056e003c1bf800d002e0e0c15d80010036313469b884b1f0a000c16182bb001e0e0c00d8d37189a000400395008037002c00182c3001e00341c182a105820eb400083290c9e308486f83f7069a52dc06e80f7020a30545fb801b1ed606cc7e191850039006e00182c1058630a400783ab0046301401e81f700363074110810c8037000c16182c118be30a40078383182a0a7402f83ab0002422408e93b71ffe07345d184130ae6089c0d2818c802f33a42348dad06523b42006c00f00060e0c1bf82a1056e0b0c1d683ab004600040068ce908d236b4692884b01fa090c1bd812f0372461404d893301610036179800f00060e0c1bf82bb05860eac0118001001a0bfc1818c4d1bca34dc6588f8f1096038c67a80171e6e35a2006c00f00060dfc15082bb05860eb4000800d05220a2c00d81a302d63794425801f1d0643941bb809b021619c200dc28b0522003c00182a1075a0eac000801b004a3134425801f01660ddc009809b19be174c0dc80b4804b006c121800f00060a841d6800107f240b43af906320d2212c0cb8f6b0b72007601b809a80370a2c148800f00060e0c16082bb0586000469b8c151d060c141a38c8f00360324834902c8037003c00182a1075a)) (q (ReplayFast.packedGroup 4 0x63c097800707c2000c3d3877504d629643958067100e004403c86bb0f322ba41f68423080e19442ff861101d21a0c6514005801e0eac0118009025e0034135800700060eb400081670b9224cc4df84851352194400280f1065250f4a5b400d80e6008c0048157001e0eac097800707c2000c1d6800102ce015406d935915fe181c06840098006003c1d683ab00121ab4009400980120004014800700061a4c005800f075a059c00c809101365404301801d00c201cc00d8017001e0eb40058003000e0f84004802902ce026c30180010032540400e800d0542188407d8487002a39dc573829e802b003c000800700120064a808003005243940058167075a026c15083e10c060074006862101f6121c240847b01220eac22684090c2a31046e28dcd05a603ac6db87891f9e129c2fe400d8122059c349806118da006c18d833d0d7a13e2004c02921ca001c00186930016003c1d683ab1d4e004c04d8019012216dc301844b054200440068e7707da0d6c985865b089a1c5422993df0946019c31b826700e202940e586f9084615fc00d8605001100360018007001e0eb41d58ea7002600a400580011dc22bbc7d2800d0d6900462db82430472216423981ca801b16dc2a1808308e62162004d1751881001e00380030016003c1d683ab0046) (q (ReplayFast.packedGroup 3 0x3c1d6802307560014753800b001a055c9018aff025e001c1f080670a4a3d049fc88ad109e44cc24a801104be296408180af154208eca38401180460024006815700ce003c1d683ab000a3a9c57f8525000e0f849fc88ad109e44cc24a88b10f063d040e7872b000604bc008800b2406063c3498013002a01e424d8460802b055c499818f0f6a3a5c550823b02e21ecc360882515c5004e0118009001a055c033800f075a00147538aff0a4a001c1f093f9115a213c89984951166218c7a0872b0016063c52c8013009e01e2009c60509f61aec07481f31cc100360048023001e0eac0028ea724060eb457f89330016) (ReplayFast.packedGroup 2 0x1000602743044003800a003c1d58023001204bc00180070eea09ac17a85f127fe12d407887531eed001e00783ab0046002409780050b86019c1d6806d0016063c00383e100061a4c0ab805327f202847e588b11542025403c40058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32455 : (runProg 6 (evenMask 217) (s32455,get4 s32455 0) p32455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h84 h94 h96 h100 h109 h114 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32455 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z675,Z4817,Z675,Z675⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6744,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2402,Z7796,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3831,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z851 65),(R Z5029 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1861 100),Z6898,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2649⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1105,(R Z5382 u109 109),Z1105,Z1105⟩,⟨(R Z2052 u36 36),Z7149,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z2927 u118 118)⟩,⟨⟨Z541,(R Z4590 u109 109),Z541,Z541⟩,⟨(R u28 Z1347 28),Z5745,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2235,Z7421,Z2235,Z2235⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z707 7),Z4866,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6782,Z1712,Z1712⟩,⟨Z2454,Z7846,Z2454,Z2454⟩⟩,⟨⟨Z295,Z3876,Z295,Z295⟩,⟨(R u20 Z926 20),Z5206,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1903 117),Z6939,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u65 Z428 65),Z4278,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z5429,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z7199,Z2083,Z2083⟩,(R u57 Z3020 57)⟩,⟨⟨Z559,Z4662,Z559,Z559⟩,⟨(R Z1392 u92 92),(R Z5794 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2258,Z7496,Z2258,Z2258⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1758 114),Z6815,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2488⟩,⟨⟨(R u71 Z319 71),Z3990,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5278,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z1971 u118 118),Z7032,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2825⟩,⟨⟨Z477,Z4335,Z477,Z477⟩,⟨(R Z1206 u32 32),Z5478,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2162,Z7275,Z2162,Z2162⟩,Z3071⟩,⟨⟨Z590,(R Z4743 u109 109),Z590,Z590⟩,⟨(R Z1469 u61 61),Z5977,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2282 100),Z7603,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z798 96),Z4961,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1845 100),Z6878,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨⟨(R u7 Z336 7),Z4030,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1046 u53 53),Z5330,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z7069,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2882⟩,⟨⟨Z503,Z4403,Z503,Z503⟩,⟨(R u121 Z1274 121),Z5557,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z7305,Z2210,Z2210⟩,(R u63 Z3231 63)⟩,⟨⟨Z637,(R Z4791 u109 109),Z637,Z637⟩,⟨Z1553,Z6437,Z1553,Z1553⟩,⟨(R u62 Z2356 62),Z7680,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z679,Z4849,Z679,Z679⟩,⟨Z1659,Z6749,Z1659,Z1659⟩,⟨(R u63 Z2409 63),Z7819,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R u20 Z875 20),Z5048,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1865 100),Z6906,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R Z2660 u113 113)⟩,⟨⟨Z387,Z4212,Z387,Z387⟩,⟨(R (R Z1126 u94 94) u118 118),Z5388,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u100 Z2057 100),Z7158,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z2946 57)⟩,⟨⟨Z546,Z4602,Z546,Z546⟩,⟨Z1367,Z5758,Z1367,Z1367⟩,⟨Z2239,Z7459,Z2239,Z2239⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z716 7),Z4873,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 (R u100 Z1741 100) 114),Z6791,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨Z2463,Z7851,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z302 7),Z3880,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z961,Z5213,Z961,Z961⟩,⟨Z1925,Z6967,Z1925,Z1925⟩,(R u114 Z2703 114)⟩,⟨⟨Z440,Z4294,Z440,Z440⟩,⟨(R u71 Z1163 71),Z5457,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z7223,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z564,Z4702,Z564,Z564⟩,⟨(R u28 Z1398 28),Z5808,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2269,Z7518,Z2269,Z2269⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z758,Z4937,Z758,Z758⟩,⟨(R Z1788 u36 36),Z6835,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2501⟩,⟨⟨(R u71 Z324 71),Z3994,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z982 20),Z5304,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1976 u118 118),Z7042,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2848 u53 53)⟩,⟨⟨Z481,(R Z4340 u109 109),Z481,Z481⟩,⟨(R u96 Z1223 96),(R Z5485 u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2183 u122 122),Z7283,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3105⟩,⟨⟨(R Z596 u92 92),Z4749,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1485,Z6045,Z1485,Z1485⟩,⟨(R u100 Z2286 100),Z7615,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3769,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z802,Z5002,Z802,Z802⟩,⟨(R u100 Z1849 100),Z6885,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2619⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u117 Z1056 117),Z5338,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2016 71),Z7078,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2894⟩,⟨⟨Z515,Z4546,Z515,Z515⟩,⟨(R u121 Z1280 121),Z5584,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z7351,Z2217,Z2217⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z650 u109 109),Z4797,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1574 u32 32),Z6661,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2364 62),Z7714,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z691,Z4854,Z691,Z691⟩,⟨(R u1 Z1675 1),Z6760,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2432,Z7827,Z2432,Z2432⟩⟩,⟨⟨Z271,Z3861,Z271,Z271⟩,⟨Z907,Z5194,Z907,Z907⟩,⟨(R u100 Z1869 100),Z6918,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R Z2665 u113 113)⟩,⟨⟨(R u1 Z401 1),Z4247,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1132 7),(R Z5395 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2067 100),Z7167,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z551,Z4615,Z551,Z551⟩,⟨Z1384,Z5769,Z1384,Z1384⟩,⟨Z2243,Z7474,Z2243,Z2243⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z723 7),(R Z4881 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1749 100),Z6802,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2478 u64 64)⟩,⟨⟨(R u7 Z308 7),Z3884,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z968 u84 84),Z5219,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,Z6990,Z1937,Z1937⟩,(R u117 Z2761 117)⟩,⟨⟨Z459,Z4307,Z459,Z459⟩,⟨(R u71 Z1171 71),Z5464,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7236,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z574,Z4722,Z574,Z574⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5820 u109 109),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2274,Z7579,Z2274,Z2274⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z779 u32 32),(R Z4944 u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1792 100),Z6860,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2505⟩,⟨⟨(R u71 Z328 71),Z4011,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z986 20),Z5316,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1986 7),Z7051,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2857⟩,⟨⟨Z486,Z4351,Z486,Z486⟩,⟨(R u57 Z1242 57),Z5501,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u122 122),Z7288,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z609,Z4777,Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),Z6089,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2310,Z7626,Z2310,Z2310⟩,Z3475⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3821,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z811,Z5012,Z811,Z811⟩,⟨(R u100 Z1853 100),Z6889,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2632⟩,⟨⟨(R u7 Z344 7),Z4058,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1070,Z5370,Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z7116,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2902 u64 64)⟩,⟨⟨Z522,Z4556,Z522,Z522⟩,⟨Z1313,Z5712,Z1313,Z1313⟩,⟨Z2223,Z7383,Z2223,Z2223⟩,(R u126 Z3304 126)⟩,⟨⟨Z654,Z4804,Z654,Z654⟩,⟨(R u96 Z1584 96),Z6713,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2386 126),Z7724,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z702 u94 94),(R Z4860 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),Z6764,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7832,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨(R Z911 u84 84),(R Z5200 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1894 u53 53),Z6927,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u20 Z2675 20)⟩,⟨⟨(R u65 Z421 65),Z4255,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z5409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),Z7186,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z555,(R Z4643 u109 109),Z555,Z555⟩,⟨(R Z1388 u92 92),Z5781,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2249,Z7484,Z2249,Z2249⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z739 71),Z4895,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z6809,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,Z2482⟩,⟨⟨(R u7 Z315 7),Z3967,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z973 20),Z5266,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1949,Z7020,Z1949,Z1949⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨⟨Z470,Z4326,Z470,Z470⟩,⟨Z1182,Z5470,Z1182,Z1182⟩,⟨Z2151,Z7261,Z2151,Z2151⟩,(R u121 Z3058 121)⟩,⟨⟨Z581,Z4735,Z581,Z581⟩,⟨(R (R u28 Z1417 28) u32 32),Z5844,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2278,Z7586,Z2278,Z2278⟩,Z3445⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u96 Z787 96),Z4950,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1797 100),Z6867,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2530 u50 50) u53 53)⟩,⟨⟨(R u71 Z332 71),(R Z4019 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5320,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u7 Z1993 7),Z7063,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2876 u127 127)⟩,⟨⟨Z490,Z4362,Z490,Z490⟩,⟨(R u121 Z1265 121),Z5542,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z7300,Z2196,Z2196⟩,(R u62 Z3193 62)⟩,⟨⟨Z625,Z4785,Z625,Z625⟩,⟨(R u62 Z1510 62),Z6273,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2320 u61 61),Z7631,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z840 65),Z5018,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1857 100),Z6894,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2644⟩,⟨⟨(R u71 Z364 71),(R Z4090 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1098,Z5375,Z1098,Z1098⟩,⟨Z2038,Z7137,Z2038,Z2038⟩,Z2923⟩,⟨⟨Z529,Z4570,Z529,Z529⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5725 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2228,Z7393,Z2228,Z2228⟩,Z3319⟩,⟨⟨Z664,Z4810,Z664,Z664⟩,⟨(R u96 Z1641 96),Z6731,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u126 Z2393 126),Z7730,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z676,Z4821,Z676,Z676⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6745,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2403,Z7798,Z2403,Z2403⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z854 65),(R Z5031 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1862 100),Z6899,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2657⟩,⟨⟨(R u71 Z369 71),Z4189,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1108,Z5383,Z1108,Z1108⟩,⟨(R Z2053 u36 36),Z7152,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R Z2930 u118 118)⟩,⟨⟨Z543,Z4594,Z543,Z543⟩,⟨(R u28 Z1349 28),Z5750,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2236,Z7422,Z2236,Z2236⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z710 7),(R Z4868 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6788,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2456,Z7847,Z2456,Z2456⟩⟩,⟨⟨Z296,Z3877,Z296,Z296⟩,⟨Z943,Z5208,Z943,Z943⟩,⟨(R u117 Z1909 117),Z6942,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u114 (R u100 Z2695 100) 114)⟩,⟨⟨(R u65 Z430 65),Z4279,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),Z5454,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z7200,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z560 28),Z4666,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1393,Z5797,Z1393,Z1393⟩,⟨Z2261,Z7497,Z2261,Z2261⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z748 71),Z4923,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6816,Z1765,Z1765⟩,Z2489⟩,⟨⟨(R u71 Z320 71),Z3991,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5283,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z1973 u118 118),Z7034,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u63 Z2830 63)⟩,⟨⟨Z478,(R Z4337 u109 109),Z478,Z478⟩,⟨(R u96 Z1210 96),Z5479,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2167,Z7276,Z2167,Z2167⟩,(R u28 Z3081 28)⟩,⟨⟨(R Z593 u92 92),Z4744,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1470 u61 61),Z6017,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u100 Z2283 100),Z7604,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z799,Z4963,Z799,Z799⟩,⟨(R u100 Z1846 100),Z6879,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z337 7),Z4031,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1047 u53 53),(R Z5332 u109 109),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2010 71),Z7075,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2884⟩,⟨⟨Z506,Z4414,Z506,Z506⟩,⟨(R u121 Z1276 121),(R Z5564 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z7329,Z2212,Z2212⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z646,Z4792,Z646,Z646⟩,⟨(R u63 Z1566 63),Z6441,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2358 62),Z7683,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z680,Z4850,Z680,Z680⟩,⟨(R u1 Z1663 1),Z6751,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2411 63),Z7821,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨Z268,Z3858,Z268,Z268⟩,⟨Z895,Z5049,Z895,Z895⟩,⟨(R u100 Z1866 100),Z6912,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2661 u113 113)⟩,⟨⟨(R u1 Z389 1),Z4235,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5390 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2061 100),Z7163,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z2947 57)⟩,⟨⟨Z547,Z4603,Z547,Z547⟩,⟨Z1378,Z5759,Z1378,Z1378⟩,⟨Z2240,Z7468,Z2240,Z2240⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z719 7),Z4874,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z6793,Z1743,Z1743⟩,⟨Z2472,Z7852,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z964 u84 84),(R Z5214 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,Z6968,Z1928,Z1928⟩,(R u114 (R u100 Z2704 100) 114)⟩,⟨⟨Z452,Z4295,Z452,Z452⟩,⟨(R u71 Z1165 71),Z5459,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z7224,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u28 Z565 28),Z4703,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5809,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u100 Z2270 100),Z7520,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3732,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z762,Z4938,Z762,Z762⟩,⟨(R Z1789 u36 36),Z6836,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2502⟩,⟨⟨(R u71 Z325 71),Z3995,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z983 20),Z5305,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1977,Z7048,Z1977,Z1977⟩,(R u117 Z2852 117)⟩,⟨⟨Z482,Z4342,Z482,Z482⟩,⟨(R u96 Z1228 96),(R Z5486 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2185 u122 122),Z7284,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3118 u122 122)⟩,⟨⟨(R Z597 u92 92),Z4768,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1487,Z6049,Z1487,Z1487⟩,⟨Z2287,Z7617,Z2287,Z2287⟩,Z3470⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,⟨(R u96 Z803 96),(R Z5004 u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1850 100),Z6886,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2620⟩,⟨⟨(R u7 Z341 7),Z4043,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u117 Z1058 117),Z5363,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2018 71),Z7079,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2897⟩,⟨⟨Z517,Z4547,Z517,Z517⟩,⟨Z1288,Z5708,Z1288,Z1288⟩,⟨Z2219,Z7378,Z2219,Z2219⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z651 u109 109),Z4799,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1580 96),Z6677,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2365 62),Z7716,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z693,Z4856,Z693,Z693⟩,⟨(R u65 Z1689 65),Z6761,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,Z7828,Z2434,Z2434⟩⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u114 Z908 114),Z5197,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u100 Z1870 100),Z6919,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2666⟩,⟨⟨Z410,Z4248,Z410,Z410⟩,⟨(R u7 Z1135 7),Z5398,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2068 100),Z7168,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z552 28),(R Z4631 u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1385,Z5771,Z1385,Z1385⟩,⟨Z2245,Z7479,Z2245,Z2245⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨(R u7 Z725 7),Z4884,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z6803,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,(R Z2479 u64 64)⟩,⟨⟨(R u7 Z309 7),Z3885,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z969,Z5220,Z969,Z969⟩,⟨Z1940,Z7007,Z1940,Z1940⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z461,Z4308,Z461,Z461⟩,⟨(R u71 Z1172 71),(R Z5465 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z7242,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z576,Z4723,Z576,Z576⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5821 u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2275,Z7583,Z2275,Z2275⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z780,Z4945,Z780,Z780⟩,⟨(R u100 Z1793 100),Z6864,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2506⟩,⟨⟨(R u71 Z329 71),Z4014,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5317,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u7 Z1987 7),Z7054,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2858⟩,⟨⟨Z487,Z4358,Z487,Z487⟩,⟨(R u57 Z1248 57),Z5506,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z7290,Z2189,Z2189⟩,(R (R Z3123 u92 92) u122 122)⟩,⟨⟨Z615,Z4781,Z615,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),Z6093,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2316 u61 61),Z7627,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3500⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3823,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u1 Z817 1),(R Z5013 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1854 100),Z6890,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2634⟩,⟨⟨(R u71 Z361 71),Z4062,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,Z5371,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z7125,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2904 u64 64)⟩,⟨⟨Z523,(R Z4557 u109 109),Z523,Z523⟩,⟨Z1322,Z5715,Z1322,Z1322⟩,⟨Z2224,Z7389,Z2224,Z2224⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z655,(R Z4805 u109 109),Z655,Z655⟩,⟨(R u96 Z1585 96),Z6715,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2388 126),Z7725,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z703 u94 94),Z4861,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1700 65),Z6776,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7835,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,⟨Z917,Z5201,Z917,Z917⟩,⟨(R Z1895 u53 53),Z6928,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u20 Z2684 20)⟩,⟨⟨(R u65 Z422 65),Z4256,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z5410,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2075 100),Z7191,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z556 28),(R Z4644 u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1389 u92 92),Z5786,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2252,Z7486,Z2252,Z2252⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z740 71),Z4896,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1755 114),Z6811,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2485⟩,⟨⟨(R u7 Z316 7),Z3974,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5268,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1950,Z7028,Z1950,Z1950⟩,(R u62 Z2786 62)⟩,⟨⟨Z472,Z4330,Z472,Z472⟩,⟨(R u20 Z1189 20),Z5471,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2157,Z7262,Z2157,Z2157⟩,(R u121 Z3059 121)⟩,⟨⟨Z583,Z4736,Z583,Z583⟩,⟨Z1447,Z5845,Z1447,Z1447⟩,⟨(R u100 Z2279 100),Z7587,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z790 96),Z4956,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1799 100),Z6868,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u114 Z2602 114)⟩,⟨⟨(R u71 Z333 71),Z4022,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z993 20),Z5322,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u7 Z1995 7),Z7064,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2878⟩,⟨⟨Z491,Z4363,Z491,Z491⟩,⟨(R u121 Z1268 121),Z5544,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z7302,Z2198,Z2198⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z626,Z4788,Z626,Z626⟩,⟨(R u62 Z1518 62),Z6305,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2348,Z7632,Z2348,Z2348⟩,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1858 100),Z6895,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2645⟩,⟨⟨(R u71 Z365 71),Z4094,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1099,Z5377,Z1099,Z1099⟩,⟨Z2044,Z7138,Z2044,Z2044⟩,Z2924⟩,⟨⟨Z535,Z4571,Z535,Z535⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5730 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2232,Z7395,Z2232,Z2232⟩,Z3321⟩,⟨⟨Z666,Z4811,Z666,Z666⟩,⟨(R u96 Z1642 96),Z6732,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2394 126),Z7780,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z677,Z4823,Z677,Z677⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6746,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u63 Z2404 63),Z7812,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z859 u113 113),(R Z5034 u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u100 Z1863 100),Z6900,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2658⟩,⟨⟨(R u71 Z370 71),Z4191,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1114,Z5385,Z1114,Z1114⟩,⟨(R Z2055 u36 36),Z7153,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2940 57)⟩,⟨⟨Z544,Z4595,Z544,Z544⟩,⟨Z1355,Z5754,Z1355,Z1355⟩,⟨Z2237,Z7441,Z2237,Z2237⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z713 7),Z4869,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1739 100),Z6789,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2459,Z7848,Z2459,Z2459⟩⟩,⟨⟨Z297,Z3878,Z297,Z297⟩,⟨Z956,Z5211,Z956,Z956⟩,⟨(R Z1919 u109 109),Z6944,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u100 Z2698 100)⟩,⟨⟨(R u65 Z431 65),(R Z4282 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z5455,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z7213,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z562 28),Z4667,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5799,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R Z2264 u36 36),Z7498,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z749 71),Z4927,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,Z6817,Z1779,Z1779⟩,Z2493⟩,⟨⟨(R u71 Z321 71),Z3992,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z980 20),(R Z5290 u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1974 u118 118),Z7037,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u63 Z2833 63)⟩,⟨⟨Z479,(R Z4338 u109 109),Z479,Z479⟩,⟨(R u96 Z1217 96),(R Z5481 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2171,Z7278,Z2171,Z2171⟩,(R u28 Z3091 28)⟩,⟨⟨Z594,Z4746,Z594,Z594⟩,⟨(R Z1471 u61 61),Z6021,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2284,Z7609,Z2284,Z2284⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u96 Z800 96),Z4964,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1847 100),Z6881,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z338 7),Z4038,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1049 u53 53),Z5333,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2012 71),Z7076,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2888⟩,⟨⟨Z512,Z4415,Z512,Z512⟩,⟨(R u121 Z1277 121),Z5570,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2215,Z7330,Z2215,Z2215⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z647 u109 109),Z4794,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u63 Z1569 63),Z6521,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2360 62),Z7703,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z682,(R Z4851 u109 109),Z682,Z682⟩,⟨(R u1 Z1666 1),Z6753,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2413 63),Z7824,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z269,Z3859,Z269,Z269⟩,⟨(R u114 Z897 114),Z5054,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u100 Z1867 100),Z6913,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R Z2662 u113 113)⟩,⟨⟨(R u1 Z392 1),Z4245,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5392 u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u100 Z2062 100),Z7164,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u28 Z549 28),Z4610,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1379,(R Z5761 u109 109),Z1379,Z1379⟩,⟨Z2241,Z7469,Z2241,Z2241⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z720 7),(R Z4876 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1744 114),Z6795,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z2475 u64 64)⟩,⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z966 u84 84),Z5215,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z6969,Z1931,Z1931⟩,(R u114 (R u100 Z2706 100) 114)⟩,⟨⟨Z453,Z4305,Z453,Z453⟩,⟨(R u71 Z1167 71),Z5461,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z7225,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z566 28),Z4704,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5814,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2272,Z7537,Z2272,Z2272⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z771,Z4941,Z771,Z771⟩,⟨(R Z1790 u36 36),Z6837,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2503⟩,⟨⟨(R u71 Z326 71),Z4007,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5310,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1981 7),Z7049,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2854 117)⟩,⟨⟨Z483,Z4343,Z483,Z483⟩,⟨(R Z1231 u84 84),Z5491,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2186 u122 122),Z7285,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨(R Z598 u92 92),Z4769,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6057,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2288 100),Z7624,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3471⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3789,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u96 Z804 96),Z5005,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1851 100),Z6887,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2623⟩,⟨⟨(R u7 Z342 7),Z4044,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u117 Z1064 117),(R Z5365 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2019 71),Z7080,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2899 u64 64)⟩,⟨⟨Z518,Z4548,Z518,Z518⟩,⟨(R u28 Z1291 28),(R Z5709 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2220,Z7380,Z2220,Z2220⟩,(R u126 Z3302 126)⟩,⟨⟨Z652,Z4802,Z652,Z652⟩,⟨(R u96 Z1581 96),Z6685,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 Z2367 62),Z7719,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z699 u94 94),Z4857,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z6762,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7830,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩⟩,⟨⟨Z288,Z3863,Z288,Z288⟩,⟨(R u114 Z909 114),Z5198,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,Z2671⟩,⟨⟨(R u65 Z415 65),Z4253,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z5400,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),Z7177,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z553,(R Z4641 u109 109),Z553,Z553⟩,⟨Z1386,Z5772,Z1386,Z1386⟩,⟨Z2246,Z7481,Z2246,Z2246⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z733 71),Z4886,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z6804,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,(R Z2480 u64 64)⟩,⟨⟨(R u7 Z310 7),Z3886,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u20 Z971 20),Z5228,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1945,Z7016,Z1945,Z1945⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z467,Z4314,Z467,Z467⟩,⟨(R u71 Z1174 71),Z5466,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z7245,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z577,Z4724,Z577,Z577⟩,⟨(R u28 Z1410 28),(R Z5830 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2276 100),Z7584,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z783 u32 32),Z4947,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1794 100),Z6865,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2521 57)⟩,⟨⟨(R u71 Z330 71),Z4015,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z5318,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u7 Z1990 7),Z7055,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2863 117)⟩,⟨⟨Z488,Z4359,Z488,Z488⟩,⟨(R u57 Z1253 57),(R Z5534 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2191,Z7293,Z2191,Z2191⟩,(R u62 Z3191 62)⟩,⟨⟨Z620,Z4782,Z620,Z620⟩,⟨(R u62 Z1507 62),Z6149,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2318 u61 61),Z7628,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3501⟩⟩,⟨⟨⟨Z194,Z3824,Z194,Z194⟩,⟨(R u1 Z823 1),Z5014,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1855 100),Z6892,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2635⟩,⟨⟨(R u71 Z362 71),Z4080,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,Z5373,Z1077,Z1077⟩,⟨Z2030,Z7126,Z2030,Z2030⟩,Z2911⟩,⟨⟨Z525,Z4562,Z525,Z525⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5718,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2225,Z7390,Z2225,Z2225⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z657,Z4806,Z657,Z657⟩,⟨(R Z1605 u127 127),Z6716,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2390 126),Z7727,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z704 u94 94),Z4863,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1703 65),Z6777,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u127 127),Z7838,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,⟨(R u20 Z922 20),Z5203,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1897 u53 53),Z6932,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R Z2687 u36 36) u50 50)⟩,⟨⟨(R u65 Z424 65),Z4258,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z5415,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z7197,Z2076,Z2076⟩,Z3018⟩,⟨⟨Z557,Z4654,Z557,Z557⟩,⟨(R Z1390 u92 92),(R Z5791 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2254,Z7488,Z2254,Z2254⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z742 71),Z4901,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z6813,Z1756,Z1756⟩,Z2486⟩,⟨⟨(R u7 Z317 7),Z3975,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z976 20),Z5270,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1955,Z7029,Z1955,Z1955⟩,(R u62 Z2787 62)⟩,⟨⟨Z473,Z4331,Z473,Z473⟩,⟨(R u20 Z1195 20),(R Z5473 u109 109),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2159,Z7263,Z2159,Z2159⟩,(R u121 Z3060 121)⟩,⟨⟨Z585,Z4741,Z585,Z585⟩,⟨Z1459,Z5850,Z1459,Z1459⟩,⟨Z2280,Z7601,Z2280,Z2280⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z794 96),Z4957,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1805,Z6875,Z1805,Z1805⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,⟨Z1023,Z5324,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7066,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2879⟩,⟨⟨Z492,Z4364,Z492,Z492⟩,⟨(R u121 Z1270 121),Z5549,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,Z7303,Z2204,Z2204⟩,(R u126 Z3202 126)⟩,⟨⟨Z628,Z4789,Z628,Z628⟩,⟨(R u62 Z1519 62),Z6337,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2351 62),Z7641,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z845 65),Z5022,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1859 100),Z6896,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2646⟩,⟨⟨(R u71 Z366 71),Z4103,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1102,Z5379,Z1102,Z1102⟩,⟨Z2045,Z7140,Z2045,Z2045⟩,(R Z2925 u118 118)⟩,⟨⟨Z538,Z4582,Z538,Z538⟩,⟨Z1341,Z5736,Z1341,Z1341⟩,⟨Z2233,Z7412,Z2233,Z2233⟩,Z3323⟩,⟨⟨Z667,Z4815,Z667,Z667⟩,⟨(R u96 Z1652 96),Z6733,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2396 u109 109),Z7789,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z678,Z4824,Z678,Z678⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6747,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u63 Z2407 63),Z7818,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z265,Z3837,Z265,Z265⟩,⟨Z864,Z5040,Z864,Z864⟩,⟨(R u100 Z1864 100),Z6904,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2659⟩,⟨⟨Z386,Z4195,Z386,Z386⟩,⟨(R (R Z1124 u94 94) u118 118),Z5387,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2056 u36 36),Z7156,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨Z545,Z4596,Z545,Z545⟩,⟨Z1358,Z5756,Z1358,Z1358⟩,⟨Z2238,Z7442,Z2238,Z2238⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z714 7),Z4871,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1740 100),Z6790,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2461,Z7849,Z2461,Z2461⟩⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨Z958,Z5212,Z958,Z958⟩,⟨Z1924,Z6957,Z1924,Z1924⟩,(R u100 Z2700 100)⟩,⟨⟨Z436,Z4286,Z436,Z436⟩,⟨(R u71 Z1161 71),(R Z5456 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z7216,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u28 Z563 28),Z4699,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1397 28),Z5800,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2267 u36 36),Z7499,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z751 71),Z4935,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),Z6827,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2495⟩,⟨⟨(R u71 Z322 71),Z3993,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u20 Z981 20) 28),Z5296,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R Z1975 u118 118),Z7038,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u63 Z2834 63)⟩,⟨⟨Z480,(R Z4339 u109 109),Z480,Z480⟩,⟨(R u96 Z1222 96),(R Z5483 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2180,Z7281,Z2180,Z2180⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z595 u92 92),Z4748,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1472 u61 61),Z6041,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u100 Z2285 100),Z7610,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z801 96),Z4977,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1848 100),Z6884,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2613⟩,⟨⟨(R u7 Z339 7),Z4039,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1053 117),Z5337,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),Z7077,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2890⟩,⟨⟨Z514,Z4535,Z514,Z514⟩,⟨(R u121 Z1279 121),Z5579,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z7341,Z2216,Z2216⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z649 u109 109),Z4796,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u63 Z1571 63),Z6641,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2362 62),Z7709,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z689,Z4852,Z689,Z689⟩,⟨(R u1 Z1672 1),Z6759,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,Z7825,Z2423,Z2423⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨(R u114 Z899 114),Z5193,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u100 Z1868 100),Z6915,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z2663 u113 113)⟩,⟨⟨(R u1 Z398 1),Z4246,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z5394 u109 109),Z1129,Z1129⟩,⟨Z2064,Z7165,Z2064,Z2064⟩,(R u121 Z2956 121)⟩,⟨⟨Z550,Z4614,Z550,Z550⟩,⟨Z1381,(R Z5766 u109 109),Z1381,Z1381⟩,⟨Z2242,Z7472,Z2242,Z2242⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z722 7),(R Z4878 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1746 114),Z6801,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z2477 u64 64)⟩,⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z967 u84 84),Z5217,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1936,Z6989,Z1936,Z1936⟩,(R u100 Z2709 100)⟩,⟨⟨Z456,Z4306,Z456,Z456⟩,⟨(R u71 Z1169 71),Z5462,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7226,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z573,Z4721,Z573,Z573⟩,⟨(R u28 Z1404 28),(R Z5818 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2273 100),Z7576,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z773,Z4942,Z773,Z773⟩,⟨Z1791,Z6854,Z1791,Z1791⟩,Z2504⟩,⟨⟨(R u71 Z327 71),Z4010,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5313,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1984 7),Z7050,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u117 Z2855 117)⟩,⟨⟨Z485,Z4350,Z485,Z485⟩,⟨(R u57 Z1239 57),Z5492,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u122 122),Z7287,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨Z599,Z4774,Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),Z6081,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2291,Z7625,Z2291,Z2291⟩,Z3472⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3799,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z806,Z5010,Z806,Z806⟩,⟨(R u100 Z1852 100),Z6888,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2625⟩,⟨⟨(R u7 Z343 7),Z4056,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u117 Z1067 117),Z5366,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2021 71),Z7105,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2900 u64 64)⟩,⟨⟨Z519,Z4554,Z519,Z519⟩,⟨(R u28 Z1300 28),Z5710,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2222,Z7381,Z2222,Z2222⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z653,Z4803,Z653,Z653⟩,⟨(R u96 Z1582 96),Z6705,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 Z2368 62),Z7721,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z701 u94 94),Z4859,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),Z6763,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u109 109),Z7831,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u114 Z910 114),Z5199,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1893,Z6925,Z1893,Z1893⟩,(R u20 Z2673 20)⟩,⟨⟨(R u65 Z418 65),Z4254,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5401,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2073 100),Z7183,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u28 Z554 28),(R Z4642 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1387,Z5780,Z1387,Z1387⟩,⟨Z2248,Z7483,Z2248,Z2248⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z736 71),Z4887,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),Z6807,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2481⟩,⟨⟨(R u7 Z314 7),Z3939,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5233,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1948,Z7017,Z1948,Z1948⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨⟨Z469,Z4315,Z469,Z469⟩,⟨(R u71 Z1175 71),Z5468,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u109 109),Z7246,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3048 121)⟩,⟨⟨Z579,Z4734,Z579,Z579⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5835 u109 109),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u100 Z2277 100),Z7585,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z784 u32 32),Z4949,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1796 100),Z6866,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u71 Z331 71),(R Z4018 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z989 20),(R Z5319 u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1992 7),Z7061,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u117 Z2864 117)⟩,⟨⟨Z489,Z4361,Z489,Z489⟩,⟨(R u57 Z1254 57),Z5540,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z7294,Z2194,Z2194⟩,(R u62 Z3192 62)⟩,⟨⟨Z621,Z4784,Z621,Z621⟩,⟨(R u62 Z1509 62),Z6157,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2319 u61 61),Z7630,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z825 1),Z5016,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1856 100),Z6893,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2638⟩,⟨⟨(R u71 Z363 71),Z4086,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,(R Z5374 u109 109),Z1079,Z1079⟩,⟨Z2032,Z7127,Z2032,Z2032⟩,Z2914⟩,⟨⟨Z526,Z4564,Z526,Z526⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5723,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2226,Z7392,Z2226,Z2226⟩,Z3317⟩,⟨⟨Z663,Z4808,Z663,Z663⟩,⟨(R u96 Z1640 96),Z6729,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2391 126),Z7728,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z705,Z4865,Z705,Z705⟩,⟨(R Z1706 u113 113),Z6780,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7844,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨Z294,Z3875,Z294,Z294⟩,⟨(R u20 Z924 20),Z5205,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u117 Z1900 117),Z6933,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u114 Z2693 114)⟩,⟨⟨(R u65 Z427 65),Z4274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z5424,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,Z7198,Z2080,Z2080⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u28 Z558 28),Z4655,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1391 u92 92),(R Z5793 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2255,Z7490,Z2255,Z2255⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1757 114),Z6814,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2487⟩,⟨⟨(R u71 Z318 71),Z3986,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z977 20),Z5275,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1957,Z7031,Z1957,Z1957⟩,(R u62 Z2792 62)⟩,⟨⟨Z476,Z4334,Z476,Z476⟩,⟨(R u20 Z1201 20),Z5474,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2161,Z7273,Z2161,Z2161⟩,(R Z3069 u127 127)⟩,⟨⟨Z587,Z4742,Z587,Z587⟩,⟨Z1461,Z5866,Z1461,Z1461⟩,⟨Z2281,Z7602,Z2281,Z2281⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z796 96),Z4959,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1817,Z6876,Z1817,Z1817⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z335 7),Z4024,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1044,Z5325,Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z7068,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2881⟩,⟨⟨Z493,Z4386,Z493,Z493⟩,⟨(R u121 Z1271 121),Z5552,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z7304,Z2207,Z2207⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z631,Z4790,Z631,Z631⟩,⟨(R u62 Z1520 62),Z6357,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z7671,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z849 65),Z5027,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1860 100),Z6897,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2648⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1103,Z5380,Z1103,Z1103⟩,⟨Z2050,Z7143,Z2050,Z2050⟩,(R Z2926 u118 118)⟩,⟨⟨Z540,Z4583,Z540,Z540⟩,⟨(R u28 Z1346 28),Z5744,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2234,Z7420,Z2234,Z2234⟩,Z3326⟩,⟨⟨Z674,Z4816,Z674,Z674⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6743,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2401,Z7792,Z2401,Z2401⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32455 ok32455)
