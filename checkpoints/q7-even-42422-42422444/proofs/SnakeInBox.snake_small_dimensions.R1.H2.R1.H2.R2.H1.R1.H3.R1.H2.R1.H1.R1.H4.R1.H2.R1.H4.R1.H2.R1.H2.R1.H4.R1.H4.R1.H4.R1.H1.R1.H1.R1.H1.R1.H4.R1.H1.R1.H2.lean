import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35568 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391797) (lf 8781541979780278698016) (lf 155653)) (node (lf 2214846487) (lf 1026938369496236043) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 8412616112101741101100) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826911) (lf 112158240014412) (lf 1826911) (lf 1826911))) (node (node (lf 684626317392527492) (lf 3408231) (lf 1044936280431722544) (lf 684626317392527492)) (node (lf 55528894275589) (lf 8633995044390051610648) (lf 55528894275589) (lf 55528894275589)) (node (lf 56629748359235) (lf 954875276826345524) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805726957799) (lf 882806691161735176) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879456909) (lf 85770967580700) (lf 111063962566726) (lf 11879456909)) (node (lf 3020251173) (lf 8486457122796149047324) (lf 3020251173) (lf 3020251173)) (node (lf 8634058124478226456714) (lf 8486457137089800208438) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503521126143666798638) (lf 108861046964236) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 118209782145171) (lf 100059853537287) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187605) (lf 954875276826345512) (lf 3557187605) (lf 3557187605)) (node (lf 6107603027) (lf 1035944469373550656) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 107762206408726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3195205) (lf 12349374500) (lf 1597575)) (node (lf 12819095703) (lf 128650377510923) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 1053936878858616876) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 117655798022230) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 122057602613296) (lf 80999653353768227677749252)) (node (lf 88859811084653856798556166) (lf 963856087935942684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 116556286296116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 7674755336560062316552) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 94561490010123) (lf 130856782774366) (lf 10403094675)) (node (lf 3288719399) (lf 837764092583575592) (lf 3288719399) (lf 3288719399)) (node (lf 114362968260804) (lf 1026922976333267002) (lf 114362968260804) (lf 114362968260804)) (node (lf 1657386792662138928) (lf 7674584206371291693076) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 101715094462613) (lf 1026922976333217803) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 128649974775848) (lf 105015777091735) (lf 105015777091735)) (node (lf 8043744303020015894674) (lf 119854821228608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326221) (lf 7305631313796454940698) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 104464745218086) (lf 2483200005)) (node (lf 88521357631641) (lf 8412490000317058220056) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042021443) (lf 900822184887795764) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 125352379547748) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 3416479) (lf 13557497930) (lf 385041)) (node (lf 57727649128487) (lf 918820090991247388) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 128649974775860) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 7453178237092054122508) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29138736029701) (lf 102263641554996) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819226791) (lf 125351036878888) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 8412679170193105797178) (lf 14027448523) (lf 14027448523)) (node (lf 135255098540210) (lf 114359142055956) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85232590831888008332066826) (lf 117653516058635) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515702) (lf 963864884029063212) (lf 1515702) (lf 1515702)) (node (lf 52232641372183) (lf 7896125307828606435400) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 1044936278955327514) (lf 3326231) (lf 3326231)))) (node (node (node (lf 188423) (lf 3473755) (lf 1071957877793341482) (lf 188423)) (node (lf 12013854883) (lf 8412535036313332006936) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 6442975284) (lf 117111747322053) (lf 117111747322053)) (node (lf 127558718603428) (lf 87970057289736) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1433759) (lf 981868290710913048) (lf 8560181067388035842110) (lf 1433759)) (node (lf 102815948431523) (lf 7896044218846057807900) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829174300739) (lf 8412553067204515938358) (lf 58829174300739) (lf 58829174300739)) (node (lf 1630361895557480490) (lf 8560081960708442816524) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 954846693886673028) (lf 119856096297012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97318457409680) (lf 102262098051112) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192781) (lf 1053952271081603136) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924214) (lf 7305649325995941199894) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143888236557) (lf 128649974513675) (lf 18143888236557) (lf 18143888236557)) (node (lf 855786745484361882) (lf 8412553061706957799468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909905947) (lf 1035937872975020104) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 93469226123296) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 130852622024736) (lf 548875)) (node (lf 4228112411) (lf 119855828041818) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 918828888426643500) (lf 12819325111) (lf 12819325111)) (node (lf 53332690001999) (lf 8486529211176512684116) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 900803498022609030) (lf 3391851) (lf 8560145030894435418160) (lf 900803498022609030)) (node (lf 125905692565637) (lf 8634031073187070640152) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 1026932871938015284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 12349145096) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940553) (lf 9328558120) (lf 8560226107782356140102) (lf 14026940553)) (node (lf 3288702989) (lf 963856089681149980) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921925) (lf 963870383869182006) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 8560199054298754662412) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7896026205551489900678) (lf 1035927978913873974) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 1053954470104891432) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151171) (lf 981902372551442496) (lf 5839151171) (lf 5839151171)) (node (lf 3482023) (lf 8560181045397803286550) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3227975) (lf 7674737337554715590692) (lf 1335443)) (node (lf 35736342749213) (lf 702645109048705048) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 900819985864507444) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 119854821277786) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3473779) (lf 12752191550) (lf 95118293082253)) (node (lf 100617059360931) (lf 85769960357916) (lf 100617059360931) (lf 100617059360931)) (node (lf 40136939708425) (lf 1035945568885194804) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498665) (lf 127552476479496) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013723795) (lf 94562295316487) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 94564442800168) (lf 4228243499) (lf 4228243499)) (node (lf 114362968211596) (lf 102262634971194) (lf 114362968211596) (lf 114362968211596)) (node (lf 974931) (lf 828759098391920660) (lf 974931) (lf 974931))) (node (node (lf 88520954912905) (lf 109960223064128) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841255) (lf 125351842578472) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681647124) (lf 7516979264) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260687) (lf 7305658335394219212826) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 8560181054193896308774) (lf 10000343173)) (node (lf 88521290514576) (lf 900803493190074392) (lf 88521290514576) (lf 88521290514576)) (node (lf 55531042054213) (lf 981886979388424244) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 76974940848136) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044590002182) (lf 117656804573195) (lf 999913478834339920) (lf 81605370723245044590002182)) (node (lf 57727112224777) (lf 85768349843484) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 1053967664244621364) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608659657) (lf 828750301761896460) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801122309) (lf 9060220980) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 8053489704) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 981886980865081402) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 5903651740395191353366) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194837147) (lf 119856096297024) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515672) (lf 1035922479140732972) (lf 1515672) (lf 1515672)) (node (lf 12618104419007622332438) (lf 918844282663174216) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244315) (lf 7674737332057157451802) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3375457) (lf 108863060230186) (lf 1237127)) (node (lf 8338730055520019054755) (lf 963853888912883736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853765) (lf 7516717108) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 774704900767711243) (lf 130854635290686) (lf 1187857)) (node (lf 129204361715875) (lf 837755300651417628) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291179273090748661770) (lf 918834384642506806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139978) (lf 891813890684928012) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 30238247673875) (lf 125353386082356) (lf 30238247673875) (lf 30238247673875)) (node (lf 1466419) (lf 117653516058664) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 963882476215304256) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023615) (lf 8560054944608236683286) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 9060679744) (lf 18143888187405) (lf 18143888187405)) (node (lf 483357) (lf 918828887084367916) (lf 483357) (lf 483357)) (node (lf 1558297154224275482) (lf 8634031101774372962380) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522857) (lf 8560081971703559094304) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 126452897726560) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 8412679162496524402732) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 1035944470581657684) (lf 14967070935) (lf 14967070935))) (node (node (lf 352267) (lf 3285391) (lf 7453376415266868084784) (lf 352267)) (node (lf 125355399856260) (lf 1035911484024815640) (lf 125355399856260) (lf 125355399856260)) (node (lf 118211393167559) (lf 112158239719476) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 104462731952136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7674638256168252833928) (lf 4295294987) (lf 114362765934666) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 85769423945756) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104516) (lf 1053942376416755766) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911055) (lf 8781695091172493295628) (lf 16040911055) (lf 16040911055))) (node (node (lf 13745439023113) (lf 102263910039610) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 116555749425192) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 1053959967663112256) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 8560226081394077073430) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3408201) (lf 828759099599880230) (lf 1089541)) (node (lf 35736342732825) (lf 83566373699608) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 981884780365135924) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 119854821408858) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 3408249) (lf 936856486981271620) (lf 112710479093893)) (node (lf 1035923583015338118) (lf 7379472334386467536924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 119853210615860) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 828744804203675660) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7748434236364146507923) (lf 954857684640038923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 102258474123304) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 7896125300132025040954) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 104463537258516) (lf 679987) (lf 679987))) (node (node (lf 6789122479188201341064) (lf 112155286831115) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802505322647) (lf 128650914381864) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 125352379449408) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 7453250302382673575962) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 828759099868315690) (lf 11074117765)) (node (lf 2617548835) (lf 981868287690702872) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 1053944574500094004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339044) (lf 828744803935240200) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433745) (lf 83572212269080) (lf 15570763880) (lf 1433745)) (node (lf 10920940892388331929608) (lf 85769423585308) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1044949476249747652) (lf 126451354222644) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638249672) (lf 8560027917512914272268) (lf 15638249672) (lf 15638249672))) (node (node (lf 117108257235091) (lf 112155286732807) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 900822184887795752) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040714439) (lf 1053944575440011322) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 7305604289999667413014) (lf 2023655) (lf 2023655))) (node (node (lf 120409073868947) (lf 125353386082368) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 6863008545114027376684) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108007568553951430) (lf 8412679177889687191624) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211553) (lf 111061009776666) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 114360618450986) (lf 40133852209157)) (node (lf 55528357404707) (lf 1053925882802470936) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311429) (lf 963880277192015924) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 7305658325498614562824) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 2214731785) (lf 85771235524636) (lf 8560181070686570725444) (lf 2214731785)) (node (lf 8633859947400709554314) (lf 963856087936139292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 100062001102902) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 1044936278015803404) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84023517438318590189256710) (lf 128649974415367) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 126450682822696) (lf 3691405331) (lf 3691405331)) (node (lf 114912724066449) (lf 1035940071326974016) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577847519) (lf 8781442895090918227990) (lf 16577847519) (lf 16577847519))) (node (node (lf 86322065875085) (lf 112159246516300) (lf 86322065875085) (lf 86322065875085)) (node (lf 434221) (lf 94564442964012) (lf 434221) (lf 434221)) (node (lf 122610245066955) (lf 981896876469731404) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 12349341728) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 828759099465662500) (lf 1335429)) (node (lf 14966595743) (lf 9060679776) (lf 14966595743) (lf 14966595743)) (node (lf 4362477601) (lf 981879284820557868) (lf 4362477601) (lf 4362477601)) (node (lf 14967038159) (lf 8412697199984778100822) (lf 14967038159) (lf 14967038159))) (node (node (lf 1400971) (lf 3408241) (lf 111062486171696) (lf 1400971)) (node (lf 30239321546787) (lf 83570937692184) (lf 30239321546787) (lf 30239321546787)) (node (lf 7896134315035445444742) (lf 1026937269984591924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8781695141208057757862) (lf 8560172030501967134728) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812127763) (lf 125353386082344) (lf 122059750096976) (lf 1812127763)) (node (lf 95119165653132) (lf 1026906485001322524) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724082885) (lf 954865381221597242) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913457) (lf 84672327663636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261025489527685128) (lf 954865381221548043) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015777091763) (lf 119853210615848) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134467) (lf 1026940568519524416) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 8560289131788860375062) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 936849888703545382) (lf 4630585349)) (node (lf 53330676293657) (lf 83569326489624) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 1053942375476805684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 8053981280) (lf 15772459235) (lf 15772459235))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 13289062470) (lf 7526974222789667537028)) (node (lf 26940786663461) (lf 819740897712701468) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532530700077023300) (lf 119854284357684) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454227497) (lf 8559964867118130970636) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46731190509587) (lf 94567329103916) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040468655) (lf 116553870114856) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 954865382027067450) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 8781532965983954173972) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635278472) (lf 116553870213131) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925142) (lf 94562295382060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112082825364) (lf 128650377510976) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211543) (lf 7305703371390492999706) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 8781442906086034505770) (lf 13221798021)) (node (lf 11476967587) (lf 1053925882802372632) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 112155286831156) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425509) (lf 6272586614173472079880) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695883) (lf 83567178874891) (lf 107764890763326) (lf 1695883)) (node (lf 90068884478223274941366282) (lf 8412535038512355262492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 8053981236) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076604459) (lf 93467883945996) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108257235077) (lf 117656804573236) (lf 117108257235077) (lf 117108257235077)) (node (lf 91880723694654925561987088) (lf 981886979388424232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843434569) (lf 963880277192015936) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 7010483406417541988374) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 126450682822667) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155454634) (lf 819749696624312364) (lf 104466155454634) (lf 104466155454634)) (node (lf 1108007568553853078) (lf 109959216627784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309861) (lf 127553684439066) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 909828291610361904) (lf 79791760605864921497911300)) (node (lf 29139809902597) (lf 900803494800850968) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412634141899923931268) (lf 1035937872303685684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 828759097586614280) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436088337) (lf 85766202163211) (lf 8560226106682844512324) (lf 5436088337)) (node (lf 1417261) (lf 1035913683047809052) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 100063074844726) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929839) (lf 8560145011103226118156) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615582834835) (lf 9329049652) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 1026930672914726952) (lf 12550824099) (lf 12550824099)) (node (lf 114912791167120) (lf 963886874261880896) (lf 114912791167120) (lf 114912791167120)) (node (lf 135255903944894) (lf 1044936278686892054) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 87971467575436) (lf 116557293027412) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564735) (lf 94565516705836) (lf 1564735) (lf 1564735)) (node (lf 122060489244874) (lf 1026932873280389196) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211569) (lf 8191210140623480274976) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 111061412429856) (lf 286725)) (node (lf 4228128799) (lf 117656804786262) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 900814491527741484) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 963886876543598676) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7379382255801213173892) (lf 3424615) (lf 1071957878195994672) (lf 7379382255801213173892)) (node (lf 88255274378863047984037892) (lf 918817894384107544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 963882476215304244) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 891813890416492552) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 85769423388683) (lf 8560199086184591867974) (lf 14026940557)) (node (lf 24741897609229) (lf 954848890963263516) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 954863184077553718) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143398363182) (lf 8560181039900245147660) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6715326495144419672198) (lf 100064618348598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557072917) (lf 963882476215304232) (lf 3557072917) (lf 3557072917)) (node (lf 5704933443) (lf 1053958868151468096) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 7453376400973216923670) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3227973) (lf 1044936279626416164) (lf 1204363)) (node (lf 14966579351) (lf 9060679792) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 94566053969964) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818464) (lf 1053959968602800214) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 127555160834096) (lf 81000833945388945089052676)) (node (lf 88859811120682653817520134) (lf 85768349745180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 981902372551442484) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 114358336749576) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 94567328546860) (lf 130857453863016) (lf 12013707411)) (node (lf 4228259887) (lf 94562295316520) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 1035930175722225722) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792661942320) (lf 90169885884436) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 88520954929289) (lf 102262098051083) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107859607) (lf 7516979240) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 125351037239360) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 87971265249306) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 88521223381137) (lf 819738698689445912) (lf 88521223381137) (lf 88521223381137)) (node (lf 46734412161093) (lf 918836583665713204) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 126451891175526) (lf 15504007331) (lf 15504007331))) (node (node (lf 253963) (lf 3383707) (lf 999910180299456586) (lf 253963)) (node (lf 57727112241161) (lf 954848888547082268) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 7516979252) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 7674539165976971395084) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801155093) (lf 102258474123275) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 126450682724392) (lf 16040452263) (lf 16040452263)) (node (lf 14027448519) (lf 8634040099078023069754) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 8560226080294565445652) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897477251082) (lf 117657073008704) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416630936) (lf 981879282806980652) (lf 12416630936) (lf 12416630936)) (node (lf 65426780905495) (lf 8043699260418551283784) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490073) (lf 104463939911706) (lf 3490073) (lf 3490073)))) (node (node (node (lf 319495) (lf 3490139) (lf 104465013653546) (lf 319495)) (node (lf 15235080355) (lf 837753097870065688) (lf 15235080355) (lf 15235080355)) (node (lf 125907840344261) (lf 125351036977204) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044961022799544484) (lf 6125057697579801018376) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1695903) (lf 83571944194072) (lf 111063425695806) (lf 1695903)) (node (lf 129204227498147) (lf 8412553052910864777244) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979639883) (lf 8486340043499488362550) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411962027) (lf 8781442889593360089100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 954848892909928580) (lf 6442876935) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318457409680) (lf 109955995140136) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750395921) (lf 109958679560256) (lf 53331750395921) (lf 53331750395921)) (node (lf 25233924200) (lf 7305658333195195957270) (lf 25233924200) (lf 25233924200))) (node (node (lf 2214830107) (lf 9060614208) (lf 2214830107) (lf 2214830107)) (node (lf 532539) (lf 837764096207568940) (lf 532539) (lf 532539)) (node (lf 52232909840411) (lf 1035937873511891016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 828759099197227040) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 6494001601647080685604) (lf 286739)) (node (lf 6375596059) (lf 119854284357643) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 918828890037256236) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001951) (lf 1026937270790029396) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1138699) (lf 3441003) (lf 8781505959779352690736) (lf 1138699)) (node (lf 94569074278532) (lf 954846691940007960) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768226848774) (lf 1035940071326974004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 999900281473581064) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879587985) (lf 100059182333963) (lf 122059079008326) (lf 11879587985)) (node (lf 97318390292645) (lf 963856090218020892) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 981884781841825846) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 114358605185036) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7896026205551422750854) (lf 102258876825607) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 112158239719464) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151123) (lf 117654187327552) (lf 5839151123) (lf 5839151123)) (node (lf 3514795) (lf 111060741341206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3260743) (lf 108862657576996) (lf 1597587)) (node (lf 35736342749209) (lf 702645111196188696) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161584323) (lf 918834384642424884) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 1026940569324912730) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479126669) (lf 3506547) (lf 1044939579503476798) (lf 112710479126669)) (node (lf 127005875298467) (lf 774704901304713244) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874311) (lf 1053959967663112244) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 130851011411976) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 94567060209708) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 1026915279751708712) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 7527172404258653405242) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 96766955749396) (lf 974899) (lf 974899))) (node (node (lf 101715631349909) (lf 109955995140107) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841239) (lf 125352379449384) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 8053850176) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 6494019610548032061466) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 114360350015526) (lf 11074084997)) (node (lf 88521290481808) (lf 918817891967991832) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042086981) (lf 102261024309300) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 828743704423596040) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 9060483083) (lf 1044949475108126800) (lf 1187979)) (node (lf 57727649128457) (lf 1026906483658752028) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 125351842578484) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 7305631306099873546252) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83417800140907063963435012) (lf 4295393291) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 100059853537320) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966972619) (lf 8486529196882861523002) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 6272586621870053474326) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 9060483136) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 1053936877918650412) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 918844283200045128) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277083) (lf 108861986488346) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3408225) (lf 8560181056392919564330) (lf 1368199)) (node (lf 1351717) (lf 981868287690801176) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 8053588020) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 8560027915313891016712) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1140957193) (lf 85765396856839) (lf 7674737355146901635140) (lf 1140957193)) (node (lf 129205167055019) (lf 900805692213428252) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 954863182198341686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 909828289194442764) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 30238650343447) (lf 125351036878859) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 119852807749672) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 981896874993221696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1958111) (lf 7305703369191469744150) (lf 1958111) (lf 1958111))) (node (node (lf 2214830101) (lf 8053587979) (lf 2214830101) (lf 2214830101)) (node (lf 532533) (lf 954857684640202796) (lf 532533) (lf 532533)) (node (lf 1558297154224209946) (lf 954875278705459276) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162411) (lf 891813892027105312) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 8560036937906308562980) (lf 1106053)) (node (lf 10805829787) (lf 128651921014880) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 963864885774172204) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245099679) (lf 1053958869091172436) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 614411) (lf 3309935) (lf 7674737344151785357360) (lf 614411)) (node (lf 1026915284114751620) (lf 83570400690200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 963886874261880884) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 7305793433487435923464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 9328656424) (lf 8560226109981379395658) (lf 1204243)) (node (lf 792728653582860428) (lf 85769960816668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920104460) (lf 100063612108854) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040911023) (lf 828744804740546580) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143619768329) (lf 900822189384204346) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 116556286296104) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 117655261069376) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 122055857782806) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3457353) (lf 7305703377987562766374) (lf 872488965)) (node (lf 53328528777241) (lf 83567179005976) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235342531) (lf 100062001020980) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 1035953265466703968) (lf 7181459523) (lf 7181459523))) (node (node (lf 112711552835717) (lf 3424633) (lf 13154844740) (lf 112711552835717)) (node (lf 1035927981061849222) (lf 8412490002516081475612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1026940568519524404) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 7305586270103599759372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1220629) (lf 981879282806915083) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 4295393320) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 8043699252721969889338) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 7305793440084505690132) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 720660063086346376) (lf 112159514787904) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135801968320663) (lf 8053981224) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295908548) (lf 1053968763756265536) (lf 14295908548) (lf 14295908548)) (node (lf 3277077) (lf 93468823470106) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 7305703380186586021930) (lf 13221601413)) (node (lf 2885984291) (lf 83569326587928) (lf 2885984291) (lf 2885984291)) (node (lf 97926681079912863791333380) (lf 102262098051124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 82472499068936) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695889) (lf 819738704125280280) (lf 15973417070) (lf 1695889)) (node (lf 10920940892388331913224) (lf 85769960456220) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 936859236700815496) (lf 126451891093556) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638233288) (lf 828753600296828940) (lf 15638233288) (lf 15638233288))) (node (node (lf 117108525670547) (lf 112155286732811) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 918836583665713192) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 102262635364410) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023639) (lf 84672461881366) (lf 2023639) (lf 2023639))) (node (node (lf 6862900449933387776138) (lf 125351036977163) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 819749694476828716) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917328870719638) (lf 963880278936961096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244321) (lf 8560199061995336056858) (lf 3244321) (lf 3244321)))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 127554758180906) (lf 40134926082057)) (node (lf 55528894275619) (lf 83570400428056) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 981894675969933364) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 91268592222216) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 837755301926486044) (lf 8781541999571487998020) (lf 3288473609)) (node (lf 8633913991695816810634) (lf 981870486714056732) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 1026920777310011446) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1071957875780075532) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 128649974415371) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 128649974513704) (lf 12550856883) (lf 12550856883)) (node (lf 114912791199944) (lf 1053954470104891456) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577847487) (lf 909828289865531414) (lf 16577847487) (lf 16577847487))) (node (node (lf 88521223348365) (lf 1053954470104891403) (lf 88521223348365) (lf 88521223348365)) (node (lf 434205) (lf 1026915279751872556) (lf 434205) (lf 434205)) (node (lf 122610245066907) (lf 112158239883340) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 1044936279357980704) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 7305703376888051138596) (lf 1597573)) (node (lf 10671579287) (lf 1053967664244621323) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 1026915279752134700) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967038111) (lf 8486484176279750525014) (lf 14967038111) (lf 14967038111))) (node (node (lf 1663115) (lf 3441009) (lf 8560199074089963962416) (lf 1663115)) (node (lf 56628540153895) (lf 774704900767809564) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1035944469373550644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 7674737322161552801800) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3422740499) (lf 9060679720) (lf 127557308317776) (lf 3422740499)) (node (lf 96768634421388) (lf 1035913683719208988) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082829) (lf 963872580610555962) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 828750302298767380) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261025489527668744) (lf 954865384912748602) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107957927) (lf 119854284357672) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 1035947767908483136) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 6272613645666841002010) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 12349390886) (lf 1409392645)) (node (lf 53330676293649) (lf 83570937102360) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 100063074762804) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1035953266137808996) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 1044943977549987910) (lf 7527046280383705464964)) (node (lf 22542605918217) (lf 837755296490618908) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532530700077006856) (lf 119854821228596) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500738633) (lf 6272586616372495335436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46732801122323) (lf 100064618266676) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 117653515960360) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 8634031091878768312378) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 7674737328758622568468) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635262088) (lf 116557561364544) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076626847213796245654) (lf 900814488306352172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295793812) (lf 128650914381888) (lf 14295793812) (lf 14295793812)) (node (lf 3227927) (lf 96767358402586) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 891813892698193962) (lf 7231862348606289805445)) (node (lf 12013838499) (lf 83570400329752) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 116553870213172) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 828747002958528520) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302663) (lf 900803497418096664) (lf 7453376422963449479230) (lf 1302663)) (node (lf 96218878664867) (lf 819740902141902876) (lf 96218878664867) (lf 96218878664867)) (node (lf 1663051) (lf 837769590544482358) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 8560054939110678544396) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117108525670533) (lf 117653515960331) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494582086001678942224) (lf 102261024309288) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192783) (lf 981894675969933376) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577650871) (lf 87970996813846) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618172539877081226) (lf 126453166161984) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454618) (lf 8633895976193365557292) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798001593970114710) (lf 8486529204579442917448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162407) (lf 90170691190816) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869319544422404) (lf 3506533) (lf 936849889374634032) (lf 79791760605869319544422404)) (node (lf 55528894308389) (lf 900803495874592792) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 1053952271081603124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 96766150443016) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5436219409) (lf 918820090991050763) (lf 122058944790596) (lf 5436219409)) (node (lf 26941055131685) (lf 1053928081825726492) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 100063611715638) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897103) (lf 107761535320076) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 118207768879251) (lf 9060679732) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 1035937872303685672) (lf 12550824083) (lf 12550824083)) (node (lf 114912656949392) (lf 981901273039798336) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162371) (lf 104463671476246) (lf 3162371) (lf 3162371))) (node (node (lf 86321998758028) (lf 116557293158484) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356244535) (lf 94566053576748) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489244826) (lf 1035940071998275660) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244337) (lf 107762877497376) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 114359947362336) (lf 548869)) (node (lf 6375612447) (lf 119855827910746) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 7822338316140471222316) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034767) (lf 981901275053113428) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 900799099506311300) (lf 3457383) (lf 7305766433879904206896) (lf 900799099506311300)) (node (lf 88255274414894044026257412) (lf 918817894920978456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 981896874993221684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 909828288926007304) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715081) (lf 9060122664) (lf 8781560015069509140550) (lf 10805715081)) (node (lf 3288703013) (lf 8043744272225569259548) (lf 3288703013) (lf 3288703013)) (node (lf 8634058124478159274122) (lf 963870382258569270) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503516619794991923246) (lf 8781541968785162420236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7895918115861830975622) (lf 100059853537291) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1387137825643986964) (lf 981896874993221672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5704933395) (lf 116555749425216) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3162439) (lf 7305766427282834440228) (lf 1335435)) (node (lf 14966841503) (lf 702645107438092312) (lf 14966841503) (lf 14966841503)) (node (lf 97322144410151951708749891) (lf 837769590141796404) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 193520556703776) (lf 117655798153302) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 130853695766576) (lf 81000834017446539126980612)) (node (lf 88859811120685952419553286) (lf 1053928081825529884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 117654187327540) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 8560226073697495678984) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 900814488306286632) (lf 7449485359) (lf 7449485359)) (node (lf 114362968260748) (lf 1053944574500143162) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657386792259289136) (lf 7674593213570546450452) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 101715631349911) (lf 102263910432826) (lf 101715631349911) (lf 101715631349911)) (node (lf 135802102669479) (lf 8053850152) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 126450683084864) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 7305649328194964455450) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 7674737338654227218470) (lf 4630814725)) (node (lf 725166411895472272) (lf 837753097467363352) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 55530505183301) (lf 954865381221548084) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 128650914431082) (lf 15772442819) (lf 15772442819))) (node (node (lf 385035) (lf 83571943604235) (lf 1044946176573243466) (lf 385035)) (node (lf 26940786647049) (lf 963856087936040988) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 8053850164) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 84671790792716) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46731190509573) (lf 102263909990452) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040583343) (lf 128649974415400) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 963872582892437562) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 127553281785876) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 119855827861568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416630936) (lf 94564442865708) (lf 12416630936) (lf 12416630936)) (node (lf 12618104422856248672326) (lf 918844281589432392) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162395) (lf 7305793443383040573466) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3277151) (lf 7453376411968333201450) (lf 581639)) (node (lf 12013887651) (lf 900803493190172696) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342661) (lf 126450682822708) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909249589412) (lf 6493992579054663139336) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695919) (lf 83571944325144) (lf 114361960628286) (lf 1695919)) (node (lf 129205167038635) (lf 8633913981795782049820) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979607107) (lf 837769593765707830) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 855785093665898508) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 954848893111279748) (lf 9060483124) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11879694480) (lf 112155286831144) (lf 11879694480) (lf 11879694480)) (node (lf 62128917192777) (lf 109959216431168) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023663) (lf 828755799991205910) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 7516717067) (lf 15944730714125) (lf 15944730714125)) (node (lf 483381) (lf 837764096744439852) (lf 483381) (lf 483381)) (node (lf 50033349713947) (lf 109959216758856) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424553) (lf 7305703374689027883040) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548883) (lf 3309885) (lf 828753601907441700) (lf 548883)) (node (lf 4228112407) (lf 125353386082400) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 954857686519414828) (lf 12819325087) (lf 12819325087)) (node (lf 12913148743045081579550) (lf 1026937271326900308) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 106507) (lf 3457387) (lf 7305793455477668479024) (lf 106507)) (node (lf 125355869642914) (lf 8634058094784834912280) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768159698950) (lf 1053954470104891444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1044936277747367944) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14027071633) (lf 4295294983) (lf 127556637229126) (lf 14027071633)) (node (lf 97318390292621) (lf 981870488190664732) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 981884782378696758) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 8781587004781436207116) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 102263641604154) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 116554675683368) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107586579) (lf 1026938369496236096) (lf 6107586579) (lf 6107586579)) (node (lf 3547567) (lf 8560199059796312801302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3293511) (lf 114360215797796) (lf 1597603)) (node (lf 53328528793625) (lf 8486204919017992585240) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235326147) (lf 954863182198259764) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 1053962167089184858) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552868493) (lf 3252619) (lf 891820490707484740) (lf 112711552868493)) (node (lf 127005875364007) (lf 6862963500321660567580) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 117655261069364) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243913) (lf 828743704692031500) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013756563) (lf 94562295316491) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 94565516541992) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 900822187572265018) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 12349243412) (lf 811091) (lf 811091))) (node (node (lf 101715094446217) (lf 112155286831111) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 126451354222632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531270608053633044) (lf 1053967664244621376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 828755800259641370) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 122056931524646) (lf 13221568645)) (node (lf 88521156264080) (lf 954846689523826712) (lf 88521156264080) (lf 88521156264080)) (node (lf 55530505150469) (lf 1026922976333217844) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731139264581) (lf 81372987424776) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1187975) (lf 83566373568519) (lf 1071971072872398928) (lf 1187975)) (node (lf 10920940892388331929636) (lf 1035913683047710748) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128106595131529) (lf 125352379449396) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638249700) (lf 87970325725196) (lf 15638249700) (lf 15638249700))) (node (node (lf 83418980732527781374738436) (lf 9328656436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 963870381587218472) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714443) (lf 1026922977138868282) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 828747003898052630) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 9328918592) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341803) (lf 94565516607532) (lf 4228341803) (lf 4228341803)) (node (lf 122609976631447) (lf 954873079682203720) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326235) (lf 8560181047596826542106) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1630343) (lf 3440993) (lf 111062083518506) (lf 1630343)) (node (lf 29139809902627) (lf 83569326686232) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377247941) (lf 918844280247222324) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 6494001586253917896712) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731789) (lf 85770967089180) (lf 108864805060676) (lf 2214731789)) (node (lf 129205167022243) (lf 918820090991345692) (lf 129205167022243) (lf 129205167022243)) (node (lf 113813212455107) (lf 963870381587300406) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857655943338) (lf 936849886958714892) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 47832447000599) (lf 125353654517812) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 6442975272) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 112156629106752) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958079) (lf 96767089967126) (lf 1958079) (lf 1958079))) (node (node (lf 2214830093) (lf 9329115200) (lf 2214830093) (lf 2214830093)) (node (lf 532525) (lf 963864884029161516) (lf 532525) (lf 532525)) (node (lf 1558295504352788506) (lf 954875279242330188) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 909828290536620064) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 7305676355290286866468) (lf 1138821)) (node (lf 10805829783) (lf 128649974775819) (lf 10805829783) (lf 10805829783)) (node (lf 4362592289) (lf 981879283209945132) (lf 4362592289) (lf 4362592289)) (node (lf 14967070927) (lf 116556286525524) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155211) (lf 3342703) (lf 108863462883376) (lf 1155211)) (node (lf 125355869642884) (lf 8634103130781108699160) (lf 125355869642884) (lf 125355869642884)) (node (lf 127008023044291) (lf 981901273039798324) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 7674728314962298044424) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 112159246352424) (lf 127556905664586) (lf 1543675923)) (node (lf 96768634470564) (lf 8486529180390187106332) (lf 96768634470564) (lf 96768634470564)) (node (lf 1495237412451287052) (lf 900822184887844922) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1076488969238724782) (lf 8559964871516177481748) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143619751945) (lf 918836583665713163) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 1053959967663112232) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14295916691) (lf 117655797940288) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 127553416003606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 96768163708966) (lf 1409359877)) (node (lf 53330676293661) (lf 900803493189976088) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 1026920777309929524) (lf 14161633475) (lf 14161633475)) (node (lf 7181459491) (lf 126451891093600) (lf 7181459491) (lf 7181459491))) (node (node (lf 112711552966797) (lf 3449251) (lf 1044942878038360132) (lf 112711552966797)) (node (lf 1035927981531652230) (lf 774704905331245084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 1035947767908483124) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 7453160222693544607756) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29138736029715) (lf 1053936877918584843) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 109955995041832) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 8486421110491804434490) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278484) (lf 116553870213127) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010591510958326464662) (lf 819749693805723692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295908500) (lf 126451354222656) (lf 14295908500) (lf 14295908500)) (node (lf 3293461) (lf 8560054946807259938842) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 96768432144426) (lf 11074183301)) (node (lf 2886000675) (lf 1026904284635496472) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342723) (lf 102262634922036) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727093284) (lf 8191029983444245594120) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302667) (lf 83567178874887) (lf 1044957171689521246) (lf 1302667)) (node (lf 1400875) (lf 819740898383806492) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 128650377510964) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 828755799320117260) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657349) (lf 116557292929076) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446953) (lf 954865381221548072) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 918844280247222336) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 8559982887014198624278) (lf 2023607) (lf 2023607))) (node (node (lf 8043492070650799079562) (lf 125353654517824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 7379517379178834346028) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568553951382) (lf 981894677446475848) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277089) (lf 114359544709146) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79790579942186610048679940) (lf 3391845) (lf 130853293113386) (lf 79790579942186610048679940)) (node (lf 29140078370853) (lf 83570937298968) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 109957605818420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427854647335) (lf 8560036922513145774088) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5435957257) (lf 85766202163207) (lf 7674755369545411149892) (lf 5435957257)) (node (lf 8633913990596238000266) (lf 85768349941788) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 1035927976698970166) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 7305766414088694906892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279848181766) (lf 7516618759) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 7516717096) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 112157702848576) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577716415) (lf 12349259798) (lf 16577716415) (lf 16577716415))) (node (node (lf 720662262378037388) (lf 112159246647372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 368669) (lf 1035922479140831276) (lf 368669) (lf 368669)) (node (lf 122610245001371) (lf 8486529206778466173004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326251) (lf 7305766425083811184672) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3457347) (lf 96768029491236) (lf 1204359)) (node (lf 12819095707) (lf 125351842578443) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 94566053838892) (lf 1597507) (lf 1597507)) (node (lf 1004422578034032798) (lf 981902374027870294) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1155085) (lf 3457393) (lf 114361021104176) (lf 1155085)) (node (lf 56628540203047) (lf 85765396955164) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1053958868151468084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 108860778528776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570224147) (lf 94561490010119) (lf 130855843250256) (lf 5570224147)) (node (lf 1433647) (lf 85769960947740) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 981886979388473402) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 7305631310497920057364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88520954929301) (lf 963872584167505978) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957911) (lf 119854821228584) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 1053962166686400576) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 828750302701420570) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 1044936279760633894) (lf 2483134469)) (node (lf 87045020344130017658339344) (lf 774702702281457688) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530236715075) (lf 100063611633716) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 1035953266674679908) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 1071965575314260038) (lf 7527046286980775231620)) (node (lf 57727112241189) (lf 85766202359836) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 125351037239348) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738601) (lf 828747003226963980) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 29139004497941) (lf 100059182432267) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 119852807651368) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 954865383100809274) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 108861583835156) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 117653516058631) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 918828887084269612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 8053981248) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 936849887898239002) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3391835) (lf 12349423658) (lf 1105927)) (node (lf 15235063971) (lf 83570937200664) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 117653516058676) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 84671522357256) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433735) (lf 954846692946640920) (lf 7674737351848366751806) (lf 1433735)) (node (lf 102816082665643) (lf 837755296893321244) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829040083011) (lf 7527109351664846848054) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630363545429098538) (lf 7305703363693911605260) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 702645114753925252) (lf 119855827861556) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 91882494649641645491191824) (lf 1035930175722176552) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750395977) (lf 109957605818432) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161192) (lf 8560009908611962896406) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1286173) (lf 128649974513671) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 837764092986343468) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794139) (lf 1026930673720262728) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 828753601639006240) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110511187370117) (lf 3539301) (lf 12349472816) (lf 110511187370117)) (node (lf 55528894341157) (lf 918817893310365720) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 109958679560244) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608643271) (lf 8560081958509419560968) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9731940489) (lf 954848888546885643) (lf 130855037943876) (lf 9731940489)) (node (lf 3288703019) (lf 85769423683612) (lf 3288703019) (lf 3288703019)) (node (lf 8043708269824413548682) (lf 7822338321638029361206) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897071) (lf 8781532961585907662860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615985504407) (lf 8053489675) (lf 100615985504407) (lf 100615985504407)) (node (lf 837769598262853778) (lf 109958679560232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728595) (lf 116554675683392) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 8560145016600784257046) (lf 3187075) (lf 3187075))) (node (node (lf 87971467526284) (lf 116555749425163) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356211743) (lf 8043681230626878980140) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060489179290) (lf 1035940072535146572) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309873) (lf 108862389141536) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155659) (lf 3359031) (lf 127554087092256) (lf 155659)) (node (lf 2080595991) (lf 1026940568519524363) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 8043699245025388494892) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034719) (lf 1053958868151566420) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 900803497552822404) (lf 3359083) (lf 104465416306736) (lf 900803497552822404)) (node (lf 125905692565667) (lf 8486457120597125791768) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 112156629106740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 936849886690279432) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456905) (lf 3489988619) (lf 114362497499206) (lf 11879456905)) (node (lf 26941055082509) (lf 8412679153700431380508) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 963870383332311094) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 111060070252556) (lf 16040943847) (lf 16040943847))) (node (node (lf 7896026202252887867526) (lf 100064618610742) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 1035940071326973992) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 116556286296128) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 108861718052886) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3211591) (lf 104464611000356) (lf 1597579)) (node (lf 1318945) (lf 702645108243398680) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 100059853537332) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1026940568519573594) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136398098442) (lf 3424627) (lf 909831590682116158) (lf 81000834017453136398098442)) (node (lf 88859811120685952352403462) (lf 85769423487004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1026938369496236084) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 122054918258696) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 837764092583575563) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 963864884028997672) (lf 3154468903) (lf 3154468903)) (node (lf 112713499443340) (lf 102262098100282) (lf 112713499443340) (lf 112713499443340)) (node (lf 974947) (lf 828755799856988180) (lf 974947) (lf 974947))) (node (node (lf 101715094462601) (lf 109955995140103) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 1035953265466703912) (lf 135802102669463) (lf 135802102669463)) (node (lf 186922681647172) (lf 128649974775872) (lf 186922681647172) (lf 186922681647172)) (node (lf 3244303) (lf 6272640667264605274138) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 108862791794726) (lf 9463472261)) (node (lf 88521290514584) (lf 83567179104280) (lf 88521290514584) (lf 88521290514584)) (node (lf 42336097181701) (lf 963872580610506804) (lf 42336097181701) (lf 42336097181701)) (node (lf 15772442787) (lf 828739306377019400) (lf 15772442787) (lf 15772442787))) (node (node (lf 647215) (lf 9060220939) (lf 13960151120) (lf 647215)) (node (lf 57727649128485) (lf 981870486713958428) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 1035953265466703924) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 8559982881516640485388) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801187861) (lf 4295393287) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 7516618792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730831) (lf 981886979791339578) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 130851816718356) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008792731) (lf 119852807749643) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416630936) (lf 1026915279751774252) (lf 12416630936) (lf 12416630936)) (node (lf 12618104422856248672278) (lf 8412634141893413404744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195163) (lf 7453376403172240179226) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3318163) (lf 7674737340853250474026) (lf 1122439)) (node (lf 15235113123) (lf 918817891968090136) (lf 15235113123) (lf 15235113123)) (node (lf 125908377215173) (lf 128649974513716) (lf 125908377215173) (lf 125908377215173)) (node (lf 127558718357668) (lf 828752500516749320) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 7600842271574581133446) (lf 83571944390680) (lf 127556100358206) (lf 7600842271574581133446)) (node (lf 102816082649251) (lf 837755300114546716) (lf 102816082649251) (lf 102816082649251)) (node (lf 99739700883462732043010058) (lf 900819985864589366) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 882806691430170636) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1237015) (lf 9328918580) (lf 1237015) (lf 1237015)) (node (lf 11879678096) (lf 116553870213160) (lf 11879678096) (lf 11879678096)) (node (lf 53331750363153) (lf 954875276826345536) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023647) (lf 93468555034646) (lf 2023647) (lf 2023647))) (node (node (lf 1946378261) (lf 9329049664) (lf 1946378261) (lf 1946378261)) (node (lf 483373) (lf 900814488306450476) (lf 483373) (lf 483373)) (node (lf 1558297154224275530) (lf 8486457149184428113996) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457321) (lf 96767761055776) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548899) (lf 3211583) (lf 7305658340891777351716) (lf 548899)) (node (lf 6375596055) (lf 125351037239307) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 8043744281021662281772) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099727) (lf 1035944470044786772) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 221195) (lf 3506539) (lf 107763951239216) (lf 221195)) (node (lf 1026915284114751620) (lf 981868289704280088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497987) (lf 112157702848564) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726941351) (lf 1071957875511640072) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 9060220968) (lf 130855172161606) (lf 14027202705)) (node (lf 95119232770189) (lf 1035913683048071196) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 100063611977782) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 127552744914956) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143619768341) (lf 102258876825611) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437260579116744491030) (lf 1035944469373550632) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430150867) (lf 1035945568885194816) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 114359276273686) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 127554355527716) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 702645112806801432) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 963870381587218484) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 1053962167626055770) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293049477) (lf 3375481) (lf 909834889216999492) (lf 95118293049477)) (node (lf 819750800901554310) (lf 774704902110019612) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 117655797940276) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243881) (lf 81373255860236) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 94566053412904) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 7822338323837052616762) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1044936278552674324) (lf 811059) (lf 811059))) (node (node (lf 101715631349897) (lf 112159246352448) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015642742935) (lf 126451891093544) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922681532436) (lf 125351842578496) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195157) (lf 7305676349792728727578) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 127554489745446) (lf 10000375941)) (node (lf 1335331) (lf 963853888912785432) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 1035930175722176564) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603338648727339076) (lf 6124994647185017716744) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302673) (lf 83571943833624) (lf 14899675230) (lf 1302673)) (node (lf 10920940888539839889416) (lf 1053928081825628188) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128107132035209) (lf 1053968763756265524) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 8781370831999322030092) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657363) (lf 109960223064116) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 102258876825640) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 1035930176393625658) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 7010456384819777716246) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073885339) (lf 125351036977159) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 94566053478444) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 954873080219074632) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 8781541976481743814682) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8560199070791429079082) (lf 1122313)) (node (lf 55528088969251) (lf 1026904284635594776) (lf 55528088969251) (lf 55528088969251)) (node (lf 117111747289221) (lf 954873077803057204) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 828753600028393480) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 85765396856843) (lf 8191246189211708604484) (lf 5435957261)) (node (lf 6862972516324592599178) (lf 954848888547180572) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 981884780365217846) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 12349177868) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 84022336846697872777953286) (lf 126450682724363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 125351036977192) (lf 3691405347) (lf 3691405347)) (node (lf 114912858317001) (lf 1026932871938015296) (lf 114912858317001) (lf 114912858317001)) (node (lf 1827007) (lf 8560081966206000955414) (lf 1827007) (lf 1827007))) (node (node (lf 88521223397517) (lf 981896874993221643) (lf 88521223397517) (lf 88521223397517)) (node (lf 532509) (lf 981879282807078956) (lf 532509) (lf 532509)) (node (lf 12765570287405265141786) (lf 981896875395989580) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244331) (lf 936849888300892192) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 8560054952304818077732) (lf 1204357)) (node (lf 12819112095) (lf 9060614240) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 981879284283686956) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 981902372954128470) (lf 14967070879) (lf 14967070879))) (node (node (lf 1269899) (lf 3375473) (lf 8560181059691454447664) (lf 1269899)) (node (lf 1368103) (lf 1053925883742339096) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 116554675683380) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 107761266884616) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 9060483112) (lf 130855440597066) (lf 1812111379)) (node (lf 96768634470540) (lf 1026906484464451612) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495239061920055308) (lf 918836583665762362) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856913489) (lf 828747003763834900) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261021641035644936) (lf 918836587893719098) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503480342) (lf 117655261069352) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698602707) (lf 119853210615872) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 130851950936086) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 8560081975002093977638) (lf 2483101701)) (node (lf 53328528744465) (lf 918817891967893528) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235375299) (lf 1035927976698888244) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 128650914381920) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 936857586492899398) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 774704905868115996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1053962166686400564) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 82472767504396) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46730922074131) (lf 94565516541963) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 112155286732840) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 918836586081779770) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 107762072190996) (lf 2023635) (lf 2023635))) (node (node (lf 828746454143238280) (lf 116557292929088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 837764092583641132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112082825364) (lf 126451891093568) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162391) (lf 828759098794573850) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 8560081977201117233194) (lf 13221666949)) (node (lf 11208532131) (lf 1035911484024455192) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 109955995140148) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108474425541) (lf 8559964864919107715080) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1433739) (lf 83571943931928) (lf 1071984267011932264) (lf 1433739)) (node (lf 90067113590792198824411146) (lf 819740900531290140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249747592) (lf 128650914381876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 61030076801099) (lf 7305676342096147333132) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 117108525703317) (lf 116553870114827) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695639569) (lf 963872580610506792) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412361) (lf 954873077803057216) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 828750302432985110) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618172539944263818) (lf 126452897726528) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 8043600165833586163756) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108003719927611542) (lf 1026930672914923592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195173) (lf 122056126218266) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 891813893100847152) (lf 79791760533807327459983364)) (node (lf 55528357437477) (lf 7527172385566955733016) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 1026930672914726964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 828755799051681800) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288604689) (lf 85770967187484) (lf 114362363281476) (lf 3288604689)) (node (lf 8633913991695749628042) (lf 1026906483658850332) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 1053942375476887606) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929871) (lf 7453340366678639755276) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517546408279781031942) (lf 7516618763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 8053588008) (lf 12282388627) (lf 12282388627)) (node (lf 114912791199888) (lf 112158239719488) (lf 114912791199888) (lf 114912791199888)) (node (lf 16040845503) (lf 999900282413105174) (lf 16040845503) (lf 16040845503))) (node (node (lf 87971467575444) (lf 112159515148364) (lf 87971467575444) (lf 87971467575444)) (node (lf 11658630516849915559964) (lf 1053936877918748716) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 120410684874907) (lf 1026932872743518284) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178801) (lf 104464342564896) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8560081973902582349860) (lf 1335431)) (node (lf 14966579355) (lf 126452897808486) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1026915280557473836) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 981902374564741206) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217805837) (lf 3482023) (lf 8781587024572645507120) (lf 42334217805837)) (node (lf 88858040197222780681601030) (lf 85766202261532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 116555749425204) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 8560181037701221892104) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 94567060111404) (lf 127558247841886) (lf 10134659219)) (node (lf 3288719403) (lf 94561490010152) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 102261024358458) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138960) (lf 87970862596116) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 84122774184073) (lf 981886979388424203) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 125351037239336) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 119854284357696) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 7010483408616565243930) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 1071957877524906022) (lf 4630618117)) (node (lf 87046200935750735069642768) (lf 774702703086764056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505150531) (lf 102258876825652) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772475619) (lf 1053967664647323748) (lf 15772475619) (lf 15772475619))) (node (node (lf 139275) (lf 3219847) (lf 936859785516154954) (lf 139275)) (node (lf 26940786663433) (lf 900805692213329948) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 126450683084852) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 7305604284502109274124) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46731190542357) (lf 100064886702132) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 6442876968) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 954865383637680186) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 8781541973183208931348) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 117656804573248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 954857684640104492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 7822338331533634011208) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 12349292570) (lf 3293463) (lf 3293463)))) (node (node (node (lf 73735) (lf 3440987) (lf 1044936280029069354) (lf 73735)) (node (lf 11476983971) (lf 819738699360550936) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 119852807749684) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558718603460) (lf 828750301493461000) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1695879) (lf 963853892201398296) (lf 108864402407486) (lf 1695879)) (node (lf 129204361732267) (lf 7822257242551085383708) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 7822257256844736544822) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 96766418878476) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 954848893111279762) (lf 119852807651339) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879694508) (lf 1053944574500093992) (lf 11879694508) (lf 11879694508)) (node (lf 62127843418185) (lf 1026930672914726976) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161192) (lf 828752501456273430) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143888236565) (lf 128651921014848) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816283967642) (lf 7379535393577343860780) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909905995) (lf 1026930674257133640) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 828755800662294560) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187435657) (lf 3359079) (lf 999900284157935664) (lf 110511187435657)) (node (lf 55528357404677) (lf 8486421091800106762264) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630279) (lf 109959216431156) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 855785093397463048) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10805715085) (lf 1053928081825431563) (lf 7674755370644922777670) (lf 10805715085)) (node (lf 26941055131661) (lf 85769960554524) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 918834387595395126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833839) (lf 7674737324360576057356) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 118209782161559) (lf 9329115188) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187621) (lf 109959216431144) (lf 3557187621) (lf 3557187621)) (node (lf 5839167571) (lf 1026937269984591936) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 117656804655190) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893935505438) (lf 900814489917128748) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410617757850) (lf 1053954471044661324) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375413) (lf 8191246169420499304480) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p35568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74a0ecc09703b11276036849c893f01b424f449980da12628b1c42f22c5453e025914ea2af04248ab512b80d644aa92ac7d30479494e31d8438a407480c03a525185f20a2a927c08f022e077c0df524d8c8a00ba3fcc70f068d1fde07987f68fdb1fe43f644a180da1282408c7bb1021492e2cb85fe902b219c40a400b841a002a41cc817107149260258dfc8103012404047c5917a1f12923c115031e05ba91ec097043e48f2922c27b227d490e12b8290851f095c14752418926175a91fc067009602123d4c3e715b903263d480c8a2b3012c8ac523d821e48ee2a280e6a3d347a40524081833e02023d9c8910f6548e6412878ea46f1f1c41352359bf61a7a912c4232449472619391c8906b22fc41a523381320ccc0734501813614028f7c0c923de05c2282c09b0a0948c6035833501cd48be1c5800aa45b034c1b2522b80660292914c7930fdd2116422856a8f5b1eb4064522780be064c0b852258db213aa8fac3fb0479452630f91488f471e8c06442f385e60a82452c8c1114a1cca8e9c05f057600dc03a47e1832603c415f83210017017c8fa88670fc20a7c005800323a547d602f87950f7e47d2409c8911025475e00880c923ae1dfa8ecc09923b1208e4568822a447096418b482f902e20ba8f4d1e901914886028830f243f096414547a58f4a03228a4c0c90ada45243d15203a40608f28f2c25723c9487602f80eb014201dc90dc7930f3548662c386030bd146fe03591bea42f16042d342d781220b5a908c2cd0fce22da692d2111a491fce1f283eb1a491e8642488170f411e7e3f988670f3d2b961f28ae4a3ff0254080831123fd485619a82ae8fcf227c3f351b58b0246d23c5c78b10a546fe19a91bea42715ec311521187ca319a42ec8c110b9483e311857b0ec122ce45a88b28f571eac064484d91822132906c6a5227d07ce07f81f2a41704140d18080a413151c07347db81fa1f6a903c2570515470e06780d52385481616c80c923ae1fb23f5c8bd0fd5480e3e98793915a1e4a3fbc063057e00d403a4799917e1e621adc7f706b5480632891cf8e66473c43951ff80a202da8fec8bf0fd947a63d188bd0f2d1f6e04a8047016d1e16023804903f51df63ed87e10efa1e143c7882d23d11e9e3d380c8a3d347a403c51fb8192121c3d38829915a20a28fcc4230b8212328fbc11923d947d603a800102dd455e0259156a3d747ac06447f9917e1fe28f9c09b23e3150407351eda3da03223ddc8ad0f7547be3dd88ad0f4d47b63d4868702dd47ae3d5835d0ffb1e143fe51e9800a121a0f9c09503e6470a3dbc8bd0f6d479e030803701e2064c03a91c5819247143c751e5868201ac1cf82ae8f9722443e5516fa2de0d628e8d1d10fb5478e103816ea3c30d041dd51df8d920a428eec8bd0fb5476e03380808f8f22fc3e351d984b20bda412c8bd1049475e45f87a4a3ab03dc3efc23d019247143e741d7812e075a3dec7bd11221f7a8e9c16f00ea1edc8e8c8bd0f1d1ebe45f87aea39f230c45151cd81ee471a14ac0990529458604d9160a3971e143f0488991822222179c7e101921e143d54295867a0bca146c28d00320a520edc09703b5472612a829e83b7049c0ed51c786b21fde06487f7238b22f43d151c3809e02da8e0c06b068246fe12b82ae810f019c043489d80d60d0412b82b08f131e2444e51bd803600b41455147809a451a8ddc5550a4146e604b81daa36f1594360917e901711842d9478d8f1a202a131c26104c61d028dac5a92367214c3b0878b8f1622e28d8c0ab0a5120064608800a35f1d2c24185c4a35b459401751ab8c4615fc436884f0b51201e4618806a353089c8d3c15703ed46962c385e8a347163c8d0c1570b69467e5f9919d87d62f1a8cdc5810b5146660b68392a32f0dac14d8390914f229c399484f916a213a3e1c78b0f854656425885b9186216a8c9c85b118622ba8c8c84b10af230c42b518f87b60f741bc82f0a31b46343a04803916a200a8c6c029005619228c5c267067e0bc28c4c74f02da171a8c3c33d05dd461619d82f0a30711b4290518189ee14828bfc75d22fb18842bdc8b3116a21b22b9c57301a615ea8bdc57f0b4d45e600b802b08ed45de12d825907bd45d61ed83df22e7026412c833d05e137f603381070101176621785d89bf7026c2a4842f0a0937e66fc8dfb0d461ad46fe4dfb9c021a946fd4df99bf237dc3558df4a2e33a8c2558e9ca2df1f6c45e87f6a2d3456c8b485d6a2db01b424d8757093145ae415868791221ef233ec67d0d0e1d028b4c75322b5459e06c80df005d459612d825d0e81458e0368549093145862a58504a2bf04942d0515d8e6a1cec2ea515b843218728acc10500ce06bc040424d819a036c1244247849a033c123515780ce133c04251558a8a15e28a9c36522a30384124514f80ce041c042514d80ce1334042514b82160d928a4c8bd1089176604d854909f9174e2ec87370ba5451604d84292289451e0338109099602128a2c5190a8213f28a1c25f05dd450626f86dea27f1d7c328913d916221d64608874a277137c2f651398e8e1d8289bc12f03a944d639d87370d361a541a182aea2671d243b0513187de0fd45fc4ab595fa0fb455a512f8b261654017512d86a61c92895c25f06760ada894c6030b0e179a893c29b059944962af85651be5) (ReplayFast.packedGroup 6 0x1b42e9438f871e1cac1cb53398a16028a99bc05502c14cd61038119037d4a9690d80a0a4fb03ac01992a50aea077493e47018db21c02999c099067a039a998c6eb1bf54cbe1a082aea65b04b48dc51ef80c247ba914d22905ad4cae12a82d6a6531974148532780b200ba992c64126471d643a047ed863e0d643f682d68cd714f43358486a643039406982b10032021298fc21b024e062a971c54925c54c7610e83d5067a104a1b3c3d5230d0d7e1b380d106bd4c6e05a81fca6334c6498d8b490d72333298dc6c30d6a2d0298cccd9168e1af466553178c52194298ac57f0b5148063149200a6270fac69141658b2e17ea0afc165002e057a988c4610b754c3e2c8880aa61b16442d9530b820615da971c42f09351456327883d111511f6971851488eb11d400d847ca613014c28e842908ed4c1e2c885b4a60b213443a864f0e5a169a981c44b0a294c062c885b8a5ff02d497ec1cf03f54bee23685b8a5f31d6c1dc52f788ce4bd62c785b6a5e7119c2dd52f18e76198432f8059085611da977c58f0b694bb62368664a5d71d6c0bf83b8a5d30b941ef52e78c721ba2972c4f70bf14b8e43f883aa5c310ec2d952df8eb605fc2ea52dd839e17ea96dc63d005d4b664588760a5af21ac436884d116616a43948760a5ab08e431252d382b616e2968c63d0c7600ba967c5a90b4e04cc21d81fd0a524b3611385550c494b2e2c885f88dbf024c04886de93b30b94375496f93b20fac4b752c98c721982963c2e507b14b1612c82f0a587024c04692bca583024c04892b2a57f22cc44552bd8ac2144a95dc77507b54ae690c92b790be4ad64598760a56718ac37052b18b0217b2957c7530ef14ab604a80ff01cd4aae00b828a901b08f440680a0a5530f3c20152a780aa0a42952c10d049148ee3cc8826a473121c91c8078a2d70864086923a915301842e088a922d605da951c03b00c203b494f889f25431edc3cb529f83d2028294ec63f0dd14a6e01c84a9090e48e403b5299808e02e2307c60f252f165c2fc52958be644da8a6c107009a4532901c4170406480a949c20d071605ba92cc32704aa49623cfc32704aa1e7a948c0ef007e143c05241d783a6075c09785f8a51f0854125524d8c8e4932219d25703e90e9e1ce83a7086310cc2188740a51b10b423b528b8b1e16ca944c87710be179a943c5810bcd4a1612891d323a20a7a941c10f06c94a06034822101cd088e1118182a4ff18e432f522b809248aa93ec507014549ee1e78209037d49e61b983dea4ef1f1c3e8823ca4eb18fc37752738b1e202a938c41f090949be08f818a901b1e643e843b187620eac3a04425884a2032936c6390ddd49ae2a78498a4d319643a05267806603ac3cf526590b621a431052638a861262930c6830941497e8b28290a4bb109c23b525b805a11e292cc7f70f1e1fac17e82d8908b1e8c4225247a2ee0a2a915c1ad23b5489e3d98782a44b0be405d521da3a247228fcc04b23b547a620f8486a3cf150c25051538c5244fa898c38707812ad632e847a918704640ff879b0f2e1eec3e2816f037e0e1c1e584129183040c28f80ba8f3f02843cf82d8885b10b42158740917f04140d4804923b522f6263923e877b1d6c1db43b5876a1ce41de48b5811a47a2179c06305e51df6032877c915b08048f348ab81264892454c53723f1229e046921c9147042c8a9489f8402491a44ac201244d1f8610087e091270234915489180aa0a2a03cc05f00f101d602f807480f7017c03d407780be01da0dfc08f037d0a7e031829e814b023405242d981220b620e0c08f0381071604781c489130194244448780ca121a050c08d014113a604984e8890b0194242448d80ca1232245c0650915070e04781c28547018c15142a780c60a9a150c06305410a9603182a482ef01840bb417180c205c20b9c06102e505d6030817482df01840b744e78126139a051c08d0145029e04680a6911b158428844eb812613aa441d13115690206034808090ef22d44534871916a220a42cc8b510b11f9645a87e4907b22d443b481b918220f23c0c8ad0f011ec645687b08f4722f43d1477b917a1dea40cc81b1031201640d88048fd3206c3f4486f90e221ba431c87110c5214e4388852908721c44214425913e1092443c89f1119221644f88849083227c4204833913e20ca43cc89f10f11e1e461878690ff230c4434867918621fa40bc8171129212640b884887ef219c1fb486590ce224a3ecc8670fb1208644888648fab22443ea477f917e1dfa40ec8bf10411f5e45f87d68e6722ac399480d91521cca3c3c8a30e65109640e842487ef20341fb40118f0e00423c1c78300211e063c080108eff1dfc008477b8ef60042901c0f100be480a8e4c0632391478e08c806123c5493e0ff924ea4af03f402391daa42b01ac90a520b80ce482a8c5c0992315461604c9184a30f02648c344fd813613f205ec095017902ee04a80ba855f01ac15744ff813613fa281c09b0a050ade03582b6856701ac15942b180d60ac215ac06b05690bde04c82f685df026417742f181320bc28a1c09922850bd604c82f4893701b424d418380d2060a0c4c0690311062e034818a8107019c041408980ce022205cc095017102de04a80b6830f01a40c3418580d20612042c067010944de04b913683ab025c0ea41d3812e)) (q (ReplayFast.packedGroup 6 0x93425180df019a15e486348e5895242c246ec02100262ad2126c06d13ea093485c45678cba500a126c9f50ace288c12688e5139623724fdc9fb1f42079476549fb83d2077c75f49cb831a12cc25b84a301be036c036806b00d20084009910b221a43b47c390471e7a187408a930708f6197481591d30f1e1edc949876f21bd2376472824d144612cc25b89f501be036c036806922163e1c79e861d03224c1c47388df11ba24563b1878b22f5239606d80cd11ca24060d5824a91cb093451188e52216128c2b2855d13ea01b425b910d096643b448a8ffd0266008400989fb08f6055c4808235139527ee036806b0cae11b43b3876b13f61a7c50f491580da01ac8238021002611e432e902b05762452472ca230aca507c472424d944609340c6941f0aaf036c066824a849b288c25989f50aba159c251806d0042004c2ab906925f6093423d90eca5f7037c036806900ce163c88581b3260e45a2126c24d096601b4876424d896e01b4886864b0b7a19741264fcb87a60df2126c06d00d601a403380131f0e411c79e81b3205600d408a82510576474c3c787910f6e1e643eb81710506081c17c8fcb27ca093478081dd014541a62b288e49cab163c97d46cf89ee1ba22abca23096612dc4fa85570ace128c36788e70ec622c442681330b5e509446e46cf8b7a01b40108013035644348768ffd1caa11ec36784789cab01a40368f87040201ac823801f0c96197481582bb006e474c128878f0f221edc3eb889502ea0a0c003811907160be44568fcb21be0c9c1b390688d9f506c23687570d9d288e4fa8a0980ce01b474e4a03816a14a24fac5570aca12ac25684a514461d8c45888b9109a21bca1389f513f645ec2d785a70c4616142c185811412280c0c7942911c9280e501806900ce184472a5429831a128c10081710f8220bc24686690da127d62ae856513ea509c25284ad0946019c74b846d0da5509e25584ad00ce3aa2755c42309cd262603580671ce601a472987550ee21d443ba8eab13123a42a12c7532835508e06d80cd031a092c0b55239a15a3a0a4e5c9cb0aca278a001c00f000648e28d7c03900ee4646229881d0f213c6e314864e943f287c501857f235e464498a416b80d2019c78d416982d605a48eb50ad895a12cc856498987162622a10c1430b5d442e03680671d4e12b4885541f80da01a42568f8703263ff294dc3eb11ad473e1b591cea067107c94d500f929209ec4e84e7180da01ac0338e71201e0b14819495587d62552a0ec2b9057639ea755c06d00ce3aac3398e9ca39f18a498b874d239d506e03680690b1e175aa0cc0671d4d505e4df83eb12b13c6e7898f1b1c9601a4033818f1ca13c6e0348f1300ce397a789cf1b032606547894f1b9e3606447ab541593960fac4b24e7d857239f2a09c1cf03ed504642685aea81f03740668364a81b0fac467540b87ca2632a04c06b00d210241b983bea80f0afc15d9018a80b18dc34d54038026007c148540181be03342bc53ff82864c52373c6e50dce1a52179c32105e51df63be82a0a7fb1cec39f8268a7f70bdc9fcc37307b54fde2d98160a7eb011c07e8082a7e7006c0108027005a20de89785b688a314b428484e708a2208e4118836a7e3459c24d53ef8aa2126a9f6c51d27d710a427e53e98be646e29f3c263055d05de103811902ed4f9607f81ef016d4f8e2cc93e1886e1d029efc0cd019610a402b802ea7bb13bc30753db81fa02129ecc47327af015433253d587d6314a4b4c1f903fa04848dc4919910e21823ffc87f0ffd2416482891904ea25a2482c27d04ee24129e9c8b110ea193a6fac62b0c6237d29e8c7450eb94f3e2c793cd8eb61d028f3c4d523ce13629e5c049010d1cbe3978384a79311249e3c62b0c9d4f163ad85d4a787165c2fc92e30bb54f0622286bb0c9d4cce10b9332a77f1adc9dec44926094eee27b8526a74b18dc9d253b98c720b7c37553b78eb6174228ac62b0a2a1b6a9dac6f50c621b6a9d9c0b5062d4ec622c846b005d4ebe02980bca4eb026c04c9274a75b0d2439053ab907a226a9d4c29b20794e9e0998384a74b1b2432f53a389be42fa9d0c55f0e3d4e7e04d80970bf94e761be8740a737214c2d34f1789be44a2756cf1b1e2e078475652d7a5ae188a9ccc09501320c5a9cbc095012e07ea920c75724814e563158650a7271b0c3af539189be1b6a9c7c6b90ca14e3626f85e6a717026c04b9386a3331d3c8cc538989be1b8242ac80510a94e1e2c885fea70b025404c8318a70700549c0c02505154dfe18b80d701960d929bec015004a0a423c6c74907261d843c688baa6f722e489953798af21492925c09b012e492a90dc03300ee486c4495377812a025c0fc53758f1616a2761c1e903be3b0a9b9c0d701960d829b8c3f312893b360f28ecca6df0cec12f82b0a6db0cd49b2536b80a602ea132c26504ce1d029b4c37926cf1d0413383dea6cb095c1585363821e15da9b0d0fb0c3e3fea9afc21d07aa074a9aec10b26b7085c073535982164d5e10c80e6a6ab42cc25990c6a6a7154424f535184b20bba8fcc10523f14d3e35d86b51bc14d3635586b10d4a37729a5c62b227d4d262c085e8a68f44f43af5345891e00ba1cbc069072d4d0e2cb92dc8ca718ac3295341a666039c04b83dea67f1c8499ec789116d4cee04691ee872f) (q (ReplayFast.packedGroup 6 0xc1c28382830c9611e2052c06d003e028c05281e51c9a0be417f838d1f4a0d9c80a438d80da01a47b09025022a4a4a11fca0900da3cec11f435986b212cc25a910886b343ac25b90f0847f43b4259910684533cd428f8f24829b05340368ffc829b01b40348f3b0452503c0a682011f0d05360369107141201c40ca80f1006a128c036806b00d212cc25b824d047e1f4c3c987b100ea28341ac87f71ec6410c0a6904886b301b4034908d212e3dac0a6c8dd022a168c0a6429985e61d72114cf3b141201c40ca80f101b60334036806b00d2007400981dd03d2077c11490451f0a3bfc7e48201016e074c17c83cb053247fc186902920ce474c128832724510a6600e80db03a60f2c034806d1f0a01ac82290931ea21fdc15f922f0f1e43743f5935f2656419a114c07103d20774504819501e201b4066806b00d2017400984b313f60a647b18eb31efe02e405b851d05f2503c7c18f6b1ea2024c29687f7057e1e3c3ca87a30ffa08a41ac4299a5f60804038811503ba007450484b313f607a40ca80f1006a01b402e8299281e3b747a887f7057e1f84917878f0f220e341c48ef50f6e4d7c44a8ed701224964a0487a30b121384319842485332824038940f1f523d4406680130172036c00e81d503a60f2c259806d0a3a17d4877861f0a62232c14c4fa99ea2036c00e820103a60f2c0ca80f100da3ea414c852d22013ea6048809320ca42441ea82bf245e436a7a8c06d003a0c841968327210a4d7c8294299819a004c05b82f9040204540ca80f1006a01b402e87a30f4a47b43c791fd00ea1fdc506829928220b5c82949fb83be07740ca80f100da0334035806900ba004c4fd8fa91ea23f1405c82010a3a3f1ca0780930a5a3ee43fb83212389406e3cc80a0941b28340368e710576406a126c61f0499500e0f49402a8230334009830f016d502604882550efd500e07680a2a7f31d6c1df47c98f621f229f2c65f1e431cec2dc4e7d895639f2765d33d0e3d393618380a4931318dc32f4901916e1d8a464c4a30da122b6128829e8ceb1e2c3b1448180da01a439d87350bb50bce3c585a6823708d431240718cea503c79d89891c9a01c450480db019a24047904071931201c40368f3525f601a400f9107212a3e1c2598531057e0c848768ecb205650447fe861f119622b2038c601072e01ac034801f0a762ad425484af095a43dc8258f8f213a3b2c10785c101e60afc9f2902d11920634038825105e6120408d53e58a76017410785c11192000607982bf06421e8c8f7878f000201d279dc4a3280139360368e4d1e7a12b47a0498980da262485c84ad218d3afe55a8ebe9e4b43b425a910c9e4318041cb806900ce39847518e530c3e17044ff4ebf80da019c8b88ea8956b12b4257911a943f0aec9424a0d86920afc73849f180da01a47c3498980ce3a22482c2b905e5224e0e793f88d3b1d54a044675920a19d450c806d00d61a7444984ad095e4f9450f8a11156a3afc4ff87470eba22c445b88750f123cec3a8869f0de61c7c50b48939126128c06f80cd00da019c754857922e1224e34e89050cea2864790806900ce1a847538e53112616c450f8a111d7e27fc2df85c313121d7421d86a100da01ac45888b710ea20cc79d84bb0d3e1d043838369142e284c452855f0c5627c42368a0c943f120ca1289fe8d3b241425180df019a019c50f8f251d2e129434e4f258cea28644fc8067143e128c036843b280245c47928762943f19d448284a301be033425684af27ca287c06f80cd00d623742bc904b2397472c81653e5895212b425180df019a15e487b49058946037c066806d00ce4f9474e90ed096624129f2c6751e42500c9f2541181b6033448054038aaa500a9f2c6751e42037c06684a30af201b40358067003e41149f28e9aa8074bec0368067003e3a749f2cf351d96472c81552fb80da01ac8234f35a20e12dc8864f25a82222c2790cf2100da3cf2790ce4d095e3d1472686750946500425484ad1e6a3c942b38f209e4b01ac79291cb8576245a834c75d0f0e22ba726c0671c993d0e11381b29e7710ec31386570c9e283274ac82b10521a1c3d3800702e139f62538e948d3b15e475146758d3a128c06f80cd0af219d273ac6370cc1272e39d87350bad246e73e8e749127037c06d80670b66163c2c8861d1d4d19d612680671d4519c636986d1023b18dc332411b864201743d287ab05e61dfc8e586750ce2046c08e829f0f0e05a4457875d11cd1a7644986a1049a27d44e584a911261a7412684a301be0334035801f0af2412c87b8ecb205a0aec48d4ecb8cba4a9a4e5c24d0946272a75fc75728352ad625180df019a287a4e5c0df019a01b4482c579220d224e34e89cb049a036c066806d156a3afc44989011ff9224e07884b50946037c066806d00d601a47c3904721da441c0c982c30aea141c28f8f01006601d43c887990146224c0ee801d0026058c17c806d0026007c2368293120a40aa75fc06d22192ad625184af01be03341268a1f8af2446a34ec24d0946037c0668a1f0d3a12bc2bc8f428d3b093425180df019a01b455a46998d3a1cd434c4a1f849a128c06f80cd00da287c55ac5791e75287e12684a30952500479a8ab5143e500c7904a1f8d4201ac50f8f24956b01ac79286a10cba3c8450fc2bb123627d68be87629397) (ReplayFast.packedGroup 6 0x5106360875ca87f118c9d2543d8876197aa1dc3b92873086c09381d4a86f09ac33254358e6216a28cad129232a4c52a19c10d0af150c61f983eb15fd50be35a8720a85b2b4c1f78c6aa813502492c542b87e62c72a14c88b11661d8aa13c8b10ec54f8e9f18504a83f0da41ed54199112226438f54118c563ceaa07c3ef18bd456e878915aa8070fcca01540987e60fac57e540387d62bca83fd07b1fc6187c83f5401805e0dec9f4c59b0e8127ee2c092b1232a169a4fac9f513f54f6e98288b0a28747f41f79142a7a7016414853a987e62bda9c7c3f315a94d7607d8844a6ab18ac922c6bd2489424e5a28ccf1872424c66b534fa6aa3a22434c85b10d14d3600d8290a66b124c72e532ba36616ba97dc3eb1a5106ee0dd81b8a56f007c06e82f6a553015418d52a5a54a0f941f58d18a54b31141f18c5aa53f038412552998c4a4a562bd8762a527120c33b528584b21992628c44922f52b965728c50a4fb0374017526f88c61992931c4650a51496656883ef18d148be238922985121992912cb1d028e3852903c4710a5147fe1f983eb15e947f656483ef18c12c2e1f98b0a929f01c44a741b18362233a8e9c33306c9472e458875ca1df440487751c598c6462e1f78acaa30b46141f983eb15dd461656183ef18b545c635b93c8a2b72b3c47bc3ef18cd23b647b88eca28708e4513513184be0cec17b4d4587ca3512885cc5307d22b42572c3f315c923de1f983eb11ed44061f583f307ca2b72878c3eb07e62bea877d0db15770fbc1f18abaa1d71af45994c5198a20fa456750db957a0fa461f4c4198ae0f8c62048ed91da0fbc4a440a58d4a0292228c42108a1425e2cb92dea1271acc9d448a9841e22a2848c3292551376e3a38dda944715545114e7d895e39f2846c6a5269d421619b935c9dbb00ec94f48ab8a6a22aa453c033114d09861308edca0cb00eca0150538d464c5a44fc061113d238e10f88e2a093011c9ed5047843e4a52371c6e32315411619d91429f533ea481480baa087140427f8591205b10a42dc502b8a0213fc016843525ba0bd2814c01900360bc407284fea04b18c437050158ce6000a7e4c1cf0bf93f1e0e78fc58bf63ee639f83de9f53034406982f1005a13fa7d2c5610c413e8e1f58f8587ca263a7c1c3eb07e224b27bfd3ff0f171e2c89c4f6b8eba22cc41f4f63839e22527b0c257055d24de1f889369ea30dcc1db4f3b84f64e3a79ad2b722513c9639386e09e271aa413b93169dff0cd415a4ef58052005c1484edd87360aca76bc25705653b3695f87609d8b1c9499e87629d7f1cfc1dd4eb38096481a3bec41f091106ee0c4926f037515b62a6833f0dca1c52001c0030ef90d76423871b064a1e9c2b6856b045e141c912835c9cbb1d4c2cb86110ba1059630881649c9b0f941f18a469c9301540b14d4b8d6a1aac6a546d9a18a435c36c905e9bc7112c3294ddb8afe1722114c2291d9a3e8a5bdcf131d11245e35b8916956b1adc35686c11c79288e2568358941b1d6431b86949413282435586c316f528265bf86af1bc527d64fa917093ff041c1b249fb9d5227d655a8f3493e3245c6ef86c316f1245e36286c11755241635186b70d6a378a473cddf269a376a03ac03300e9238e09793e891bb03f494c48cb85c60c6244ac5910bf520363a0842d0ffb190c01747f7884e498a3f5c25f230901d607592a500e91f5e09785f723711ede32284f50dd11ebe085824a8f27006c21493f68b870b9418a4567866a0ac22abc08f0232081c8eb40a58e8a18a49e9875e80e301a425180a500e2155c25694011f1d155e03480671ca513860f780b8896b094448244258bba1872209c28b0cc90e36076880c849b1d8c2c082f2847f16843a0422983d2077c7624071814a09341148071032212b401a81150266036c066806b00d2019c47381b31e76412c4f4824903ba503c84e87f7047e1e42126c4a301be03342bc8229014a12bc25684a9094601b40348ebf21ee09342e98601284a27d4035904b11ba472a126c0a5045212b425490f700d6412c75f84af00e204cc25180df01b609342e085c322321d7430e88b9260e21bc46e902d0576188448b424d80e208a40c880a5095e12b4099806900ce27fc46f8763036622e4113886f0c4908a6114838d094650040338071026601a40d98e611d460934471438d814a3cec2708071022a08a40338ea30a5e037c06e80db019a017412481dd071a12d474884250aae0e1c20983cb0ace03248f787cb0b7a1704a0c933522b6073c72e456780ce01c408a8229014a3cec751852f096a3a44107876f2215155e0528f3b00ce3a8c0388115045214bc21280db019a09241c684e100ba47b41078a232829138603580671ce60374190914b1cf510960338424896b019c06d80cd04920e340358e7300ba0cb41c5820d23da109607d940f1cf50e36046808f1c9207bc72e423f8f5e0fac0a5422980ce01c40c78e61031a155a0a6c7370e7e0efa052c06d217201b4a079095047e05340388a0900da03cc4f88191014a08a497d82bf0642159c8159131250908a603684a301be033411485751e6902964f884a300da029479a8f010322037c06d80cd00da01ac82387f70f221e6493e40a593e206440798035094601b497d82bf0fee1e3c3c887b70f321f5c2b3902b1e0209440108013014a)))) (q (q (ReplayFast.packedGroup 6 0x54849cb95510d3a0dcc204956f0dc656b41ec81bd0afa512c3508763116221741f894ed17de44ec5f446e3ab4a1b8aad8c3f907160f643f5903aab5f163ca5e5377819603541259376ab5b568401795ab8396554aad4d56f039655bcac681c70309569e069861cab4b0dccab794f9038e07f430e80d326d553e620487552b1a0f640d294f8ab47187c84e55a186f20dec017559f8c7a09a2aacd5590b224e2c7b181cf0c2e16e42ff815302ae056c93e876f1f51567667c8cf7276a33d2acdc7612b331d243a38cec9f53463c1ee80d11f52092c0fc559781ca034c1b05559aab216caa4ecdfb0a0252742ed55958aca44b2aacd521250a163caac957907d65542ac9c1f703f603fc1255551ab261d24aa8559399de33a46768cf919ee56062b0958eaaa30fc4a7695512b022fbaac8c5652b1f137cac155598b261cfc39d92ed22ea5564a56d4ad0a4d4da62a08504a50b0dcc204875507b24da4178928504c94da6204837307b20cfca2a93690b65562e19982f0a6d3163cac54d058e8e1d24682527d839e13cc3b3876f26d249f48c7558d86e610243aa955b077d562e39f83d907b6087ca9680e50c391b8e1b9945508121d541ec86e30e814a1639f873b08124a141ec558988da10a427f558786f218f43a055858d821d8aac1c60324ca44a28fbc06123ed37562b0855d1ba9560626f8be8aa13197ca84866693131a844c4557f8d361a5c2a88498aafb119c9d2557ba2ca0a2aabcc3f107d62fc2abbc1bd0bd955d60999573844e07daab8c1bd2adf0dcc20483daaadb0dcc20483d8813f158404f8512901b1d44406556b805e0de440655698852140aab3c04f016d55960c185daaac7055c2dd55619406456a594c27d04f62ca2aafd51d18d555763ac86430e81556e3f583d8aa8f1cec39b9546aab307c42dd5531aaa61ce434f95310fd60d041ee5557816255562378528aaa70f7c1ed833d05e155463b088b107e221745f88bef22522fb2aa7c55d0c4140e681c82bf1d0d55361f88be6aa970fc45fa554986e64f3aaa3c2ab0d3d551639e83d8aa870fcca79554180ae11e2a9fc7570e812e7e13a8b9eaa7b0dcc20283d8896b03dc25a553b8b2254e602c80550b7154b6a9682f087c30dcc1f0546ba8d61742a9bd347278d4e6e9cd93c6a79311249e4939ba73621ea70fc57f1c3d2aaea7a8aaaa9d309f413d8b22955753a455554f587d60fcca7a4ab387e62acaa5dd4bb0eb954d61f58be8aa670fac5f74bc998ca0fb45e45531855e1a7aa97c1430b5154b631e9284aa570fac6b6552187d65482a94c3ed15fd549e02c847aaa37546c630552586d64b6645292d8aa47112c982552187e22feaa8fc3eb07e22fbaa8ec3ed179d546e1f68bc4aa33317c1f68bc2aa2f0fac6d5551583ba456aa89c3ed18b1543e24186b12a1e1d82a88c867115d543e45b88850ced48363148745241954361b5874d0f0d542e3a28c36a5b7199c330847125b54ccea6b84ef039e3f1c2fd873b0e7e45d41ed8665067a147423882f103f2517c00f9332aa131cf48ba55078bee1d02a82c0e10489540e5fd83f118d5540661083f119ad53fe1f58acaa9db0faca7654fd87e22fcaa7dcbcb07da319aa2fc0ab03f2517c0fd54f98fd63d42a7bc6bb279153d61f88aae817b014405e54f387e22ada555caab07da2af29f0c43527c153a61f794e8a9e30faca77c3f117d52ace1f88ab2a9db0fc45fb54eb87de0fcca74c3f51771539e03485daa9cb014405c54e38d4a4f42a70c3eb1591537e1f98c608fff1ffc37054dd87e62c0aa6dc3eb15f1536656083ef18b1535e2cf81d10bf5535613d9316a9a7027418d54d184f62a7aa67c44b22f553363ab8694a9970dcc99254c9885e152427f54c78e7e0f6aa62c5810afe3862a61c58128ad43c61ef8f1187b208740ea4f0da1e225ca771cf0d1dc61c7478854c18a3215042d985930b221412a5fd4b9140552f63a98740a97722c442e9128a97315042bc54b781a61412a5ac7570d3d52ce04d912f0b6616d42148153005d52c623685b2a95f1ad435d8c7ca0ff0d5483f54ad8a0a1504294502d813600bc0ae902c8af7188c2bd875ca957180c8db54a9813616d4090802f085216caa51c02b0a093106a518c40a94f11bc96954a5911620f49e354a387d60f9468a54a18aca18924d4c0711351527e3388666a93b038c0c1549b87ca349aa4cc33305ed525e014802b05ee0394282544981c2038ca2454958212021297dc3e525f5524e1fc92aea92300ac00d8160a91f1604a46c0b529174b3c3b1548998960f8c630548798aa0f8c6354d3f87ca34faa42c3eb07ca347aa41c3e51a5152061f5947f87ca3472a3ec3eb1b3151ee1f58d9ea8f30fac6d8547787f20e42a3ac5650d8a1c7aa39c36b070951c62318a02a8df15c4073546d94060d242aa8ec4a8bb0084a2e546b8e761a52a34c599005d519e1f58d7ea8cb050c8da546387d6368243fc87f112d518612080e6a8bf090c0b047278e4e1d72a2ec0df0a0951562049454a59f22c445c884d10de4b3aa2dc43b140551662aa871ea8af18c43a29068a8ab1d543bc54538ea218dc34f545190a621eaa27c7510d3d513621b84290cbd512e13382590cc1512617b802d0a093b363a28ecd276950c656683ef18c950b6a18942ca88f166c017544582fe174aa21c6ab27a1) (ReplayFast.packedGroup 6 0x7bc0de956d287e1a84184872b11b61d8c458885d2562546246dc4db231e1d8c1b588b111120facace472b87820d7ca788b3918b6327c83f8c968ce31cf431e83d92b5a1dbc240416b8e56557c39595bb0e5649f4038816b02ca285c2a9852b0ce210ec22e894f11b519c6038816b02ca285c338472b92ba1a84395952092bb01c40b58165142e154c92386608e5749f4038816b02ca285c2a9852b0ce210ec22e92470cc2236c2be94bd06f61caa338c553248e19920c5c45d0cc905ae2958071039e285c338845d02d6062a4a7c57d0b0252f44ae95a082d71d4c39d873d0c7a18dc0b589870ede0f620c5c18b05335484aaf418b839e01c42958a170ce21174502927d07820d7c21d81bd0ea6253c3308a190516284c12b91650eda15f434b9285212656ec36c82990316481a942c5a710a622e43b083eb0e921d1467a494f80e214ac0e78a170ce211740e587530d421b44999843b129e4a12999c0710a56073c50b867108ba072c395c6d10d4210ec3a98763116221342d3857d07d626a4ab542998e621cac14c5285aad61d8c2be82f2a4fb0c2488cd4f105cd2816ac6911902fe0f22338c1cf00e228143385207997e32c4a618cc0a31f0faca7683f117de530c5fa4d018e921d146804671839e285c338865f0cce18f41454671839e285c0e386d10ce20a2c509802d06f2095c205876d295a514c0558497268145166fd85d0a13f02c49034a17803602c423894ac9427487c145891f86f20f6246dc2f30ec519d633a85aa901b0dac3a483908aa71cf431e955285cf2efc1f68c5a82d7072c04b958727e2539cad64071861201c40e7816b0ede0f6c1ee873f0e7a0dec04c85ff24fa02c423893d703f505ae9998fc880e30c240b5845d08c611c4038915f0a56147cad095ad05ce00a4a25880d0da114ae04a809b019603649bc407182d6118c038851f923e253a038c071272e0c240b5847108ba56b450b875507810b9ead095ad07b21da450b407180e205aa0c5c43b09b645144fd909f197101c6231818b00ce01a4a1181b700e2236a0c5c45d08e24e5c88c830908c65684ad68029142e1d443b387690eca127450995b507b2062c0e382e70a3e07f4295824b296e463a295c18d04860d8c073852b0aa615048c7cf2d1eea430485490cf2172434c81d81152b6219cc45445539e5a3dd4863907d2152433c85c8eef022a083c07783230b824cea28fc0ab2612147c2a980e6a23310243aa8a131ea13dae033806903712866a258986942f00a42d09586942701ac3f58a11ab420f624fcc01f04d20b9c0734987ab8e56b248fc3eb13511b8e04b80252aa505ae184816b08261b8c470c91f07da252246fc10d236105ae18489f9287e104ca5686e3016202ac00e80db28ba1a744c385210aaa28440b0959304960f0c0de816b11be57044704a1180d2019c20994ad078206e40f981b693f30c2450289f880173dd481d8e8920fa3cb4854832d07160644079800a940b03347b549f988261b8a0c5d31f031603848c746e3a95a1b8c04a80b10e721da44b283d8930f286450b89f9140a284c4c38a110b020dac35594568dc752b437180950162561cad65111830a0ed27b5c0df28ba15e42904965aa5a037417395ac8dc71cec39f85a10cca072c8ba4413805a006c31d841286134a14aa8847308ce117c23686e31ed6163c3a991a32b0e25949bb95ad0d3a0c244bd496592ce2594ad64f6ba50a11b4233955108be140c21d86e31ed64444ad49590a22310ec7b595132b8657648888cd71976563c6575111ab8657642b991112bae5732888c1572b4a446488895cf09be54627b5ccb1194a321c6608cc5198631d4adb84df0e8e157c7b58510abb315842b28c6cab8732b46478cb919aa31f426f855d2b05570690c860324c921a626f855d10d14a169869284ab131d7445c886f0c421584ae25285a5164a12184c3092b8a1b04aea4309ab8a56243a483092a315626613958187da2ed2184c75d116222dc45c94fb10361e2443795130ac2137c39286250a2610641848bb8a50b4a142d95513aa262ef2942c6e32b124a14a8d95912b82335c65d8cd91922560465755c18e7e1cec2be95d72bb21a843319175037a556445895c12b8557663ae88b12b8a53ec4449559037a45d41ef866305aa1b245e495d38c621bd436e5591aba6335c65d8c7f19b23244ac88caeaba7575cae295cda9f65734ae991b6abaf1d243a38c2ea13f2f0c65b8c5f18e632d41a985650dea427aaeacbbb07da315a434c62110d217aaae9d5d10c065462ae8cbc107da3172ae7ccb70c0632aaae6cc6d18e2560463955898b7656242d94ecb8abe3b2aae5cc850c06320aae4cb3307da2c7aae3c0dd05e157165e683ed18d1570e89c8cacab831b0c89c8b3aab7f564c1ed821703ed56f6199810106c156eeadd86c10d862cd2addcb470d8e31f2adcc6c30d663342adbcc750d82330aac4c73b0e7e164c976917503e252b2aacc85d2ab20fb46338c592276317aaaccbcb177a44ec5e146e3aab21b8caa8c5911ec6073c30a95890bfd1b8e1f5955908e6119c22f86e32aa2163c3a9958713524ddcad65551aaf21b8c1f5955908da119cad49550ab6b0f6c1ee80992b4152ae3a394aaaaa315ccaa883c31b7a35dc2b090c6ab67025c04c83dc8dc70facaac846d08e6117c0ab91a32af2)) (q (ReplayFast.packedGroup 6 0x54623f5d5d70aae0fb45e18bb5178244cc3018a13116222e4099885d10de486461086228aaf0faca7d81cf2ade575c31583ed176a2f04899857f116222bc3c3884d06d2169c3f5844b2a25139613895212a3909c64fc91192a0601c413844e39162566a138c1dd04e20dcc20487552b525634a7c955b031a0e8c0d081a7051a0d7c13f94e9202239a47ed8f23204e407401a82bf240509fe5dc8c6718ba2ccc98c874704ee4d2a138c27107e22fb45fb8bf90e8e1ad45098383269509c65dc894718ce31a4aeb8c5d18be1ad42bf86031e6a4d2c3ae84e309ca0c0413f8271060a22c445b88af10ba22243c488570bd256dc39285c70df215a42ab49f9a232540c0e7956f13f20fc45f68bf717a62fe43a3857f0c560dac35a906893f3073cab78c6718d2575c62e862b0d6a15fc3ae93d71162544c45283690fd7073cab586e32b5645d41ef83db2aa61fac206801904ce517c4fc513da27a4e52179c44b05e556c642b88ae94271d84458884d262a16a42c08a1286c70d8c080810b03f1371622584491b89194ea288652803f073c2c8801f0bfe529cad8555b86e6556c7a855ab805256aaaeac3eb198555e605881fcaa3755e4a8d527787d635f2927d24f03fe03e493b55cf86d61d3c43b541f837a507aae6c3eb2b89571e1f68c16ab23564463455c387e2317aadbc62b0db94d9e9b39552ab6313ccad055a587d636baacec449242d56461f88bf8ab1704140fe55898c621d3437a829b0cf155d62309562803f55ac371955307be0f6c00c801f00520cf4132840d01ce1644a2f556b8c2a13bc2fe555f8c3212442e955598a961872aa8c54d27c21412a37c56f28dd246648c86daaa5b01c48ce550998ee0fac6af53178d4e4c5aa7ec1bd24314e1e0e79386a9e3261ca6654ef89be14428ced19d29cf53f463154cdaa9a315a4c3c3eb130d530ea768c66948308e4520545daa3e5462a29d4ed29f5508ea778c5aa33b0fb48ce53f9886212829f8c44b242e514432a53d788964e6a9bdc55f0a214de61a193e6a677197c02c828aa667159476252b98e8e4ae2991c6c306aa3b1295ac12b030d22864508620a50b15940398ea2a4fb0d4c1a88b66a4cb1664a5e51bb89b646ea913c599091e10e28bed2650bcd40ae2a58500a05316643a04edd8a8214026e6c1bd13f5284e6c483ed181d261e1f68bba92cb03b43cc8edc914321bc45048db8ac215746b148978ac215746e64869942619d602981fa8cc7161c30191888aa715843914309a762197a173c39f07b105ae433889680e345f4aaf830902d6073c038917d0aa6489c0b2956f2bae0b9c33a86012b8a544c2b095890c421a84ae8886b0afe21342d485a7026610ec50981fb00a2198a33ac1cf0aa617ec7e2939f0bfa15f439f859d205640a44c380df10d2236c4b281330d4210ec33a5227a2fa546a903c6c90d2d45f68be9520a31f152c27f498787be0f6c19e8986a2fb05ac0e7807106120594abc94f107d60fc45f48bf917da15843a38761256a22c4436884d0c4a55d498a5093888645ea5ebcbe7236e2fe2434ca1303f60144029866482d705aca8c816b2abe01c40b588692a360c24a7d82e72a26137c5eb885f109e485cae2843b1d9a4e945e44bd789be160495891290bce06f430095c51d9a2f245eb95d0a0ff0fb46134fb98c021882792c63717b130860de957298330dc41b79227029530560a1919a91b7236ca84837906f64ec20b5c16b2a41302ea668c0986860aba603c49309ad05ae0b5951e8fdf094c3c087ef05ad300e12c958a82d701c4434816b2af20fc41f58c03180e302442f92b50e922f4a604c3eb07e21604a7684df227644a42f381bd17a62fb4300836b0e921d8445888a517ae18c45fa4c0787d60fc45f44c0387d60fc42c0956f2ada06f416a94ed17d2137c89d885f10c24ad44438f2497fb18dc3314bd9892653325ebc5530d92124c3ab869b0ba21fac7dc4bd586d60e4a434c07117aa0c244348bd917ae324463f8ca119762f6c66b4bd797aa01c4184886917b22ff4a8c95132baa16042218bd7242e137c429937b18712ff65ea830905cd2f666438c751866331464b907f19612f56434807103ba05ac5ec83f117aa30646108c0b18062f6e2c08c1497af110c2ae8c0897ab0fac1f88bd5180e2f5c5fe8749088615743b088b11172206c426886f0a2e16bc31086250076050c102838c97ab0fac1f88be917aa1d243b088b1109a485c2218be697ab16045ea8bdb182b110c2ae84df1813169c2888bff908221425ecc3f1183a30245ff8bd9182a41fe2218a198e9246cc90b494fa2fa1d82434c071129e0c24ab7956d037a286430088692a3654642c0955910d61884aec95c490d332046378c95193a21a464b4a19a8aa0cfc4c34a1383ee07ec07f80ba940b05fc9fc49fb8b0244ea4c3d52d05e2257600c802d08ed253e038956f037a05ac1f883eb29da2fa45f38bef09be110c4fd45cd8b9a1d0246dc55322ea1982395c637264519c6368865e82d70c24a78407180e205ac209c611268505ae0b58463082601c450b94ad012a02ac4b2956d0ce219941af924707820a2c50981c703de007c205876f01ce15bc3959521169231ac66c907f19891cae0b5846300e2104c50b94ad012a259433886650cbe0a2c00f80ab248e071c509840b01ce15bc29084db0ede) (q (ReplayFast.packedGroup 6 0x3a3484082bf207956b63ad859b06ee1d02a98d12f2a6200ba8d4d1a907c60fac59851a9a3522ccaad5c1fd03f609048dc55a9969256461f58b76ab1b02d429240759d1201d4777556b8e7e0edaaadd0a920fa105c7f85553a062501c73c554d86fa10b2a98c1530b69520e02b816098ab520c1f583e318a9520ea418c6aaa5b048c0928740aa4b0f8c5b35521a9361b0c8d4551f81a6038c125551d825e1d02a81c12503f551861219460a9f31b248684fc59f8a40c41618e78a9db08640fb54a594122df46f086b31bc925264a083e3129152761f18c52a8c704a42eb4e35974a0a6c71a545f8b3e17ea888c3c92221507e19c8364a4070f946a951a987ca2d3a89ec3eb16e93f1616082cb1cdd008631c82e50dd600840e78fc50eee0f72010c63905ca1bac377854d240613f4214865f0042176404d870f0e0e44f4054831713fe4d8c8d453d787d635d29b3cc8f0aba31f26e1c5651baa370a96cc3eb1ab54a4e6358cd906aa2d22901c63905ca1bbc04d86eb016a48bc9d984f506320ce41438365019a042c01781cb03f146a626986d0a33f1dcc3a0518987d6321289ec70f01ce10340e383dc965b1af459650eb8eae1a5a111c5d70446174283fccf714e205b46c8506987d65532813c62b27813ede35286b519a13cd616a8f349f53073c2ff4f3589b61b82791c4392b413876213849c9c07336435b8c7e987318ac36d46a78d4e390a5ebc6bb0d7a1ad45be4bb58b0215fc70e491d82da3dd2470c3eb1871211eae695908f1b1d6434b46538d7a2dd22f2c5810afe362217ec44b05f9178637a92928bbf0b544fc43638ca6485a1adc4490d6e4e6a180c40d038e0f6a17ec4491b9509fe1f58bea84e316042c38e02803f54b4a8d801f29da007ca7d4071a056527200fc01f053201c41b9841304e2468c1e1827f07e2409c3158749248a0fac591427f8b4616f4315837306d20bf45dc8bc3124224745da827f22661d2411c88b1117222ec44488a510de206431186250c02181c30285df0db61bcc95783f9083657141aa835a85fb54641b9907f234618ac1b9836903ba0f2c3a483ed128e252c5239133116222e444488a510de163417e86231e6a188411b822d0bca06fc36d92b30f9614cc19580c885fb18ac30085e10bbe1b6c95986f305fa4abc20583d306c63eda00fc30100e20dcc14c801f04e21e34aeb862b06d23c8cae8858725b11e364238bc28603007c14c862b00e20dcca8f83f120d1007e03882710e7e073c96e86150bfe2f5c0ab83730602185c9c582990e720da41f883eb17da24ac5e98a3f003e05b47d483f90f190c0603883730532575c03882710e7e073c96e86150bfe2f5c0ab84db0c2e18049c5829906e60de439e873911c2007c7d494c90eee54c45e486a529c64d2c45888b9111221bc959862306022ee411c8a3c97af16e40fd851d20851ff63ab87410eeb19043fe407180e2546a133c45b0b7101c613394ed00e117ae1f583f11645099e13890eb2346163c0388775053256ac3a9826726ce06f40e383f10306409c1f8874907d61d84458885d227a17ac26f8be924e62f5a89ec7530b1e18042ea50eb80e21dd414c862b07e241a4ab781bd25723f6a834cfdb0b0e1394813c3eb17a53f6e1f58bec8f074ae4656427f97822efc8d18a3c80e353ec14c807104e21e0c1338bb9234628f411c858f2b562ed489988b910de188c3008753297a09fc9b3478380e209c43ba829904ce163cad58753297a4d9c0de87830c020fb479acc2722661d24458885d0bd6137c62c927318ae46dcae24783a34609fe0e3818322b901c63ba82990f0655bc03881bd25722f02038c07107da09fa3c1c775053209c43c1884697ef06f495c484797822ed4301858722664ae445788b9037a215c43791890c4646a451e4783a0fe575c1f68c5d0c06161c79a84df2a2631a435a91b70eba315c457957510ae462452346e392021942133c69d279e163c8d1875b0dc655b43c1826702b616cc21695ac8eeb211c13887752a3d211e13887752a311ecea318cba8eeb073c1ed85911ec61dd49b34783a5de56a22f4c5990c8254fa138c27100e2467c038827107da17a23c0c3eb186917a61f88c6284e3546c138841303ba446414c8fdb0f021d4c3d983eb0ea62fdc5f787830b0255bcab681bd05aa17a445887630d6a2fe23d9cbc3179616043d98bb52ade55b40de82d50bd222c43b186b517991ece3158749226622c4452836907b60f640de82d50bd11e061fc84090f020fac3c1cbf717de2f4c315858109c91e065e18bcb124224745dc8bb50b0218ac3a49133116222e445d8875109a2294437881929ee485c2d4836f06e2112c220844f0f021e0c42387b3029608e420d86230c4a181c30280fb0ad60d343d34fdba2320a641388fdb07da409a610c6f31841409e1f884132b8616043a98c67204e55bcab681bd05aa17a445890eb0ec5409e63384132b8616043a98c270e92571431586b50eba4d2c4588301114a507c2f44fdb87da0fc414c84092b8a309c3a48c670d6a4d2c13b8b329e470fb4ae14c218c024aba509c85b2691240643c890093f35294adb47eba27a1d8a2f4c85d111217a4adb85578c021bcc3bc435b81f61c6c192835a89cb1d24a924271aa3609c41f5911904e213942ab80710fd655bc0de93190ec622c442e95d12432) (ReplayFast.packedGroup 6 0x57963a0869f04c65792b66c2e107bd5b2e3838694a4b7006492d55e586820ea4157517f8abe1c9281bca6d07d6294a809d5e5005d3e6627b8fc89cd71d4438386968bc31ab42f0491b9f32246c7354f999f320afc15d901e9f33404c1629036962b081c1058f9890471ad458a44e98b1e58d2210c7470c0645fa05dc42109d2208c2294047808e02eab64c58f25bd4d1e9a394f6aad7015c2d9538d8b0e4e32a83d50707bd38f63a49392975f55ac5d78e3cad8f026419f965caad707a471e532f8e6e55aa7dac091011e3ed28c8c257075e4cba80ac53d202900e601c84210a1a4644b34c0eb00f1080e10180f90f594cf619f82f6a0631d3414d9668a033150c24f4f9d9f3a408c84082b920793e767ce82c7057a40c27ced0190582403278fc4450c9d3af67578f1903c23c7a71ecec903be3af25d7c1e51f392eae5d38e3d17562ecc3518bae9c874cf43924ba79c865b1c5d486ab174d5b1e35286b51759390e35986bd0d8638ea71ece431c821abc71e4e438d521ae472146bf8d7e390203bc03700ed064e74481931ee95b168b292a6ad87099417756c1843a0f540eb42938cba0a4ab5fc265230d3d3e1018f4e80070b0c33780028fef12f43fb56bd884614d424356bb802e5aea75dc091011e3aeab5dc02b08f15536016802b2a995ae6025865f05212c3e5878a2d04722be2947c105251d3c8e79183d8ad6f04242678579209215cc2a0852695af2b5c551829b161d0cee12f833b055d5ad67b0804b01a2476ab59c1072d630cd41b256afab2608540fb560f824e583a2a4c1050495020e0c48187019e005c04144a18a9210bc25056ad8852463ab55c53f0a661882b54c53f0e095a9e030806307295a9627b85fead47047c0c356a186860ad2b4fc22103114ffe42693fea2a71d148a9569d8c06188ab4dc78b22f55a66296856a852701641495535aa6a2ef2b4bc73b0bf617fc21b918ead2b1cfc39c85d4a7571c7c9d5864ead27142438f569189f617e2b47c59b0bad59963158879110e59943285419a8321b6a8a2d16122895a3602c9608a617146c98552978c224a5a5ffc88d17fe45eab45c6730cda42eaa0bc875109a19541c185aca8170bac16e801ea3e3084c04b810d23e14fe64178010a543098425093f9005a0e94159529b81320cec0735065a0ca4a8444f49838c721baa418c84d10611a76a0b89830d3a05b494d940aad1340ec1c590a893071a741c380691305502e34e838700d2233c0b68983878a3dd249dc2390c451a7649d968713061a74a05568787d624ee4a4893a92831a744a049498d3a2522b42c63f13b1531e0e794c6a5771ce439b81cf25764b72b41c397137d5a062e989be92830f8c4a0567f822a162c2e3429d853a19e2b3ec4db0dd159ee21d96798aaa134ab3bc4a921f159d61359052ace71d4c03680692ce3165c30885daa67b4cf43af566f8e7a1cd41dd566d9cde19cc741566b81ea03e40cc5375a6ea1d72b34c36d07f60e42b33c373258d5996adb826b05aa0c52738c34904d60ae473856639e421992b30c9d905ca5512848c20921212aee05a85268ff70fac55d435d8ff60d723c9c4350f2505a60308168a3db01848f64e9580c23a5267bc8750ca923864708cf6acbf015c23b565d821a4822b2dc4ef0bf159667968e8903223dd2b2bc04d010d411637590450d3d595604a809b0a4d594e0c085d72be61752b28c18107755796af095e4ac9f1cdc39c8130817703f405d564d8c76117c32f564b8cce198431d8476ac931cf439a83b8ac8f00ec101838cac8b1a3c3a0460f8bf217fc307821f01cd590e3ac869aaaa71d648979552a72f4e5c0ab9376ac8318f41438660a897512c17b529f81a24a7ab1fc213237158f60fe81f902424cdab1dc1cd029e07eab1cc377237158de1f58ca0ac6b1d6c0bf85d6ac670fac618563187d63092b17c02f039656d2b16c599087158ae8a680759d12408403a82bb207540a63ad9028ac53325c90b8cb0ac4f35a42218d58976f0f8c5db562582ae4c1ab11c46d0a514fce22f93f2ac43149ca608528ac3f056c2dd561d82ae0f229f4c75727d1586e04b809907bd58660aa805aac13026cb045617abc24f32b0ac3e51a35584e5a783e71645517e0e6945ea79b165c9e6561186660ce4375558187d65602b07c21b0309578e31c86612bc6583602c865eab47568c7f3560b84b20bd299dc73d04b64cea955c21b024e060a826c02925553a9e753904d057e4282b04c429005d581e281863b085219920b8c11502e1394eb038e53032a3d6ab03c18f03223982b02c33d05ed580e21a84fcac030eec1db8221030957fe89785b2abfb3594afdc3eb18fd3c8e39f873d1e4557e61f58a48abef3a2483e82bf207557d61a082b0abe7153c24d55f189e6148270fc59f039a387caf7d18f0bfd387e2fc85fb09fe07348b3427184e2387c70255ed81ce184e30981c9839217eaaf5c7592aa757843a05407aaa6399ca03900cabd30f9468c55e7877604ac3a044b7895612dc74155e58eb64fa2af1c6390dde487c3304be597f60f8c5f255e186ea5782460c053118157360bc81b2aaa75734aa955e186ee00ba2bac5450ae9395e72b85c11d3d577e1a182b08003018c00055dd8472576aa76d4ed2b25576e2ae86249c2f169c90b857f1c2d573616282b91cdd57161e090d0ab87))))) (q (q (q (ReplayFast.packedGroup 6 0x183c27c95ecaeab1c1c94e520581224812a9fc6372a7d5d4e2eb811f044556263579588aea30bb4134572387720eec1a09722ae9f18a47a1574d90ba21ac0f58622ae9709ac906574988764a2a84bc611212d5d1e1b688a4ae8b18442cb92e4ae870f945b05203a4063362ba0c73d06ee0dd4184573f827a050c57750178c72415cb8e93bb04b201441879016a68b1a14b504aaf88c6199a556d3c5276e06049a247a98f522abc1f18aac8f530fb43d4573d88621262a82c0d12a095b8e014802d12ba4b6c23d4a8798ee31b42258c6e9237246c543813f028e295a543ca87027a326a990c30b264151a60fc804f03ed4fb602a805103f543c609294689c830b94b79802121e138ee32f927f0c7652b26f8c12103a937561238ff09b87370c6ea8df0956b5b8c65248e78dde0c642a693ec8d4f239c55a86a70d761ac471d46a7956a39043258ab50d4d5cee3239056ae730f5447157378096021ab9ac2e506315cce2b0871ea6af10dc281472f90ea20043978650a4231b0c9c9835524213d0e225864e9dc304cc7a147298e5216a276dc49328093b46015801b02b90c0e04d854b26ad0bee1818ee11da20bec76d5559843e5562b98c21f237158e61b99638ae5f1cdc39f83b89d3b577c37544b39cde12cc74e53ab8d4618a49d5572d80d60a8ab95c10f22a9064e0c98ff0ae53163ca585727a7ba165c19c87150c224b92b92c6f313055c7e27d86e8a4ef49dc64b536b85da4ec493f535b8d761952846c2e50ddd415e27b86eea02f02dc068810323020bc2482c0cd11be0434b468524907314842938103016d1f36058846f0a4d1e7639e8735076d0d161a2935a89cf03dcb8f43079e9a078475840058a6203bc28585e303821f343e588390f3a139c00280a286070c1c82b8303203d0c1e18382ff202d0d8619a836091cf239c84689051bc94d7e278929ca01b14749b54367a6be3a5c1b3479581a20aba151c25723dd0a0e19d91bf063100de15d8251006e403414187d90f2901e6151803700f15c8e13182b0ae4301348ed53218096487a558c08526422ac2b8fc3250f4d47a629784a523d15c7631c86649d2b043c74a57098ee21d0217bc3db05ed1a4e34686930e815b4e1bb8127075e0f6ab22c68b2c89551e1ba95472ab9482629983310f4d3a5619c9208890b3a542425271894a49c2b4cc26505ed570e31f86e50d2d4e3634482b089171f04417848aa6bb17042455329841a47d2993c25726511ef603583ad0e8210b4095912f0b41121e1a185510e29108e21184868ad71c742b542a7854e1ef40bb51d18e364d7203cd1d100f145262989148a4371a343a0449b898e1a24990849aa3eb024419487a6a3df10b499350f7899e0222806c0f500f13f162a596d29d5b17d46fd4ea3825657aa74bc0a903f939be7378e97095a43da737c4a509523a8a736c58f0ba9399e72683e707da30fa5d7cbaf1d593996af092f89cc7161c48c4e4d87d60fc41f28bdc94c735ec6b3938d1af129167268a6307d62912580c215030919ae20f866a9563006c24d4a2d81225c22512cb6f07d62d023d0c0eb24351c0602781628ad71424b4c42c98f4215aa161c32b0e0100368f78e95001a121215ec2bd204640f415d8e8c857b0b2416182bd1ccd0b2680682c91cdd08761ef821d07b1246e5168b0102862b32165cfc52b8508c611882ca8f8b09ac2e14231846208e41198a9e84632db41188aa2859728e4519823514490b1e48d82c705961f1448d82c7059639923eacb3329d22dba163c91b058e0b2415e8e6c8f8b0b04731479b87da0fbc558479782321e6c3cb879d0f761f143ea91e323ea06fa74cc4ad094a3a62b8dc04d01095c660838088ae2f0f8c1f2894cae2b163ca9f5713897a197ab88c0d70196025404c8365062d3af62b08624845308a475e491388da5952484c9ed1212244c1f589e6ae1f119c945491393da1b0c1f58912921325e43618908ae1b026c04a85249233137c48c85e6ae1710ec9d25709865247b29ccd3990515402e39c873d0d290d6635084af06b10b2e16182cb0592402ab83c52b08c65952b82c317051527b64bf83eb13d949e604c809724f15c0e04d80990ddd080e4178202ad971d4431f96caae0300b4015837cadab18dcb6a55cf8b0e137cae7888b0db53c862368f2125d94ade18c831b256e48cab7fc6bb0e8e54daaaac0ad06320c6c170810f2aaa00bab7ecabd15fa3cec54f53478d764d1ab7dc80b08c2164ca5656f9adee0b8450856f7805e0744ada56f588b613cc29356f38c7200ac172837b13b249b41ef854d03a213f2b78c099013649b2914c47324515bbe17285c32ddb0c6408080b8add718f414392ecadd311b450194c115755b9e68d94131b115b9622593c6adbf5b7c65056e3995a159463856e19f6e331c3558ccaadbf112c6484173822a05ca151c25105760a8a5cfcb3f197a09dc5e24b2996522e7c60d4bbf84ee2efa53ac3eb14e920961c19152903f209440f4171841a05c2b6ec10b0635384665283eb1b152c0e581814315a538367068e150d463842704c6ab0d6a3822707ce0b0d4a383aa5ac759077d43ae87594b509261b4ab6dc63f0dd55a4e37a969327695b6631f96d78e0e1baab32c3492cc95b5619d869eada710d42f88504ada354b401756cf876e0eec11095e7279e06128e5d3052395) (ReplayFast.packedGroup 6 0x102c8a9826b0b865cd408080e709e213e4b77801703a91f161a487c4a9b31abc54e51bb957a1fec55589d90de62b3492c91bb159622cea6c8721113622cca71942ca9b31fec55583490b8609ac906942ca3772aac55e87fb2cd21c1c55e925915561fec54e83552cd21bcc566942d0e8a4cfa7cfd4d907d646ea7acc7550e810b6612a832705b13d3e32382e30dd53d267a48207040208347cf4f499e9207fc1048f589e933d3c7a4577985ca0c5ab69c06b005e0ac4157859f0e552ac62a695df27d6167cb2246e78d922832098c09b06764dbc3ac95e10dce44c428196d303a2167c098449b898e126c344802d15620344158456b81f612c42b5577399aa5da691d9290aeb703ac80a5759819e038c2bc572f8a121b6a95fd443257e574a87bd0f722b91e563ca8084ada3019c02496d0ae27053c0fa56c98d4e1b2c86851d18a664742b5bd11d0e324272b3fc10f0af159a61728982ac2302d4a564831a2f620c425c55e78a9a4faaadec2e304d156c62ca815caac352c439d92ecaabb4b2423186d0a40b094c9025559ac224a0aa7dc58f0b6613a4a7d96c8aa1f158439254fb884e57caa2dc58f25de13a473584270b654f6e8a396b6a7a35c7401a535d820a48fa985d5e1005e191c9e7529b8e8a1acc3af52998d9239d2588c6c316214a56810907d057240ea947c6c1253149c6231971ca4730f040da51e18a9a13f27d3cfa70cbd058e015801b02c5472e39e873b030204c2730c75b1cc143deaf989ca9f5754b45e54fa7a5a20a243334309ac820c227cdc4c32e253d6e54f86c315f939967dd83cf20a939862eb8a59ae5e0d0452c4a8b81ae57845454b039cc2069c7ad4a8b8eb647847324a2f821243da09eca2f160604fc09e8ca0945f2a2c517814714b9380ea578e029e971cf4b914e598e7a0ddc18447e19f563e6c7d38f4b0fc239628ddc3f315d946b665e8acb046a318a896c17b1395442e0438192a1f744ac15b8343130543b66d783eb19953afe39c873f2d312b9e88583e507e62b9a0ecc12d03b13aee75d8c4707d22b1275dc3f307ca2b82755c7470b0e180c3ae95b10b893a661f580349cdf35641f58c709bdf15942af8dee9cd705440ac802e8a7314ec9ae42c38a720b0a733c4ab1d31387e10c824a98f700a463d4cd78a6a3aaa66ac52f24e11a4618695bc890f1a442434ccf85f2399a664c63f1cd5330601996688347068c9474cb78a824c2a655c06b2535086e0468eba83b7086c0ed435d81ee0d72005d5f7001532761bb95e6991b1d1ca874c7b802e387a270c3752ab903fe07f84e098cf17d4aac4bcb80aa46b25a2c2b305620e1c18e91ec845f08bc7f84acf80a610a428e84788cd717d48b044a7894e19aa52cc7371d7d12ce73784b321d925ce91c90b692e3056c0a9877491ef118c2904821899e133450147b19d12455c863472786820ad2306c44b23951616aa7886b10da21d44598727278100d601a8cd489d718848dd85e68977106494c4035aeb6335c25d84eb252a00d46678cc10c4a3af42b28c8d287e31ea275d75b19ae330427585550ac232343b188b129f63324bad88f7193a4c14a2d915a8977335c63384bb168913aebbe8cd68977319c6608235159e00d4667975b19ae23dc64e85610aca323463d943f199259fc11dd3db0ec500d66338cc109d612ec1178585047600d22c2cc6719ae5d6c9e888b70f120d3225dccc118ce335c47b8c9d2eb613ac25d8c8d046a2b3c9e888b910de22dc3c488850e8a156c37d912d0c422f2c29d80b50cee1cb496744eb99ae5d6c66088f7193a4f4445c886f1162189475e8565191a31ec52c843b08c64c14664403592e225cc06488210f4a20d43d387b109d600d22c1c57f259d13ae21d8cd72eb6330463393d1116e1e2452c8235159e12ec64694fb08325de450144bba7a222dc3c485612ee500d666b975b1982319c47b8c9d27a222c4426881b10ea16bc8bd92170b4e32ac65b872d0b0a160c32784eb19922234646803518f6118c306861121f500d645c886f116e20cc2b284bb0c4a00d411c8235029529666608c6719ae5d6c9e888b910de3af464686250aaa0fb4ab08bca869b0d3437e872091ef335cbac88f719565e04bb48a58af07184472e94c925955e0647b8cab19ae330463382390ec622e44378ebd191a49cca508c7a91ef335c6608c670e8e1d7445b88b90f1221bc47b8c8d2eff1584312977388321c9247bccd70e8e23dcbb98aceaefb2d14633577399ae1d7445c886f116e1e246608c672ee644b43128bcb044e08e498d815714b15dce66085550aca5dcc63d577b86925de62aa8724aeef18047b154518c52533c35194511e850fde1fb87aaa427484c89c57718d764ef4a13567f8aaa10ecbb852558afe1d1c3b0920f116222bc45c884d10ae21bc98a917b0b8e59fc31080430402063c0a580f90f624952bbac565218d5dce2309771940653eabb7c82f23d15db60ac84690b6d5dae9b783d8aed3468c8ad5767855609a2bb2c36d23315d8e22b85b2aec350e41ed543b8eaa55bc1b9840928754cfe99f875eaebf18dc976546b8eae124ca35575d89261d5c2c785d0aeb75d6466b4b45a6462d12bacc6c3168912ce2599106aeaf13cc22e8526abdb1d5c2eb46f189ee1bbc376873b0ed617e20ebc5fd0bf2075c39b873b28aa1de498e86f08c1f)) (q (ReplayFast.packedGroup 6 0x1fc0c6820307c21f4c80280811e811f4e0d690c687c30f8432987d3029e2b9a3e9c65307c207dc57342038242080a1b0c1e100fe133402389090982095c025806706c25e0422c8463276257843e988dd029e211407f8202908b053c033804b12121f443ac8845077245640fb4ab1882e3dea422d1e5108a06d2516cd8507d6327a3e9c4cd06c25e040338047121201fc0f08759009613043e884592bc21f4c8ac83b9108b1c441a247d38096095c03384cd008e24240f083610eb213043e8978108b20a2c156868b01825b440da96b323ca0c5c38393fa8fa3095c506829086c3095cbc284c104ae1334157834306c11e9e7ba868f21511e5e048809320d91a3e106806101f62114777850b218114b629785330a5a4412329c71d0e2e4292053c4cd014e593a0f0c4cd008e242426082570096019c0f082af1dae0d0c92183618cb61d4434a41e1852205e49d84081844e3d248728f8f1faa04540ef80811e16078484e841701ee08f43e987d10f761f1c44f927b070e0cec838408183be095c076803b01021e5c050841705f20d8484e431f814e011c4849147009647e492496b523b6495c1c380e9063e108c7c786531e92401444f818f1d861eec3e9823d21ca105c84e4653a28e4794863442380965ad43ac825700ce0eb4151812b2f190c7e8a38f40814f011c484804b04ae019c148865b08b24ec409780a72d6a476c06895eb26c9029e12b8067008e24240258291276204b4097865b014e451c18f9159218d0c7e0da8741074a48e2188cbb3165e0d4c5bb420384ae0a440da865b1cb24ec41d2951c83cb36bc3298dbc814f011c48482570096019c1014047a28e029c02381e51f21080e093978683cb451ca6c90ca83c30c441b0408183be00ec928838c808f012c12b829104060d0c7b082572bbe1a2c334868f2d6614e425184c10102029c0f0852f0096019c22c8463063e026472c93b12b5a5b4c06087bd1e2a3e347b78f55084603ec413879903ca3ae4187804683cb00ec0f29338863f119c22c82570406577c33496b30a72128c2608081014e07842978a2d012e025418f8f151f1a3dbc7b48f551d72108c07d803b05fe079480d8826863f012c06591db00460d0c7b082572bbe19a4905919129b205fc1d696450b42177482f831f1fd2426c84480f906521e9a18fc0fb063e43143d3c0950116025c29780650846209c41488350f4e335c2858ef904123b1a516c45904060d0c7b082572bbe1a2cb5985390982029c0f0804b00ce4ec475195df0d1619a4297806509463e347b78f690182024c21180fb063e3d5441487a7162a08243bb8f7c8407029c025825700ce080cbbe82b101ae03448ed8291276205e47ca42038a72128c26080a703c2434476b866904ae0abc18e91c10a5e01948ac94d91eba3e347be80930406108a29cc25700960d0429c833b055e0394148848b8852122a29cc42904ae012cbbe936f05620394148848b88c6260c27f43418852012c03382572c12026c1a18f612bc22ac4231978083c33e24a6c90ba814f029c803915921a104c629e848a81ab083451640c780c2428c83990e701f64ca2060c459012e4ec409795ea814f020426084a30096019c06380d5070e029c9b7977d0d163d1444f87c1105e44343348099018214e421486e52bd63f1488f40a7826227fc75984a30982031c06a813126ca19a41c380f90402089c0b380810096019c0f091db031a06d48f28f45022a227c3e0882f014e030483590e1220614b451640c18a5e03020f0c0fd062d04c625184c1018e03541c380f90402089c0b380810096019c068834123b63d140c680a7022a4454886907321ce14d451640d581f208040308257067646fc15791c11dae034418e83430cd2428c886907321ce448c2978091082e1c6c90491eb10520be417f80c1201a3c3a063d1472235029e12b960906ee10a414881b50cb6118c1d2813115621d044c1859f2ad102068a3978b014e008c0158125018e020406a81ad21950356092837704ae012c8ed80d12f1a4d92063c04b04ae019c0c691db21a203449539365074a3eaa040c0a72f120204bc584c1221a044c10080f902420ddc02582570a5e5e3c9b78fb51689029e03382572d1a0204bc583870982451c251804b2f22476c0c69787012e035c9b28669014e4424889853503c1029e053808b012e012c8ed818d24560204bc583872f12130407c97932175029e06b93650cd2035404a8099012e012c8ed818d01025e2c1c397890982451c25180c703c2442405388c385f23aca0f0c0c110561a1c8f18fd88183108c88a40a7818241ac78191031f9a0ca428581e121c2230c0535793840214bc8f681191fb15e46025825700ce032cbc3578f824a5e36395829081035e2c033978d0102047c1d683b301960a8abc6d78b04ae019c7bc978d254e48ac9b283a5073618dc065952d05455e3606880811f295e2eb5a81ad21a15e2645f9006af0f4ec4148577daefa5e02bc2c04b05215e060259242aefb283426093a4a9b3069c1d196b49f5739d431b8faaa3774a0c072967ea2bf16c48af5153a2022af2394c84d0e5113e68a9863f09f1454e5558abd0ff6276438384f989f24962476d08d0a9a2762459c051052113e65668aab157a1fec17288f111da53648dd873d0c724ba41ec821d159650b445986f30dda) (q (ReplayFast.packedGroup 6 0xf3c86e4173abea059c7a4936f00c214cc0b98fbb011e04645a281c181f23f9a0b9d1d10122023c7d640c1818e011c0d681c302ce001412b80c11dae57d429640d58a660c9438d8702818f070c12b804b000a0ecc2b38ed72bea577c15880d1018e43a410691db0522192c0c680e5070e128c06a88a9221e43f47a38577083e04540218507108a05ba06ac0c701aa129a063c1c104ae0ecc2b3936f1dae57d4aef804b056203448ed81c302ce1d5414583170ef20a444c1818d063a039406b838700c20014251806704c215ac45e84c5094e14b472c85bd0c2245640b993e30f7e1eec3cb881510ca031c1ae820d08020b0c84e8fe701f24822161c719082e3f84161900286bb421c8728ff70a660d722b5d09521be08340b787bf102a100420b90b922b23ff2253c3b31dae095c15880d101ca57d40e18167000a22f4950852c84c3019c08981151f4e126c79e41c184ae0ecc2b3936f1dae57d4aef804b056203448ed81c302ce1d541458317000a1de4148818d01ca038406b838700ce11fc0b8861d03fe07048f18261041a05bc089811525a200bc78c85f5087109867988fc3113e3fdc0f78248838300140e182570766159c9b782b12bea3b5c02582912bbe1d543bc816705160c5c03380d708fe05c407080e50c3a177432584a30f721f1c41a881d04c243647989063083e045402188ab08a6438c28385f511ba3f0c0ee8207038109863e0882f0f7e20543dc88350f7600140e182570766159c9b782b12bea3b5c1c3804b2bbe1d543bc816700ce035c23f817101c2039430e81ff0bba14f418e820d0802100c2b584a704c2415473288ab0bea4262130c1c3041a0ecc76b87550096095c14895f526de059c030800500de105c130852d20ba1ec407d91f484c345641309269200d15ae8478417216645647fd417382e605d41068f3082e31d6c2eb89cb0e7e16da063d11b0a66031a06ac3b31dae012c12b82b101a2476c148828b0b7a577c9b78983031a035c1c395f50ace070c0028067214a43a487e8f4702e21f044248a0d117a131424796b91f4e448c88e80d5239615ac3359116941b095c1d9856700960ac406891db052206340e18167000a22a44e591570cbd22a6aef95f526de447485290e91e8e41d4887852f01f6083408a8091168921163dc881d08a51f4e883871b2129035688e90a521d23d1c83a912101f6045429880d48f4f38fc7158e0b13f637da38ec34f06aa308a347c41f074916de81490128a733b7c7f392a31e550ece12b804b23be03020e1c00504ae011c0e183b3014e095c02580671dae0ac40bc829101ae4b44b5c43b380de00140e183b304ae159c0238ed700960a4493f95f50a5a577c8ac8f970a723db42cfcab1160514e629c8db716e236d43618f948a73167c29c8dbd0dea36ea2cfcb750dea2dca29cc6b31f2914b6b2496b88767070c06043a580ca14f48fd434193965ae20e1c3411dae070c1d283b31ee9122e73585b683870ecc12b83410562039407080d72bea4dbc76b85670936133c002804b00ce0a2c14886590916070c13082a30c3a175c93294468387039407080d7070e019c52c8e6107721874af085dd2be210e47bd8c67062e23740ee8f671ea6082484883cf101e1f1c0e1448b84ae0d04afa83e1abbe1de21d9c25706820ac407280e101ae577cafa8ed7008e012c03383b3075a05e40bf829125a20f82211c5871af50f8615183618c3a1de21a0c04b01010c7e3a3934a860f44c418b42a38e8207fe2cf81fe840749042cc944683ff167401741e1a1a61c6c83e40ff9a2636f41fd8d528183001412b80a780960a4431b96b88103095c8ef40478096476c0689365000a095c02386850d165ae2023c0810936011a040d6b50096476c068936504ae1b9c14840478096476c0689365000a095c34696b8800b012c12b8067099a011c48480812d6a476c06893650eb2029c151820301fe0204b5a804b23b603449b28759099a011c484806704ae029c26082a30226495c8fc831f0846078492183b90cb6283406083410eee3d5c7a68f731d623ddc18381ff0009078626680471212012c04091db01a24d94211831f01fe5ad43ac806704ae029c26082a324ae47e41b081e10ed61f421b0c4cd0a7107868f281130fa259140978f4904523d4c75b8f8b000a3e4a07fc0810096476c068936504ae0784266804b0102476c06893650982011c033825712125ad4053875906c20c7c0b382a302260e1c8fc86950e8256b41a0812f0b3e03fc1dc877724ae19a492484c104520f8484a9099115242821f0d25703ea0f845898b1115450f8638e925703ea2c245868603219d03fe266804701025ad402591db01a2019c12b8909014e4d943ac84c105461a543a0812f24925ad402591db01a24d948f2925704ae1c1c9fd80fe86c35ad402591db01a24d943ac890904ae019c1518203aa5a078631b829081ff0c5c75940a786ee5e1a040c4cd008e242426091470946012c12b8067031a07841b085671dae4dbc15895f52bbe0e1c072831d1756122c22c846327625784089808122b222fc1dc80a72c9e14b407f82030e2e1c7477190591ee2422c07780d4840714b4089818d0f2e3dd4101820d0d1e47b40778ede840714b43d390868103095c03384cd008e24241b08ed7228e577c2b38bab2762012cafa936f03c2) (ReplayFast.packedGroup 6 0x394c98a43a98c025a0c33483a90e8a1aac3af88b70f1222c4426941501ba037c38a86012e66180c4d789c525ca16444db917b087651648c043a98c0201b403485d3137e01b4034910f0b823e5a19ec2c51ce50c8e39f81ff063b0bb41ef430780ae19d2161c2e5051f4ba41ee873d0eda2762130c74107ae5b0a114c6151129070e0e18ea52cee4422103c73d0e721cfc34d9379201507d60338069036d07a619e8ebe838b136c89441c39446399c74f41c1838234ac2b08d2c838315742b28d3682eb4dbc7a8417388da4f920b1d58902d61c82098c6f70ab21c7a08cc6f52e5e1c7a074c13f2629035614d880c818f18f412b866081832ca45cf40a78f9206fa040d0d100df01bc5eb89f11bba1b1c5d4406f80de379435f8bb280df245c4f886b916fd011e0fa801f23710016033804b04ae00140428795019603440699365008e126c34680a7084e57842db8498808f019c0258257000a1e5404280cb01a24d94023868b05221a1405380c10eb201bc040928d06e63102040c0670096095c0028795010a032c0689365008e1a2c8a7810905221a1405387590516412422e95e105461494aa886e5062d01be04080670096095c0028795010a032c0689365008e1a2c1488685014e0304b9b875900de0a2c17c838726ba41240d6839b23de1d04946812f263608a406380d5154e1b1c58e40d58d8a1b0455440c79f2a401c78792a31e89030622f955281030014060804b000a02140689365008e1a1404090d08183012c0428109218d020625590b880df0eb40bf82a30f79011e002973700de011c0d690b8808f01bc00290491e0203040378081008e012c002808501a24d94b9b82570f2a1f4433f8759031a0e1c074935d011a035478e9001022a14cc8f68207041a083c7d08ff5018e3ffa06ac0c100de0204030804b000a412412b87952e6e021406893650fa24c9c023818d070e03a410080d51e7e3ccc299850f007e230c45a40d58402023408a906523da14cc18340c180de012c00280850212441a037c0810096001482482570f2a5cdc04280d126ca1f44993838702124d74060806f200a3c2c7a0828b05f24a8a063d5e52e7204c2037c06f035a1ec2060c081008e012c002808501a24d94b9b82570f2a19a4074914f26ba412406080c7023247a4415882d0d0e219406a81ad1ddd035633483871d5e227c06a8ece8233031c00290491df5031e12b800500961e54b9b935d010a03a406893650cd2011c040808d018e0462098d56d11c50466297818d070e3fec10091ed022a3cdc0d690b2818f47a408c88270c961e6414782f9252103068528fe71dbe423c100808d094a1a3a040c04b000a0214068936504ae1e543e8914f010203040638f6c8233143c01f84a5083e47a440f8452818f012c002808501a24d9412b87950fa2031c04041139ac603e61f58c7c818f03040258005010a04249ae973700de3e5c7c7871b018e06b47ba40c784ae0a440da865d23ca167c7c084a51ac503060258005010a03449b2867f04ae1e543ac973701a6033c065914f26ba01bc033919129b20eb40bf955b05220a8c32e861d20fa434c3d8871b1ac636a425293608103230c7c380052e6e06348a7935d209246440cf94d92ab63cf478090df1ffa07a4b234047800a453c0239095064a443a023ceb30096001404280d126ca095c3ca87d126ba011c0409009000a4124b9b804b010a042412b879505f2447406893650cd203040d690d281830e1c148865d01824a8c44f8efd2ede1f02060ceaf1e725da48f44081864a011c0258005010a03449b282570f2a1f4417c867f0eb20e1c8a7935d209202041d48539094e10240e24081864a0cc48434047800a453c0238331064a02048c89086810300148a78f6c808f00148a780471ee25364841404786463e5c8c890e8800b012c12b80c1000a0c748ef9364801b04c40ba40058182095c025800523be57d2002c0c104ae012c00291df26dd0016060804b04ae477c02380c10936070c040820f099e031c0d6818d117e001425182570096019c2b38ed70562577c1c380d701c2003407c85310226170400480fb0381044e08980fb02e5044e298820f00c213147e78fbb1f423ebc38d8091229103e60c690cd20f642dc29f820f0b82002407b90048103030424d84cf018e011c0d681c3000a095c08c850701020ecc2b38ed726de0ac4afa80f9218d00360b181f12e0900260068009090903e60d6816714b2038406b88bf01f208041068f4904c23fe409085f5058503e60d688bf022603ec07c8fe2822714cc0d681671cc2039407080d7070e063402584c502260a2c18b81f11f7d044e0c68533070e1314025806711ba058c10d91ed02263f5c30e930d1c91058e09082c3005e4c340b144e7811a024c76044c5811e47da253c09b0e8210d4b6844018e820d762f8854b2c050c1e879850f1e09046608c80818182031c02381ad0096095c04095df21a50b0eb1c83d9237109860d681672c9210e43aa96d0838b1ba418341198182012c12b91df023105ce07c8fe48233095c0e18167008e030476b95f5018e06b4b2488bf0ace126c1588e6114b2039407080d7070e4dbc37984cf031a001425187550ef25b4430e84390bba17d40b981671e9241ec7ea8061011e04648f187b90f761f1c0e282610a7a139c8024261a0ce)))) (q (q (ReplayFast.packedGroup 6 0x3ac3cf4323988231dc63f8a491c0631d411c8763116222e443a886f1d7a31b405a85c1006a5cd424d826b06452a9eaa6847884fb09f45924aa3860e11e2545c4f72ea9296605a95aa94470b8c377434386861de2509c315063228460808364941b583cb5749f1a5565aba191cc7f241a31e2000c001064520de000883682e300040b842a380020a8a0ffc00103fd16de00085b68917000424542038002080a4f4c00128b5278e000930a93bf00045e549d7800239aa4e8c00115150c260008308938b000472c4971800225c2307c0010c1d26fe000936a936f0004ba0430380020c0a4d7c0012dc526a600090f08eeb00043ba47fd80021ff24c6c001155925ee00091f292b300048f7495580025a324a4c0011d290d16000834492830004b7c492b800257aa48bc0012ded243e00092d091c70004aaa48dd8002500246bc0012bfd234e00096c6919f000450848c780023c8a462c0012cb9230e000962e917f0004a3048bd8002582245ac0012c2d22ae000953091530004af04855800251ba425c0012b41212600095b4908b000496d4835800252a2416c0012965207e000902c901b00049d847d1800248ca3e7c00126b11f2600093408f8f000484247c180024ab23dfc00122d51ef6000923c81cf0004073402f800200ba3ddc001225d1ec600091348cd714244a745c1a78e4e5421d826b0b8101be037866a8d7f073cab7469b8c8a4992347d60f077101be03787970f2a01be35f8c41082601bca84868f1aca17846ae8d5b0b02315ca4690688d1f57eca84806f0d7e03e462083eb0d6a104c63a8c73291e261a23ac70728a901be23a85730f621a3c037869b0f791ee625389d88f63377c6ee8d5f0f1b375c3d88dc68d370fac34d47198c06484a35fc7991cde1c643dc95fd0afe1d1c08986b50eba1e3462b8d5d0d7e41a23c6c3eb130e1afc63a47198f721eec38c878c8f7b1a746e447bb8ae611d403747b99abe37446eb8ddf0f72371c2bf83ed180202d496791388f7337743d8c56126462de23d1c2391d791e6e3cd8aeb07ea2f9a3ccc7950f2f2bac1f98c568f2b0fac1f78abe8f1b374c34c8dc08e331c64afe878b8f16533a38ccd5507d631b2381d1630d3d1c0600080b52636280c55d91f103f51afe05a92ce85fb0b541a493b280df372c6f282fd1bb21584369806f21f11a76037856a8d3731b434cc6b50ad51a3e6aa8d650bc215aa346c72d1e851a2e13d86a9239d19fe05a8abb03f6136cabb46758c7e41120f3c60303ce466c8d5884b03c6284a0f3c1e72e9a4d22335cd5707d631ba30fc0b5063117d63c496650e4117866b186b51ac917065018abb0026043ca5c451589be14522cfc561217d15aea9194268acf159c1f383e317cd159e5ef83ed1a2915661729545211914f600081cf270e13ecada453b88e64f642dc4539a98e3ea2296c52d07aa5a92296c4f70eee1bb228fd2e51f321cec27b90572d8217f217ecdcf05fa377a262c00103fe5a4401744ab8e82129e000924c89371c1cb4244858c221752240c1cb2e25107e17080b5083e10ac21a8526883f0004b17802f07aa540a1d9c0011f8e4b7417081fe871758fc0fe424980020254380802f225e08f622d85b2841f1704bb941f58216474a0ebc2ab0f1906c6a2086c11d950376087923081b72154a3940cd8c621782036c32f2eb500ee01d838c80d7397c745861f1d0d019e1aa942e80bb1aac033400181ba01744a0800080cf1d1403340698dea00d2033c6f5267d00763018fa480030f040004013816a0c6a000c05d0026503400e805d0002255200ec0db019a01a403381f50372055c124400181ba25eca0a800101ba2522000c0dd003a06c4000895900da01a42e981f50c0204cc96b40018362007402e801301b60334036806b00d2019c462824b11a63d5c7f58fdd1cbe1d24899838b241e22ec29d820f1032000420d41b181ba004c1138f6b119d007606e801300d2019c89c857f116221342d48133003a089c0d8401da27222c4426917b087622e4437851f00da019cb3c86248027075c03480670026063400e85a302c259620ebc05d12aa017403494252d0e037448e895881bf5a247ba40dd87d601764f1805d121d027e37a871e80bb017406e80cd06ca027c03580671d4d027e4f486c3013e017406f80db282a18744f489bf0e8e1d7c45c886f1f4a26bc458884d135201a4033930f136e0ecc2bf93751dc2483a04fc9e90d8601744d4806d00ce1d4cb3989c5282a506c4db8763116222e4426886f242e59ec310405d93d218044d4806d00d601744eb8751013e075c36489d1121e107c4ef823d0de6513c24089bf201e0c7a20fc06d00d60ea631f83978e0e513a11ec05d13ae26a40eb86c913a2243c3a8809f0c0201b4034862b2d0201ac03480670e8e44fc99f82c5057239c42e08e4e83af01744eb8751013e1804036806b00d2019c34c94050d361bcc4e88627090226fc3a38e57227e4cfc162890e813f01b403586a10d6a50144e8405da82a0ea437a89df0dfa14fc37987450d5618040368069072e06342e989bf0c06182c4e2805d0d9e1cec972405d8ebe22e443788b11036231c06d80cd00ba004c4d78ebd0ac2390c07b83490f461f3c11e81dd07d202e40eb898d2ef2136c04f892a872f18041cb869c876726fc06d80cd0496235c0348067136e) (q (ReplayFast.packedGroup 6 0x2bda767c3eb19593b2e23085289d8f11a4761c0550b753b062da976313ad3ae61f293129d6f1d24a854e598e7639644874eb3a3463a4a758c01f176d3a6e1f38d1e9d271d5c249858f2ea64bba626c6130b2e517cab249c5938a31341f38bc697a33a4c1f683e317a13a4e66d83e717a52ede7268ccf176e2ee273ec60128d537563ab8eda82e711b40b94d3587c634d26e4cdc906293396009831b015e592a3cdc01f0f3512c661d83e519c908c61188dd486b30d6473e8e9309623a6a25bc4b71d0e12bc85b4e718b1e08f44eb92ee97c739c41f183ed17c539c65fc83e71a4d399690b8cb89a570e0c9954be196660fcc54f4b2387ea0fbc59149c587ca0fc45f0498988be22aa3fbc45d0cbd0cd64c1926d0e1a13f20ebd36f066904ae69594048223044420487f6822308840888ae70c6e39c43aa89090d42262432f83c91cca59040eb872b12b204ac1dc41d795ce24243508373138a075cadd4e6585164cec15583b693132b9c31b86a12c1904464848e71131201645738637161a116449588a90d420444184812f07b61fde0eb86b107c62cc43618c528d632ccc3618c6883af0faca904111921239c44c4805915ce18dc58684590d6222a435087551ba250fc826835f05165cb40eb8e65199250141db83bf0e261fdc0d2817d01ce04449d78b21803e39346678b2117713a9e028805503f93a8e45f81fc961b56ec1f58b0c9ce339c4110c22116852d8e31b9405084e55fa586cb0d0d822d8a74ec02f121e40a2358c6b11d3a2d0a590c3ed07c62c843618be2968756e45a14e9d9d3a3a8a752ca9d0d862b42751d5bb0d631ac4110c3eb04421b0c3598db49d3f285c14546b18d623a763aa8ae712121a8431b84932b5a50141558e95901a4e92745c61127852c962cd8dce8d632c943584e6788be399a5a8c46d0cbd2c9657386372b5a1d5448486a113123a2c36086c307e20f945928b512c8219841b989589d170fac586cb630d8e2dd20b9c6a102e6199c0a98b0c9cff189ca1e4e7383fe17e25bfc7bb16fd393e3b088b1109a2004a1a83849c072814ad6972c9bc344f45a34b4396861aac5a34b7d805a2df2110cde116e9047e39a873d0e765c8c08f818501c208847014de18d562dc25d6d743168d2df6015801b1c9d0cd619a82b09413034407285768d631ac45048b7d0d663782358c6c70d821ac45d6498993122b9a738cae70c6e1a843304b6396c61b0c6b14e6b87360eb40db4e678c6e11cc63c4e658c6e1d6406381d70aa25012586c6a12c9a242432f873b0e6a2c32730cdcf02b939660a985b89caf18e4ad64e53a6de3a72727c9090d422034724c90f0cbd38fe23395629c5748840fd4e0b96da0fac59f448b88ce122a701c63d05621e726fbcc5d07c6311a19ac3350629377e15895df277131c66388d889bbb0f9464d4dd7829e57326e9d61518b9374626080052809373e3ad96529b93539418b448b8d425934484865f0e7618f42454dc788e6243a6b2c73d1ac937067448f2d032a3fc2422c66708ba21126b2d33b0cc106d60db935d0369357eb26846d02e6197c31e89d69aa718ec87b4d3787c634b61f58c4c9a57001426a4ce787d62f225eec45711552de61b9976b14091ea63d48b7907d20fd45ee4cd78b1e176a309c5970c2506e60da81b90092525264ec7bb0e8131fe2c8874098f31eec4954c778b4e4612638c3eb194530061db81a7077d2f9e1f18c4497bf103c0734405880a101c0734bd78e7e0eb42ed4835965220d25e5c5930f76275c23785ba97530e7c1d781b6973f190c39d864116ff275c2da468f86e61a3a459c31511660c5a5bcc3ef0f512d1690d95ec965355ac2da4b1d8e76173cb214b0d93be16e2573cae703cb1ad458681e4962b11a49694171830205c2588d761077d1a3e34783da961b0fac98c4b0986e655bc204960f077d2c0e155964295cf2b9c87647118e261c440734ae78d864c641f58b6e95630fbc1f98c6295473274b00498791521d0240bcce707d630a23fec5990ff91eb60f090c68a1302d40fc40f981f202d4284470b8e121c2c07347038e064a723cbc5872511087e1b9821f07b51e5640983fe80df01bc3cb806f0f291e7e3a887750e81126638387b709325b2a3c6ce7f0f423b922f0c0d122a114363a887070ef1083e85d8ef121aa432c7bc820f2169091606980e30489142e30c80e68a134c1c2da859506450e2e1c5850d0a161424773450da15e143c775438b9dda42fc28690b086470e2c0fd427d84fa2cd207cd3070b6a16ec2ca859308f22a8c029838a80df01bca66898700df044c0378c4101f2468c0ab83231aba357c6b285e11ab21d1c3ae88b110ba1e3405a92ff03f653f46ad478d9aaa08a446d84211ab50c8e0378c4101f2055c8d18323016a4bfc0fd81bd2bf60fac63a8c71257231ca191d5fb06461ad43b188b70f121e32114c1cf270e08a416190428f1b0fac63a95d90b8312ec39243238f1a377a07cc0f9299a261c07ccc4103ba0be407c8d5f1356269c6b18d6514ca178462b8d5d0ec622c443a83231aaa02d42e08d6107921e7a191c763117221bc45b8789116221d446d97331d7a3e9439296ab064a08b411b91c70f5a09eca088817241a5aa207cc0f907d60c8a556d77b14051e7e17c86d52e6a5de424d82e524924db435386cb20be3a3481e8ef10066) (ReplayFast.packedGroup 6 0x29cca088a468503122c140831e86db1b34868431f89161d243ae88b110ea3d84444831f06da3cf47b3436d9a5635fa18fc48b04a21d243ae88b110ea2c5c79b94111bed0a063a4875d116221d41288b6f1ec20be40ee88b910de22bc40388b70f120f1c86886cd1d660a047cc8f972e663e9437986010ea21de418f83f906da0f946738392863f1d4418f4f998e921d7445888891e7a08546c64f979ade504462c43f788c2280a18fc2810e921d7445c886f115e201c45b87891162206c43a8ebd063e5ccc7d292c3045a08dc1a586f30dee18043bc83f91f2e251c1fb4f9786d650448cc8d8c96df36a46d1941118c10c7ea8782819b2636bc18f8c6884a31d243ae88b110ea3d8445b8789111222bc5198b7512222dbc599862b272a4f1c79e82811ece2d9408c82509f274bbc9e58e889f230fac1f78a9c9f1f440486d4a2994520fcc5234f8d87d6450a7c5c15b02a6243a7c4c2bb05723a247c3d71920f93e0614d8c649efb28cc599946516d53dee50188bd2b193dce1f591c49ed70fac7b54f71992e18346434f6f8eba22c443a9749278d3dae12391431fe1289e1f78a269bef1d24245875d116210cc4448215149a18347588f3d149510ce6fb8c92842b0f1c0d1c91d042a4c7cb5181a3086508ce1198ff081d32af452380e918b53da61f994d09ecf4f1c21d862b0e924a2c7b3924518b2183462d4f6796ce18345b24f61a9ce4e547aed4e90faa09dc5dc4f579eae3d6e62e8c59299e316a7abc27b07062d9c98a8b689e6f3cdc6c642518c56201c3a4836b09ca4914b53825116d10c7e13d831e955b2ab40094f5599ea33e4a2186f5257e22dc16a8789275a0c5255cc3ef07d62ae27a1cfa50ac25ccc75e82050e4a5aac1928f429ea7359c26f8d7a9e9b2bf41f98c689dc7159404f4e3394e651946cf4cd59d7231923fac36d187d19de721805d0ac238ca16bc4931dc5094e14e83eb07c6323c37a92bf013e19dc12982d70fea3352695c48b0e921d744588889109a200453785a318c63d141b58143070a466c6958af704d63664a97843b2686165c30981cf1f521cb4573918f2922564a3fac82f0fe93d2637a97328c370f0c868858f25de4a2c0a984bf0ea6088a285c61b0a153d1e2548e8c9e8b4ea46314f43846e471a1c4c57f0e920e227a0c18703124c7cb4f81290052038417b4f3faa0a1f0279ed34b0c5654dc79cc26b08762b9a6fbc88909164d2c31595372a4609ac21d8c8315ce007c6fb43898c62515c241867b0712376a041c2150106247279bcd7f1efe318a58bcb171b09085648e81892d4608546e04f3598ca0fcc57c4f3387c60fac52b8cbf189e198c11c857b2eee32d2798cc5d0dff0fcc578429d8c621bfc14e4f258f760b849fe42fda57e0bf402e4f2398ba31940668c689aa73ac455544078c6e354a10fc407043d2f5e39c8bd687674e7c1d945858d7616124a0c0251281387e3648f249bab1b246ea4c7b8856457a4dfc10d1c3d24160158c7a8fef18ec3fb44e7811e139a0f4c3d103d1099e2c9826691cf239c37548e381562412463c0cb11c51e4e01587928c1f56cc46344af8b2e183a001c4af000526be04c89be928300644d74079857601e248bd5b3122d0cbe1979014919f56cc4a0474bab66233a066c74b01993c7611c94a09dbf360c53893ff1b21353e31593c7272a409c9a3843b04d62b9c6404ce799ce31740b68a4699cf327478c8a4b2efe294a64ec16d164632b25dad6a313e12c8e64187a319492c8600f8c40961b0fc45e94ae78c3e3cd455d48839876220c615443d887a18b43274883a8da004a2d8c01b0166015ca56458ba46e06fa25ac7510b150e3e3a0842d0b62597a030c0f7272a4f1c9608045096a10f41c8838f06de0dc403091d68f93401c20b90e68b171dd464e42518b1609423d8c40d08161f22211c4231af11ac664f83e51a79122e5738b0d0222242435088831642590424586b1044218dca1f8c0b274a0c2421d845918f61ec45168edf16451ec6110943f0d862a6c08883c10d421ec47054b21908e1b0c2f5c5eb2b91220e0888ae7161a242435088830d62088431b943f2afa302c9d28b21061228b476f843b08b231ec591d1b317692c865738111078e1a8444186c31c165904586943f15361ec62b087b1218d2a6e59b83eb16c9220e59088830d862c8c54d83ed1eb5194e32996b69793339caa58bc89a9b353c3528d4c9e3329cc1f58a5a9e2b1e046794f0b994e0fac6c64f05a8ce3262781c43b0cfd3c06a0992fd044e02bc311860107653bf6aea8da89df755d4b128ae399123c5c65942a185422b8c1f78d209df30fac6618a5b195a08e431187190c023d8c65c4eed9dca3baea4d8c689dcb0f8c9ea4ee3917221bc1f5823919323af43118c890c0202d462692cf0b0232ca752ca6f07d629525f1cda307d632f257bcd371a420f9463149c5803e2f8a3eecd8d262a35fa2c4c01f13890a861f183e915ed0946403816d23320e54128832d05421f743bf86330b121e1a604cdd518123c9258dc75116352c5e6348f7f1b251ac67718ea507de1ac2411cb170d56208a771c3f307d63d6a58dc7130d2d2c5e58d86a5162d1ec63a886371f361a5410394050f6259125dacbb50b4d3b867678d929dbf1d1c3a48d069db750c41f994da9817124cb20863718163752558cab129fe))) (q (ReplayFast.packedGroup 6 0x30a4a7c8c36810f1d8c45c886f07d630cc3d18c3a80e7122c03580890ec622e443788b110ea0fac6198c35187608e431586e3278e3af4135843b110501ae0448c27091604dc6798763117221bc45b8789116221341e3806b19d6050c3948e4f0b5e09ac21d811d1ea901ae6788cf916965ba467485611d7a3e9404f82270c0233d431b957d2452205c043857300e601aa09bcb4b184e03a6315827b0dc502260448137050228a2044c1371556122c0448137045603a41e3824702d21d243ae88b7110a057c7c883552b120fbc09f94f91f0e37020b4c2470e921d7445b888502d23e44ac483ef031218dc91480871f1a0fac72f8073157d062612386d1161e3fca0b4d57d046256241f7813f87d62b32074c137155608ac09b808909161d243ae88b90f8622bc40388b7110a06243a4875d11721f0c45b88851162213440083c717c2057cac48f3501d205a41f98c5b18ae04fc039819b1c9607b49fa8eae82d32bbc0b48abc81d3057c1e386c909ba3cbc798973f01d106261e38be12b123cd431b957d2452021c0c483f318ae01cc7c98f3102da065c0cc8e5103be4aac72d4189957a2bac1b580731f262bc40b691991ca24aac7a081870312396c73b8129043a0f3c56e422ba81204de044848b026e08ac13682d105a70fb41f58a3c85a31d243ae88b7110a0f1c168958926460d3c2aa947129f20b4a1a7d0370aca57e2169ca910ac229fa168c7490eba22dc3c48a390b8215542b08565146e51c451a426d826e09b451f83f1148d0a7632e8a0284db04dc46c88d5146608ac0ee808909161d243ae88b910de22dc3c48a6d04da1c9438f834b06ae1bdc13cc625129e08143ef426d8aaa15842b28a6728e22992115c1371e3108561fe822b083506fe1a78c1282d31d240a1932b28e610ec135949e826f05a41368279091602246a981370e921d7445d8819117221bc45b8789110a1f9c1e381bf06aa562499187210de6085414e853118ea01cc1688f8905a514c611c8d2b12750fde64b856518dd0a762aa94711c3e32fc2b08c8a842b08545918ca9287e2ad20dfcb3f04723c743128ebd166a1554a388b36826f07743a4875d117221bc45b88851162217464f8cc312ee25d411c893b07c61894300853118a615541fb9343197228648da8607087604dc5018c8f2bba158c4fd8c7d037e13743e58cd1053a03221fbc215195909e61368089091609e46a9431f86a22fb213cc7490eba22dc4428c691666562413c83c718c2319426e8c570aca01cc86890c7145e3a2213cc21518b909b61f5827902d202242458d530e921d7445b88851162213418f958907ee09b22bdc01303ea187a1fbc3c707ca0fdc31b875709ba15ec91780871d1201cc68a8d57182a104c6ad457b8ae6431c2bd8f2d028635f444b8d668af75244a96965f266e19921fbceb908260fda26ec6c918150fde6c08c151b3509b61e390d1042a35e46c781430d923cb49e5826d1ab10c7e5b38f7d07ca3dfc5a7841316d109e60b483eb0e92361458b8e3308263baa0b4c1690112122c3a4875d117221bc4578857116e221418f848b1aa60fdcac493230aaa09e41f584dd2bb231d42af8c8689bb0fac3a4970f2afa3ccc59143f79aa60fac59f82392dd23af454d431f82d2022424587490eba22e443783eb1aa63bf45a082392e1e5ba49b3862484f311b4501416987ee02241e3848b0e921d7445b88850c3656246a9816918ca18dcabe922904f2315a0b4cd5326ee122c3a4875d116e221430d9589117221bc3e188af100e1e24458881b10020f940b48eb90c6e55f49148d1504f3021c136c0731d1105a62bd90212dd20dac13c826d07060c7c0b3816d02d235a46b8858f0ea618dcac392290cca117c46e4169add2279cb8784130ae6581c0b48d5d1b2e157c9d14169a58615840b484dd217d279e6c58d8f1d7a18dcabe82272452442a30dc48b0e921d7445c886f116e1e245b68b33122224346a983f11e865ba45b243f798d23bb40448b7509161d243ae88b110020fc45fc89e711721f0c4578807078e5ba41fb857b84d60a1c1449473115604cc9f943f786d60fdc5da8d9302da3d7c1c1831e87ef35d46d4970f0826236c2b98d9f2c0e4e8a18fc19705760e5216bc75d116222245e6861b193d08ce18c9499063505a6b9985611d7a1be437b8725046e05a416281968113122c1e3808904621d243ae88b110ea08cc18f828187d6289a119c48b011208cc1e38f6a8467091c3a4875d116221d41e38f4517c218acb7e823316dd094669785611a7102261e3848b04a20fdc16b806f0da60a040398e8d01124fd49e5958a8503122c14083f789161d243ae88b111120fdc24583eb1aa63c647528a531e7a4c8c2b08a4a87ef0fac51842d794e6094424587490eba22dc3c48885078e0fac6a983f7193a0d54ac487210de6339c2bd8be3198e1d4c16b457b8eba22ec40c88b111123cf47b882390af634ae20d86012925339e12883eb1bee08547854c9d89161d243ae88b1111228b4876861b8c1a3cf464743f787d61d243ae88b910de186c5da8b41264615541fb8c9d1ee92d0677c8eec94e7094424582818e921d7445c886f1162222424583eb1aa6382c5a38b4104723cf475e8b3684a3122c3a4875d116221d41e38f6104a20c7c140806f0da601cc74680892796041474b431f94de) (q (ReplayFast.packedGroup 6 0x2bf407485f50aca46dc09886f91c86189430591cc803b04dc3a4806b09161d7c45b88850f1200740a281f3287e08ac55e8c6118ba316c6348c650afe0fd404f92bf00ba5624a2b83e90ad20dbc3f6422b86d6461476d83f30a7e515a0f9c7490ebe22e443788b7110a22c44268f9f230a07cc55e8c6118ba31a498a81eb1d7907ce19683f30d9206ee54f8afd2b122be20a2c06b026e00742458467261a051498894b11226164c5e583c1295a5bac8e181f30fb606ea0a2c467261a3e7cabe8edb078218c43a4875f116e1e24458888907fa42cc08c8c68803b1d24245875f117221bc45888b7003a08ac6a98531157a318462e894b128e318c62d8c69028a5a6c09c862b0afe110445281eb06de17d490986250efe1be437b860b0ad21e9200ec74909161d7c458801d26224c3c40584610afa3d146a9862b114a59540448563879e2f2a00ec7490ebe22e443788b110ea3e7c558862b278e10ec98683fd18c2317492c801d18bd0ff627283f315e2161c579432d8e920dac1fe832d0dfd14c629893a8845721347a2862b04560dac1f988a5230a14fe2bf8af08a6321d4277c38327290ff61f98aee879f0de4170834b87be08746f8432d909a15fc8bd8e7f114909b6599958918c908c61358aac842305540a78231223104de09b874900d6122c3ae88b1109a2174108826d1afa362c6ae90931ada15fc8bd9315087604cc196931b0cfe280c55d82431b2e13bc2bc426d8422122c3a481370eba22e443788af100e22dc3c481dd00d60634136834b07fa02d4a4587310afe5a9c4e08d591b2604c42b283cf0e3d0d3e37c834e87fb122c3ae88b910de22dc3c481dd00d6063400f89c50ace04c42b2871f0e4a584c31286f901ee0d44494892d04f10f3e39286f90c4a0d3e07b827886971d2409b848b0eba22c4426821100d6063445b8789117221bc136834b026607741a78d591ad23174aed8bdb07ca089cb73434f8e921d74458884d031a0d3c84985731aea0f04bba434f8e921d7445c886f116e1e240cd434ba62a589c995426d83ba35e44dc89b51aae06646c24211842204dc1368d7d1b1615fc24587490eba22c4426917b08760b42196c01f1d362fc2168c48b18c20daca2b93a51b4909b610882d109161d2409b875d117221bc035826d1aa651c4966931a85a3084409b806b04da122c3a4875d117221bc458884d1aa60b4419689c318ba0dac1f28d1b1e0217942d3945708764e946c7432d8e921d74458884d22f615fc21d93a506960dac19694571ae10d2e2bf87490eba22e443781dd129a4954632860328ae317c7808088865b4e943a4875d117221bc1b583e528ae348c4ed8f011b6a00746cd42d1917221bc458885d1af226ec62d83e51a323c046bd860314c509b624587490eba22dc44288b1109a04cc0aa814f1aa608c498a932b1386317421d890f286e393a118c9bb121e0c246c28b670d9256246c04211826e084424587490eba22c444488751afa362c6d1860d0afe18ac9e393951ada5d1c21d826b1a3e2b9c00f42118e9204dc108848b1aa61d7445888891e7a02d46bf8d8d0afe522a115cc5b262a3172108c231026e122c3a4875d117221bc458885d1d6208ac4ea8d8d1ade2bdc780821084571d243ae88b910de22c442688750c564e547ad838307ca13941158d79137634642c38f011af508c6099848b0e9204dc3ae88b1109a21d43ee8f57272908ae3ae88b1109a183498a8d688363180c27541978b2257bc44a413780d6055c3a4848b272e1d7445888af10ba201c8d093070b7610eca9b822b032e11cc2368d530f7606c41438c6106d60f9409b8d1e832f01ac3a4848b0eba22c442e8157260e16ec21d95370456065c6d1422baaea38fc6b78da31b1a084678b8d98832f01ac0ab848b032e4fcc0d8846d03db4c04b088d5283631d243ae88b910de22dc3c488b1103607740c6819b036226c46b489ad1aea06660988565236e1c7c39286250c1606620d8c1570e92576c46d822703fa027428b85130876137c2d9930118be15f46cf84e50dae06c20cdc9a71356358c6aa88db1d7a5ccc7d28725040a5aac0ccc6f923a9065e3a4848b0eba22e4437815700de065c6c68daf0aca46dc31284210c02089c6cc81fd26022b3c96541978e92122c3ae88b110ea055c3159537204e10ec2d993010afa164c75884e52c2231620c4c3eb185d05a61f68bc082830fbca70413fa9be2bd209bc7bb0e7e3c94170829728ee0f6206ac2870cc902261b587f480d701ac470806b01123a64538408981aa0224035951515f503560358e98811301ac01a83eb00d6530c03580891b5a00d424587490eba22c43f983e501aa360c76f94650826367206acb7309161d243ae88b910de22bc40388b70f125ba46b98db913c227742458da71d7a15847d29733045a08dc392853f06961eac40a886507fe0354382408980d6022401a41358e5a522a044c06b1b7227844ee8b7309161d243ae88af10ae201c458884d100221d41b58f3b04f60f9467b872d0c5a18bca39843b2a5e04cc0a081351b061dfc2dc880f0b1e41fc6c883950726171c196821107fd01ae044806b14be0fac521406b80d60224043d581161a309a035c08700d6022455c408780d60224039d38f184d01ae039806b01120f1c2458763117221bc04383eb186630ec6158f1d05fa) (ReplayFast.packedGroup 6 0x1574aed851703d600ea0f6c0110e92122c3ae88b7110a00740f684dd037500463a4848b0eba22e443788b7110a22c4426881b100222bc0f6801d00d608440088089029206642c092170f0e18c466a84dd1882110c115cc5903370f9468b4199a8fe317a0a4d2972992397209dc4dd1dda06641f28eb92b122d3a008c01d03da104c3a4848b0eba01ac4588801103622dc44288b910de0844195884d002235b46cb8581242e10ec22182d11ab900463a4875d1162200440d88b7110a22e443782110f1221340ee85bd031a08ac62c89b3136226b46b5836b0b02466c90b84e528ae052409d843b0c4e18cc31a8d710cca00443ab84dd050e0a244178573033635d41e088dd0262159424a848d216d08ae3a4875d117221bc45b87891162213440d81dd05f20634196819b11b608aa01dc20500750cb63a4875d117221bc45b88851162206c0ee82f9031a13741e090d11e5a06641b583830292408432e90b30b4a515c6da8d9b1d7a15847d284df040a0e34289432b91622134400806b0266053c0aa85af0b52466c21d857d0656492c209890f0cca0a1c1be94bc8657317c4e49473121e50da108d1a303ba0be40c68d7d18b626ec6b383e51a3208447808d7b1ea60cac6ab954f0aba576c30385110a26111c1c6432b89ba36047668d848423468c1f28d191ace26ec099814f02aa0844a39890f1aae09ac332954f0aba10ecb2f86010a22166496e8f5285ef01f402d41ed9aa600743a4806b091607b417b8f45230a18347cf42f7831a1d243ae88b910de22dc3c481dd05ee368c4e989cf1ade36bcb998ebd0ac2390cb55834e85ef1d243ae88b110ea3d9a115d5db2a9e110c28b8205007616ba0f6c2f900d600748d1874909163e7c558953708764c343a49537087e4d2c022875d1162222431588af04560fcc1f4894718be137c0f6858d06e21e1a115c7492a6e10fc9a580450eba22c4444862b11ea2af457983e509ca137c2c681eda58230e4959832b0fdd06d606882f6803b08ac00e848b036a07b419687490ebe22dc442925907de0fde564826d0aca2afca1f8acd2b122a720f6c1b503da08ac00e874900d60634245832d1aa60dbe1b7875f116e1e241e090d1050619745018555264609b459f4283a1a202d417c81dd00262ab4141962a8713325c1fb826c86df330c6568c9f0afe52320dac01d0e92122c0da828587d614fa0dac2850ae607b40ee822b0e920074245875f115e215c458884d00d60cb41f185630b1245ec2bf9315087604cc1b786690c6e19941e081b5218e059c98f8ddb0b8e3efc8f4820b022e162a1b7c7490ac61d7c458884d0b1245ec1c48119212631f2142cd5303da08ac3a4801d09161d7c458884d00d606341e083eb0ac616248bd843b274a1d242b1875f116221342c49315026645ec1f188b910de22dc3f3828504d60dbc661897918a633445a38f01224e32e420c969c86df1d243af88b7110a170408cc1190c620dba2e0cc8b2b122cda08cc75f116e1e24458888902320dbe2988cbe850b1d242b1875f116221342c4917b262a010c21d857f05f2077432586650c4e22942e0836f0f6a1f6414290208b8321343a4857f262a22941b8814a8b13329464185311959158e64b8c810a62327a1c4c7490ebe22bc42b88b7110a32046418c6d0712322a211d049229a0c6a0f6c32d04560074035842303da051455541ed884611b40ab826703d9108e3a4848b084614fe92c81411f3e14c62b0826c88471d240ab8e3f27e6122c6a993970382108c31b92291156212c14382e106320c5413480a92d61108e9cb842308e610ce45586d12c81108e2d9873b0ce107061f18ee51896070413643fd85aa4afa16bc74909161d7c458888910ea0b5c00f8b21268e2f9a16bd5371e7a353c543422b84560074245806b031a0b5c19691c50e921d7c45888890c5654dc9a592c1008a1d243af88b1109a22bc1f7918511d60ff456242d785ae08ac1968ca7193232f43a4848b0ebe22c44269315026615fc4b688b910de21742c48af71e02523457142d783ba08ac3a4801d09161d7c4588889109a22bc035818d0c5654dc9a592c10876011413583eb08660fb475882d715ce3dc41368561190225441fec57f08824c5460c8786879f055cb0d83cf13ad08ae6a9801d091601ac115832d197a329c8c58ccb0e921d7c458885d1df601bc2b2826c865b0fac00e422b8e9254dc21d83eb045649641f787fb02822a7447893230aca15840378f9f261a4c442b1880a84db12ec721422b8e9254dc0f9c43b2ac506ee0dd83f3033309b4634414592265bac5e594b0826f128426940e98bca108a064c46d2601018642a8520803b007409b874900d60634245875d116222e4426886f00c203a40648abd18c2317462b8c5b18d24c542b281eb0c4903a63a4875d116e1e2444280c918c2317462b8c691e4615948db86370e3e108430086f318be4b2c2c8875122c657943bc40c98e921d74457880706d65a9c3ae88b910de22dc3c4879907e647fc57888f903322bf2030c137003a122c03780e909161d243ae88b910de22bc40388b70f122214458888910ea2af46308c5d1296251c6318c6907d215948db80cd0262390c38f86250c1603dc37c80c90f2a0182074c7490eba22bc403836b2d4e1d7445c886f116e1e2455583f323fe0fc45588af111f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35b42258d7c8023004400e88e08077244c79092ed02a20564487401d814e00ec00e801100d606342458d5300e6078c0f58ab907c60fac6128c2d0826523c61841eb984e33ac1f283f319b62b54209948f19dd078e03981e307d6575c0f541e383c633b20f5cab907d60dba0f1cc2719d60fcc2bf948d15a900ee0358011003a00ec0534117822e598a01dc46d0076354c0ab8abb14064fcc9809368814f0074008848b0ec622c444488751e2a354c31593c7272a10ec1358ae7007500760088073003a00ea039ccf107d630ca00ec48b00221d8c45c886f116221744268d53003a01ac0c681dd00e6078c1f183eb184a24fc6158c2d1e02029c61841e383ba1d8c45c886f116e1e240c68981130a33a40988cf880e704cc03983e307d630946169315233630bc2098c3080e7309c67583e5262a466c66d8ced082633ba00ec011003a00ee55c8072803b0044035818d091607748d1815703c61d8c01d88b7117226044c28cf119d233b467c878910de00720f1c01f17a1070666f8ce10ad6337201dc3eb07c630bc6198c2b187630941148561084230c2008c03b0022514a0ddc09526fd052e2cb8753090900ee01d801122b500ee01d80111d3102263469416807700442458db900d600ec8d18d831b4e1d243ae88b1116e1e240c681dd13ba278445c886f026235cc05a92cf0e5a052c6d685811b3a22bc4038088829721d498280450ca104c62b097331d7a3e9439296ab064a08148ea403b802236446d380111b7227844ee81dd0e9201ac0c6848b0eba22dc45c878910de00746b980b50b0600ec6c141199e4211b4b758117851220da01dc0111b72122c3a4875d117221bc03581572aea4c6c6b082272941007675e85611f4a5ccc10287250c120c948ea40119aa6007400881170076122c3a4875f116e22141f783eb07ee496200ec03b0022122c00e81172e520464209874907d60f8c6298c4b05fa313c136943f0aca310208cc48b0e921d7c45883eb10ba213408c8131196204ee2c0919b242e04e60998f0282631d243af83eb026222dc442948f027250fc0f14139a91e09b42b28c728263330ca478cb88233327c17e8c9b287e0e2208bc119022e00ec245801d0e921d7c4588875116e0fbc1f5925902822b2c47791710bea1be437a953700de1bcc76d826d0882124c2aa8569078242e43d683a5114608ba08cc117003a1d2401d848b07de0fac8c28f6f1595045e008801d0076122c035811909161d2408b8d368233104c3a483eb022e468c64c8cbd291e32ca08bc75f029622c2022c43b046100ee6a9801d0022122c035818d00765ca40228749230a1d7c4588889109a04fc7a68f8f022e06e48cd81310f3250fc08c41318ebe22e443788b70f1215940988e430e3e189407b832503d623e447a8278822f165c92587530c224a5cac394d709b613cc9da802f1db618dc9174089ae0e02d430993dd0b2e5d5c209808903761d4c30881650272517c06896991d46277c30f40458e92122c3af80110076007403580450276122c0358749003a004401d80450ebe22dc3c49729031a045c0e0943f07820cac14190d1263619741218211a97e2aea09dc8b7110a0044035801d0076184c2098165027604e4195820b84863a5a0e0cda9291e367a09cc0b527ba104c0e68579256e427c1438f7a808b1d7c45c886f116e1e240ee9729031a26e44da8c5b1b0a35f41f282fd1a323604209943f1af6355c5b38565236e04c4a3a87250c4a181c37c83570fbd00ee00e848b00761d247a2862b1e9a16f43af9537227e22c445b843b008a21d442688890bea4b0437a8edb251646149a384410f32124c99a83c12dfa3da40dc90b9128e2ccc8cd877d04de04e49fc403b80d60074008848b007506ee30887530b2e4f742ea933502ce0e4c1fc92af2e4e1c5419f93b280771d243af88b1111221d401d81bb082607040f6c62b2a6e3ce49ca41c19b46523c6cc41178e921d7c457811705fa366ca478da483771d243af88b111123cf457b403ba34600ec6bf41b998be0fcc579414b91123cf20a4c6c9181104663a4875f116e22140dd41179b0a31a46cf81191b6900ee62d935516cd00466a9803b00221d242458284814f16048cd921713f6137c2f38043022e082c053814a823318c42c0950c807700ec0089133116e221400e874909160fac08c8c87191e09b4aec84dd0b8104660dc801107d644cc458884d003a1d2424581190382104c0a49217088631d42988c7c82930fac6588dc304da32e208cc1b900220fac01d9133116e2214458884d003a1d2424584dd02920f040f18581242e137c08c90c119a24d5c281945706d249920f1ccb5167a562465c41b980220fac035801d23461d242458562807701ac00e91a305f2004489988b1111221d445785bd0e92122c1f583e3193a158c01d8669078206e4644895112a62cdc621862b05ae353ca9b934b0826124c227844104de321485c84890b02209c3c383710efd06e6306853117c500ee1f59133117221bc45b8789110a1d2401d8c89191637d4a9b8253269500ee306867717c6106475e40119aa61d24245875d117221bc458884d1036004417c801d00d606347cf81ed0f3204fcaed81b9230a110c01d85ae83733e7c3cc813f0aba5e0c1138f9f00d60f0486381b91dba50e48608fbf09be078c579403baa9e) (ReplayFast.packedGroup 6 0x22ac31c88f0820b041400844478cca3e2cb314105820a4b24241844725925c74233877d8da20e5e31c8911072d111e08292c92e3a119c3688483112e1fba082c01111d61d243ae844700ea0414b8e843b00421ed43be89c587ca25ce458884d12e6243469992171a5d25ce6a392171a711df63a4875d1162213421d83e50d03352490b8d3c888f004403a8105004204a631c92c909065c744b991790da22574094877c820b004403a86392592120cb8e96f107820d7c47294070da245e44ae804d20925c6c08288bd005e111c06892e708561a0413081f88f6b1ed400849ab88ce14723fcce65193d1ed6964971d0ff2119c36889ab112e1ed24d5d71d08ce01d496486d109060d7c4d591a30ef91fe6b8e843b0e9223ac4e2875f11622134b8e843b2592120c03a85a70afa27244b980210da245e44ae837d0ff127261e092c909060d7c94a49c5993e320464b9393121b22dc3c488b1103624324dac1d90a2d26ce6409217190926ae1e29657280d239e1f98aa48a3b1b245fe41d98abe576463a412986fa1c1203ac011155626ac1e089b32e3a4b2423184230906117431c922f05f25bc44d687531362239c38e82df005e166ca9681d90da252f4baa81290a3a0c6c1b2810b16f62ebc03a49b380224b24b8e89ab0906118c3be86d083b30764a8e49b185ca239a4d6c4f70d9e415c171802f03fe17fc972812d2e1126ae00889a7ae3a2aac4ba90ee92db166c4b64975adde014cb9a497385f24b24b8e864b0946132426683c10906408481d90c7006e3a224b6c75328c652f244bc5910c7248a444b87070f2a1fe43be82e30c1204b40b247b58c721ed23f7c77d112e1d442cb86110ff214341e887ee92a31d5c46e48f186f223c249fcb81242e2e12486c88d2e66136c486493ba6de24b61548a1292231a0c2ec92e6921b1bcc97348f5866e0d92478d2c909065d42173d36f05cd23ae35092c909152396964971d099a0d7ca0348e1857a37f47ce47dfa7c22aea358d2830bee5632128c2510d611f6635882510fb20d546c18f531d9a3602128cec50e421f7c12886f51bb91f66a9287d88e3b0b8c47343118e3a0c42134c90f04d20a8a46dc8550a51236648782a2914322843a044018c7e5d54200850c91ab1fb418a810106310d861b082f4914700940138648914309a43dd48978e0e260a44ac41117bd0d1e2078346910f495c9248316910b033cad34883951e137c5424831a5c64fbc37647a38c7e1c0a38ec71d1b7a1c743d147f98c7e1c1c664867d289d0bae20582eb0ff120be27880e6902b2e8c40a8b9b172e06f4ab987188efb18e43a887070efa1c0a413c90d16ca2dd45b689110261205e93786d0902b2e6c5cb92b91745203e6bb8dbb09be36823fec45d293d1fd6b6c931d0a191fbeb6c96bf0a191fb6387870d01cd19c63a992970c2219c23efce070ac237a23eec6f50f951f665af8b5d16a62d6c5ac86310f591f2e26f94188f6b1d4438387952eaa176434f47ad8dea137c2b094188f470d445fd47958e0e0cecb6d477f90de3af23bec98325ce1b2419d95c28eeb1b24220473196c22d6c5af8b5d1e922d4a394c4f72d4a17f439d876b0d9d040eaae971c81930324081471b8566120c06346358d4249fc24543e98c6a2bfc1f48d288e0b165ca5e46f9a7c2149a37bc88718711b5e23886648d1b1cec32284790b7119de19a842924d919c6a648c4c8ca71cd43b286e88c6b0fbc1f18ae886c30bbc8c380e101ca1c3c1b0463388d24c0230dc6eb0dda191427e41c98c2e0722244d6ef009e5cd2227c44f0911184e216823e8ac707fc2b1460987ee0264253971f005d171e9c585c683c7492c0f146078aca02ea09bc1370a4117966a58d4c80034aec0e780010e8115a631f8bd88a6314c42b48bfa8b8f129c63f45698a6215a22e0c43b15590ade07282b687cf0f9c5f245afa972149a1f3c3e707da34a22c5c1cf0b3a13ec2ff45898d4617d22c1c00506dd15a61f78ab68ac713ec21c4543adda0c5229fce0f1c290cbe892832e8a630fd4a94452389ea1bba289c4310bad140e2e783ba81031b4c04044e5a94a4342103c495040d088e6fd822300564512038c0710056140a25bd3e90ffa00ba256c02b08f5047e31b811e865f37946e585611bb10aee15d832e891329ec53b856114f1113e2278a930abe29f2242d16326a64b9a241c33b268a260a227c55d0aca2a0a036d03b1dde42e403690d2888f5c7445e926c8883458c34192e6867f0cfc17743f78dd61bb404d84a6867b0cf4a0e8e69057e407219ed035067a40421d2c05708f503c607580f11d910e4e5448a95151a4fc4540438d8616300a1acc5432cfd070e1ac81c286df12dc1b7432b92e60cac4728e86871315cc25943718ca6448c851871b22350dbe74690cb095a42ea1a7cb8b09be2e7213cc27921650cb62ae8e00865742b42528e8085fb228439242d78136148a168c2ab2d9d0a1619c8714850742f481f866f21ad09e674484a9217109beafa83ba84db157c22184831061094e48788a9279d08c6489846d1cb108bea88875e82073c84489846d27e652b402888372dd602dc06981030a0a460a0cbc591032e10a42ff4229a64a1dd449541eb8026187c199969883c74a5c0b284f3014f0734017406b80264ecc501958d04b2026402c842912aa230ca2f9496803b)) (q (ReplayFast.packedGroup 6 0x2be4555849b21dd06e61bc851e827f04fc0008f7300023d1409fcf9f0d1e0444877813f07d60fbc27c915b03722b143a3860d028254dc3ae843b11622174ab781bd243217320dcc13f07d60fbc27c868f21de0dcc5558111000206e4291858f279e55bcab6928b2f0650e41708457248219220dcc13f07d60fbc27c915b0d1e04443cc8901204d04fe34790ef155604443988f310e8e1ed43069185067a456c315813f2a6e1d7422688b111722174444886f2ade55b40de82d524321b840dc84db08a23ee4965460d8e8e18323dad0ef15561a3c08884452dfe24548ad833d23091cc68778aab0d1e044409f856b230a163c19e915b081255bcab682d50e621e64bc18a2728724902398c4450b0a30844fc45ad889616b2381c63f12551a3e7cf8011155643bc172833d230a112c05296d91db51736563930d158516ae3c4950e8a5b4c346584523958615ac560451f8c8e5d42262c02b1649122601096e888ef190c3da444f8c8a148a11ec5930479111e352882482571b240954249809e0922219c4cd1ba110ae3a98e8a88471d54584441f8132107a200d39f09890d9e296851e867b0b94b7789750912005c00d930105b61cf478892e885b7423447684fc809b21d402642d184f633da134c2690d6a2cb2134cb2b0d86307a044c3512a1d01362258088806f5c049f04001800200dc31b82690cca4e140268e670f6a117c914929911521d641c7840105b600a41b38323061a0274330842305a2077415595af031a10ec4758763067a22c445b88b9102a206c3c4886f104e0fac4da8b368803000401b8269009a4e141b390ee85a31d6431b83c905a2399a1b3c6370cca117c91487ef11c9013601b863704d2199494c8001086610ac94c86370cca25748bc87072dae5d549dc8429261222f4b2f804d08020d9c18d922d27d5100638387590e0610041e48573218e113c6e08b012cb110063ac8e6b175210021b3c5970c220c6c28685fb06ca07d41b3442b92ba1d641198053085611dc2a18315084e02a41b2941f055a1a7a220c053063510ce01b863704d2199494c80010eb223ac1b9872b251a0e3c0298319063607d42be875906e64a34029843b03fa1d8c458884d18ed0bde204868e84d300dc13480011aa626ac96496f12e3a27743838e670882551a16dd38b0b2224aa134cd532e3a00dc00088eb08761d8c458884d146e15f4395825186e62eda082c8bd1ce500de4d38433006e119c9cb8446806f269c08284330002273c3aa80372e3a199449d873d0c7a09441e48269076d0946332863d0e7a5c749c2875505ee0b6a01bc8eb020a10cc0008251006e279a128c43308d6116400089cf020a269c47587630b9a4e1445487551276094431e82db921e05e41df8269881e581418c831501520d92128c43308d6116400089cf020a23ac3b185cd270a22a421d8755116e1e24458884d0e8215f412885a70fb109460008755086611ac22c89cf020a269c47587630b9a4e1445487410afa262449d818d087622dc3c488b1109a077448288d904d20b6c398833d06920d940fa8e97026616ac12847318ec622e443788b70f121cc41f188268b9b11ac22c843b0eaa5bc431c88a90e8224ecade81ff0b99273e4d381050866000493c84092ada273c23582f70d030f240ba4105886604142338680820b0414340d71d1aa504166a980010eaa10cc23584592de222a431c87410afa0d7c4c4843b11d61d8c458884d0d0219dc9b785a7067a0412340c001134e1afc5db4433934e297c3409397086528f6ab682e111551a06a4f89a714be28f4000895d14c61b443408ce529320c62531c75506e655b4216928d2cbe02bc18d81f503f9297e51e8d5294870604b914a3d8da24b2251cc0af2c3110ce223847308be10ca17bc0af02aa0bda01bc2f90946192c26684c90792408474490c7006e40ec49dc93b03ad28de2d39118946b0f8c62c4a33a7424dec379967c87fb0ff4ab64a2788120dcc3aa8a2694531d541b98409119e289e58882e72875279e1e490d093bb5bc4b8e8e5704a505d63aa840902ea55b24edc6f328a9269e00089a722b643bc76d956d05aa4afca04435d8dd20d743bc49d58e763e2c2dc49cf85c2230c09489c58c7619924d9c73b1e95262633284cd0cc125ce2c7845f1b9e094e239845f04a524fe22f85b291e3005c0ad832291cb1ed4733442b8eb2257423b842b084e532c898933d0d3d1fbe1708c788f6b0dd4bb3477d8b1e4bbc5948ed11cc11a06368949f00a6592a02dc05b005d173645889b3109a0f943404105927e2e4203ac75b0b9a4be2000c01100ea000408296f12e3a18e422f84730f6a2f443f7871d115500060008010849b0b840944001820a01d4475971d087600043be8021049a1d8c4e289b2849b340c1268d0a8efb000496483c109061df447285ea8efb120c3be412988d61164461400180ea00040948075176e000631c971d2de2073c2c5830710960002082c105002123565d0856117111fbe2c8971d2de207243f788d513051fbe31c96f105c6225a340c9730d010416b8e843b00ea1fbc01081050e9223ac3af8989175a0f9447849c985da22aa49fc8b1109a24fc4868b8d242e2e624d9c8b1109a58a44d9890d0ff126265a38b37121a2cfa478cb5b121a2d4a44bd22913111fbe08285ea8f6b5c74239845f2de2) (q (ReplayFast.packedGroup 6 0x48c0da93b2937f5c1c4df945f13552caea8f8b250056006c22e843511be092c07093f70e012c96ac6810d16490a7614e857a93571f542bd40a793565d5c0534b25ab1a2aec231857895130f245444b2381525b7474b485590aa13247bd4b1996320fcc66641398b0244e4458884d10ba4c5409c917a95032a046664b2198ca295c11c8cbe9233161c48c47fd8ffa0002103c027040e12da58bc7230e4a5c942454b0f881255bcab686bf039626c40c58b0d85da0b8400f49b188e25c7450b418b921e062c46149758c720084172971d1362415c4ba43fd87fa0042538c399078522b65db87d585120a1c01742b986420ae4456427594e21f54631827517e510ce266965680b310cc9d2405380b2014c1194b01a78e2a5601a83eb04f62dca539d27914e526269be898884fb2a5413e4affaaa248d22e5c5cb2e792b6e1f98ada95f74ba439e908c939f0a1c4e789d70231162637a858895f31b148bf467b86ce18e4b3482e5245e113c3a5884b25d2087489b919e81e71aa4314867a800703cc190800295eb0384067836495e70b7c18c431f837e2c9c5b48353172d06fe0df831f1b251e8e38387a291eb08cc18a810111e92216072922c8aeb22142ba4aa383fa2a8c0fd4aef86763bfc18944ad802e12b2575d3e109f92ba619b83d895c7547ca1941bf86aa06fa02fc05f00ca3a0a2a4c1fd03f6084c2a44add86ee4632520cbf31482306a544c73715112b5663d84d2959b1d1c3ae4acb81aa2b2655285b293671cd44d9447785c211da4e8c46b08b227444064ac38dea18c4a0c41f5863207d418d4ac1805602d4bab8a58957f15946f54abd8f820c6a55cd36f2bea0f62521c73b0c76290a55bd641005e0a244224a438eb622a4521802e93a3060454889d105612ad61448473293d035631e80d4954b1cec91487ba9547084c3d74a918eb62a4248cc603123124fe5bf87bb127d13de27b95e28943128480c8e1d0a4100ee01d80008d5b164435643b9877253ea356d53b2af5033635680cc953f371c4ea4a9d84ae394a54dc45d08e222a209bc7db026d2a5613d8277177527a613d8bbe89c3187c009843b06664a0c50143b98b1e13844f44185ac0222749b283b901c20612549c73f06ea0ddc59485b50f9a05722d7c5af0ae52a461bb9650951f3b441334a8d82b60c1c2dc463382b618ca21cc63f092a13d422d843895131cec39f8aa2950f2ca43e64a8589ea2aea541c23d115611bcb0f4a8199b21a8c6694a7f8afe4f22066c0cd1dc529f6a8b8cc494f736dc1f58cd2905b58dc6c3416b9b7a0fac66c40cd82d60332197c75510590cb61978e39065a379253cc37308124b1a0efc1df243129de42a84d285ef1d5417b4a7386e608a2538c64b1eb90d161fb86ef0a9a0d12533c2e308012996824923f021214a2475c2e1123d1c760ab95632c4a468423484570e7616543dd88eb0e39297e05788f0946f11242228d668417055c10549cf889e116c27a830f0a4d20b62048f5090431cfc2db47cd97ba235a394c80b2b624c42385d5570e62116c27a852084d34c641f88268899302c493141e585c6187a040c64b03ca020206fc4f5005d020600884510c9620841e180df010202d41e1870b09ee4eec264958c8e171bc477a80b507861c2c2308abb06da126c38388f11e9e20b2385d63d266e07ec19181c70f5e5de2378c0b50af6187c009931b03f20b7c171928302420d9429293df0a51182627b87cd25961ca4378876b039a0b8c30444c98992434206fc64b10420f0c06f86d3146d037e4e7882107860044228864b24e611844fc9655176e021c5da8a370d9a18fc38596d9081a0cec06f4a378c960a341af8a66939f004422889cf14c62eda4e7c8210ec622e443788b110ba213400884510c962edc532806f26ee546c04391190e924c1421d89cf2a3216048cd84eb259e04cc30180b12ba228dc42587312b7e4c743b681cb07ed273e1f88a5f07d6393c0a18a3e904311444e783c1031a192c86880b505f2141c36984a310421e8677787a11d11273e325828d06be0f0422889cf2aea1b4c53349cf8c962edc532806f14e2004431f927508a21d8c4589119260a10ec4fc870b0482273c48a87070f6d29c6325828d06be0f043668a67a102408c2f58847060a0d5413d8bb894cb1d8c45893bd2231298e0e7872894bf1d8c458884d07d60fc41c1919b17dd1006a2f8400946f13d422a8645244d289e21d823a93f315c48d849e78c7e1c2a4eed19b1945273e0e5814f03ed26d630a965a8a8f13c42a385209357528c8dc49a78f7612aa4c4c8e513bd2576a48948329591ede3db86eb05da00ba385c70b105d24560aa9578905f1bac374940b105d23ae16d8323061e1bbc375854d2c052396016934c90cb1fb4b3045c98b0e1722413c8b910de22dc3c488b110364b0c09847318e62230a29ec1cf0a7a056c1839300904b5b6419d8cc8902b2f2c76047ef8c964c62228c01108a22aac877849b0fb25d2c76d47d985ca5cd405980ad089e0254425874b043a1ec43f684f10dd91ed63148c8c8e630bb43a546e185da0d2a347c63f0b9b1c1cb6c84930676513a291c6f32d090d9e27b908d0ab21cec1b3451f90ca5aa227cc02b03a9114622883eb08a200441f784f888a311441f9801108a204fc135920d29d643bc24d8c6488a304fc1358011241a) (ReplayFast.packedGroup 6 0x4a0408784d6820f031c02f8a911baa01f4083828914860c22083c05f008e0d7c16540eb80be031c3ad89b70775035e90e8cc0818f2424868405f80fa011c2de84a304ae031c334849302920e1c02f80d7012e026404a809b12123bc4746905f218a42ec7e080eb2d7a14d441588290d0e05dc7bc83af215608248fa40d7818e18dc03e8257029256b474a40c780fa095c9b6936f1dae4d9406b810702f60eb40c0817f1d3a014402a828925ee43440888b49165e2e4c0638a3a82f701f476b936501ae095c4e889b30cbd041e03e8ed726ca035c12b89d10cbe01f476b936501ae095c44e936f26da1cf452192eb00a2015414492f721a2044453d86af0592336454c8c23018f050c7578f2705fe3ca203ecaaf00020a645578001018e4b2402396410cce198421d846b08b22034313873d0c6e29ec0eb807d013a041c18a8543020224140bd82bd06ca0f241e08337140905ee5d88bb317160d3c37a847d0db5041e04e82d5061a0b1c5d88bb31716574c44788430a2e15845d2407dac82198431b81d700024b2418d831904660cccad482bd22960f241e084811451011e0238aaf000201f4063c099012a0c64484809501324dcc17d893880fb011c03e80c70982041c0d389cb0cc1041e03e80c708d6130402383c502e207fa063c0470ccd01f602380c700fa199c33084c1225a243a063c0470cce041c023846b0cc239d40638a430565041e92b8047155e00049648dd5020e5c84333410794f603440698109020e1c547ce829d17161304a64838a827b04f47964047809606ec1a0865b08b21304023807f02f600146ea880d0faa09641da86eb06be0d0ca2283470a150ed60028341008e118c22c817b0faa203412d84c11baa0ed4af195e7098239721dac343140a1ddca22434386be00441e08a7b062240ec840866f20ed0d061a0804b037702640dd9380868305ec0258e48808f05ec02591db0196243c32f846702f6012c8ed80cb08b2520c406825904b6118c260890f0612034c06780d123f2495c0028dd507921c1419a8715053a011c181c91b1e5905ee0bd84c10cb625b20b8c023005205c214ec22520750a0e1f28ce2844b5a2c141417b800a0894548927f053a05ec2cd8dd50ea6175481d90d1002229ec336876b21a50a760028225152249fc0158dd50096495c8ed80d3021214a427f9257002229ec81d838b17160a6c67f42258b3600ac0118029000a012c14e849107821d6c0c088a9131a0efc11283c900fe2f7a164ce150d5e2e4a14ec0290096134408491db02f60d020ffc6670cc211acb9080cb121d076e5b583eb167907361448d528393177428241b790960f7a092c8bd0dd1028e297850f094a028a077c15f02ba04942d940a381de0b2405141b588762aea0d5c3030f7e56320d4c1cf05850676531801e824f1944327826b09c1048e143828911b103fe183866481e30c6c18a80af14cd037605884710a4d029e1f98aa880db072437a80fe804f22a41de400b80164c6c28481210246025c05a81dd0a0e0be4325802700da187c9d98289050e1f544878f7b15ea221420e87f708ba5d5c94180dd129246e48ab8abb26621a7c244953d266e00440c691bb09460f0453d81b52cda03c48d788a71dcd01b6013800b263614240908123012e02d403687d508ba5d5c55d93e107ae5124996406d80164c6c28481210246025c009806d142e243c332845d005e0b84053406d80260ccc0058509263604840138123039e1ac4b4c402780164c6c2848121012e1cdc39c8735245e009c422866508c601b2053caf52371009e013800b263614240908123012e02d43ea845d2eae2aec05394492371029e005931b0a12048404b87d50fee0a1c0138735245e1ce439b82dd038e2154036c79f0da1009e39a922f0e72002c98d85090242025c05a861f27660a1c3ea8af51ef65d5c9418ae92371002e01386390016048ca96806d0eca1baa036c0270016048c31c814f2a3e2c9405a86e50af647e418583c9014e280c93f8ae3094650fc2618a9d1d1257dc03640a78016009c31c81232a5a053ca8f8b250af647e405384630a3219748b683c913ea1d442724123814e18e491796f10faa079401740a788ba2a12005c0270042002c5608b2a801702d40fd8213004e5bc431c922f004226b4191932d03b600a409787410eaa1d443b487650ca643ec9dc84f1117e15243d783c30015009e05a81230482009c84f8a030a4a5c3422e812703f615ec14387d503960734053949701ca452c9d941278246009c501845d2e1a053c4d54027804e048c05a819d024e06a40fd9707016a15ec9ed91470faa073471d419d82465c1c05a81ab03f615ec3ea819d039a072cb088463286646ec072944b2765049e01381ff02465c1c05a8ab7029e07ec09381b683ff048cb8380270af6067605a865d0faa58ecb0840278aaa048c1218241031a02d40ee850705f2009c3fb845d0c765d5c3508abb0cca37ec4bd854122ae16bc251943f033a0b749d9956d2462507c1e0801114f606d4b3688a71dd219cc76941b59d1e229c779419d886a136c6fd802b031a0c8c0ce81ab22d206d43aa876900221e3453d80ff158607260088dbb1a220fec6a841b5a7c25c0420783430769048e05a97072a3e2c945958505137e427c14e9641156e07fc0e6945f039207ec3b787af0496)))) (q (q (ReplayFast.packedGroup 6 0x4bcc02a80ee84d3292c5278a490d82157c56688b70f1209a213bc2752e1e292213ad585116e1e24525855f0d8209a6392807b148d090e00580c08007438c8438e9121be410429a8002846b009400a9398830b1cdc39f8595030908be4418a96844b5834330420986e62c42100c75b03ff0edc50283c883ef0c6c18a80b305c200ba0f9cb0d03af0b7442a41bb8f0e19342d341afad464ad42dc41ad96a211b448989d482f7040c00041079dda03ae423810701d600d44ba8b47050e18e424d8a7919a2394c61d817785360f0481d4173a4e20002075c84702261b5424587631162217400880eb1972041c64f94090016323c6e6956e81d703ac0b98c5328121afc008417387963bb2075c979020e03ac0008eed108e058e31c908d050e0a24b7984fb005d052630084008273002c00f4107a812041c6658163195a044c64f913911622134a678c8f010204440a48a631dd9041e6348ccb02c632b40898c9f227222c442694cf191e32e41f68bcd0272041a0b1c17319963edc0a48c690226327c7db856b191e3344a7188b110ba2134ba287f908760fb40b18bcc82e7332c0b986a1091652bc383856882e7044c64f8ccb0ad61d8c64788b1109a05240b9843b15161fe20b9c1490226327c665876311622174426856b191e00c40b1d409027602d49dd8cb88293044c64f8ccb0ec622c444488750ad6323c01a862b272a4f1c135843b28122b9c4234113a812211c0758113199600044bc828705122a940a48eed06e622ac31d8f588293044c6658c6900220084a4e41158eb6468c2c7928b25de2c5421d8a9302a64f1c2558034822703ac6478cc318d2045465691a314b608e43f78763117221bcaee862302261804945975d08760294668411598d2330c89c88b910de045452d82390e32188c65c86010b224b74776411583e6055c6619139117221bc3a380eb191e02940878cd1022a31f4aa795db0c023bb4423822714f21fd40fb411592f21c74423410f806a122ca9b410787de2b4205bd4ad016e52dc41c40f58e8e11b431a84212976155426d918281d75024776810701ea330c35f956f197206f40758782820f041c45887632266044461d4107993e041c65c9409109a217409d8846820f502463481070022298ca4e4107a8121afc77640f5802202046658c69198611b407a8ad1202e08d465c87192e5232b207ac0811996002c42340eb99b249cc07594af02e6332a075ccc318d2468c52d823919b2163ca5389790ec622e443786250aaa3b94423800b1406332c22d8a3d0101035e027812103e20572063c29b207503061698a4680f70d5451840798e76196c2dc40778e8a08bc33c4065adc22a0202fc0af062d01061448e9c80731bd41aa816280630d7c146800d108e00c41f8901d00670d4c1a88b3280630034423919d053200c4146835f0bd600cc80e818d06aa48345fa8bb91aa62edc1f994f517e224a43b186e3116222e4413872d10ba33dc4378be9087602045318bef09d6180423a4033801a0a341e49020801b211c13a800d06aa17aa006c275108e0a642f59323018215548ce85eb04ee00cc1af82990062211c01c80410aca158413e8bbd010249cc4f48763214641f411d88b711721b341e4843b0f1221bc249942f001a134a01cc3eb04e900ce03282990e8e0d7c02f80330062211c7218555267e1bcc13a837120fa1b341e081ad00720302032c2990062211c3a38e430aaa4cfc379835f0da60dc202fc3c920f900e62b0803907da0fac5558bb71aa6544c49182430482279a020cb3b04ee2f0201cc3870aaa128c02084d308fe00e2020c3ed07d62aac5db8d53177a248c6eb863f08ca1eda006c3870cd21554251818d098e06bc0d380c11eda568c31187d304020032019c0310532211c8ce933f0de6390c1af80330d9a0102019ce43267e1bcc146901d00660f040f04033a67e1bcc7218033008315541b84033870e09d4334875f116221d4721933f0a66128c0c6803300be019403c8f2b1cf63db4020811501ea40cc03b83eb07da193c3c789210c5e18b43bd407989461bcc0f08e7b074603d415d903480bf0e1c25180398cd239ec84a80f50d1201e481a40338aaa1bcc26684c70fa6423c8f4882b0d0e00cc7b681a720f900ce79581e1113e06bc7f3403184d20a62013c2b50ea24f9a007c05f1baa01f402384a3070e2a4481d80c70066003c0888b7d14f619bc07580271692035c76a8e471dd2472401c91dd005e1e3c018805500f64bdc7578143172503ae02f8a9100fa031c6ea800f16fa1f543ad825913a249fc17a91731ea1035e02f8a9100fa031c0238dd5001e2df43ea8111165e40ec53d866f0cda035c7418e771d1e124401c82ff13a239e493f828481af003c02f903b1baa044453d866f0cda2a4403e80c716fa1f541c384a301ae418482d84910072274493f82850622414201cc75b04b6140c8b2400f8066017c81d8387008e128c7468027001e3bc406b905e8067011c02f807d018e2a443ad8051121e0c248de828b115245941dd85cf09ae230426a400f804e011c746805f1baa01f4063903b070e192c251825924422744778927f216a00cc660838d00721e3c3c89081218a477440e8321054a0a7c00784530a0e53242b68224804f03ac02f80470596031c3ad807d020e0064016964122ca009cacb85cf066e) (ReplayFast.packedGroup 6 0x123cb16902b0bb5028e01f8411081e10240bf8075aabe039c03f81b3117e43ba023c03f00aa26a4023876f25bd011e02380512b5a4cda023c00f251500fe023803f00a318e46a986370c7a0a241e48a42808f00fc32c86390c7618dc31e873d001e05fc502814b26ca4dbc002956d09b2282471d805105165844877403f807e0a2400c804701460f24128875503fe01d41f040a3ab5a0154023804b212e05fc0d980a316f258fa051c04b00aa05fc0d9804705121d540518251077d028e9b293ed0bc100fe0078755014600b4814848f2c5a0dcc8de803f04ee377c1d68bd72ce240ac09ec00b21dd00fe051848f0b321d542e88dd52b5a003c247962d237a0c242cc902906e6180430897312c6a1e4c1e492f50ed653b41238303027a495c267888726422ebc24e81e1007d04f62698555196e2ebc09e87451b82253c51540a3ab5a1d54454802f04ae07fa007c75508b211ac45480a302e2196c701800e82e3118c051800102e10936475801e82e311ac22c942d05323154126874a819711ac22c88a909261b2431b83bd096d028e20480a32b5a1164456846300023152051c65b0cae01f2007c65d001d011e3ad849301461b24a1f817108b211ac1de804722ce203460380cb0aed0b3e12d82591e2245da024c5bb00921202106c33b1dfe0c520c8c44108f5016e170869100b503ce31f86830bb21ba2004c29b06d61d34314827b1e7621cc43e880710ce1fa44028391072a19e407982cd059e51cc10683310df60d5c0c88008893b441c88e867320950ade24e849f005a0ada064d279132102de11e80c908da056498680b6899b57441f88fda898f14fc7048e0c89871ec41ec44c187d60172252c3f100b9126601a848b27290916a3c8ccc8427072c22784a70e961db437541ef842607bc122449188da0324ab080550901077e0ef969c89130d54a8740398d5e00e2240c0ef0b7511f643380f285870f8c5aa419d8b224e1c96e81cf033a10a48c782c310d107d60fa81fc833b4bfc0ce4475875e126215dc74917a90a06b7882ba8427084c140413994c604e20b8c01702e1016602c929888bb1d1ca5d4453825a3f2a21cced715dd10762338aca87f7163c21c43c38d6a1c7a1dec6431605046648981188777244c6af43b5820e33621d7c70926bd0e5e04c89c8871b119c4b9435d8e6e0d721b8d65511b50d360168562868f18e434643438b32144a082d39f02090b9e1cb8cc882570e6c173411781aa045a051c12b0a3900fe92b8a2f099a131c77790c7216642e401f80a2840f18dcb20822512a212dc1b9820686830de44594337a90a0172188c3eb1b490bfe31c96f1211a00844aa867b2de50bee71a8d0e83e718c49c841d98f12210443c8f1f088a189c519410f8d6e29fa02ec05d197e1d440f98035198605046438c61198a122c008810f197a18dc00082f5167e09ac45b83550fce1e2416687250e420a5c0ec86f3240d07cea8d805d03e632fa0a0c141167d04ee426885d027505060a08cc300ba32fc36286b918ea50fc65e41f3893652220a0d48905fe0bec65e8c6100ba32fca8d849b006a0504a8d956d05c255bc1b989670d7e2a0c18081cb196249dc0f98581279231d217fc2fb197a0204662405d80ba33143598b3e80bb017466142fbaa36002c8fe4215801619ea02eccc52912085465e874518c2546c59f835500ba4cfc01a86f32cd10856a8d9489198a1d1463082f912c60294a71920d087622c445b88b9117609ac43a88890f121f0c40c834d05f6321c09f974f24ee4a2cb499563194a00d403d8a7905ca170c61983c3176a0d240b6942f1c8608547b286fb2cd6481217dc7d90b1200d217bc9df1ca90bd6088876284ef11649d2410f990e09dc36a8c87198a050417a8ca50e8e183408792770876558c060948885eb1bd465f86f30c56259c17a82f70d3249da17bc4932a8e0b4a17acc7512024f02169c58f150d09de13b862b167e0d54390889910ea222432786db0876137c2964277a4ee0fb42258bc504ee5222164cb630cbd0b1e3a98e6c857b5c0434d42bb82c625d2149c63920ae096427b829324424eea152c7f7156d047e1e4811e853f0e54403887281b7050c06d9420851b312c1f58d1e850b09ec43a931684df0f24137428183de3cfa13ec5b30b761cfc2c986e113ad01a60348cd884eb1fb43dc424394ea01ea08ad2ed000103061e482f680f701ec5238a5d01822954121828080f701ec08a8a5480f7296c03d8a5c84d34dbcab6407b80f6293c1348a4d0afe292c5298561227222c445c884d10de169c21d863504fa046c523407b9496294c2b088cd050a077413a8a49051a1d8c762807b104d0a36088848b0d5618e42e68a56801f0f24007411594ba03061468a5b022a030453c8a44822b02045258a5d0d6a291c08a8a570e8a294c2b0807b1c85045652e8a47022a2944522828105a6073cab781a900210456529856114ba1ad4523829f022a2914b4282d2853f1bcc38380350c561f2a146ca5d022b122ca138a47002200d424588891aa60a0443a939504d64f1c21d862b11a22b9c525844b088a29345248a45022a55bc35f8a4f037a294495c8a5284ef29e4ab685df006909a613b8268850b0a04523426984d2077413a8a4908ce18d413eca4f0e8e292c4668a530eba209c45b807b0b5509a6000826908ce)) (q (ReplayFast.packedGroup 6 0xfb46a9894b128e1b540ae9513076a5ccc0988fa52a1e3af419296ab045a08dc18287ab241a147a0aec3ed129a0be45db8763117221bc45b878901021d54204956d2ade0ed417681cb02ca1554385815d144e44620b2c71f0aae18820aec5210a5202c406440df85f22aaa03acccb194e32641368c8880470fbc477401580ae00340388023057a05748d1818301be4aac03a8aa3002a02d418683472db210ac03e407581be05748d1807126ee003401182bd0ea6163c0ad815301ae01d44ef88ca81bf05748d1807126ee003401182bd0ea6163c546816503c6054c03a89df03ca037a0f1d1a303d5060e0ae91a300e24ddc0068023057a163c0c181e3151a05940d9802f02a607ae4f894ed058d078e038815d2346003401182bd0b1e07ac0f185b883d7056c0a980d7039a01d20f1c18302ba468c0389377001a008c15e875300ae00541a38aa72b5e04b41be87d505c60c520c1c15d0ea6163c009800b294e497a0aed0ef004701c4172849b0ea6015c006858f00465d143ec844f22ca54e43a588310a5639c4455876f0306335a011c07105ca0a3c038815d082606cc02b85730936008435386cb001a468c1e3937705f24aac0e380230e7a114c16d89d9211a2194214876b0bb202a4107402382ba072c03884130366468c9bb87530b1e1a6c2558023015e54e40fa418385ca50e497483dd06f610340c1415d8ea6163c038833d22ca05740b28835252d057603882e500ae163c2da85b3069619dcaa0873d08524232038c00d00221d4c006858f285a468c03886710826529c0f5916503c501c6a1691a300ae00341e380712a3e2b8c0ae832d218d057605a85251406116c282407183fe50b4038815d0ea6015c2c797590ae64c6c28493b30026054c4ef91b908b60f5c3ef415d8ea6015c2c780712e560d642e84071a85a468c3a98057001a163c101832d0ea601c41e38fef02ba42fc407823914f9080e8d1800d0b1e02d4111852483ff50b48d1937680d31d2c27c83dc80af003402b8e9300d10736911831a80d3015c945846908ae119c21d9273001a163c0fc85b502a601d40e683eb07c601740348af7199a004420981b280d30ed40ff8c5514f632442b084132756037c03441ff802202940d981a9189d07369458467087607fc62a8af7039a029463241ff80ae0034945846703f24ddc2348457087649cc455841301be00446dd8a7b02d635dc6d88da10dea1a8c28a41f9a85a07862288ab0839b315457b80a51d71015e02b928a836700b406fc64701bd060604c807c82bf0a4412e80df85c601f202bc4670b1e5db43a9925f234649cc0af4053805e212cb664051859e00ba006c75b001a163c8b2814b0145003602891a302be01440bf858f24e64a2c2da846f001901460a5805300a21d6c2c7805724e64bbc06f8153162a4a2c21d8457030206cc01795af04ca189cab681cd066e31547768af70c9e029443d8eb919162c843bf41cd822231520d9c8a30e81037e977858f0b662ca406f418180ae163c920818100a64e14594822880af4bbc02b81b3039a1d6c2c78053279e01440a58263168a19220e6c053279e015c1e4966e8367014c02b875b068500369c280530eb6163c2eb93c5084e57cc2c793cf045225c40064057a70a052c029875b0b1e06049458057085a11e401782650c3e037a0afc13f2859057694b822f217d052e94580530b1e4f3ca9f865b270a0e3206fc00d02b9028ea9c829080a74a2c029837506ee028c04a802f04a6115c21384e927ea116c1e485730da60dbc03740a380a60dd41bb9711005e01441b980a311ca08ca051c3772e22094a029c37506e6014c028c0a300a20ddc1ba80df117a4a2a090c7cf03f1037e028873d06ea0ddc051858f0dd21bbc04c802f01be109c3b593b681bf037c028873d0dde0264051837506ee00bc91383b881bf028c028837725de163c9fb40c98136037a051d2ef00a20dcc0ad90ee80fb1bac8f086ee802b005405788f12a762c8c57984ae80a301449774075805e4ddc0ae405180a21d6c9e786390b1e26249c2956b095501460a9800d2515008e2c7961b25d20b944eb812101ae277c18c400d804600340c0875b0052166c920837704de06041bb83c925f1008e006802b00460e940c0875b2d1e1df41e4859b06ee1a4c5484023801a06041bb875b02be11b4203838e801b00ac011802913ae014400680750cb656b203ac029002e0a44006c1810eb65a3c25f80230052005c101800d00fa2eac817400d8052008c01589d70242166c0c08377002e1d6c135968f00a2080c25f807d001a2b7497490ee80a3166c1bb84ad0e561312023ca9b0cb616da01fc00f2e2e49e44a283eb0191003e007803f2e3a147402383c900a2354c332893b0f390146007803f2e3a10245db80d52c0a23d2023c00f007e14740238b79001e00fc28e8047176e199439e893b1409011e0bf800f007e1dbc8ae8664807f00fc204800f008e03545db4047807e10442078409001e011c02880a300ea003c01f805101464e943b7814a814718e40f08411081e10241d583b10b6e173c0258a770145052e3aa969504dd028e00d828905de0cd2028c047007e1044207800f01460144ad681b303c207fc0e695ad0eaa3a740a5802e83ff215474f41e18eaa165c30883b10ba906ce01f8171881243ba0a5c73f0756) (q (ReplayFast.packedGroup 6 0x3f408083a1073e1f820ddcfa312960f8c4a141a393420f944b5416da5d20b941bd83dd081a09d20aec3eb12bd05261f5896a8227263c1f2894a81db1a14aef40a58c9611440088081003a00f4076815d272e017c2d9843b2d76496c052811318821aec0b6855d0ec622c445c881b10de145c2888625013a136c11381fd0292055c75c8b2082db192c00e801102ba00f42288081272e017c2d9925b2d76044c21d80a5051a05b41f18da482db03b4325801d0022057401e8451010200549cb805f0b66496cb5d811318821aec682875f116221d49e086270ea24e720aec0ed003a0044325806f0d761d8c45b81d9108d03b606f80812a6a114401e801d01020044325939700be16ccb5d925b022603b4620411382262b3c4aa973482270b942ac876d0dd903b62288011010200f49cb805f1652114400e803d0102192c00a8011272e017c2d9925b2d7622f425386e90de603b43da81131a6a0526baa801082271c1c6b840ed83c635a202fc73b0b2a16442c981b305b6297c017403d810200f493b801d1b8a192c02f806e807b0074325806f2ee200f2074cc43177a06a4642403d81d2007404080df007a36fc67e9133116203b46408285170103b60408cfd226622dc3c486bb180a00446f38deb0aca0f8c38f85231a5d00f607686bb007903b600e80a18c9601ba01ec0e908a2077406f8585088a15743b180a502ba22c445b88b90b7a21d440d883310de10f49ad85110a2e12e4aed853701da00f4050923b091903a600e8081002203a46b38ceb1aae1d2435d8761116e07646c240e9810203a46aa86bb146e08ea074c64b0d39017e35d823a803b007402f811301d2020406f959b116205240b68be90f162faa0b6c85d01020044228816d045606760d481891ad505b642e801108a21e2c0b68d19035206246bd416d87ca316a0a4c11301d2017c0408d6d0f1649da089c05f003a566c04080df022635b45f481490455044e02f801d2b3622bc40388b110ba03a4040801108a2037c0898bf1139a33c438e8a6d02da017415d83e507f20a342ac853d05ca136c6cb81ff0b0e55da089c8af10ae1144074805f0022037c089819d02922f4c5f792b90e32198c0de8227234e28fa0a4c451272e00440ce88b110ba22bc074805f01021c740c48cef029229aa0c4d2b903ca44a20a4c451272e0044040871d078e00745da82e5033a0f2c42b880701d2017cacc86d501be07fc0b686631eca317c1b582bb072a0fe419482d90ab21fc463388131eee182c1ff411381d2017c00e8081002211449cb8189187e2edc45c886f115e215c403871d078e2ed46138a4502da198cbb28c5f079a18cc7b2811305c605247d2418988a24e5c074801d00be020400883e51c9a068c66d40e9803a017c008845101be2fb40748d890352374a074c01d00be02046b485dd031235e407482f32b35062602f801d13861144008808101be2fb438e8a691b1635a46769133117221bcacc8c5d07ca346c0c4822d046e22dc3c4836b115e26f44e0849b1b1e364c31486a5014a48347d297330f0e113421f82730c0a1bf42c691d683133af46c9405f803a017c0c4805f08a200440dd81eb033a4e5cac084c108a20044040871d2c661c641f5823900f5017e2608451037607ac008820f00be007404081bf04070fac64141bf83d611440de805f002206ec0ce80812572462202fc74908a200440dd81eb033a4e5c04081bf03660b9402f83eb01d506fe0df8451002206ec0f5819d01be080c107d39703fe0bb43e6815b162a11a439f95632b7d07fe1ef81ff0e7e2c52101d139116e1e240de92b9182e1ad42b084bb2a1d07fe1ef83790f9906769cb819c837f1d2400e80df03fe304c35a85611c8606fc59341ff8e9211440dd81eb272e0074040801105ca06a40d98ecf00bf1ad42b08e430692017c3e641eb803a07ac1f183eb188d07ae1f1963108a206ec00e8081002207ac325803083d74e5c0d1c71d078e068c52241e387c634c20ddc01d0102078c35e81eb1706114404080df2a6a1ad400881ff05ca06a46f59139116221342bf88af0e8e06ec1b483eb07be32145fb805c83ff0f8c04086bd16a507ae35a86bd0d4a07ac0ff878b058507fe0f583e316ad07ae0ff844b0406004422881a90f16112c0f58b4d1432386a101c0df2d362c9a0ffc0df171e30340f5c49b0021078e00e815d87c60fac040801108a201740ae81e31886320c0d48c85257211740f2c1bd09b62bea0f1c3eb002215ac952849b03c906de7a780f181e23a9c200401d8102004434781b700ae078c02e81eb07d600720f5c0a50621078e00881b700ae1a3c0f181e507ca07ac0ff856b0d4a1ad46da41ff8022192c6808d85098e34646c08561241a1f1472141eb87d607960088eb7076a3edc2b0856b1c86326c62d8349241a09ac1f185c31889078e0088081036e1144325868f1bf2078c62c8eb7076a322c3af920d116e09ac3c483e31886104c17285c306921c8437988850c35078e04081e307d633a20f1c1b700ae192c008868f010237e422887490ebe22c442683e507d6359c68b8d71082635ac223919a836f020406f953500221a3c5e486a5014a15ac21d928b22310676319858b039e0e5c0db4183833a4c020aed1190ad6544a06fc3f101be1ad41da40df81be12943b188b910de22dc3c483f505f2) (ReplayFast.packedGroup 6 0x3f411c807b2aea3254a8c88b110ea2cf436180b500164b3c659872d024d03f645d8819116e1e2462f835512c2106c1f1951907f231243928721016a155437984c90a4a14a4b308429049a230a01bc03709f9030e00089b10462045205fc42f086e1a7a05cc757280901b60e69784804f50ac3a88a7b0d5e1d5439a87390e6e0f040638727067610e476b80272d420acc1ec86eb01a2006405c80bf215601b486b40bf902e1b3205ec6f52a01024e93780008123414c14d829e811f0fcc589403b90fe5cca011c6a929a9001e0f2802311620bd4003890b004622c489981e4800f079401188b1253625bc0dd8007093600ec71e81e28077001c0f2802311624a6c4b781bb093624dc0754023818606ec05e803b10ba001c08981e500ba008c00a81a912b606244af408d89e2151c374408b8502390201dc03b0116023442e8113011e074c00383670375023e049808f10ba4ac400389ef12a60f941f98995035223ea046c1130122044c1f6892f1242024c047885d256224cc00383e507e6249c53188e8811702340618093011e217401d92b10a0e022c00381e5000204fc50381a90345022e283811307d621740038113011625ac0f583e302c6250a048c3ed1261023640d821b10ba044c1f1899903fe001c08983ed07de24c40d488fc8077044c1f58956800f001c0f2848b007650a4960403b9d32044a003c03b000e25bc10788b11112206c0f28113012202341f692bf126a28541f792c311fe002c4f9408d812602448128a208077001c4b781e50122286c95f8a1c800f083c4588113000e05240f2801100760234ab781e5022600441b9872b0afa21740478093017e18042f985ef02b9035e1708aa4817f079400883730e56022c444885d28aa1bcc05f81cf003e093455281fe817f1b7c786408d83ca004452280bf0e560f240f28011265e44c404640c58e5618dc3aa80e50e260ab458d944f0ef21b242e540bf8c6e079408980110eaa024c1ba8377017e44c475f933d01c20ccc94f944f0ef20f2488881bf0c2237ea05fc3c9011b023c04680911f5a3b540f780d71fbe3c9c92b81951ced00ee31b81e500221d54047808d012210242078a45017e1cacb4c83b114e23b547d681ef01ae495c5bd400783ca00440038409034600ec39580bf83ca044c008840f0822102405f829523b2000400587fa817f023c049809120da1f5c7d9403b83ca00440038091073207a482e400783ca083c4588011017e001c1b982290076068a003c0bf041e22c40898007029200ee08983eb10ba222401d81e50226004401a81eb120e1b7c1f793230de60f8c02e88ef0dce250c09c95d8817b0fac089403b83ca0044047809313fa25dc95883f307ca282c48188931345001e0f280110116001c0bc80bd0e5600ec2c987d50187040408940bd8292044a003c1e5002202f43aa808b296a001c5cf8c7e800f07940088755000e4f84aa891610ef1001e049809120da06340f28011070e001c06180c50126023489883cb01fa3bdc75a8403102205ba07ec1e5011e488401d8a0f140e4ae450040bf83ca00443aa848b0116024c046817f045202fca5a80fd05560ab49c684870d2637ec3dd822305e24fec7848779015e411a05fc1e5002205fc114847f017a083c457885702ce05e40be80bf1bf608acab6822d140e28043a385c8845b0794049808d045a00ea115c1e5011e024c04881a3237200ec7d8922109cd08a60f2801101161cfc1b983750346399c2d9417f83ca02f410788b100221d54045809302fe08a405f8373073a0eb40d1822b0d92458c86040bf83ca0044245808f012602fc15582ad07464e347e090c50bee1a4a05fc1e5002206343aa808f01260edc60081a5017e1a0c3bc867d0be217cc7e840bf83ca044c0088387091602fc062808d012241cc787904f1d521f249108691143e407a0bfc1e5017a083c45880110eaa122c0458093011a024411480fd06e6068c0bf822b0d061b243bc926b22c641b43fe822da4423c1a115c73d136e0b220bfc37506e60ab41cd938d2262417a07ec1e500221d54245808f012652d415582ad271a121c3bc86930be217cc7e940bd841e22c40f280110eaa05fc05e83730812281407e82290c2259c42439454845321740ffc11303a70fac0f540fd89d2163c34940bd83ca00440bf820f1162023404881a30c6e03f40a5811523465ca4b0580bd1db103f60f280110c6e56b401f808b0eaa023404881ff0b2e1844b3893cd092a125c45482250d064abc208840f073207a407e85f901ce074c76a94c9196e4c248d8422383ca122c04980911bf64e34837421b8126023498141ff90ba023c04981eb04360f940ff421b90ba26641f281ea83ff4ac44cf41eb811e024c4ab92b112bd044e4a58f8303d607fc458888910ba086c4f281e50116023c049811306e629e4ab686bf13c20ff417089c7258225bc95889d313722a94395421b92963e0c0f280110436274c11183f311f1088e0108f84843707944c2874900222794047809308a21ad43af88b110ba044c0d489c7256217b44dc8587002a2702107c1e509161d8a0ffc1e522661d8c088898483d723e41f9894a83cb25f41f589ea83c724941f8893c83b31d041ed93e1025e16820dfd0a71fda105c83c410187da3e0c49040fd8822022c0738387011e024410d8fad0f82))))) (q (q (q (ReplayFast.packedGroup 6 0x497432f420fa43e01f2106d3151c9e27720ffce27027649da0c8d527032107be21686f883d3120c36887510f450416a6b810483b307a459941d5987a0a6c5a4414d9b1e0fac6544017aade005c0e79184802f0dcc0a680170512076410e83df063202bc0ea41d9829a0a24000885d06e6022c0ec872d2ade06f46f68e13227638120ecc2d506e6022c44481d900ed053693c814d121e189c1b9808b111201dc8c281cb07be0b540ecc3eb02cf320401a9389192905360b3837324f220b40008287157216dc3aa81752ada10245848741244208240a4814c82cf001441640fb87d601da002c1d90c6e0dcc93c800502f216da03bc9bb03d601dc6c094231b0e03ec0f78637000a00040bc8c5b050e0f9468c837302cd07be6c280fb1ace07ac6c382f5116e1e2445888890222508c03b8d811afe461493b97330de6316c1f28d192d0a360cab686bf05aa3d4c95940fba84603ec1078d7e81f7316c0f58d8705ea22c443a811128460f9468c9185016a03ec21d8655278e09acb9a8d8281f736140f58d8705ea22dc3c488b110ea0444a1180771b02280c556855504d61c7c9ca81fe80ef44646c280fb0dea360c03b81ef1afd074e31c81d281f7361c3a28d8703d63614088933f041a07ac62d8d8507ca346453c83fd1b0501de0f583871b0a18a43518c5b1b0e0bd43a2920d248a0fc445b8789043601dca17871f01f60ae4190916e8437316c6c281eb07e22fac37a8d8314f257a2107c00b2309083693e8bea83d7361c048801118b60f9468c81eb223102466c380a51afd00261b586a30e9a0a6c004827b0046480404888730b7e11f20ffc6f32d0a360a0f7d2a503d700848c241e99f02309a0f2cc2f053632a20f1c59324a5070e112921e834b1b5c000403f807e0fc4062412fa37a41342d040c5834a18dc3ac83730e8204bc062927902e3076455240c5834a18dc0978115038605c40d286370eb20dcc0978c7f022a1024062956d24424b14b1183af0a1a5d6430e412f834a0014097800103870dcc0dd8409018a4b14ab6412f8eb20694002803f0c6e0dcc3a0857d05ea22c44268409018a55b409786650876169c13f412fa37a41340e192c4800b1d6431b8179034a49e41b981d9054605c4097800483b30a1c23b412f80160dcc3a084092ade076409791370c265d6429040058eb218dc0d2837324f205e40b8803f00020a1c15180051cde0facab780fd17ee3572002c0010eb218dc0bc81a524f20dcc14382a302e24a343a092f103c61a24342800528aa15d425941e38eb218dc0bc81a524f20dcc0008287054605c49468b0908120cbc1048c01296a230c1d3838883a70b94476908d042a541c57541a5827a06920e1c637052608fa0d2c03f07ca06941f58d16834b00fc0d2817107d60bd4458884d07ca4a9468d90931a2906960e187a9007e0f940e181a526e223ca0d2c637022a0a1c135803f05ea22c440081a4838705c45db800b0c6e0454143803f05ea22c4400826b07ca22dc3c481c3034b2a9431b87591cce06943a041c38132264c4cb8235134a157c1a48b16834b1cfc1b493a70b7105c6abe81710c6e024c364803f0eb22edc1b9872b237a41342d081a522ea073ca7a41a5abc626bca834171807e0bd4458863707ca1b24426957d0cbe10ec0b89279133a45ec4cd41718d9218dc32f843b04ee05e4abe8171007e0bd445883e5109a24ac184857d025e169cab78d1882e30fac01fc1a52afa041c0e18637034a04543ac82f5116e1e24088803f00ba57640f181d305ea22e443788b70f1204440b8816483c72ef45dc8489163d074e14393971cce2b220e1c107007e069431b81150eb201740e196eb03a5070e5e080f50385074e489863724522a9463c94cb0279070e3568bc2834b0694a1f810700ba1d6401f82f5117221bc45b8789022204f420481650aca2eec0058798827b04f45db41bf98862cc42448c3e83771c1c31b837308120d7439541a5820e0174000875905ea22e443788b70f1204440d18373081249e4ab6956f0e56059412c812f2bb225649d241a3831e065651a8c42831f017417a88b910de22dc3c488b1109a044475e950f254a43bc20c81dd18ba251c4139315031a063c0998a0d07923dd20bfcbed14f2346a0bcc289245e0002065c0cb274900fe17c803102221d54019805d05ea22dc3c487210e4a543c37985550aca333c6a98aab29e2544c1b9840924f218e497386bf007e1c2c0ec4131929a31740078c56800f001c098416f800e1e920b3c5e912a1050685a8f47217504e676b820c810b128c15a8ed7056e0acc06880e5003225042bc80850385049ea3e8cb281fb03f4089d47b197103f607e81130f66049c09c814125b20004b888289050e500c01080110eaa00fc204956d06e6230c16e830f04ee0ac40ba8b0902bb0efc0a4c1a1034a07f20a0c0fd0016500a09cd48101f9049e08987b301fa51f403780fd003a04e40938a790281049e093814187d63472093c01d0d6a1024ad9956d06e655bc17081272806072c1f58d6b1b3a15ac1fe8d7b1b3612d4057815b0fd609ac0fa4127aada0b74170956f06e61024ad98127280504e61f280fc824f0c040e588548227044c1f880fc822754cc07ecc7319762cf407e8c8500ba040662f8561264503f665d8b3d0d86503c56381410ec6317c65d8b3d0d86) (ReplayFast.packedGroup 6 0x10ec042826b155a023e0ca83eb0335021617a88b110ea044424c93950fe5003e04293770016000448283c90512058419b92a51dda2914047800f0346050c7964085a6ee0bd4458884d010a002c0008337254a3bb4522808f0946003c07e8c150345023e8d48a451dda15cc62097372509021617a88b1109a04449528af71dda291434c93bd01fa160409d952f032901d605a8322806729e48774027842a022a004c755006607ac1f5800900661d0c3b088b110ba1d540f59277007a00443a887531926326464d83b50d56010c6408027192a180c8948421236e136c2aa88f718dd010e45b878909122ce2019c755001200f400887510ea61d0c04780bd0ec222dc45c878910de00cc02196e100ba331c6538c6319125ccca878fa51d7a01d4379834906a618043018227235a03f40db8bc6808700243aa803d00662f8c0048755007a023c01987430ec222c442e884d0ea6010c90b83eb014d010e0048755007a00cc1f983e50ea6010c70c8d4125762c1a021c0090eaa00f401983f3017a1d0c3b088b1011e010c1f2884d1efe424c07e80bb010a070495d8ad8810b22bc403836b2d4e021205dc7510bca4aec411408587d6209a021c3eb1add00ce3a18009017a1d84458885d109a023c3aa80110daa00f43a9873901d2485c8cd843b008618d40199465028e044c042952b0c0644a475591b70a6a02ea042c8af10ae00441f8811b07d60f9410d817680671d0c3b088b1109a485c21d86350eaa00443a9805d00660212074c7430ea2002405e8761011e1d543a9810301d20172042c7430ea21d8445788070eaa00446458c2b18b20fb45de8085166e40c462140e980222d0c0198c591f3e0fb41f180e8806722e44378fa51d7a08142b088b70f1222c4426881b2e66543c37996ab064a03dc25d92e7128e317426d816f262a4af401989648207023c00487430ea202f43b088af100e22c442e884d0eaa00443a987390206169c2d4952f0876051c31a811307d60f941f8838102d2046cb53882702ef0cdc0458bf082d335b45768d17033a2fa208dc3eb1302209c67841139c220fac6b489bd104d040e000826b0afe053472786ab0b4a38441f5890d1ad102f60048753020e02f42bf8ee0817b00243aa803d011e02f41f587550ea6138c42685a9028e367c57e83e52576349a05ec7550ea61d0c2c080bd00020ed413587611c9e0fcc45888af109a215c1f285a7087618d41f58da91b26086c67c40bd8b021d4c3a187611162213442e85a717c6029c1f58106814f35bc6c686030cd644a2047c755001200f43a98743011e02f42c080a70ec222c445c884d10ba21bc2d3843b17c6160408d40a780121d5404780bd0b021d4c3a183b50ec222c445788b9109a217442b886f0b4e16a421d81470c6a029c1f2810307d6086c6c941038362341a05ec7550022009c089408f8eaa00240088027007a1d4c3a1808f0ec222c445c884d10ba21bc05e94c50b4e10ec081811b83623c2a081c755001200f409340bd8e861d440048761116e1e24458884d011e1d5400880270ea602f421d921722f6328c70d80fd1b120fcc3559595160a002c60740bd811e1d540048011004e141c36a803d0ea61d0c39a86350cca1d7413588b1109a217405e8103262a45ec021811b084244a42ad860682371d54004801124fe1d4446480fc820718d43ae88b1109a08340998c710c6a1d74458885d0b02040c1f58af107e219fc5f64103958a317433f8168817b22e443788b110ba213400896f107e6083405e81df07ea31745e083e3042a311a05ec0fd18be159408d408f80121d5400880270ea61d0c02e87611162213470b843b011e0fcc053c0090eaa00443a887350e725bc493f86d109060f0481d833715ae0c044fc8765105d023e01e8be2810b1cd439c8084804f1cd439b86cf0ee24b92004c009004e0ed2044c3e7003e14c2013c7550ea229ec00481d5169232843a98caf187a017439a86af004e2f3c1a880891922023c42f889b0e421bcc05e86cf0dd2071465d408f96920d4453d86af107a1f944388f13059a5624666826b020600d2044c3510d5e51440448ccd1132226c42687e510e245ec1669589087609ac9e840278012521c39a8739004e00d4042d2c70ee62762013cb490ea229ec3aa8c3d007231aa004c75114f61d543a98739001202140538e211a1e2e941f88c1d011e37cc1f2828d0116009c71b92bb0dea18c4ae78e28811f002c04740a785321d5405392fb02ee0214004875114f61d543a987430e72022c95d82710446388c5d88dff1c5e1abc2b0860305fa0d546dd42238dea18c4111836b10ee22944458881276a56241a742239a12343448c8cfe82ef00240bb96f10532002c10a83e882ef05dc1f994f3003e0f9a0bbc0090eaa002c053cadb004e029a042ce1500121d4453d87550ea61d0c39c8de11a2638941b5857f24060214722863110ee2294399888b1012214c8cb85a907e20fe49128c2307b24aec00582d51c624e2470040858eaa344c6f0875114f61c6c0bb4009a8f20024ac8875114f61d4c3458271010a4aeca6e857f161502163a88a7b0d1602142bf8d3e810b1d4c6a2400980121d5468940098ea21d54366800907d633ea004c75114f61a8c3aa87532b22002414d8085209d087681c907a84371c6495c8663249e108205cc6370172)) (q (ReplayFast.packedGroup 6 0x28602792a881271544930408782661c02042c1ef2c2101be2b990cc80d302a4057966706e6101497488ed0396129a02dc79900b63104a78802100dd016e05087992bfa016ca8480112e22018e005800105120a1c17c802f009a18ec455405b8f36159a026c179005e1d5400a8115018a0a1c36887bb2c9a261a022c6d1035900f60cb85b2805f001c022802f00b6192c00882f51162222443a848b22b653dcb728799007a3e7a017c02f0099016e0039184805f0114008802f00b6018c204837304d20802031c00721dd016e0228d53000e00240228011005e43bc204837324f205d4ab783d902562c24170820918020efc0e881a10246236409f801b08e2016c0fb404d800e2ac2022c007009a0112030ca79006101360038033000e43bc02680072de200241bc81d3155501360038639009a4b2432f82ff1555013601786d100c201340038aab0c72024c4c196f1000e002433d81d302c61db43b583dd28725a52030c04d13065bc431c800703d2024c03081790cf6058c3b68069019e2bd46e44061800e2aaa026c00705ca2aaa021c63902f61b440e1402f800e00bc0218707155659a48774043805e001c0088d53000a43ba017c0071562001c8c2802f00220bd4458848b00864ef40374043800e010c022c03303f1010e0038043027e09ac008848b05ea22c443a915b272a2ac2021c007005e004424582f5116221d4444803d9aa6456c55890ef278e18ac93c956d05ba10ec16a86dd25661bcc26d9455043e0182017c007005e00ce0198aaa805f001c0fc400f86f20c72003c00f000e00dc008800900620d7cb78803d09060bac0178a630086072c0e3804504260bb41ea921f0315011606e8471136202c484f8ea709e20dc4a1940438022298c018803d00864fb44d840438062004424196f10c72491c0dc80930ffa23740f4402f801e0044003803700625bc400091bd209a010c0e7917727da00ba021c00f000e00dc01883c10022002401e848320760b9c0438bc9053617aa01ed6f10c7249fc96482251aca578c826921f07ee0f7ca83870d04264faa01bc0110daa077417c802103520b9424d80172ef20c649b686cd174e0f04b8888e51dea417c778903b064e09549338e8d0096057c1098052802f025405480af02da072c0e38274800f003c01e8af7000e003c0048bb700225bc431c800b02f20004143840105461dac308837d13064b9c633952d1c55001e01b800f00222edc00581b3002e0abc17383c120760774003927703d634041f5876116860ed40218c80800f018c000826b008a1d243b088b70f120cdc0038b43076a06fc1f181d8800f1d243b088b910de22dc3c488b110020dac1f5838504423bb40478143000d01160228761116e12c4110808f23521e2419b8489184e0f9466d40458e8a0a0c75b4037801e00f457b4017801e004400480d101ca1c3c00b8045009a18e44c192e705d20d8401b909f019254b42cd8741025a07ec806921f2e39013600780110e1e005c018804581ca3d3c16f93b90c36280c9e9861e802f003c008870f01c228245db800b1e9e0b7c30f80b512d20a4494f8ef500aa2962007c00f002e29e4018800f2ada502c35f8a792ade0dcc20480090c720984022800103764d94100812e808b18e4ab682ed2ade072c1b9830124f210240048b0f12b2023407380ab11be07bcb1e89150e61005e00b813d254a005c022826b05ea22dc3c4811115ee2edc77685c10475011617a88b110ea044419b8af7176e194405a8134802f023c9528017066e003c08880090ad62bdc17a88b910de22dc3c481111dda15847d28ebd2e66543c0b28601044e1bcc1a4840f0822260c9a88259061e03c44b4401780020112007c2f51162354c026800b001e005c952400f809a354c005800f031a077404286bf1dda023c0539097031d02160268d530016003c0c681dd010a0bd419b88b70f120444776808f2352029c0c78101091200d42de8bdb026102162048084814f0fac17a83e5117221bc45b878902220cdc776808f1316001a042c04d1aa6002c0008287001e0024ab68373000a05d4a05830f05620572026cd5305ea22e443788b70f1222c442e811100120214ab684092ade1afc16a81bd017a01343d38be302ca15846b783eb1911013617a88b11112013403b83eb006a18ac0b3404d809a0bd4458888910ba044402e80350ad63214adb93490de6180495795ca809b0bd4458884d02220fac02680a71ae6466c1c187ea817b354c042956d05c2502c35f956f03960dcc180927908120bd445c886f116e1e24458811110aa01bc07480bd145a213443a959d29ee38b205ec009277a02f493b40e99aa6021493c956d28160dcc180956f03960b8442a806f0d7e102417a88b910de22dc3c488b1022200240ff80bb017b15940b240bbab4a041a022caf702224a942b5808e801f354c0078045000a1a02022c2f51162003c20488b910de22dc3c488750222002405d927700ee28b41f58165006a32642b08499278e011464040bb82220bd4458800f0d7e55bc0de956d05aa102445c886f116e1e24444885d001202ec02e83b5006a05942b0856501fa04ec9a48c890c02276cadb40bb909a21d41f580a70b02466c09d952f070629bc9ca8392814f03f46cf93bf1b31003e00780859dda0bd445b878902224a9457b86990476) (q (ReplayFast.packedGroup 6 0x9462e40499b2a09ec1f28d1b10ea1af49ca83f11b22126c5f6402584f62da2007d273261e001c0078025009e024c024404f804a003c1f44049804a003c02780a107d1009623085bb01120124012815b02a6129c23080b1016a03d450140b1801e2eda044c04f261e012401684612c220044044404988c24c3c05e80951505003e9878049001e11844fc96550b72099c39d8595016220dc06480b5003e1cc43b687b6819359540fe94ad0e620bb41a240b188c227e4ab180b12af207ec0e3824a801f11840249655261e003c54140bd82b6054c29380c92df5003e0ad84612caa00b405e94ad05da084c00740bd816a07c4007801e816f44e48c981888093118402780b70022595405e8815009e00742309273035e0f1c12385b309021cec024819301e24c4402a81a481e302ac53040ef8ed21d0205bc0ef261e118405b965504fa1184b2a804f163250fc38d83c514f6085481d954303a902de07780b709222c6205bd30f01de118498885b3047a02dc39f8ccd079e2aca077d30f08c2192c0778243262216cc11e873f079e00c2077c0f1031a1184024864b01dd03c6078849b0a6103c6230818d0c964c3c98884810b6200c2050c01d0541013e078804f07920282027c04f00610286a1f80f108c249cc2d981852ac1013e230804f261e4c4407880f70e5216c42d9873b2ab2028207bc5b30e7608f4b2a80b51506584407ad5590399024e19b80f51d75013e0278ecb0166118450180f10901013e9878d531016013c230852109ea03c4765925724e61cec37580932621013e988880b1d96013c230965501e249cc3dd825f151103c62309563262205442d981590e6e1cec39f80f72e06269c07882ed05c61ea2078c0f701fa3b2c9888159047a11842d98151261a558c93983f701e21f6c049cad50126136207ed31102a211842d9873b01ee5c0c0ac87370e7e269cab1857101fa559c28d8a2281fb03f407b931102a2056423085b30e765c0c39b873f134e09641fb82570ade15c43f6817d112a0efa07ec0f708c24c440a885b30e765c0c0ac87370e7e269c93780fd05c600c207ec9a711420aa49418313006103de230931102b2558c07880f7298220e207bc4612ac603c42d9873f0e761cdc9888159261a03dc07e82ab15fe20e207ec23d02a2275c12482d681ef03c411e8461261a558c9398137295903c6230823d261a4c442d9873f079e558c87740ef847a118493986cd23cd02161b9801f016a1d5435f808481bb1cec41040d79dae031a062c02f011b035c062808d2e6d0316041804b011a035c06280dd002103a612c807c81bb18e4b788aab21de0a241438aa5211a5bcc40f40c5811a012c06b8083002211b493f86d1018a2ad40778118818b0ebc236927f151e413407480c4811b012c06b8083011a11b400880dd0b76244c4e780bd1121037606b804b0106244c4e787a8816f051405b408d8106035c07b808d01ae020c2d9930d0e76164c00896f100fa096449f408d81ae020c2398ec28097035c041805b011a0044b78863901e2468c0ab857327e603f493f81172602037403e804b243d03f604180d701ef197402d95c50d8e1b046f040f181e2020c008808d01ae016c1e3857301ee16ec9e5934e81ef15cc1e3863900b6117c239865d01ee00a412c825b2e6e578c4c1807d0b8e0dbc2a6916c81ef11cc14540f18106004431c96f1011a035c143805f112e16ca046c08308da035c0228a650782020c06b801108da244c4ea808d035a002c02d904d237a09e4074c9130eea45b42c782f681bb1dd424240d78106004431c8115005d012e02583c10655031602d83c504f1020e052807b805e01ec0418d8d002a4672041c07b19e61d2402d8da3015600bc0418a6f02ae0314003818315ed031630191b71b5d020e2de818d078e020a03dc78107c60fb4055802f00b601ec00a91a31836307c52080d680f70fb4055802f00b603140a9815707d6061c1e38ca7123a01ea062c0ab1a5a00dc0c18c1b1822307ca55800681870d9c140406780b602e42b9925d0b0501860349734800f019c3d980c528ba002c000971105f2018400880fd000e128c026865b13a9019e061945d0f66018400882f51162222443a848b018a03f401a8067196609ac31593c7204e10ec5738c84818751743d9806100220bd4458888910ea122c062800701fa00541f58d991b3a3624813874703da35aa033c499196501860ed806700c2031462f83f117de00840cc406181ba1ecc0338061018a001c061826b2c661d241f583ed24222f0c14b829b00160b9c65a40dd80ce367cae380c500423bb2033c7b300c20294093406180c2049c062945d004206641f183eb1891018632580310f6600bc32580e900b6019c13580c50de21ecc17a80dd03665c4445b878900be37bc2d9806107865aec52f86f3094e0492074c4a301f903766f0827b1971019e32587b305ea22dc3c487e7116221d408880c5006203740748c5f196a2cf465c87590c7e0d540338725059a1bcc32a8555052e1ba434f843b14061762074c64b00c2520206ed20d0f65035e2b2928e819f5bc472b86390b1e14ec4f140c5818a0fcca0740c5a8062b1a05ec64700520bb41bc800f20ae3c42055c38703c1009e2c894b106e6009c006969703a2243c55a84732eda047c98040a786e61d54ab680d70e81) (ReplayFast.packedGroup 6 0x1a040c0351bc2122c705957d001e1d8c45b88b90f1221bc04085611d7a543c04f841916e102068d483fd170d01460e7805080c3003c236949f14ca016c088803f09421b440a083bb079101469f69246806b2894006c083001a00bc030873b0b26164401a8087014a044417a88b110ea003401a813f04d6040a01ac083010209ac9c28061010600bc01a87370e7e029439d8319015e1eec49688a0806b0b540408051014a0bd401780610b22001c041800d00ea22c444488af0b1e15f401a862b152900d69c4803507d60dfc00e87470f0d0206030802f0106003403a80a505ea22c443a81110caa126421d872f026616ea03ac5910b261cec0c0805e80c3029417a88b110ea0444017800d016604fc030808102b6054c2d9843b278e3c6c03a408180c2020401782f5116221d408885b908762c02030c02f0b6a023c04180b3001a04fc9c28061005e0bd445b8789022201440ab83c901ae434421983371d1246a413d82c52a1e0ed206bc5b3005d023e01782f5116221d4088808e81670bd44588875022200bc135808fa5c21952043c2db21dd020608882f5116221d432a843b005e16e424c81330e5d01d601a87f307d629cc6d94051810200340178083002a01d435a808700220bd445888b710ea2174028939504d604fcab786bf037a001c2fa86f328aa18048d2808e80a300340438050811f080c6b44087810629e40524075801a01d2040c00d011d01d604793d701d5014674c8d72801b003404080e900b6036c17a88b102224ef407d400d81060034040927900ea036c17a88b110ea0444028843b278e0b4467b826b00f2239a028c083001a01d404080d7001a036c04082f511620444041805100264ecc13582dd010e1cba028c083001a020493c807501b60bd4458811101be09ac397813304ce4c042dc94ad0b2a02cc02840df81060034040927906360c5405982e111ad035eb10830d2ad901e630f82e1150500b622d8078801b01d4074805b01b6020417a88b10222020c016800d07ca350c00a80df1a76112467b400d81b60fcc04082f5116222243158083022221d49ca826b278e10ec57380e900b653dc01680d715be003457040d787ca036a016c08105ea22c442680e900b63144016807501b621d408880d7026613bc1f28d3b01be03f498040d781ae020417a88b10e8e01d406d888910ea0444041872f07ca037c0f683eb22a5035e1f980da805b036c1f280db01020bd44588111005a04cc397827b010600bc0068b5701ae00b4099808101b6044417a88b10c561cbc00388af0e8e161c07840d781b6020417a88b1022200b4099872f04f601d45af402d8102044417a88b101b601d443a802d04f6035c06d802d04f600bc03a85b916be18ac06d827b0102020c0068b570afa036c04082f5115e1d1c078c37f0f0d00b6041808102220bd445880db00ea00bc0168875020100b605a802d04ce0c8ca568029087608cc1358cf6805b02d443a81330e5e09ac119802d295a10ec9e380de81af10ec9e38b5e80eb020406b864b0106036c089808102220bd4458826b19ee10ec0788ef50e5e04cc03a90ee81e303c49dd80b30521044e04186f101061f64877410782aa3dea081d39522b504069ca8ae481fb10ec67b40f78396073c4ae40f5838e072c05a93b3039a075a074c00f005d037e13d8b5e81b7020406d80df01d103c6171973a81d3035c87740df8106036c06f805d010602d406d80810222192c0178a79001e297c08386f100b60a4499983490399037e304802e81b700d4040811105ea22dc04181070bea1bcc02e88b110ea126413588890c564f1c21d8ae7005e003c02d933306920c5418d82d5015a4acc26d852122aa515487740d794f2020e017808302220292041caab176e192c06f808305ea49e445888751aa6036c2c795490c4e191c322864f01ae22aa06fcbb7155602946a9939706e6036c9e7864705a5036e0528aab176e133406d86bf000d036ea8d80a5176e55c495c40d788764b4a064c00f1d8e1f34016864701d1030610b87c7157902f6221805a8163005cb9a40a18ac255bc0de95c1000e1afc55840939e0a1d54ab682e11562022693c8373016a02140f7807988de22aa034c0a70cb649e43aa80a7081227541044027a4f2009c053404f86e60a1c170893b2b3d012e93c837302e21caa024c3eb0039011625984d300b500961f78aa08047164c32095e4803b317437f8023009222c443a801d18ba36540128a69005e023408880451b1a0fc45f6820b07ca08440bf843b278e3642022c02f011a00fc0224023809222dc3c488b1003a016c62e8d95004a29a44e18d69009e055c04681110046363400080791b260f942af8d1b0e4a029c18f402398ba008c5b44049803a365417a804b005d00766ca80491b1a007445882f5014900766ca802514d23cc402795630876003c0248d8d003a31744e1887507e24f1c5f6871d1b21013e0178d94809331746ca802514d200bc71f86fe804721d40248023029900960128c5d07ca346c0c680c0804b00946c68c5d018a00440b98b6904d606341e38ced009e4e94abe843b01b601da027c0d70299009662e8d951e6206344e180df014a2fb417a81111162013c6c880250e5e0f940998d1b05ca01a45518316809f365405282f5116221d4088804f27290076088801c809f)))) (q (q (ReplayFast.packedGroup 6 0x45f426d803500021adc05281b5278d007e0558035076a013400f800100ba1584013803b0de6008c00384df007201c4ac1805e8073013401a800709be0ed42b0803700ea16045ed8bff29de016c02f883f107620f442d93c70bce1a8473e40238046104c03340238072017c02e801f000201341da8023006e01d45ff4023804e00ec37980ab00ce16443a88fa90d7e3d8c8c794c9017e008c19d80a680770ed4026805d015600d400f80010c5600e461c888f1086223421d807500e2017c48c930d000d00e602680ab006a136c26f800700860fbc01785390ede3f22013c3b5009a01742b080ab006a007c000862b0116019437a93ab0fba506403a800709b64e1c033401f80ba0ed401c808b003e1bcc02680ab006a1584013807100be019cac7809e804f010c055803500c200dc013884d07de00ec01784130166001c5ed805a804f0ed42b08751008601b4013863700c22264033848915f21a8402d96411cea197c34b8695025247947cd90c6803f00e40458027009a0ed4030801f11162224427889900ba5ccca3a80ad00b655f401d401f80ba0ed402685610072022c31b80ab006a01b4391889910362134033803d000e137c8a094ef257a0b5421d809d2ada4e9432f83170782016c00f85730d060ce44ff832a807b0134209803d0077017c01b9093016d00e60268027076a02ac01a86af007600fc01c804280771bd4ab682d52ba600ec02e40b7a2f65c2c02d40b381961372056c6a10d5e081c04540ab876a019c05580210fc6126c53c80b10116019401f826b00da449c01340ab90ea0084000849b016259d404540a787ba073c0334029aebe18dc48987d52a5a046200cc0ab0b2226d4053801900520de417088cf098603bc12e88c68157003c27996f508b64b2c05691552be1029e986846f020a1dbc48b40a5805e0fbc02140a38c22001a050c04707d6013204fc007007b16440e7803c81333d8c00340359d3200d2000c0010489024e0009590811f0004121408d80020bea045c00114f5021e0008c54810700040b54081800220b203ec00114f901ee00089ec80eb0004b6f406f80020cb2036c001252501a6000829880cf0004a164063800227da030c00112fd017e0008cae80af00046d54051800236f2027c00119fd01360008c90808f00046bb4043800231aa01fc001187900de0008ca0806b00046dd4033800233ea018c0011a2500be0008ad2804f00045a4402580022dda00fc001065a01ba008c09911550016a2f80068003009c5db8005005e000400880252e2200c404683c1003e04e438e805f162a00cc36688e101463d3c3b2916480630014017803100225c4401a8027000203e4b0e96c8806b0be431c804c80630014008802f2e22003c02f80310067119c2d94031805e00140089711001e1c741e4811100020db2013c0050022009c53c8036804f009c0088005005e00c4b78817300a20322013c011005e000402b808d0062010cab6400580222aac01380570009009e0088aab006a5bc420e802e800b4404002400da092453c0364005800a00cc0084005801a001487780110c72009c555828105b6423400384db289a1a840008027027e3b5c5558025005e00541e0903b00ba11740f24027803e00ba002c0ab186900060088001001a001403d802f104a003c3ca83a9097e4c340794005800a0dcc0134005800200140184027801a000457b400580220004002802f0c7e1d643a0800d18fe164c03a82db05410016002802f001e000400886d308e90016008863f2e2a00ba000c0112de2013c01f80cb05ea22c442e8e570b7a04441c3863f0cd20004964927f044a094c00287f7054a011c38188b52bc6487c12782ab0afa2c7400384db1f2a41cc82785ed064e0a9a002c75900ce4a341cd80b880030044027803f0c7e018400080050512009c12893cc804f018400080050512006c00c8011009e00fc3ac863f122201f40179549067e19d2002c0610002197400896f1009e00fc065863f000a018c013820e800b0004b78803f0196016c17a88b910de22c442e8e570c7e00140a582870faa0cdc06e84952c5a0d349db84db000e1804943954f157e1882030c011009e00fc030802e80c746f43fe406187f6033a027c0c5002218fc012943f0d9209dc03083c1009e3bb2030c011044a5bc4425808b004a0f04423804f8d864342013c6590da24e0c8de88b5007d00160258004803f003c04640118022013c0068be2802300440178063002a00fc00f8061009e009c19b4063803e2aaa030d561027d007e0278011005e0cdc1b9840924f20f6c0e58a9f014e007a027c01105ea22dc3c4802f0916354c00a804f007e01840318001004e0f8c1f581bf1dd9018e0178d53002a0044027803f00c2000401380631dd9009e143837324f2009c55c806880c7004417a88b70f12122c692806307ca31647a48c6480c7348c7a48d16809f00bc6a98011001a013c631806307ca3482031cdaf002a36342d180a1012635ba027c035005e00540088755001a2bdc1f58f0b01761024050824d0112322201ac00d156100962f580352352382c02780c30042001c05b802f002a009400e4057805e29e4046404f806a46a40178057011a0dcc93c804b009e2ae43aa840900c6009c1044057a35200d46f0848b1c16003c02b808111aa2e540088421004e) (q (ReplayFast.packedGroup 6 0x1b74445808307d620f40124013802614240fe81cb0f7a041c07b4013821606aa007c01705c20b74ad9800d0daa00bc05a8013006a007c3a9802b001e1864010850a805702d417095b30a123a9c1eb81ef118500863df88e30a4a00ac0e4401f802600d416e95b3001a1b5400f800f035608640698424801f003c035401f802602d417095b30a123a9c1eb88c3083e07bc0108008801f004c05a82e105ba56cc086800f038e007c46982110ef200b4004400f87b607ec39c837b0ef223141209759001e4cda01ac2e105ba56cc01383db0a124fb41bd88e303560042017c01705ba0b54ad9800d0006002c0008031006a00f4020802707b61cfc1b48007006e00a401784db01ce4acc054888b063607ec401826b274d010602087790ea2016c045404180021804019c62b07d600cc023801d06d6137c3a78796807b00549578601014600ee1f5804700ee112c021403580160004006862b002e0b5436e888b107a000c04183eb004b5044012403180160004006862b002e0b5437986dd111e210c001876b00320f6c39f800707d601f40418033008e1584ae794ef003a112c00a80908033002c000800d0c561b744478863000606f401383eb00fa011c90c89fb0075005e00583d90682247c90a83d90e7a1ce439f83dd004e071c005800d002e2844509914b2d8a07f200bc6d501ca0ce43bc83c1084a43ac0458bab0d9a1b64756829c801b002c17c81dd006a126c0588a7905ca005c5d581390d9a5de457a83c12076417c778832704aa499c746800d13fe492403f840b0031008601685b280230014003802300a5002e001800b0042013401e9711006200443aa83732ada515418082d5007e022c08e87112532012c216965f164500fe37980350c621b7404183eb00fa223c023805d1086137c1a494d3257900461e08010807701dc00a801c802300c402697110016000c01080350076034c0718885062a0c6c17080af0022022c89580408023002c3a8811d0e224a64b6a84270022497201dc0310076012418d403b809a00f401880450042002c01d9711015e02a42bb80e7038e103442489c508b201bc01f90be80930134010800b0076000c01a936301420fac26f80510b3e015a022c0d12816102c18a84c306721ce43bc4031809a00f40058021006a000c143804501ca502ca9e803b0782024c027803101160acc063404585120a1c026803d2e22000c010803500160124069803b00b218dc3a8804f06e655bc20494550b6e072c4618959086209dc32f857300de03b402290c7077e069c211404f87820fac023805709be430c301801d09ba01442b08573217d00c6018804f006601cc2b084df06aa42fc9b1907880b30a1c001808b056201641e08093018e0fac0194049850e013401e97110016008401a80030092022c158805900830f040498041018e013a02cc75506e655b42048175077e0804211830f029101263a8804906e65154180871080930d941e08093055e012402c86c9059501262b9806f247e0872020c3c12076022c046863100ba031c16087ad006100f601080350016180401e843b00824e5c0218062808300f421d86010006008401a800b00820184021c4df01060204943886100fa21044464041804211cc22f876f049a22aa01ec0210016010c001803500ca010426f80d901ca034c2a785450092022c08e93a5247e01bc75090f5007a43fa020c021006a019426f80d50016010c0018041012a02bc054857700be01bc87a80bd11ae020202fd3a501160124070940b08161094307848f0e95010603280210016010c00180350082017a032c00b000601861f5804680bf137c02f404181aa5c441e0806106e655bc10f811d03960104212406187820f24204821f16f2109202fc0d5071615cc50493630aee4e941589079021240ec74282bf012501360018021006a002c013956f009a00a4017876f0ed61d9cad983dd07b60b5416e873f06d21cf407380370152136ca6496ad03f65b543328133011609ac1c286310ffd01360138039000a001c04d873b086a013202ec05b03e6222444c80830aa601f202dc6f501050126300850b00921bd41f58050809318c47318048809b014c3ea80fe8073009c01c40438a9600ea01fd0c90bc63ef201ec4a900b500ee2ee8500800f17ec00340398bfa001a01bc5ff000d00be30b8006805318540034027839e001a011c59d000d007e04b80f4803356cc432400380ce007c0018019006e01741da80ab006a002c97f81cf08260004099850900be043c98a822700b621348d5886b0c0218941d985550991000e0338007004e008c01b8581003e01741da80ab006a0184005813b000221ac1ad804300b600a455d958d0876115423285550ade15c426584bd2736212c31284c3082a0c043d887d11956000a014c0070b0200d4005800106b604ec43580b50a0e0be426d8dfb005245f496a86250c02023c11385d3263606840cf87a0805316042aa85290876485c9cd88510e2e1bda013c023006e007c02e805f0c06079c017813b10d61884b4e8555044e563498d84db02664652011c01f00ba02ac01a83b500e2003c02f805b0b0e180c2b280cd0c4245f4ae0808b10da136c0de875110b255bc01f874f0b8a11fc011846d03c600a2011c3b5003e0174007805b0aca02ac038805f0c06188443588750b0e) (ReplayFast.packedGroup 4 0xb8416e82d52ade072c1b983010eaa49e4204800d0daa002c05a8085011221540f7895900120642002c00d0daa003c2058005016a1da4003802707aa0f4c9d981ef110a4a0c0094007800a02d40fd8509001e1034205800700224e5c03c815301ce45dc4714011800e001405a81fb0a12003c3b7840d0816003436a807b0182039c45f8055021a5244008801383921492003c0050a1202d40fd800f0ed21dbc0058001001a000c06c951f02ae053c0aa8053002213b40f7852707a210ec30f826b06c603ea002c00f0ede003436a80030016004c00b8027000e00e400280230136014c27f93ed28d21e141838a392a3d005e00080a109be0fac028805700ee1604225888d107e20f44278de3070616b2009c00b000200340018015013200cc1f5807d0c060072007d5b3001600040068003002e0b5416e82e1001e0c2c1868009003e004c3008025004200ec0134021802e003cad982d505ba0c34170830b0012007c00980250c02002c000800d000600ec01040258c020034001800b000200540198027004300a4090401f802e0b5416e82e1001e0c2c18680090016003436a80030e721d443a983db0116009c00c803f0081004e00b82d505ba0b84007830b061a00240188778801356cc0058001001a18ac36a800300f2002400987790de6))) (q (ReplayFast.packedGroup 2 0x6437994550c0200ec17092790012006c21688d68013001493c84092ada0b84461800705aa55bc0e5802706e60c043aa800d0006002c00080190de65154300803b002a056c21281fd0012547c4ac956280130014ab780072ada0b5400c86f328aa009c005800100060034300803b02b607d2003c0052ada) (q (ReplayFast.packedGroup 1 0x55bc013927908120034001800b0002006437994550c0200ec00480af03e2230c21688368013002c0008003001a00143aa83732ade009cab682d5000e) (ReplayFast.packedGroup 0 0x67010e01a4002875506e6001cab682e105aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35568 : (runProg 6 (evenMask 217) (s35568,get4 s35568 0) p35568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h84 h90 h96 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s35568 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z7473,(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z4599,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u63 63),Z5252,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2401,(R (R Z5750 u120 120) u124 124),Z2401,Z2401⟩⟩,⟨⟨(R Z188 u84 84),Z3786,(R Z7695 u28 28),(R Z188 u84 84)⟩,⟨Z884,Z4855,Z884,Z884⟩,⟨Z1768,(R Z5363 u90 90),Z1768,Z1768⟩,⟨Z2644,(R Z6840 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z363 71),(R Z4110 u120 120),(R (R Z7819 u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R u30 Z1081 30),Z5016,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1921,Z5468,Z1921,Z1921⟩,⟨(R Z2849 u63 63),(R (R Z7018 u44 44) u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z535,(R Z4317 u96 96),Z535,Z535⟩,⟨(R u30 Z1294 30),(R Z5138 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u57 Z2089 57),(R Z5612 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R (R Z7268 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),(R Z4711 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z5308 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5800 u112 112) u124 124),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z268,Z3831,(R (R Z7727 u44 44) u108 108),Z268⟩,⟨Z940,(R Z4912 u84 84),Z940,Z940⟩,⟨Z1817,(R (R Z5380 u90 90) u124 124),Z1817,Z1817⟩,⟨Z2666,Z6869,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),(R Z4191 u90 90),(R (R Z7850 u44 44) u108 108),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R Z5059 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5515 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7090,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z575,Z4399,Z575,Z575⟩,⟨Z1373,(R (R Z5174 u84 84) u112 112),Z1373,Z1373⟩,⟨Z2131,(R (R Z5630 u96 96) u124 124),Z2131,Z2131⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R (R Z7601 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z785,Z4778,Z785,Z785⟩,⟨Z1720,(R Z5328 u90 90),Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R (R Z5860 u120 120) u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3875,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u7 Z305 7)⟩,⟨Z977,(R Z4941 u90 90),Z977,Z977⟩,⟨Z1848,(R (R Z5399 u90 90) u112 112),Z1848,Z1848⟩,⟨Z2683,Z6926,Z2683,Z2683⟩⟩,⟨⟨Z454,(R Z4258 u90 90),Z454,Z454⟩,⟨(R u71 Z1172 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),Z5553,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7163 u44 44) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z621,(R Z4435 u96 96),Z621,Z621⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5199 u90 90),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2207,Z5654,Z2207,Z2207⟩,⟨Z3430,(R Z7360 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,(R Z7651 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),Z4807,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1749,Z1749⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6789 u44 44) u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z4018,Z7780,(R u71 Z330 71)⟩,⟨Z1054,Z4970,Z1054,Z1054⟩,⟨Z1883,Z5425,Z1883,Z1883⟩,⟨(R (R Z2744 u54 54) u61 61),Z6990,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4284 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5112 u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2044,(R Z5594 u96 96),Z2044,Z2044⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7208,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z654,(R Z4455 u96 96),Z654,Z654⟩,⟨(R Z1499 u125 125),Z5229,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2308,(R Z5699 u120 120),Z2308,Z2308⟩,⟨Z3505,(R (R Z7430 u44 44) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R (R Z7485 u44 44) u108 108),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R Z4638 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1592 127),(R Z5261 u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2406,Z5774,Z2406,Z2406⟩⟩,⟨⟨(R Z192 u84 84),Z3803,Z7703,(R Z192 u84 84)⟩,⟨Z909,Z4864,Z909,Z909⟩,⟨Z1789,(R Z5367 u90 90),Z1789,Z1789⟩,⟨Z2649,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4128 u84 84) u90 90),Z7825,(R u71 Z367 71)⟩,⟨(R u30 Z1090 30),(R Z5026 u120 120),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1925,(R Z5479 u124 124),Z1925,Z1925⟩,⟨Z2863,Z7025,Z2863,Z2863⟩⟩,⟨⟨Z544,Z4350,Z544,Z544⟩,⟨Z1355,(R Z5144 u84 84),Z1355,Z1355⟩,⟨(R u57 Z2097 57),(R Z5617 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3335,Z7276,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7547,(R u65 Z31 65)⟩,⟨Z761,(R Z4738 u96 96),Z761,Z761⟩,⟨(R u65 Z1692 65),(R Z5315 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R (R Z5821 u112 112) u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z287,Z3839,(R (R (R Z7737 u28 28) u44 44) u108 108),Z287⟩,⟨Z954,(R (R Z4919 u84 84) u124 124),Z954,Z954⟩,⟨Z1822,(R Z5385 u90 90),Z1822,Z1822⟩,⟨Z2670,(R (R Z6879 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z427 65),(R Z4201 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R (R Z5066 u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5519 u96 96) u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7118 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z583,(R Z4422 u96 96),Z583,Z583⟩,⟨Z1378,(R (R Z5180 u84 84) u120 120),Z1378,Z1378⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z5635 u96 96) u112 112) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3386,Z7325,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,Z7616,(R u65 Z63 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z4787 u90 90),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1726,(R Z5332 u90 90),Z1726,Z1726⟩,⟨Z2556,(R (R Z6727 u44 44) u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z317 7),Z3939,(R Z7760 u28 28),(R u7 Z317 7)⟩,⟨Z986,(R (R Z4945 u90 90) u112 112),Z986,Z986⟩,⟨Z1856,(R Z5404 u90 90),Z1856,Z1856⟩,⟨Z2695,(R Z6936 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z460,(R (R Z4262 u90 90) u96 96),Z460,Z460⟩,⟨Z1182,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5563 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7173,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z629,(R Z4440 u96 96),Z629,Z629⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5203 u90 90),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R Z2213 u44 44),(R Z5660 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3445,Z7378,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R (R Z7669 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R Z4829 u96 96),Z859,Z859⟩,⟨Z1753,(R (R (R Z5349 u90 90) u96 96) u120 120),Z1753,Z1753⟩,⟨Z2613,(R (R Z6802 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨Z334,Z4055,(R (R Z7793 u44 44) u108 108),Z334⟩,⟨Z1062,(R Z4977 u124 124),Z1062,Z1062⟩,⟨Z1894,(R Z5432 u96 96),Z1894,Z1894⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6994 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z496,(R Z4290 u90 90),Z496,Z496⟩,⟨Z1235,(R (R Z5118 u84 84) u96 96),Z1235,Z1235⟩,⟨Z2050,(R Z5599 u96 96),Z2050,Z2050⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7236,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z663,(R (R Z4462 u96 96) u124 124),Z663,Z663⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5236 u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5713,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3515,Z7442,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R (R Z7497 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R Z4654 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1598 127),Z5279,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2439 127),(R Z5781 u124 124),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,Z7712,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4884 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1796,(R (R Z5371 u90 90) u124 124),Z1796,Z1796⟩,⟨Z2658,(R (R Z6852 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z386,(R (R Z4139 u84 84) u96 96),(R (R Z7833 u44 44) u108 108),Z386⟩,⟨Z1114,(R (R Z5039 u112 112) u120 120),Z1114,Z1114⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5504 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),Z7036,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z548,(R Z4372 u96 96),Z548,Z548⟩,⟨(R Z1363 u28 28),(R (R Z5154 u84 84) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2115 121),(R Z5621 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3653,(R Z7578 u28 28),Z35⟩,⟨Z770,(R (R Z4752 u84 84) u90 90),Z770,Z770⟩,⟨(R u65 Z1700 65),(R Z5319 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R (R Z5835 u120 120) u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z3859,(R Z7743 u28 28),Z291⟩,⟨(R Z966 u84 84),Z4925,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1830,(R (R Z5390 u90 90) u112 112),Z1830,Z1830⟩,⟨Z2674,(R Z6907 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z436,Z4215,Z436,Z436⟩,⟨(R u7 Z1149 7),(R (R Z5074 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z5533,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R (R Z7141 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z593,(R Z4427 u96 96),Z593,Z593⟩,⟨Z1386,(R (R Z5188 u84 84) u124 124),Z1386,Z1386⟩,⟨Z2171,(R (R Z5641 u96 96) u124 124),Z2171,Z2171⟩,⟨Z3415,Z7337,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R Z7633 u28 28),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),(R Z4791 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,(R Z5336 u90 90),Z1734,Z1734⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6754 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3988 u90 90),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u71 Z321 71)⟩,⟨(R Z995 u28 28),(R (R Z4949 u90 90) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1865 u108 108),(R (R Z5409 u90 90) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6957,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z470,(R Z4269 u90 90),Z470,Z470⟩,⟨Z1195,(R Z5103 u84 84),Z1195,Z1195⟩,⟨(R u71 Z2022 71),(R Z5582 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7181,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z644,(R Z4446 u96 96),Z644,Z644⟩,⟨Z1484,Z5208,Z1484,Z1484⟩,⟨(R Z2236 u108 108),Z5674,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3470,(R (R Z7384 u44 44) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z156,Z3763,(R (R Z7678 u44 44) u108 108),Z156⟩,⟨Z871,(R Z4834 u96 96),Z871,Z871⟩,⟨Z1757,(R Z5354 u90 90),Z1757,Z1757⟩,⟨Z2629,Z6811,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z339 7),(R Z4060 u90 90),Z7801,(R u7 Z339 7)⟩,⟨Z1072,(R Z4982 u96 96),Z1072,Z1072⟩,⟨Z1900,(R (R Z5436 u96 96) u112 112),Z1900,Z1900⟩,⟨(R Z2771 u125 125),(R Z6999 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z515,(R Z4297 u90 90),Z515,Z515⟩,⟨(R u57 Z1251 57),(R (R Z5122 u84 84) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2069,(R Z5603 u96 96),Z2069,Z2069⟩,⟨(R u127 Z3254 127),Z7247,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z683,(R Z4526 u112 112),Z683,Z683⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5240 u96 96) u112 112),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2332,(R Z5729 u120 120),Z2332,Z2332⟩,⟨Z3522,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7512 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),(R (R Z4666 u112 112) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u30 Z1620 30),(R Z5290 u124 124),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u127 Z2444 127),Z5790,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R (R Z7719 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z919,(R (R Z4901 u120 120) u124 124),Z919,Z919⟩,⟨Z1813,(R Z5376 u90 90),Z1813,Z1813⟩,⟨Z2662,Z6861,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z398 1),(R Z4166 u84 84),(R (R Z7843 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5045 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1951,(R Z5511 u96 96),Z1951,Z1951⟩,⟨Z2885,(R (R Z7064 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4383,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1368,(R (R Z5165 u84 84) u112 112),Z1368,Z1368⟩,⟨(R u121 Z2123 121),(R Z5626 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,Z7290,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7592 u28 28),(R u1 Z39 1)⟩,⟨Z777,(R (R Z4761 u84 84) u112 112),Z777,Z777⟩,⟨Z1706,(R Z5323 u90 90),Z1706,Z1706⟩,⟨(R u121 Z2538 121),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z295,Z3863,(R (R (R Z7750 u28 28) u44 44) u108 108),Z295⟩,⟨Z971,(R Z4937 u90 90),Z971,Z971⟩,⟨(R Z1839 u44 44),(R (R Z5394 u90 90) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2679,Z6915,Z2679,Z2679⟩⟩,⟨⟨Z447,(R Z4248 u124 124),Z447,Z447⟩,⟨(R u71 Z1165 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z5544 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7151,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4431 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1390,(R (R Z5195 u90 90) u96 96),Z1390,Z1390⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5647 u96 96) u120 120),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3424,Z7346,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7642,(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R Z4795 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,(R (R Z5341 u90 90) u96 96),Z1741,Z1741⟩,⟨Z2590,Z6767,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z326 71),(R Z3999 u96 96),(R (R Z7772 u44 44) u108 108),(R u71 Z326 71)⟩,⟨Z1046,Z4960,Z1046,Z1046⟩,⟨(R Z1870 u108 108),(R (R (R Z5415 u90 90) u120 120) u124 124),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2735,(R (R Z6978 u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨Z481,(R Z4278 u90 90),Z481,Z481⟩,⟨Z1203,(R Z5107 u84 84),Z1203,Z1203⟩,⟨Z2036,(R Z5589 u96 96),Z2036,Z2036⟩,⟨(R u121 Z3059 121),Z7193,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z650,(R Z4451 u96 96),Z650,Z650⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5215 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2240 u108 108),(R (R Z5691 u112 112) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3495,(R (R Z7393 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3780,(R Z7691 u28 28),Z164⟩,⟨Z878,(R Z4842 u112 112),Z878,Z878⟩,⟨Z1761,(R Z5358 u90 90),Z1761,Z1761⟩,⟨Z2635,(R Z6829 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z343 7),(R Z4071 u96 96),Z7810,(R u7 Z343 7)⟩,⟨Z1076,(R Z4986 u96 96),Z1076,Z1076⟩,⟨Z1911,(R (R Z5440 u96 96) u120 120),Z1911,Z1911⟩,⟨Z2829,Z7007,Z2829,Z2829⟩⟩,⟨⟨Z522,(R (R Z4304 u90 90) u120 120),Z522,Z522⟩,⟨(R u121 Z1279 121),(R Z5132 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5608 u96 96),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7255 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4562 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1553,(R (R Z5244 u96 96) u120 120),Z1553,Z1553⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5741 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3546,Z7458,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R (R Z7475 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z4610 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u63 63),(R Z5256 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2402,(R Z5759 u124 124),Z2402,Z2402⟩⟩,⟨⟨Z189,Z3787,(R Z7696 u28 28),Z189⟩,⟨Z887,(R Z4856 u120 120),Z887,Z887⟩,⟨Z1773,(R Z5364 u90 90),Z1773,Z1773⟩,⟨Z2645,(R Z6841 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z364 71),(R Z4111 u120 120),Z7821,(R u71 Z364 71)⟩,⟨Z1082,(R Z5019 u124 124),Z1082,Z1082⟩,⟨Z1922,(R Z5470 u120 120),Z1922,Z1922⟩,⟨(R Z2850 u63 63),Z7020,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z540,(R Z4318 u96 96),Z540,Z540⟩,⟨(R u30 Z1305 30),(R Z5139 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2091 57),(R Z5613 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,Z7272,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7529 u28 28),(R u65 Z28 65)⟩,⟨(R u71 Z749 71),(R (R Z4722 u120 120) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R (R Z5310 u120 120) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5812 u124 124),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z269,Z3833,(R (R Z7728 u44 44) u108 108),Z269⟩,⟨Z941,(R (R Z4914 u84 84) u112 112),Z941,Z941⟩,⟨Z1818,(R Z5382 u90 90),Z1818,Z1818⟩,⟨Z2667,(R (R Z6874 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),(R Z4192 u90 90),(R (R Z7851 u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R (R Z5060 u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1973 u118 118),(R Z5516 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7091 u44 44) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z577,(R Z4411 u120 120),Z577,Z577⟩,⟨Z1375,(R (R (R Z5175 u84 84) u112 112) u120 120),Z1375,Z1375⟩,⟨Z2136,(R (R Z5632 u96 96) u112 112),Z2136,Z2136⟩,⟨Z3382,(R (R Z7303 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z7605,(R u1 Z44 1)⟩,⟨Z795,(R Z4784 u90 90),Z795,Z795⟩,⟨Z1723,(R Z5329 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R (R Z5866 u120 120) u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3881,(R Z7756 u28 28),(R u7 Z308 7)⟩,⟨Z980,(R Z4942 u90 90),Z980,Z980⟩,⟨Z1850,(R (R (R Z5400 u90 90) u112 112) u120 120),Z1850,Z1850⟩,⟨Z2684,Z6927,Z2684,Z2684⟩⟩,⟨⟨Z456,(R Z4259 u90 90),Z456,Z456⟩,⟨(R u71 Z1174 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2010 71),Z5555,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z7165,Z3018,Z3018⟩⟩,⟨⟨Z623,(R Z4436 u96 96),Z623,Z623⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5200 u90 90),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2209,Z5655,Z2209,Z2209⟩,⟨Z3437,(R (R Z7366 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R (R Z7656 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R Z4813 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1750,(R (R Z5346 u90 90) u96 96),Z1750,Z1750⟩,⟨(R Z2610 u122 122),Z6793,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4022 u112 112),(R (R Z7783 u44 44) u108 108),(R u71 Z331 71)⟩,⟨Z1056,Z4973,Z1056,Z1056⟩,⟨Z1885,Z5426,Z1885,Z1885⟩,⟨Z2758,Z6991,Z2758,Z2758⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4285 u90 90) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5115 u84 84) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2045,(R (R Z5595 u96 96) u120 120),Z2045,Z2045⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7220,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4458 u96 96) u120 120),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5232 u120 120),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2310,(R Z5700 u124 124),Z2310,Z2310⟩,⟨Z3509,(R Z7434 u28 28),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,Z7490,(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R Z4639 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1594 127),(R Z5266 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2408,(R Z5776 u120 120),Z2408,Z2408⟩⟩,⟨⟨Z194,Z3805,Z7704,Z194⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4866 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1790,(R Z5368 u90 90),Z1790,Z1790⟩,⟨Z2652,(R Z6845 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z368 71),(R Z4131 u84 84),(R (R Z7827 u44 44) u108 108),(R u71 Z368 71)⟩,⟨Z1103,(R Z5027 u124 124),Z1103,Z1103⟩,⟨Z1928,(R Z5485 u120 120),Z1928,Z1928⟩,⟨Z2864,(R (R Z7027 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z545,(R Z4369 u96 96),Z545,Z545⟩,⟨Z1358,(R (R Z5146 u84 84) u124 124),Z1358,Z1358⟩,⟨(R u57 Z2099 57),(R (R Z5618 u96 96) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3337,(R (R Z7279 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R (R Z7548 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z764,(R Z4744 u112 112),Z764,Z764⟩,⟨(R u65 Z1694 65),(R Z5316 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z5825 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z288,Z3840,(R Z7739 u28 28),Z288⟩,⟨Z958,(R Z4921 u90 90),Z958,Z958⟩,⟨Z1824,(R Z5386 u90 90),Z1824,Z1824⟩,⟨Z2671,(R (R Z6880 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),(R Z4202 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R Z5067 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z5521,Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R (R Z7124 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z584,(R Z4423 u96 96),Z584,Z584⟩,⟨Z1379,(R (R Z5181 u84 84) u124 124),Z1379,Z1379⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R (R Z5636 u96 96) u112 112) u124 124),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3388,Z7332,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R (R Z7623 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4788 u90 90),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1729,(R (R Z5333 u90 90) u112 112),Z1729,Z1729⟩,⟨Z2560,(R Z6738 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),(R Z3947 u112 112),(R Z7761 u28 28),(R u71 Z318 71)⟩,⟨Z989,(R Z4946 u90 90),Z989,Z989⟩,⟨Z1857,(R (R Z5405 u90 90) u120 120),Z1857,Z1857⟩,⟨(R (R Z2713 u120 120) u124 124),Z6939,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z461,(R (R Z4263 u90 90) u96 96),Z461,Z461⟩,⟨Z1189,(R (R Z5089 u84 84) u96 96),Z1189,Z1189⟩,⟨(R u71 Z2018 71),Z5572,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7176,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,(R (R Z4442 u96 96) u112 112),Z631,Z631⟩,⟨Z1447,(R Z5204 u90 90),Z1447,Z1447⟩,⟨Z2226,(R Z5661 u124 124),Z2226,Z2226⟩,⟨Z3446,(R (R Z7379 u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,Z7671,(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R Z4830 u96 96),Z864,Z864⟩,⟨Z1754,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1754,Z1754⟩,⟨Z2619,Z6804,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z335 7),(R Z4057 u90 90),Z7798,(R u7 Z335 7)⟩,⟨Z1064,(R Z4979 u96 96),Z1064,Z1064⟩,⟨Z1897,(R Z5433 u96 96),Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6995 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z499,(R Z4291 u90 90),Z499,Z499⟩,⟨(R u57 Z1239 57),(R (R Z5119 u84 84) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,(R Z5600 u96 96),Z2053,Z2053⟩,⟨(R u128 (R u127 Z3245 127) 128),Z7241,(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4463 u96 96) u124 124),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5237 u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5714 u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3517,(R Z7446 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,Z7499,(R u65 Z19 65)⟩,⟨(R u71 Z733 71),(R Z4658 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u96 96),(R Z5282 u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2440,(R Z5784 u124 124),Z2440,Z2440⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,Z7713,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z915 u90 90),(R (R Z4886 u112 112) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1799,(R Z5373 u90 90),Z1799,Z1799⟩,⟨Z2659,Z6856,Z2659,Z2659⟩⟩,⟨⟨Z387,(R (R Z4140 u84 84) u96 96),Z7835,Z387⟩,⟨(R Z1123 u94 94),(R (R Z5040 u112 112) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5506 u120 120) u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),(R Z7043 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z551,Z4376,Z551,Z551⟩,⟨(R Z1364 u28 28),(R (R Z5155 u84 84) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),(R (R Z5622 u96 96) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R (R Z7287 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,Z7581,(R u1 Z36 1)⟩,⟨Z771,(R (R Z4755 u84 84) u96 96),Z771,Z771⟩,⟨(R u65 Z1701 65),(R (R Z5320 u90 90) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),(R Z5838 u112 112),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z292,Z3860,(R (R (R Z7744 u28 28) u44 44) u108 108),Z292⟩,⟨(R Z967 u84 84),Z4931,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,(R Z5391 u90 90),Z1831,Z1831⟩,⟨Z2675,Z6910,Z2675,Z2675⟩⟩,⟨⟨Z440,Z4223,Z440,Z440⟩,⟨(R u71 Z1158 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z5534,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7145,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4428 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1387,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1387,Z1387⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5643 u96 96),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3417,(R (R Z7339 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,Z7636,(R u65 Z68 65)⟩,⟨(R u1 Z817 1),(R (R Z4792 u90 90) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1735,(R (R Z5337 u90 90) u120 120),Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6760 u44 44) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3990,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R Z996 u28 28),(R (R Z4950 u90 90) u124 124),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1866 u108 108),(R (R Z5410 u90 90) u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z6961 u28 28),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z473,(R Z4271 u90 90),Z473,Z473⟩,⟨Z1197,(R Z5104 u84 84),Z1197,Z1197⟩,⟨Z2024,(R (R Z5584 u120 120) u124 124),Z2024,Z2024⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7184 u44 44) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z646,(R Z4447 u96 96),Z646,Z646⟩,⟨Z1485,(R Z5209 u96 96),Z1485,Z1485⟩,⟨(R Z2237 u108 108),(R Z5677 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3471,Z7386,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z161,Z3775,(R (R Z7683 u44 44) u108 108),Z161⟩,⟨Z873,(R (R Z4835 u96 96) u120 120),Z873,Z873⟩,⟨Z1758,(R Z5355 u90 90),Z1758,Z1758⟩,⟨Z2632,(R (R Z6814 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),Z4068,Z7802,(R u7 Z340 7)⟩,⟨Z1073,(R Z4983 u96 96),Z1073,Z1073⟩,⟨Z1902,(R Z5437 u96 96),Z1902,Z1902⟩,⟨Z2825,(R Z7000 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z517,(R Z4299 u90 90),Z517,Z517⟩,⟨(R u121 Z1274 121),(R (R Z5123 u84 84) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5604 u96 96),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u127 Z3255 127),(R Z7251 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4539,Z689,Z689⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5241 u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2334,(R (R Z5736 u112 112) u124 124),Z2334,Z2334⟩,⟨Z3524,(R Z7451 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7515,(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z4679,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5292 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2446 127),Z5791,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,Z7721,(R u71 (R u65 Z233 65) 71)⟩,⟨Z926,(R Z4904 u84 84),Z926,Z926⟩,⟨Z1814,(R Z5377 u90 90),Z1814,Z1814⟩,⟨Z2663,Z6864,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4182 u84 84) u124 124),(R (R Z7844 u44 44) u108 108),(R u1 Z401 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5048 u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1954,(R Z5512 u96 96),Z1954,Z1954⟩,⟨Z2888,(R Z7072 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4384,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1369,(R (R Z5169 u84 84) u120 120),Z1369,Z1369⟩,⟨(R u121 Z2125 121),(R Z5627 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,Z7295,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z778,(R (R Z4766 u84 84) u124 124),Z778,Z778⟩,⟨Z1712,(R (R Z5324 u90 90) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z5854 u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z296,Z3864,(R Z7752 u28 28),Z296⟩,⟨Z973,(R Z4938 u90 90),Z973,Z973⟩,⟨(R Z1844 u44 44),(R (R Z5395 u90 90) u124 124),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2680,Z6920,Z2680,Z2680⟩⟩,⟨⟨Z450,(R Z4254 u90 90),Z450,Z450⟩,⟨(R u71 Z1167 71),(R (R Z5079 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z5547,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7153,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4432 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1391,(R Z5196 u90 90),Z1391,Z1391⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5648 u96 96) u124 124),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3425,(R (R Z7349 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z87,Z3733,(R Z7645 u28 28),Z87⟩,⟨(R u65 Z845 65),(R (R Z4796 u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R (R Z5342 u90 90) u96 96),Z1743,Z1743⟩,⟨Z2596,(R Z6769 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z327 71),Z4002,Z7776,(R u71 Z327 71)⟩,⟨Z1050,(R Z4964 u124 124),Z1050,Z1050⟩,⟨Z1871,(R Z5418 u96 96),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6980,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z484,(R Z4279 u90 90),Z484,Z484⟩,⟨Z1205,(R (R Z5108 u84 84) u112 112),Z1205,Z1205⟩,⟨Z2038,(R Z5590 u96 96),Z2038,Z2038⟩,⟨(R u121 Z3060 121),(R (R Z7198 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z651,(R Z4452 u96 96),Z651,Z651⟩,⟨(R (R Z1496 u94 94) u125 125),Z5218,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2241,Z5693,Z2241,Z2241⟩,⟨Z3498,(R (R Z7407 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z165,Z3782,(R Z7692 u28 28),Z165⟩,⟨Z879,(R Z4846 u120 120),Z879,Z879⟩,⟨Z1762,(R Z5359 u90 90),Z1762,Z1762⟩,⟨Z2637,(R (R Z6835 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z344 7),Z4079,(R (R Z7812 u44 44) u108 108),(R u7 Z344 7)⟩,⟨Z1077,(R Z4987 u96 96),Z1077,Z1077⟩,⟨Z1914,(R (R Z5441 u96 96) u124 124),Z1914,Z1914⟩,⟨Z2831,(R (R Z7012 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z523,(R (R Z4306 u90 90) u124 124),Z523,Z523⟩,⟨(R u121 Z1280 121),(R Z5133 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5609 u96 96),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3317,(R (R Z7261 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4578 u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1554,(R (R Z5245 u96 96) u124 124),Z1554,Z1554⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5744 u120 120),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3547,(R (R Z7464 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R (R Z7479 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R Z4622 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,Z5258,Z1590,Z1590⟩,⟨Z2403,(R Z5766 u124 124),Z2403,Z2403⟩⟩,⟨⟨(R Z190 u84 84),Z3789,Z7698,(R Z190 u84 84)⟩,⟨Z889,(R Z4857 u124 124),Z889,Z889⟩,⟨Z1787,(R Z5365 u90 90),Z1787,Z1787⟩,⟨Z2646,(R Z6842 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4126 u84 84) u90 90),Z7822,(R u71 Z365 71)⟩,⟨(R u30 Z1087 30),Z5021,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1923,(R Z5474 u112 112),Z1923,Z1923⟩,⟨(R Z2851 u63 63),Z7021,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z541,(R Z4319 u96 96),Z541,Z541⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5140 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2093 57),(R (R Z5614 u96 96) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,Z7273,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7532,(R u65 Z29 65)⟩,⟨(R u71 Z751 71),(R Z4733 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1680,(R Z5313 u90 90),Z1680,Z1680⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5814 u120 120) u124 124),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3835,(R (R Z7729 u44 44) u108 108),Z270⟩,⟨Z942,(R Z4917 u84 84),Z942,Z942⟩,⟨Z1819,(R (R Z5383 u90 90) u112 112),Z1819,Z1819⟩,⟨Z2668,Z6876,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R Z5061 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5517 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7102,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z578,(R Z4412 u120 120),Z578,Z578⟩,⟨Z1376,(R (R (R Z5176 u84 84) u112 112) u124 124),Z1376,Z1376⟩,⟨Z2145,(R (R Z5633 u96 96) u112 112),Z2145,Z2145⟩,⟨Z3384,Z7313,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7613,(R u1 Z45 1)⟩,⟨(R Z805 u96 96),(R Z4785 u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1724,(R Z5330 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2550 121),(R (R Z5869 u120 120) u124 124),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3895,(R Z7757 u28 28),(R u7 Z309 7)⟩,⟨Z982,(R Z4943 u90 90),Z982,Z982⟩,⟨Z1851,(R (R (R Z5401 u90 90) u112 112) u124 124),Z1851,Z1851⟩,⟨Z2685,(R (R Z6928 u44 44) u108 108),Z2685,Z2685⟩⟩,⟨⟨Z458,(R Z4260 u90 90),Z458,Z458⟩,⟨(R u71 Z1175 71),(R (R Z5084 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),(R Z5557 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R (R Z7168 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4438 u96 96),Z625,Z625⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5201 u90 90) u112 112),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R Z2210 u44 44),(R Z5656 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3441,Z7370,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,Z7667,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R Z4826 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1751,(R (R Z5347 u90 90) u96 96),Z1751,Z1751⟩,⟨(R (R Z2611 u118 118) u122 122),Z6795,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4038 u120 120),(R (R Z7787 u44 44) u108 108),(R u71 Z332 71)⟩,⟨Z1058,Z4975,Z1058,Z1058⟩,⟨Z1888,(R Z5428 u120 120),Z1888,Z1888⟩,⟨Z2761,(R Z6992 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4286 u90 90) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5116 u84 84) u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2047,(R (R Z5596 u96 96) u124 124),Z2047,Z2047⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7228 u28 28),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z657,(R (R Z4459 u96 96) u120 120),Z657,Z657⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5233 u124 124),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2313,(R (R Z5705 u120 120) u124 124),Z2313,Z2313⟩,⟨Z3510,Z7437,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3603,(R Z7491 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R Z4650 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1595 127),(R Z5274 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2427 u63 63),(R Z5777 u124 124),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3806,Z7705,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z4879,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1791,(R Z5369 u90 90),Z1791,Z1791⟩,⟨Z2655,(R Z6846 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4137 u84 84) u96 96),(R (R Z7828 u44 44) u108 108),(R u71 Z369 71)⟩,⟨Z1105,(R Z5033 u120 120),Z1105,Z1105⟩,⟨Z1931,(R Z5486 u124 124),Z1931,Z1931⟩,⟨(R u127 Z2865 127),Z7030,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z546,(R Z4370 u96 96),Z546,Z546⟩,⟨Z1361,(R (R Z5150 u84 84) u112 112),Z1361,Z1361⟩,⟨(R u57 Z2102 57),(R Z5619 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3339,Z7281,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R (R Z7557 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z765,Z4746,Z765,Z765⟩,⟨(R u65 Z1695 65),(R Z5317 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),(R Z5832 u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z289,Z3854,(R Z7741 u28 28),Z289⟩,⟨Z961,Z4923,Z961,Z961⟩,⟨Z1825,(R (R Z5387 u90 90) u120 120),Z1825,Z1825⟩,⟨Z2672,(R Z6891 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z430 65),(R Z4203 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R (R Z5070 u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),(R Z5529 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z586,(R Z4425 u96 96),Z586,Z586⟩,⟨Z1381,(R (R Z5184 u84 84) u120 120),Z1381,Z1381⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5639 u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3390,(R Z7333 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R (R Z7627 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4789 u90 90),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1731,(R Z5334 u90 90),Z1731,Z1731⟩,⟨Z2563,(R (R Z6744 u44 44) u108 108),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z319 71),(R Z3985 u90 90),(R Z7762 u28 28),(R u71 Z319 71)⟩,⟨(R Z992 u28 28),(R Z4947 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1860,(R (R Z5406 u90 90) u124 124),Z1860,Z1860⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z6942 u44 44) u108 108),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z462,(R (R Z4264 u90 90) u96 96),Z462,Z462⟩,⟨Z1191,(R Z5093 u84 84),Z1191,Z1191⟩,⟨(R u71 Z2019 71),(R Z5574 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7178 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,(R (R Z4444 u96 96) u112 112),Z632,Z632⟩,⟨(R u30 Z1449 30),(R (R Z5205 u90 90) u120 120),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2228,(R Z5669 u120 120),Z2228,Z2228⟩,⟨Z3449,Z7381,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R (R Z7674 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z866,(R (R Z4831 u96 96) u112 112),Z866,Z866⟩,⟨Z1755,(R Z5352 u90 90),Z1755,Z1755⟩,⟨Z2620,Z6807,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z336 7),(R Z4058 u90 90),(R (R Z7799 u44 44) u108 108),(R u7 Z336 7)⟩,⟨Z1067,(R Z4980 u96 96),Z1067,Z1067⟩,⟨Z1898,(R Z5434 u96 96),Z1898,Z1898⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6996 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z503,(R Z4292 u90 90),Z503,Z503⟩,⟨(R u57 Z1248 57),(R (R (R Z5120 u84 84) u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,(R (R Z5601 u96 96) u112 112),Z2055,Z2055⟩,⟨(R u128 (R u127 Z3246 127) 128),(R (R Z7244 u44 44) u108 108),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4464 u96 96) u124 124),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5238 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5715 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,(R Z7447 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,Z7505,(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R Z4659 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u30 Z1609 30),(R Z5285 u112 112),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u127 Z2441 127),(R (R Z5786 u120 120) u124 124),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R (R Z7714 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),Z4890,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1805,(R Z5374 u90 90),Z1805,Z1805⟩,⟨Z2660,Z6858,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),(R Z4146 u84 84),(R (R Z7838 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5042,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5509 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u120 120),Z7051,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z557,Z4379,Z557,Z557⟩,⟨(R Z1365 u28 28),(R Z5161 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5623 u96 96) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R (R Z7288 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R (R Z7584 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z774,(R Z4756 u84 84),Z774,Z774⟩,⟨(R u65 Z1703 65),(R Z5321 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2525 57),(R (R Z5845 u112 112) u124 124),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z293,Z3861,(R Z7746 u28 28),Z293⟩,⟨(R Z968 u84 84),(R Z4934 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1834,(R Z5392 u90 90),Z1834,Z1834⟩,⟨Z2677,Z6911,Z2677,Z2677⟩⟩,⟨⟨Z443,Z4239,Z443,Z443⟩,⟨(R u71 Z1161 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z5537,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4429 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1388,(R Z5193 u90 90),Z1388,Z1388⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5644 u96 96) u120 120),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3418,Z7341,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R (R Z7639 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),(R Z4793 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1739,(R (R Z5338 u90 90) u124 124),Z1739,Z1739⟩,⟨(R (R Z2586 u54 54) u58 58),Z6761,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3997 u96 96),(R Z7766 u28 28),(R u71 Z324 71)⟩,⟨Z1023,(R Z4953 u96 96),Z1023,Z1023⟩,⟨(R Z1868 u108 108),(R (R Z5412 u90 90) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2719,(R Z6972 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z477,(R Z4274 u90 90),Z477,Z477⟩,⟨Z1200,(R Z5105 u84 84),Z1200,Z1200⟩,⟨Z2030,(R Z5587 u96 96),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7186,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z647,(R Z4448 u96 96),Z647,Z647⟩,⟨Z1487,Z5210,Z1487,Z1487⟩,⟨(R Z2238 u108 108),(R Z5684 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3472,(R (R Z7388 u44 44) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z162,Z3776,(R (R Z7684 u44 44) u108 108),Z162⟩,⟨Z875,(R (R Z4836 u96 96) u124 124),Z875,Z875⟩,⟨Z1759,(R (R Z5356 u90 90) u112 112),Z1759,Z1759⟩,⟨Z2633,Z6816,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z341 7),(R Z4069 u96 96),Z7803,(R u7 Z341 7)⟩,⟨Z1074,(R (R Z4984 u96 96) u112 112),Z1074,Z1074⟩,⟨Z1903,(R Z5438 u96 96),Z1903,Z1903⟩,⟨Z2826,Z7002,Z2826,Z2826⟩⟩,⟨⟨Z518,(R (R Z4301 u90 90) u120 120),Z518,Z518⟩,⟨(R u121 Z1276 121),(R (R (R Z5124 u84 84) u96 96) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2078 u112 112),(R (R Z5605 u96 96) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u127 Z3256 127),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4542 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5242 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2336,Z5738,Z2336,Z2336⟩,⟨Z3525,Z7454,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3627,(R (R Z7518 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),(R Z4683 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R (R Z5296 u112 112) u124 124),Z1659,Z1659⟩,⟨(R Z2449 u112 112),(R Z5793 u120 120),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z247,Z3829,(R (R Z7723 u44 44) u108 108),Z247⟩,⟨Z935,(R (R Z4905 u84 84) u90 90),Z935,Z935⟩,⟨Z1815,(R Z5378 u90 90),Z1815,Z1815⟩,⟨Z2664,(R (R Z6865 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z402 1),(R Z4189 u90 90),(R (R Z7845 u44 44) u108 108),(R u1 Z402 1)⟩,⟨Z1129,(R (R Z5054 u120 120) u124 124),Z1129,Z1129⟩,⟨Z1957,(R Z5513 u96 96),Z1957,Z1957⟩,⟨Z2897,Z7075,Z2897,Z2897⟩⟩,⟨⟨Z573,Z4388,Z573,Z573⟩,⟨Z1370,(R (R Z5170 u84 84) u124 124),Z1370,Z1370⟩,⟨(R u121 Z2126 121),(R Z5628 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,(R Z7297 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7595 u28 28),(R u1 Z41 1)⟩,⟨Z779,(R Z4768 u90 90),Z779,Z779⟩,⟨Z1715,(R (R Z5325 u90 90) u124 124),Z1715,Z1715⟩,⟨(R u121 Z2542 121),(R Z5855 u124 124),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z298,Z3866,(R Z7753 u28 28),Z298⟩,⟨Z974,(R (R Z4939 u90 90) u96 96),Z974,Z974⟩,⟨Z1845,(R (R Z5397 u90 90) u112 112),Z1845,Z1845⟩,⟨Z2681,(R Z6922 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z452,(R Z4255 u90 90),Z452,Z452⟩,⟨(R u71 Z1169 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),(R Z5548 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,(R Z4433 u96 96),Z599,Z599⟩,⟨Z1392,(R Z5197 u90 90),Z1392,Z1392⟩,⟨Z2189,(R (R (R Z5650 u96 96) u120 120) u124 124),Z2189,Z2189⟩,⟨Z3427,(R Z7357 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R (R (R Z7648 u28 28) u44 44) u108 108),Z88⟩,⟨(R u65 Z847 65),(R (R Z4797 u90 90) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,(R (R Z5343 u90 90) u96 96),Z1744,Z1744⟩,⟨Z2602,(R (R Z6775 u44 44) u108 108),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z328 71),Z4010,Z7777,(R u71 Z328 71)⟩,⟨Z1051,(R Z4966 u96 96),Z1051,Z1051⟩,⟨Z1877,Z5420,Z1877,Z1877⟩,⟨(R (R Z2741 u54 54) u61 61),Z6985,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4282 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1206,(R Z5110 u84 84),Z1206,Z1206⟩,⟨Z2041,(R (R Z5591 u96 96) u112 112),Z2041,Z2041⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7200,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4453 u96 96),Z652,Z652⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5222 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2295,(R Z5695 u120 120),Z2295,Z2295⟩,⟨Z3500,(R Z7413 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z182,Z3783,(R (R (R Z7693 u28 28) u44 44) u108 108),Z182⟩,⟨Z882,(R Z4852 u112 112),Z882,Z882⟩,⟨Z1764,(R (R Z5360 u90 90) u120 120),Z1764,Z1764⟩,⟨Z2642,Z6837,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z361 71),Z4083,(R (R Z7814 u44 44) u108 108),(R u71 Z361 71)⟩,⟨(R u30 Z1078 30),(R (R Z4988 u96 96) u120 120),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1919,Z5454,Z1919,Z1919⟩,⟨Z2832,Z7015,Z2832,Z2832⟩⟩,⟨⟨Z525,(R (R Z4307 u90 90) u124 124),Z525,Z525⟩,⟨(R Z1282 u90 90),(R (R Z5135 u84 84) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2083,(R (R Z5610 u96 96) u112 112),Z2083,Z2083⟩,⟨Z3318,Z7263,Z3318,Z3318⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4579 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1559,Z5250,Z1559,Z1559⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5745 u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3550,(R (R Z7470 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R (R Z7484 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z4627,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,Z5260,Z1591,Z1591⟩,⟨Z2405,(R Z5770 u112 112),Z2405,Z2405⟩⟩,⟨⟨(R Z191 u84 84),Z3801,(R (R Z7701 u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z897,Z4863,Z897,Z897⟩,⟨Z1788,(R (R Z5366 u90 90) u112 112),Z1788,Z1788⟩,⟨Z2647,(R Z6843 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4127 u84 84) u90 90),(R (R Z7823 u44 44) u108 108),(R u71 Z366 71)⟩,⟨Z1088,Z5023,Z1088,Z1088⟩,⟨Z1924,(R Z5478 u120 120),Z1924,Z1924⟩,⟨(R u127 Z2862 127),(R (R Z7023 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z543,(R Z4342 u112 112),Z543,Z543⟩,⟨Z1341,(R Z5143 u84 84),Z1341,Z1341⟩,⟨(R u57 Z2095 57),(R (R Z5615 u96 96) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,(R (R Z7274 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R (R Z7535 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z758,(R Z4735 u90 90),Z758,Z758⟩,⟨(R u65 Z1689 65),(R (R Z5314 u90 90) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z5817 u112 112),Z2507,Z2507⟩⟩,⟨⟨Z271,Z3837,(R Z7735 u28 28),Z271⟩,⟨Z943,(R (R Z4918 u84 84) u120 120),Z943,Z943⟩,⟨Z1821,(R Z5384 u90 90),Z1821,Z1821⟩,⟨Z2669,(R (R Z6878 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),Z4199,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z5064 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5518 u96 96) u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7108 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z580,(R Z4421 u96 96),Z580,Z580⟩,⟨Z1377,(R Z5178 u84 84),Z1377,Z1377⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5634 u96 96) u112 112),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3385,Z7320,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R (R Z7614 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z4786 u90 90) u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1725,(R Z5331 u90 90),Z1725,Z1725⟩,⟨(R u121 Z2551 121),(R Z6721 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3923 u96 96),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u7 Z316 7)⟩,⟨Z983,(R Z4944 u90 90),Z983,Z983⟩,⟨Z1854,(R Z5403 u90 90),Z1854,Z1854⟩,⟨Z2686,Z6930,Z2686,Z2686⟩⟩,⟨⟨Z459,(R (R Z4261 u90 90) u96 96),Z459,Z459⟩,⟨Z1177,(R (R (R Z5085 u84 84) u90 90) u120 120),Z1177,Z1177⟩,⟨(R u71 Z2013 71),(R Z5559 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),(R (R Z7169 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z628,(R Z4439 u96 96),Z628,Z628⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5202 u90 90),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R Z2212 u44 44),Z5657,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3443,Z7377,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,Z7668,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z4827 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1752,(R (R Z5348 u90 90) u96 96),Z1752,Z1752⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6796 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4042 u124 124),(R (R Z7792 u44 44) u108 108),(R u71 Z333 71)⟩,⟨Z1060,(R Z4976 u120 120),Z1060,Z1060⟩,⟨Z1893,(R Z5431 u96 96),Z1893,Z1893⟩,⟨Z2764,(R Z6993 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z493,(R (R Z4288 u90 90) u112 112),Z493,Z493⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5117 u84 84) u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2048,(R Z5598 u96 96),Z2048,Z2048⟩,⟨(R u128 (R u127 Z3243 127) 128),(R (R Z7234 u44 44) u108 108),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4460 u96 96) u120 120),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5235 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5712,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3512,(R (R Z7440 u44 44) u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3608,Z7494,(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z4651 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1597 127),Z5277,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2438,(R Z5780 u120 120),Z2438,Z2438⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3808,(R (R Z7708 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z913 u84 84),(R Z4881 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1793,(R (R Z5370 u90 90) u120 120),Z1793,Z1793⟩,⟨Z2657,(R Z6847 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4138 u84 84) u96 96),(R (R Z7829 u44 44) u108 108),(R u71 Z370 71)⟩,⟨Z1108,(R Z5037 u112 112),Z1108,Z1108⟩,⟨Z1937,(R (R Z5492 u112 112) u124 124),Z1937,Z1937⟩,⟨(R u127 Z2866 127),(R (R Z7032 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z547,(R Z4371 u96 96),Z547,Z547⟩,⟨(R Z1362 u28 28),(R Z5152 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2112 121),(R Z5620 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,(R (R Z7283 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R (R Z7562 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z768,(R Z4749 u124 124),Z768,Z768⟩,⟨(R u65 Z1698 65),(R Z5318 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),(R Z5833 u124 124),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z290,Z3858,(R Z7742 u28 28),Z290⟩,⟨(R Z964 u84 84),(R Z4924 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1828,(R (R Z5388 u90 90) u124 124),Z1828,Z1828⟩,⟨Z2673,(R (R Z6897 u44 44) u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R (R Z5071 u84 84) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z5532,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z7135 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z589,(R Z4426 u96 96),Z589,Z589⟩,⟨Z1384,(R (R Z5185 u84 84) u124 124),Z1384,Z1384⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5640 u96 96) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3413,Z7336,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R (R Z7628 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z811,(R Z4790 u90 90),Z811,Z811⟩,⟨Z1732,(R Z5335 u90 90),Z1732,Z1732⟩,⟨(R (R Z2581 u54 54) u58 58),Z6751,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3986 u90 90),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R Z994 u28 28),(R Z4948 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1863,(R Z5408 u90 90),Z1863,Z1863⟩,⟨(R (R Z2716 u84 84) u124 124),Z6945,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨Z467,(R Z4266 u90 90),Z467,Z467⟩,⟨Z1193,(R (R Z5102 u84 84) u96 96),Z1193,Z1193⟩,⟨(R u71 Z2021 71),(R Z5578 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z7179,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z635,(R Z4445 u96 96),Z635,Z635⟩,⟨Z1461,(R (R Z5206 u90 90) u124 124),Z1461,Z1461⟩,⟨Z2230,(R Z5670 u124 124),Z2230,Z2230⟩,⟨Z3469,Z7382,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7676,Z141⟩,⟨Z868,(R Z4832 u96 96),Z868,Z868⟩,⟨Z1756,(R Z5353 u90 90),Z1756,Z1756⟩,⟨Z2623,(R Z6808 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z338 7),(R Z4059 u90 90),Z7800,(R u7 Z338 7)⟩,⟨Z1070,(R Z4981 u96 96),Z1070,Z1070⟩,⟨Z1899,(R Z5435 u96 96),Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z514,(R Z4295 u90 90),Z514,Z514⟩,⟨(R u57 Z1250 57),(R (R Z5121 u84 84) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2057,(R Z5602 u96 96),Z2057,Z2057⟩,⟨(R u128 (R u127 Z3247 127) 128),Z7246,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z680,Z4523,Z680,Z680⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5239 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2321 u61 61),(R Z5725 u112 112),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3521,(R Z7448 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7510,(R u65 Z21 65)⟩,⟨(R u71 Z739 71),(R (R Z4662 u112 112) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,(R Z5289 u120 120),Z1614,Z1614⟩,⟨(R u127 Z2443 127),(R Z5789 u112 112),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3826,Z7716,(R u71 (R u65 Z231 65) 71)⟩,⟨Z917,(R Z4899 u124 124),Z917,Z917⟩,⟨Z1808,(R (R Z5375 u90 90) u112 112),Z1808,Z1808⟩,⟨Z2661,(R (R Z6859 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4162 u84 84) u112 112),(R (R Z7839 u44 44) u108 108),(R u1 Z392 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5044 u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5510 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2884,(R Z7058 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4380,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1366 u28 28),(R (R Z5162 u84 84) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2121 121),(R (R Z5625 u96 96) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,(R (R Z7289 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7586,(R u1 Z38 1)⟩,⟨Z776,(R Z4757 u84 84),Z776,Z776⟩,⟨(R u65 Z1704 65),(R Z5322 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R (R Z5848 u112 112) u124 124),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z3862,(R Z7749 u28 28),Z294⟩,⟨Z969,(R Z4935 u124 124),Z969,Z969⟩,⟨Z1837,(R Z5393 u90 90),Z1837,Z1837⟩,⟨Z2678,(R (R Z6913 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨Z444,(R Z4243 u120 120),Z444,Z444⟩,⟨(R u71 Z1163 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),(R Z5539 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R (R Z7148 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4430 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1389,(R Z5194 u90 90),Z1389,Z1389⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5645 u96 96) u124 124),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3422,(R Z7343 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7641,(R u65 Z70 65)⟩,⟨(R u65 Z840 65),(R Z4794 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R (R Z5340 u90 90) u96 96),Z1740,Z1740⟩,⟨Z2589,Z6762,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z325 71),(R Z3998 u96 96),(R Z7768 u28 28),(R u71 Z325 71)⟩,⟨Z1044,(R Z4959 u112 112),Z1044,Z1044⟩,⟨(R Z1869 u108 108),(R (R Z5413 u90 90) u124 124),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2731,Z6975,Z2731,Z2731⟩⟩,⟨⟨Z479,(R Z4275 u90 90),Z479,Z479⟩,⟨Z1201,(R Z5106 u84 84),Z1201,Z1201⟩,⟨Z2035,(R Z5588 u96 96),Z2035,Z2035⟩,⟨(R u121 Z3058 121),(R Z7192 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z649,(R Z4450 u96 96),Z649,Z649⟩,⟨Z1490,Z5214,Z1490,Z1490⟩,⟨(R Z2239 u108 108),(R Z5687 u112 112),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3489,(R (R Z7392 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,Z3778,(R Z7690 u28 28),Z163⟩,⟨Z877,Z4838,Z877,Z877⟩,⟨Z1760,(R Z5357 u90 90),Z1760,Z1760⟩,⟨Z2634,(R Z6819 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z342 7),(R Z4070 u96 96),(R (R Z7808 u44 44) u108 108),(R u7 Z342 7)⟩,⟨Z1075,(R Z4985 u96 96),Z1075,Z1075⟩,⟨Z1905,(R Z5439 u96 96),Z1905,Z1905⟩,⟨Z2828,Z7003,Z2828,Z2828⟩⟩,⟨⟨Z519,(R (R Z4303 u90 90) u120 120),Z519,Z519⟩,⟨(R u121 Z1277 121),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5606 u96 96) u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u127 Z3257 127),(R Z7254 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4548 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u30 Z1521 30),(R Z5243 u96 96),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2339,(R Z5740 u120 120),Z2339,Z2339⟩,⟨Z3545,(R (R Z7457 u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7520,(R u65 Z26 65)⟩,⟨(R u71 Z746 71),(R Z4698 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5300 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z5794 u124 124),Z2463,Z2463⟩⟩,⟨⟨Z267,Z3830,Z7726,Z267⟩,⟨Z938,(R (R Z4908 u84 84) u96 96),Z938,Z938⟩,⟨Z1816,(R (R Z5379 u90 90) u120 120),Z1816,Z1816⟩,⟨Z2665,Z6867,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),(R Z4190 u90 90),(R (R Z7849 u44 44) u108 108),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,(R (R Z5514 u96 96) u112 112),Z1963,Z1963⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7078 u44 44) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z574,Z4391,Z574,Z574⟩,⟨Z1372,(R (R Z5172 u84 84) u112 112),Z1372,Z1372⟩,⟨(R u121 Z2128 121),(R (R Z5629 u96 96) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z7298,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R Z7596 u28 28),(R u1 Z42 1)⟩,⟨Z780,(R Z4771 u96 96),Z780,Z780⟩,⟨Z1718,(R (R Z5327 u90 90) u96 96),Z1718,Z1718⟩,⟨(R u121 Z2544 121),(R Z5857 u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3868,(R Z7754 u28 28),(R u7 Z302 7)⟩,⟨Z976,(R Z4940 u90 90),Z976,Z976⟩,⟨Z1847,(R (R Z5398 u90 90) u112 112),Z1847,Z1847⟩,⟨Z2682,Z6925,Z2682,Z2682⟩⟩,⟨⟨Z453,(R Z4256 u90 90),Z453,Z453⟩,⟨(R u71 Z1171 71),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),(R Z5549 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z7157,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z620,(R Z4434 u96 96),Z620,Z620⟩,⟨Z1393,(R Z5198 u90 90),Z1393,Z1393⟩,⟨Z2204,Z5653,Z2204,Z2204⟩,⟨Z3428,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R Z7650 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R Z4800 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R (R Z5344 u90 90) u96 96),Z1746,Z1746⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6783 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4014,(R (R Z7778 u44 44) u108 108),(R u71 Z329 71)⟩,⟨Z1053,Z4969,Z1053,Z1053⟩,⟨Z1879,Z5421,Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6988 u44 44) u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4283 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5111 u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2042,(R Z5592 u96 96),Z2042,Z2042⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7205 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z653,(R Z4454 u96 96),Z653,Z653⟩,⟨(R (R Z1498 u94 94) u125 125),Z5223,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2306,(R Z5696 u124 124),Z2306,Z2306⟩,⟨Z3503,(R Z7424 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z185,Z3784,(R Z7694 u28 28),Z185⟩,⟨Z883,Z4854,Z883,Z883⟩,⟨Z1765,(R (R Z5361 u90 90) u124 124),Z1765,Z1765⟩,⟨Z2643,(R Z6839 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z362 71),Z4107,Z7818,(R u71 Z362 71)⟩,⟨Z1079,(R (R Z4989 u96 96) u124 124),Z1079,Z1079⟩,⟨Z1920,(R Z5462 u124 124),Z1920,Z1920⟩,⟨Z2838,Z7017,Z2838,Z2838⟩⟩,⟨⟨Z529,(R (R Z4308 u90 90) u124 124),Z529,Z529⟩,⟨(R u30 Z1293 30),(R (R Z5136 u84 84) u124 124),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u57 Z2086 57),(R Z5611 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z7265,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4594 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u63 63),(R Z5251 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5748 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3563,Z7471,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35568 ok35568)
