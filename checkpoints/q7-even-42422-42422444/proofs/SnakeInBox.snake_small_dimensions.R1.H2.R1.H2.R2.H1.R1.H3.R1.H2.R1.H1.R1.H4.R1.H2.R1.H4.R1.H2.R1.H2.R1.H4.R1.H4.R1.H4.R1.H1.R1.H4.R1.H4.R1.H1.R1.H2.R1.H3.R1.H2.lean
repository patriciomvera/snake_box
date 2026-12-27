import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s28974 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117653516058635) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 918836583665762362) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1130496975696117792) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798647) (lf 7305739396888977145876) (lf 7986798647) (lf 7986798647))) (node (node (lf 13490069641) (lf 810733701276532764) (lf 13490069641) (lf 13490069641)) (node (lf 1351104630041640972) (lf 1144034160575987776) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (node (lf 3260687) (lf 8191183119025716002848) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 918828887084367916) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 9150611998930776129622) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510733439131) (lf 693629116385280008) (lf 121510733439131) (lf 121510733439131)) (node (lf 3350935) (lf 7453376426261984362564) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 9371927873127721943092) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 1130496974353940492) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007335) (lf 7453160222693544607756) (lf 15504007335) (lf 15504007335)) (lf 3375481))) (node (node (node (lf 1138823) (lf 139647037456448) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 9150548933142830039098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 1130504672546062372) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130745) (lf 7305604289999667413014) (lf 16712130745) (lf 16712130745))) (node (node (lf 81000834017446539126980612) (lf 954848888547180572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 918844281589432392) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 138001997692998) (lf 14698602707) (lf 14698602707)) (node (lf 3293467) (lf 7231952430489609371686) (lf 3293467) (lf 3293467))) (node (node (lf 117110136283283) (lf 9150548925446248644652) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 1144040757645852768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 7231871349203642138632) (lf 14832738461) (lf 14832738461)) (lf 3440973)) (node (node (lf 88521223397517) (lf 8043618185729653817398) (lf 88521223397517) (lf 88521223397517)) (node (lf 139650796011694) (lf 1130494775867523092) (lf 139650796011694) (lf 139650796011694)) (node (lf 15772442795) (lf 747674510937079820) (lf 15772442795) (lf 15772442795)) (lf 85768349646859))) (node (node (node (lf 1409392645) (lf 1026938372113596502) (lf 1409392645) (lf 1409392645)) (node (lf 101166211170440) (lf 981894675969933376) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979623499) (lf 138000118186026) (lf 58829979623499) (lf 58829979623499)) (node (lf 140204310257855) (lf 7305793441184017317910) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 253963) (lf 8634031075386093895708) (lf 253963) (lf 253963)) (node (lf 3691405347) (lf 8634031101774372962380) (lf 3691405347) (lf 3691405347)) (node (lf 9003002017000365523092) (lf 8190984947447971807240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326247) (lf 8191210146121038413866) (lf 3326247) (lf 3326247))) (node (node (lf 84023517546408279781031942) (lf 819754094670823476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 1130491476527284232) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 7305739390291907379208) (lf 1859683) (lf 1859683)) (lf 3539291)) (node (node (lf 4228128799) (lf 1144014369366474806) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1103473178237517846) (lf 13624713411) (lf 13624713411)) (node (lf 811091) (lf 855760901994168332) (lf 811091) (lf 811091)) (lf 981883680853491723))) (node (node (node (lf 73735) (lf 139647037456480) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 1035944469373550656) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 134705073340464) (lf 1679437) (lf 1679437)) (node (lf 3318163) (lf 7305739400187512029210) (lf 3318163) (lf 3318163))) (node (node (lf 3288473613) (lf 810742495222071340) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 9150566961834990714964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761493) (lf 6789077433839769534472) (lf 1761493) (lf 1761493)) (node (lf 3522869) (lf 7453340390867895566392) (lf 3522869) (lf 3522869))) (node (node (lf 1515669) (lf 1144013269854847028) (lf 1515669) (lf 1515669)) (node (lf 105015911211163) (lf 1103492968507588616) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727339044) (lf 5534689831825006821388) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309929)) (node (node (lf 10805813393) (lf 9150566945342316298294) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311491) (lf 1130491477735243802) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859795) (lf 6789122476433113088020) (lf 1859795) (lf 1859795)) (lf 102258876825611)))) (node (node (node (node (lf 155659) (lf 9060483136) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 102261024358458) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 1130507970812559392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130775) (lf 7305766418486741418004) (lf 16712130775) (lf 16712130775))) (node (node (lf 221195) (lf 819740898383806492) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 136347495694400) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679505) (lf 138001460822078) (lf 1679505) (lf 1679505)) (node (lf 3195157) (lf 8191210140623480274976) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 1026915279751872556) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 1026940568519573594) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 7010483398720960593928) (lf 122610245001371) (lf 122610245001371)) (lf 3227975)) (node (node (lf 8043618171440365453450) (lf 1144013269855109172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96111964126363120197550110) (lf 1103486371706159116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108012517094375590) (lf 7231817308207136849932) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539321))) (node (node (node (lf 1204363) (lf 109957605818379) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 9371927876426256826426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477237857281671176) (lf 1103503965503078436) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 2056411) (lf 7305631311597431685142) (lf 2056411) (lf 2056411))) (node (node (lf 95118293049477) (lf 1026906483658850332) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 8043744296414825070664) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 134705073422430) (lf 14698569875) (lf 14698569875)) (node (lf 3473693) (lf 828753597881057318) (lf 3473693) (lf 3473693))) (node (node (lf 14295408773) (lf 1144008871808598060) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558581) (lf 9150621013826612281444) (lf 35737953558581) (lf 35737953558581)) (node (lf 69825498701915) (lf 747672311913824264) (lf 69825498701915) (lf 69825498701915)) (lf 3391829)) (node (node (lf 103914386186381) (lf 8633913996089433210934) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592313) (lf 1103483073708097556) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 7305676342096147333132) (lf 1925351) (lf 1925351)) (lf 1116978478823964700))) (node (node (node (lf 4630683653) (lf 119855827910746) (lf 4630683653) (lf 4630683653)) (node (lf 12349390984) (lf 1117002666804314176) (lf 12349390984) (lf 12349390984)) (node (lf 99739700883462732043010058) (lf 1130512369530224682) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1040481) (lf 891795196571336726) (lf 1040481) (lf 1040481))) (node (node (lf 647199) (lf 1026906483659112476) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 9150566957436944203852) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 5903624711100845686792) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309867) (lf 891806191687614506) (lf 3309867) (lf 3309867))) (node (node (lf 963870385950048390) (lf 8043618184630142189620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 1103475376321282056) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 7453340364479616499720) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 6375596059) (lf 918834385984782390) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 134700241125398) (lf 14161600707) (lf 14161600707)) (node (lf 2023669) (lf 891789699013197836) (lf 2023669) (lf 2023669)) (lf 1116991672695062580))) (node (node (node (lf 1122439) (lf 1144040758518464614) (lf 1122439) (lf 1122439)) (node (lf 129205167055019) (lf 981902372551442496) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495237412451287052) (lf 1103486374658949176) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227913) (lf 7305793443383040573466) (lf 3227913) (lf 3227913))) (node (node (lf 9731940489) (lf 9150395803058917769260) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 1144030862041153620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745097) (lf 7453160220494521352200) (lf 1745097) (lf 1745097)) (node (lf 3227961) (lf 7453367412465659838520) (lf 3227961) (lf 3227961))) (node (node (lf 1515657) (lf 918833286473154612) (lf 1515657) (lf 1515657)) (node (lf 9224227824150619963546) (lf 134699302060040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134155788370116) (lf 6124985642184786214924) (lf 134155788370116) (lf 134155788370116)) (lf 3457387)) (node (node (lf 2885984291) (lf 1053942375477149750) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 134700509560858) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040053) (lf 720657311219318804) (lf 2040053) (lf 2040053)) (lf 981886979388424203)))) (node (node (node (node (lf 548883) (lf 125351036977163) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 1116994970222854202) (lf 11611185285) (lf 11611185285)) (node (lf 963880284776317062) (lf 1103503965234642976) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114783927) (lf 8191237155624174780436) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 819740900531290140) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 1117018059967332416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 1103503967650562116) (lf 5839167571) (lf 5839167571)) (node (lf 3227927) (lf 7453376406470775062560) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 1144008871808335916) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 9150612001129799385178) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 8191075019440519381000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457353)) (node (node (lf 18143888236557) (lf 9150620987438333214772) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 1130514566540247052) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66527500738633) (lf 7010483400919983849484) (lf 66527500738633) (lf 66527500738633)) (lf 3383707))) (node (node (node (lf 1597587) (lf 1117004867103031372) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 9150611983537613340730) (lf 12282355879) (lf 12282355879)) (node (lf 13490512009) (lf 1103483074916057126) (lf 13490512009) (lf 13490512009)) (node (lf 2007261) (lf 8191102048734865047574) (lf 2007261) (lf 2007261))) (node (node (lf 7526974222789667537028) (lf 1144000075715313692) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369121227842879504) (lf 9150566955237920948296) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 186922681647172) (lf 5682227753418909384712) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211553) (lf 7305793449980110340134) (lf 3211553) (lf 3211553))) (node (node (lf 117110136348821) (lf 9150620983040286703660) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331252) (lf 1103458883646619656) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 105785658223678075989245982) (lf 8191120055436793167880) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3539285)) (node (node (lf 6936696433977169445004) (lf 954863182198341686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35737953509409) (lf 1103489670777962516) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892527) (lf 76972793659404) (lf 1892527) (lf 1892527)) (lf 94564442800139))) (node (node (node (lf 13221568645) (lf 125353386082400) (lf 13221568645) (lf 13221568645)) (node (lf 32438613270563) (lf 1026932871938015296) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206375243971) (lf 134702522892336) (lf 129206375243971) (lf 129206375243971)) (node (lf 794689) (lf 7305631313796454940698) (lf 794689) (lf 794689))) (node (node (lf 1187975) (lf 8486529180390187106332) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1144026463994642508) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 7305577260705321746440) (lf 14430036119) (lf 14430036119)) (node (lf 3244337) (lf 891817184522125360) (lf 3244337) (lf 3244337))) (node (node (lf 12416458903) (lf 954862082686713908) (lf 12416458903) (lf 12416458903)) (node (lf 1414164371814563866) (lf 1103483072902791176) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15772475619) (lf 7453367386077380771848) (lf 15772475619) (lf 15772475619)) (lf 3391845)) (node (node (lf 1318945) (lf 954863183003811894) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1103486372377247766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007219) (lf 7305586274501646270484) (lf 2007219) (lf 2007219)) (lf 837769595577647158))) (node (node (node (lf 1122313) (lf 7527046286976412385308) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810634) (lf 1053959967663112256) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758980237) (lf 1103492971728814136) (lf 13758980237) (lf 13758980237)) (node (lf 3178765) (lf 747685506053357600) (lf 3178765) (lf 3178765))) (node (node (lf 1187977) (lf 8633895976193365557292) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 9150639019429028773972) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 6125012661583527231496) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 891813888269008952) (lf 3440955) (lf 3440955))) (node (node (lf 50031738740763) (lf 9150539922645040398388) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 1103464381473275916) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 7010429357724455305228) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 12013838499) (lf 9150611981338590085174) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 1130507970409906202) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023543) (lf 6789149498030877360148) (lf 2023543) (lf 2023543)) (lf 1116994971498381370)))) (node (node (node (node (lf 1138821) (lf 128652189450304) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 8043699252721969889338) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575395639430) (lf 1103475378200330276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2039929) (lf 891794097059708948) (lf 2039929) (lf 2039929))) (node (node (lf 24740957921293) (lf 8043618171436002656284) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 1144040757645852736) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1130514570432561222) (lf 14430150867) (lf 14430150867)) (node (lf 3162395) (lf 855774096133701668) (lf 3162395) (lf 3162395))) (node (node (lf 12147925139) (lf 9371864818334892130348) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 1053967664244621408) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 6272640657369000624136) (lf 14832853197) (lf 14832853197)) (lf 3260747)) (node (node (lf 1279039888305635340) (lf 7379535399074901999670) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551833775) (lf 137998105378828) (lf 140200551833775) (lf 140200551833775)) (node (lf 199018786078762) (lf 738667311682322444) (lf 199018786078762) (lf 199018786078762)) (lf 85770967187484))) (node (node (node (lf 872488965) (lf 1117009265149542484) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 9150639005135377612858) (lf 12416508069) (lf 12416508069)) (node (lf 13490495625) (lf 1130512369261789222) (lf 13490495625) (lf 13490495625)) (node (lf 2089087) (lf 828744801788035094) (lf 2089087) (lf 2089087))) (node (node (lf 139275) (lf 9371864809538799108124) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 1117002666804510792) (lf 3691421747) (lf 3691421747)) (node (lf 14295916741) (lf 630578717843881992) (lf 14295916741) (lf 14295916741)) (node (lf 3211559) (lf 999890383721447462) (lf 3211559) (lf 3211559))) (node (node (lf 10256632915856606773254) (lf 7527091336166825705524) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515703) (lf 1103464381204840456) (lf 1515703) (lf 1515703)) (node (lf 17047478490) (lf 909801896485978120) (lf 17047478490) (lf 17047478490)) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 1026920777310011446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033730115) (lf 137998642249748) (lf 5033730115) (lf 5033730115)) (node (lf 139653682086062) (lf 7231979437793722482700) (lf 139653682086062) (lf 139653682086062)) (lf 98960341893131))) (node (node (node (lf 13221666949) (lf 136347495694343) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 963886874261880896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053954476615417994) (lf 134703462531120) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3227907) (lf 7305658335394219212826) (lf 3227907) (lf 3227907))) (node (node (lf 95667176423558) (lf 8634112140179386712092) (lf 95667176423558) (lf 95667176423558)) (node (lf 1482805) (lf 9150621000632472748108) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 5682272789415183171592) (lf 135804116066455) (lf 135804116066455)) (node (lf 3391797) (lf 107759119401008) (lf 3391797) (lf 3391797))) (node (node (lf 1515671) (lf 1026919677798383668) (lf 1515671) (lf 1515671)) (node (lf 103916399648923) (lf 1103489669972656136) (lf 103916399648923) (lf 103916399648923)) (node (lf 15772442787) (lf 8191246156226359771144) (lf 15772442787) (lf 15772442787)) (lf 3539301)) (node (node (lf 53330676293649) (lf 963870382258569270) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 1130512368188047382) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023603) (lf 7305604288900155785236) (lf 2023603) (lf 2023603)) (lf 981884780365135883))) (node (node (node (lf 1188989884648439812) (lf 9150359765465805717532) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131685) (lf 1026940568519524416) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 134702523285560) (lf 14832738501) (lf 14832738501)) (node (lf 3293453) (lf 891800691847594016) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 8043618180232095678508) (lf 1812111379) (lf 1812111379)) (node (lf 65424767508503) (lf 1026938369496318038) (lf 65424767508503) (lf 65424767508503)) (node (lf 1558297154224275482) (lf 7010456377123196321800) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162431) (lf 7453376422963449479230) (lf 3162431) (lf 3162431))) (node (node (lf 85232590957989897410068490) (lf 9150548929844295155764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1103472078054785036) (lf 12684992669) (lf 12684992669)) (node (lf 13208400238713586335814) (lf 8191020978444014092300) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3473779)) (node (node (lf 15235080355) (lf 9150639002936354357302) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1130525562596212762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523800679) (lf 828743699055116308) (lf 8523800679) (lf 8523800679)) (lf 112159514787904))))) (node (node (node (node (node (lf 155653) (lf 119855827861568) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 954865381221597242) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 137999447097376) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986667575) (lf 7453313349478921994260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1646729) (lf 8633886960198017777692) (lf 1646729) (lf 1646729)) (node (lf 103915460059301) (lf 125351037239360) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 1103503967247908926) (lf 6375989323) (lf 6375989323)) (node (lf 3293455) (lf 828750299346173984) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 954857684640202796) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 9150621006130030886998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 6125039683181291503624) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 909835983359918150) (lf 3547567) (lf 3547567))) (node (node (lf 837755303000948874) (lf 1026919677798645812) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 69823350956091) (lf 134699570036748) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577781959) (lf 675616916899020812) (lf 16577781959) (lf 16577781959)) (lf 3408249))) (node (node (node (lf 1204359) (lf 139646432968715) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 9371909862027747311674) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1130507971080994852) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905708437688) (lf 8191048005539336503318) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 95118293082253) (lf 963856087936139292) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 9150503904843137646664) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1130525565817438282) (lf 14430134467) (lf 14430134467)) (node (lf 3326235) (lf 7305739406784581795878) (lf 3326235) (lf 3326235))) (node (node (lf 12147990677) (lf 9150566939844758159404) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 1117021358502264928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 995415378645057692) (lf 7305658325498614562824) (lf 995415378645057692) (lf 995415378645057692)) (lf 3457357)) (node (node (lf 86322065875085) (lf 837769592691966006) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019321196298414) (lf 1130496974890811412) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772246187) (lf 6789167508031340363788) (lf 15772246187) (lf 15772246187)) (lf 1026906486007955484))) (node (node (node (lf 2483134469) (lf 1117010364661170262) (lf 2483134469) (lf 2483134469)) (node (lf 12349391012) (lf 109957605818432) (lf 12349391012) (lf 12349391012)) (node (lf 58829174300739) (lf 1103483075184492586) (lf 58829174300739) (lf 58829174300739)) (node (lf 17114587327) (lf 882787997316579350) (lf 17114587327) (lf 17114587327))) (node (node (lf 385035) (lf 8043744272225569259548) (lf 385035) (lf 385035)) (node (lf 3959840787) (lf 9150539935839179931724) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 630578721601978376) (lf 1761367) (lf 1761367)) (node (lf 3162411) (lf 855777394668585002) (lf 3162411) (lf 3162411))) (node (node (lf 12282159251) (lf 8412535051706494795828) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 1103472077786349576) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 7453313342881852227592) (lf 6913040483) (lf 6913040483)) (lf 3211615)) (node (node (lf 6375612447) (lf 900819987475267638) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 1130494776001740822) (lf 14161584323) (lf 14161584323)) (node (lf 811059) (lf 7305793435686459179020) (lf 811059) (lf 811059)) (lf 98962489376779))) (node (node (node (lf 188423) (lf 139646433230859) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 1053958868151468096) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 138003608223792) (lf 42336231399437) (lf 42336231399437)) (node (lf 3514795) (lf 7453313352777456877594) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 8043591158634331406380) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112755220) (lf 1026937269984690260) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16711868617) (lf 7010438362724686807048) (lf 16711868617) (lf 16711868617)) (node (lf 3359031) (lf 8191210153817619808312) (lf 3359031) (lf 3359031))) (node (node (lf 12416458889) (lf 900818887963639860) (lf 12416458889) (lf 12416458889)) (node (lf 102816351084699) (lf 1130514566271811592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603336999258325028) (lf 5682263784414951669772) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359083)) (node (node (lf 10805805200) (lf 9371927874227233570870) (lf 10805805200) (lf 10805805200)) (node (lf 125908377182403) (lf 1130493676758532122) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859763) (lf 7010483405318030360596) (lf 1859763) (lf 1859763)) (lf 102263910039610)))) (node (node (node (node (lf 286731) (lf 6442975243) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1026922976333267002) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1103489671583268896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712130743) (lf 8191210134026410508308) (lf 16712130743) (lf 16712130743))) (node (node (lf 352267) (lf 7527091322972686172188) (lf 352267) (lf 352267)) (node (lf 103365704237220) (lf 139646433230912) (lf 103365704237220) (lf 103365704237220)) (node (lf 1646737) (lf 1103490773510832196) (lf 1646737) (lf 1646737)) (node (lf 3227925) (lf 855771897110446112) (lf 3227925) (lf 3227925))) (node (node (lf 14161240211) (lf 1035922479140831276) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1035947767908532314) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 7231844327605877866504) (lf 120410684874907) (lf 120410684874907)) (lf 3260743)) (node (node (lf 981886983751221386) (lf 8634103146174271488052) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96114251527134608856891422) (lf 1130507969470382092) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 66527500755045) (lf 7305604284502109274124) (lf 66527500755045) (lf 66527500755045)) (lf 3187075))) (node (node (node (lf 1335435) (lf 1035937874518523976) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 1053944574500405306) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490512069) (lf 1130525563267301412) (lf 13490512069) (lf 13490512069)) (node (lf 2056379) (lf 720658410730946582) (lf 2056379) (lf 2056379))) (node (node (lf 112710479093893) (lf 1035913683047809052) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433767) (lf 963880277863219272) (lf 1433767) (lf 1433767)) (node (lf 8043744303020015894674) (lf 138003608305758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3490077) (lf 7231979452087373643814) (lf 3490077) (lf 3490077))) (node (node (lf 14295670933) (lf 8486529189186280128556) (lf 14295670933) (lf 14295670933)) (node (lf 66524279136309) (lf 9150639028225121796196) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701911) (lf 6789167505832317108232) (lf 69825498701911) (lf 69825498701911)) (lf 3424597)) (node (node (lf 121506572230797) (lf 9150422830154240180278) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356162593) (lf 1130504671472320532) (lf 35738356162593) (lf 35738356162593)) (node (lf 2089195) (lf 7453250294686092181516) (lf 2089195) (lf 2089195)) (lf 837764098019508268))) (node (node (node (lf 9463472261) (lf 119853210615819) (lf 9463472261) (lf 9463472261)) (node (lf 12349374600) (lf 1144024264971190336) (lf 12349374600) (lf 12349374600)) (node (lf 99740291179273090748661770) (lf 1130514568553513002) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1040449) (lf 8191264178321450680342) (lf 1040449) (lf 1040449))) (node (node (lf 647215) (lf 1053928081825988636) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 1026932871938179148) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 6124985639985762959368) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3457325) (lf 891813885987192880) (lf 3457325) (lf 3457325))) (node (node (lf 10134659209) (lf 837768493180338228) (lf 10134659209) (lf 10134659209)) (node (lf 32439015923739) (lf 1130496974085505032) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772459235) (lf 8191210127429340741640) (lf 15772459235) (lf 15772459235)) (lf 3342687)) (node (node (lf 4228112407) (lf 8412634131997808754742) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 137998776008726) (lf 15235342531) (lf 15235342531)) (node (lf 2056437) (lf 8191264172823892541452) (lf 2056437) (lf 2056437)) (lf 1116991672963498036))) (node (node (node (lf 1237127) (lf 1117021359777448042) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 117654187327552) (lf 129205167022243) (lf 129205167022243)) (node (lf 182524098150412) (lf 1130507972423172152) (lf 182524098150412) (lf 182524098150412)) (node (lf 3260681) (lf 7453376403172240179226) (lf 3260681) (lf 3260681))) (node (node (lf 10805715085) (lf 6863008545114027376684) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 8634103163766457532500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2040021) (lf 8191029983444245594120) (lf 2040021) (lf 2040021)) (node (lf 3277113) (lf 882806689014251576) (lf 3277113) (lf 3277113))) (node (node (lf 828750302433935496) (lf 8633995059783214399540) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224218816401005428890) (lf 137997836943368) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134155788370084) (lf 6272559594774731063308) (lf 134155788370084) (lf 134155788370084)) (lf 3506539)) (node (node (lf 2886000675) (lf 1116992771199860790) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 137999044444186) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007269) (lf 7010501419716539875348) (lf 2007269) (lf 2007269)) (lf 981886982677020730)))) (node (node (node (node (lf 548899) (lf 126450682822667) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 1144016568389730362) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 1130525562998865952) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781975) (lf 882786897804951572) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 8412535038512355262492) (lf 1400971) (lf 1400971)) (node (lf 103365704188044) (lf 1144039658134208576) (lf 103365704188044) (lf 103365704188044)) (node (lf 6107603027) (lf 1130525565414785092) (lf 6107603027) (lf 6107603027)) (node (lf 3277079) (lf 891800694129475616) (lf 3277079) (lf 3277079))) (node (node (lf 10182836931262867980292) (lf 7822338316140471222316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 9150621008329054142554) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 720650714149552136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490121)) (node (node (lf 15944730714125) (lf 9150639001836842729524) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 1103503963892465676) (lf 105015911309487) (lf 105015911309487)) (node (lf 1621361843598311496) (lf 7231844329804901122060) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 9060483083))) (node (node (node (lf 1597603) (lf 981901276059746388) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 9371972912422530613306) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 1130504672680280102) (lf 13490512009) (lf 13490512009)) (node (lf 2007229) (lf 747680008495218710) (lf 2007229) (lf 2007229))) (node (node (lf 7527046280383705464964) (lf 8633977032190565351452) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 9371927884122838220872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647124) (lf 5903588682303826657288) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244321) (lf 882796793409601574) (lf 3244321) (lf 3244321))) (node (node (lf 117110136283269) (lf 9371999926323713490988) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405189058732695606) (lf 1130480481410842632) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 140202699612375) (lf 828737101985349640) (lf 140202699612375) (lf 140202699612375)) (lf 3359063)) (node (node (lf 8117288054694580748428) (lf 963870381587300406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362543153) (lf 1103490770289606676) (lf 4362543153) (lf 4362543153)) (node (lf 2089135) (lf 7305739392490930634764) (lf 2089135) (lf 2089135)) (lf 1053936880133685292))) (node (node (node (lf 11074117765) (lf 125351037239307) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1053954470104891456) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 138001057775664) (lf 129207314784459) (lf 129207314784459)) (node (lf 3162371) (lf 720660609754202138) (lf 3162371) (lf 3162371))) (node (node (lf 1433745) (lf 8634103132980131954716) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 8486529206778466173004) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 7453151213295266594824) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260721) (lf 999903577189630000) (lf 3260721) (lf 3260721))) (node (node (lf 1319063) (lf 963869282075672628) (lf 1319063) (lf 1319063)) (node (lf 1414162721943142426) (lf 1130504670667014152) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 8191237149027105013768) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 35736342732817) (lf 8634031089679745056822) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 1130507970141470742) (lf 1613893) (lf 1613893)) (node (lf 2056439) (lf 675621314945531924) (lf 2056439) (lf 2056439)) (lf 100064618348598))) (node (node (node (lf 1188959098322862084) (lf 7822194192156302082076) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 1117010363385823296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793849541) (lf 1130514569493037112) (lf 121509793849541) (lf 121509793849541)) (node (lf 3195149) (lf 7305676353091263610912) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 9150404810258172526636) (lf 1319057) (lf 1319057)) (node (lf 34638441930791) (lf 8412697199984778100822) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 6272586614173472079880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473723) (lf 909828286778523704) (lf 3473723) (lf 3473723))) (node (node (lf 85231410240267290920763402) (lf 8043744285419708792884) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 1130488178260787212) (lf 12685107357) (lf 12685107357)) (node (lf 57731273482311) (lf 7231790286609372577804) (lf 57731273482311) (lf 57731273482311)) (lf 3359091)) (node (node (lf 15235063971) (lf 9371972910223507357750) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 1130511268944838682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121147495) (lf 7010510426915794632724) (lf 8121147495) (lf 8121147495)) (lf 1144016569262653498)))) (node (node (node (node (lf 1204357) (lf 136348502523968) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9150503897146556252218) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 134701180649508) (lf 1646665) (lf 1646665)) (node (lf 8121147449) (lf 909808495569223700) (lf 8121147449) (lf 8121147449))) (node (node (lf 42334217805837) (lf 9150422815860589019164) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 1117021358502264896) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1103503967784779846) (lf 14698586323) (lf 14698586323)) (node (lf 3195163) (lf 6789167522324991524902) (lf 3195163) (lf 3195163))) (node (node (lf 14295408787) (lf 954857685445673004) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1117018059967332448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 747672308155727880) (lf 14832853149) (lf 14832853149)) (lf 3293515)) (node (node (lf 1279038238836817932) (lf 7527109351664846848054) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844192430) (lf 1130485979774369812) (lf 105015844192430) (lf 105015844192430)) (node (lf 199018785882154) (lf 6789149493632830849036) (lf 199018785882154) (lf 199018785882154)) (lf 85766202163211))) (node (node (node (lf 1409359877) (lf 981902375839809622) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 9371999934020294885434) (lf 11208532105) (lf 11208532105)) (node (lf 1646729) (lf 1130514568285077542) (lf 1646729) (lf 1646729)) (node (lf 8523604031) (lf 7231979443291280621590) (lf 8523604031) (lf 8523604031))) (node (node (lf 253969) (lf 954848889352650780) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 1144024264971386952) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 7231754255613330292744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227943) (lf 93465468076074) (lf 3227943) (lf 3227943))) (node (node (lf 10256777031044682629126) (lf 7822239241346715402292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 1130485978969063432) (lf 16711622839) (lf 16711622839)) (node (lf 17047478486) (lf 74773770403848) (lf 17047478486) (lf 17047478486)) (lf 3440987)) (node (node (lf 8117414157133615890572) (lf 1035927976698970166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 1103469879702585366) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 7305766414088694906892) (lf 974947) (lf 974947)) (lf 954862086109429812))) (node (node (node (lf 13221798021) (lf 136348502524000) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 981901273039798336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173263995018) (lf 138001997414448) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 3252619) (lf 6789167515727921758234) (lf 3252619) (lf 3252619))) (node (node (lf 1187857) (lf 9150620974244193681436) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 9150639015030982262860) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 5903633718300100444168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3424565) (lf 909835981346619440) (lf 3424565) (lf 3424565))) (node (node (lf 12416458901) (lf 1035926877187342388) (lf 12416458901) (lf 12416458901)) (node (lf 103916399583387) (lf 1130511267736879112) (lf 103916399583387) (lf 103916399583387)) (node (lf 8634112179769926238370) (lf 891787499989942280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359079)) (node (node (lf 10625612834976808796176) (lf 8486466144289054965814) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042086981) (lf 1130514567211335702) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056419) (lf 693635713455046676) (lf 2056419) (lf 2056419)) (lf 100062001020939))) (node (node (node (lf 1188989885118226438) (lf 9371720694350722990108) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941055131661) (lf 1035947767908483136) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 1130511271360757822) (lf 13758931085) (lf 13758931085)) (node (lf 3162383) (lf 999887084515098656) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 8633913990591875072044) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 1035945568885276758) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558295504352788506) (lf 7305604282303086018568) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244351) (lf 891817186803892286) (lf 3244351) (lf 3244351))) (node (node (lf 102814874558611) (lf 9371909858729212428340) (lf 102814874558611) (lf 102814874558611)) (node (lf 851282596235411612) (lf 1103473177566429196) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 13208400238713586335782) (lf 666609717644263436) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3506547)) (node (node (lf 12013887651) (lf 9371999931821271629878) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 137999044902938) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8523800663) (lf 891794094777827348) (lf 8523800663) (lf 8523800663)) (lf 116557292929088))))) (node (node (node (node (node (lf 286725) (lf 119852807749643) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 963872580610555962) (lf 11611185315) (lf 11611185315)) (node (lf 56630687899719) (lf 1103483074513403936) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114800375) (lf 828743702276407316) (lf 17114800375) (lf 17114800375))) (node (node (lf 1138699) (lf 9150395794262824747036) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 126450683084864) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1130525565012131902) (lf 6375989319) (lf 6375989319)) (node (lf 3326223) (lf 7231979448788838760480) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 981879282807078956) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 9371981935014948159574) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 6272613635771236352008) (lf 122610245066955) (lf 122610245066955)) (lf 3162439)) (node (node (lf 981870491076804746) (lf 1053941275965521972) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956087) (lf 137998104920076) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577781927) (lf 6272586616372495335436) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 1335431) (lf 954873081225707592) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 8634058113476532584506) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477237857281687620) (lf 1103490771363348516) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2089211) (lf 693636812966674454) (lf 2089211) (lf 2089211))) (node (node (lf 112710479126669) (lf 981870486714056732) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 9150539933640156676168) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 134703731245130) (lf 14430134419) (lf 14430134419)) (node (lf 3375389) (lf 7453313359374526644262) (lf 3375389) (lf 3375389))) (node (node (lf 14295474325) (lf 1053936877919010860) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 1144042956669141088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7453232278088559411208) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 103914386186389) (lf 8412553067204515938358) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356228145) (lf 134700106907668) (lf 35738356228145) (lf 35738356228145)) (node (lf 129207851638955) (lf 7010528436916257636364) (lf 129207851638955) (lf 129207851638955)) (lf 1053928083772227612))) (node (node (node (lf 4630618117) (lf 1144031961552699403) (lf 4630618117) (lf 4630618117)) (node (lf 11141415048) (lf 1026930672914726976) (lf 11141415048) (lf 11141415048)) (node (lf 58829979639883) (lf 1130504672948715562) (lf 58829979639883) (lf 58829979639883)) (node (lf 1148555360443547838) (lf 7453376400973216923670) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 647179) (lf 9150548916650155622428) (lf 647179) (lf 647179)) (node (lf 12282405043) (lf 963882476886474828) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 5534689829625983565832) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 7305793452179133595690) (lf 3195179) (lf 3195179))) (node (node (lf 14429905047) (lf 9150404814656219037748) (lf 14429905047) (lf 14429905047)) (node (lf 2039993) (lf 1130493675550572552) (lf 2039993) (lf 2039993)) (node (lf 7181475939) (lf 828737105206640648) (lf 7181475939) (lf 7181475939)) (lf 3244383)) (node (node (lf 2080595991) (lf 9371846809433940754486) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1103475377260806166) (lf 15235326147) (lf 15235326147)) (node (lf 679987) (lf 882782499758440460) (lf 679987) (lf 679987)) (lf 98965375418420))) (node (node (node (lf 319495) (lf 1117018061242564708) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 1117009263874179136) (lf 129205167038635) (lf 129205167038635)) (node (lf 182524098199620) (lf 16442523696) (lf 182524098199620) (lf 182524098199620)) (node (lf 3178761) (lf 828747000811290650) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 810742497369554988) (lf 3288473609) (lf 3288473609)) (node (lf 103915996881045) (lf 1053958868151566420) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761481) (lf 7231799291609604079624) (lf 1761481) (lf 1761481)) (node (lf 3424567) (lf 855785091249979448) (lf 3424567) (lf 3424567))) (node (node (lf 1319049) (lf 8633977045384704884788) (lf 1319049) (lf 1319049)) (node (lf 9224227824150620029098) (lf 1103503963624030216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1603338648727093284) (lf 5903624713299868942348) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391851)) (node (node (lf 1335331) (lf 1026920777310273590) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 1130494776270176282) (lf 125908377215173) (lf 125908377215173)) (node (lf 1728691) (lf 7231844334202947633172) (lf 1728691) (lf 1728691)) (lf 963872580610506763)))) (node (node (node (node (lf 548875) (lf 9328918592) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 1035930175722225722) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1103490771094913056) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114783975) (lf 855765300040679444) (lf 17114783975) (lf 17114783975))) (node (node (lf 614411) (lf 7822239228152575868956) (lf 614411) (lf 614411)) (node (lf 95119165653132) (lf 1035953265466703936) (lf 95119165653132) (lf 95119165653132)) (node (lf 13691846800) (lf 1130512371275055172) (lf 13691846800) (lf 13691846800)) (node (lf 3162391) (lf 7305793446681575456800) (lf 3162391) (lf 3162391))) (node (node (lf 7748434236364146507923) (lf 1053936877918748716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1117012562409160794) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 7305631303900850290696) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293511)) (node (node (lf 1286173) (lf 9150611980239078457396) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608856825886) (lf 1103490769752735756) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731273498697) (lf 7453178237092054122508) (lf 57731273498697) (lf 57731273498697)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1117002668079775816) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1116994970223116346) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 1130496976098770982) (lf 13490512069) (lf 13490512069)) (node (lf 2056413) (lf 6789149499130388987926) (lf 2056413) (lf 2056413))) (node (node (lf 112711552966797) (lf 1053928081825726492) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564847) (lf 9371909869724328706120) (lf 1564847) (lf 1564847)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 3522845) (lf 7305766428382346068006) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626117) (lf 9150611975841031946284) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023607) (lf 9150639029324633423974) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232909938767) (lf 7305676339897124077576) (lf 52232909938767) (lf 52232909938767)) (lf 3473749)) (node (node (lf 103914654638221) (lf 900819985864589366) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592305) (lf 1103486372243030036) (lf 4362592305) (lf 4362592305)) (node (lf 1925295) (lf 8191120057635816423436) (lf 1925295) (lf 1925295)) (lf 94562295316491))) (node (node (node (lf 10000343173) (lf 1117012563415990362) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 954875276826345536) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1130525563669954602) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991329) (lf 7010483408616565243930) (lf 991329) (lf 991329))) (node (node (lf 81605370723245044590002182) (lf 1116978477548699676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550856883) (lf 1053954470105055308) (lf 12550856883) (lf 12550856883)) (node (lf 14967038151) (lf 6789068426640514777096) (lf 14967038151) (lf 14967038151)) (node (lf 3178801) (lf 909828284765110320) (lf 3178801) (lf 3178801))) (node (node (lf 1237141) (lf 9150422829054728552500) (lf 1237141) (lf 1237141)) (node (lf 1414164371814629418) (lf 134699301601288) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 855758702970912776) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 6375596055) (lf 9150503894947532996662) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1103483073842315286) (lf 14161633475) (lf 14161633475)) (node (lf 2007267) (lf 999876090070286348) (lf 2007267) (lf 2007267)) (lf 1144013270459334708))) (node (node (node (lf 1368199) (lf 1144050654123114616) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 1026938369496236096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980293) (lf 1103489673193881656) (lf 13758980293) (lf 13758980293)) (node (lf 3293449) (lf 6789149504627947126816) (lf 3293449) (lf 3293449))) (node (node (lf 1187981) (lf 819749694476828716) (lf 1187981) (lf 1187981)) (node (lf 9002857884217955877012) (lf 9150611997831264501844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2040009) (lf 675614717875765256) (lf 2040009) (lf 2040009)) (node (lf 3359035) (lf 7453376419664914595896) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 9150503893848021368884) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1103463281961631756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099004218327990436) (lf 666609713886167052) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539307)) (node (node (lf 11208532131) (lf 1144014369366736950) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1103483074110750746) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007253) (lf 8191093040436098662420) (lf 2007253) (lf 2007253)) (lf 102263910301754)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 900822186498523194) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 134700912672800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781943) (lf 7453376399873705295892) (lf 16577781943) (lf 16577781943))) (node (node (lf 1663115) (lf 8633895967397272535068) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 1053968763756265536) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 134703328591940) (lf 6107619411) (lf 6107619411)) (node (lf 3293463) (lf 765702103586127908) (lf 3293463) (lf 3293463))) (node (node (lf 10182981046450943836164) (lf 918828888426643500) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 9371981937213971415130) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956382669815962) (lf 6125057697579801018376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 18143888187405) (lf 9372062981116543303732) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866551) (lf 1130525561656688652) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925227) (lf 7305631306099873546252) (lf 1925227) (lf 1925227)) (lf 810733698323546123))) (node (node (node (lf 7158066364012550996100) (lf 116557293027412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 9150620990736868098106) (lf 15503646887) (lf 15503646887)) (node (lf 1646789) (lf 1130507971215212582) (lf 1646789) (lf 1646789)) (node (lf 1810621) (lf 7305739397988488773654) (lf 1810621) (lf 1810621))) (node (node (lf 7527046286980976582794) (lf 8633995046589074866204) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369129474381430800) (lf 1026930672914923592) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1531270608053633044) (lf 6124949611188743929864) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277089) (lf 891803992664358950) (lf 3277089) (lf 3277089))) (node (node (lf 7822230220957683957892) (lf 9372062976718496792620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 1103463281693196296) (lf 12416639157) (lf 12416639157)) (node (lf 14967062742) (lf 882780298319101960) (lf 14967062742) (lf 14967062742)) (lf 3408215)) (node (node (lf 8117414157133615939732) (lf 981884780365217846) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362543137) (lf 1103503964429336596) (lf 4362543137) (lf 4362543137)) (node (lf 17114685671) (lf 7453313345080875483148) (lf 17114685671) (lf 17114685671)) (lf 1116987274916986924))) (node (node (node (lf 13221601413) (lf 126452897726560) (lf 13221601413) (lf 13221601413)) (node (lf 58827026554915) (lf 1117004865827602496) (lf 58827026554915) (lf 58827026554915)) (node (lf 129207314768067) (lf 138001460478000) (lf 129207314768067) (lf 129207314768067)) (node (lf 3187075) (lf 7305649328194964455450) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 9150611967044938924060) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 9150611993433217990732) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 8191020976244990836744) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309873) (lf 104460584468528) (lf 3309873) (lf 3309873))) (node (node (lf 12416376969) (lf 981883680853590068) (lf 12416376969) (lf 12416376969)) (node (lf 105016045559987) (lf 1103486371437723656) (lf 105016045559987) (lf 105016045559987)) (node (lf 15504007331) (lf 882780300735184904) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 53328528777233) (lf 9150539923744552026166) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 1103489670912180246) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651)) (lf 100059853537291))) (node (node (node (lf 9740205138888510980100) (lf 774704904257503260) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 1144031961552699456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 1103503966845255736) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244301) (lf 765699904562872352) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 9371765739143089799212) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 8486484176279750525014) (lf 34638441930775) (lf 34638441930775)) (node (lf 50033349713947) (lf 693629112627183624) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506491) (lf 999900279326097464) (lf 3506491) (lf 3506491))) (node (node (lf 85232590831888008332066826) (lf 963869282746941492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 1103469879031496716) (lf 12685058221) (lf 12685058221)) (node (lf 57731273252903) (lf 7305577262904345001996) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 11476983971) (lf 9150620988537844842550) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1130512368456482842) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121147479) (lf 7305658332095684329492) (lf 8121147479) (lf 8121147479)) (lf 112159246352448)))) (node (node (node (node (lf 1335429) (lf 136347495432203) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 9150539925943575281722) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 137999715532836) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032761) (lf 5903651740395191353366) (lf 8121032761) (lf 8121032761))) (node (node (lf 80999653353768227677749252) (lf 900805692213428252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1144042956669141056) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1130525565549002822) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 828753594659766310) (lf 3244315) (lf 3244315))) (node (node (lf 99516339626131) (lf 8634031084182186917932) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 1144039658134208608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 6789149491433807593480) (lf 14832804045) (lf 14832804045)) (lf 3342667)) (node (node (lf 1279039888305586188) (lf 7822257256844736544822) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 139650796044470) (lf 1130491477332590612) (lf 139650796044470) (lf 139650796044470)) (node (lf 1630361895557480490) (lf 7305658327697637818380) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235622940))) (node (node (node (lf 2483101701) (lf 117656804655190) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 954873077803057216) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1130525563401519142) (lf 1663051) (lf 1663051)) (node (lf 17114783967) (lf 7305766419586253045782) (lf 17114783967) (lf 17114783967))) (node (node (lf 385041) (lf 8412670146501176623132) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 9150611991234194735176) (lf 3557187619) (lf 3557187619)) (node (lf 14832804037) (lf 7305541231908302716936) (lf 14832804037) (lf 14832804037)) (node (lf 3260711) (lf 7453313361573549899818) (lf 3260711) (lf 3260711))) (node (node (lf 10256777044238822162438) (lf 7896026217641687826484) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 1130488177992351752) (lf 16711622839) (lf 16711622839)) (node (lf 139652943790294) (lf 7010591485112017682440) (lf 139652943790294) (lf 139652943790294)) (lf 3473755)) (node (node (lf 2214846491) (lf 1053942375476887606) (lf 2214846491) (lf 2214846491)) (node (lf 6644392003) (lf 1130491477466808342) (lf 6644392003) (lf 6644392003)) (node (lf 974931) (lf 7453340366678639755276) (lf 974931) (lf 974931)) (lf 954862082686615563))) (node (node (node (lf 7231862348606289805445) (lf 136347495694347) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 116554675683392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058123378647646346) (lf 134703730999344) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3260675) (lf 7305676349792728727578) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 9371999917527620468764) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869924) (lf 9372062994310682837068) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430150857) (lf 6124994647185017716744) (lf 14430150857) (lf 14430150857)) (node (lf 3473717) (lf 7231979461982978293816) (lf 3473717) (lf 3473717))) (node (node (lf 1319061) (lf 1053941275965259828) (lf 1319061) (lf 1319061)) (node (lf 105015911276715) (lf 1103490769484300296) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 8191264170624869285896) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 10625756950164884652048) (lf 9150548930943806783542) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571876035) (lf 1130525562327777302) (lf 125907571876035) (lf 125907571876035)) (node (lf 2056403) (lf 6125039689778361270292) (lf 2056403) (lf 2056403)) (lf 100064887046198))) (node (node (node (lf 1122437) (lf 810733699129049116) (lf 1122437) (lf 1122437)) (node (lf 24741897609229) (lf 1053962166686400576) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 1103490773108179006) (lf 14832738445) (lf 14832738445)) (node (lf 3211535) (lf 87967909937184) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 9150422824656682041388) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1117010363385905238) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 7453178234893030866952) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277119) (lf 8191264200311683235902) (lf 3277119) (lf 3277119))) (node (node (lf 120407060603027) (lf 981883681256456244) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1130494775330652172) (lf 1564735) (lf 1564735)) (node (lf 108203214755541699262988326) (lf 6272568601973985820684) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539315)) (node (node (lf 15235113123) (lf 9372062982216054931510) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1130493677161185312) (lf 1630279) (lf 1630279)) (node (lf 8523800631) (lf 81370840170516) (lf 8523800631) (lf 8523800631)) (lf 116553870213131))))) (node (node (node (node (node (lf 548869) (lf 119856096297024) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 981886979388473402) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 1130504672277626912) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130791) (lf 7231979442191768993812) (lf 16712130791) (lf 16712130791))) (node (node (lf 106507) (lf 9371756723147742019612) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 128649974775872) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679561) (lf 134702925938750) (lf 1679561) (lf 1679561)) (node (lf 3178773) (lf 7305766425083811184672) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 94564442964012) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 9150639020528540401750) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 720650710391455752) (lf 122610245066907) (lf 122610245066907)) (lf 3211591)) (node (node (lf 981886983818403978) (lf 1116991671688233012) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 69823216705591) (lf 1103483073171226636) (lf 69823216705591) (lf 69823216705591)) (node (lf 15503777959) (lf 7010456379322219577356) (lf 15503777959) (lf 15503777959)) (lf 3473785))) (node (node (node (lf 1597575) (lf 963880280748900424) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9150566947541339553850) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477220814650114056) (lf 1130514568150859812) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056427) (lf 7010483406417541988374) (lf 2056427) (lf 2056427))) (node (node (lf 112711552868493) (lf 85768349941788) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433771) (lf 9371900862525073948744) (lf 1433771) (lf 1433771)) (node (lf 14698569923) (lf 138002266128458) (lf 14698569923) (lf 14698569923)) (node (lf 3440925) (lf 8191183122324250886182) (lf 3440925) (lf 3440925))) (node (node (lf 12147925125) (lf 1116987273641721900) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 1144050653250650208) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 8191102041038283653128) (lf 53332690034775) (lf 53332690034775)) (lf 3375445)) (node (node (lf 121506572230805) (lf 8486340043499488362550) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356228129) (lf 137998641790996) (lf 35738356228129) (lf 35738356228129)) (node (lf 1126029114627145898) (lf 7231889365801174908940) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 1116978478555529244))) (node (node (node (lf 2483200005) (lf 1144031962425442390) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 1053952271081603136) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979607107) (lf 1130507971483648042) (lf 58829979607107) (lf 58829979607107)) (node (lf 1040505) (lf 8191246163922941165590) (lf 1040505) (lf 1040505))) (node (node (lf 385055) (lf 9150566931048665137180) (lf 385055) (lf 385055)) (node (lf 12550840499) (lf 9150548943038434689100) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672326) (lf 5682263782215928414216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244331) (lf 7453376411968333201450) (lf 3244331) (lf 3244331))) (node (node (lf 118209782145171) (lf 9371765743541136310324) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 1103473177297993736) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 7231979435594699227144) (lf 7181492323) (lf 7181492323)) (lf 3277151)) (node (node (lf 4228112411) (lf 7822338321638029361206) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1130496975025029142) (lf 13624729795) (lf 13624729795)) (node (lf 1666396739890462770) (lf 7453376395475658784780) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053941277911760948))) (node (node (node (lf 581639) (lf 1117019160754192486) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 1144030862041055296) (lf 102816082649251) (lf 102816082649251)) (node (lf 182524098199564) (lf 16845176880) (lf 182524098199564) (lf 182524098199564)) (node (lf 3211529) (lf 8191210137324945391642) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 8633886968994110799916) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 1117009263874277460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2040023) (lf 7305586267904576503816) (lf 2040023) (lf 2040023)) (node (lf 3178809) (lf 7305793459875714990136) (lf 3178809) (lf 3178809))) (node (node (lf 1515681) (lf 7822338320538517733428) (lf 1515681) (lf 1515681)) (node (lf 9224227824150620029082) (lf 1130525561388253192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 125909316706469) (lf 6051198665889813790732) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 2617548835) (lf 1035927976699232310) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 1130496975293464602) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224480056518695862450) (lf 7305631310497920057364) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981886982408585274)))) (node (node (node (node (lf 286739) (lf 125353386082368) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 1053944574500143162) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 1130514567882424352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114783959) (lf 7305793440084505690132) (lf 17114783959) (lf 17114783959))) (node (node (lf 1155211) (lf 7896026204447548293148) (lf 1155211) (lf 1155211)) (node (lf 103365704237196) (lf 1053967664244621376) (lf 103365704237196) (lf 103365704237196)) (node (lf 1728595) (lf 1130514570298343492) (lf 1728595) (lf 1728595)) (node (lf 3211543) (lf 882793494874718240) (lf 3211543) (lf 3211543))) (node (node (lf 1220629) (lf 1116987273641459756) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 1144034160576036954) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675162) (lf 7453205256490795139080) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342663)) (node (node (lf 18143888236565) (lf 8634112153373526245428) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 1130512367516958732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66527500755017) (lf 720652909414711308) (lf 66527500755017) (lf 66527500755017)) (lf 3416479))) (node (node (node (lf 1335443) (lf 112156629106699) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 1144016568389992506) (lf 12282290339) (lf 12282290339)) (node (lf 1646791) (lf 137999849750566) (lf 1646791) (lf 1646791)) (node (lf 2056381) (lf 7305658333195195957270) (lf 2056381) (lf 2056381))) (node (node (lf 6346382602072256233604) (lf 1116978477548437532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 981894676372734024) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 5534653800828964536328) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178785) (lf 8191210143922015158310) (lf 3178785) (lf 3178785))) (node (node (lf 117108525670533) (lf 9371972904725949218860) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 9372063010803357253738) (lf 66524816023605) (lf 66524816023605)) (node (lf 69825364451415) (lf 7453250292487068925960) (lf 69825364451415) (lf 69825364451415)) (lf 3490133)) (node (node (lf 121506840682637) (lf 918834384642506806) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592289) (lf 1130507970007253012) (lf 4362592289) (lf 4362592289)) (node (lf 2089191) (lf 765688909446594572) (lf 2089191) (lf 2089191)) (lf 94567328645164))) (node (node (node (lf 11074084997) (lf 1117012563684425818) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 112156629106752) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221763) (lf 138000118644778) (lf 120410282221763) (lf 120410282221763)) (node (lf 991297) (lf 7231844337501482516506) (lf 991297) (lf 991297))) (node (node (lf 1187979) (lf 1144000075715575836) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1117004865827766348) (lf 12282388643) (lf 12282388643)) (node (lf 14967038103) (lf 7231790284410349322248) (lf 14967038103) (lf 14967038103)) (node (lf 3211569) (lf 101162049536048) (lf 3211569) (lf 3211569))) (node (node (lf 10805764233) (lf 918833285130879028) (lf 10805764233) (lf 10805764233)) (node (lf 1414164371814629402) (lf 137997836484616) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 7305793433487435923464) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 6375858207) (lf 9371864823832450269238) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1130504671606538262) (lf 15235375299) (lf 15235375299)) (node (lf 2007251) (lf 675621311187435540) (lf 2007251) (lf 2007251)) (lf 1144013269854748683))) (node (node (node (lf 1630343) (lf 774704902110019612) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 1035945568885194816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832738507) (lf 1103490772705525816) (lf 14832738507) (lf 14832738507)) (node (lf 3326217) (lf 7305658338692754096160) (lf 3326217) (lf 3326217))) (node (node (lf 10805715081) (lf 8412535047308448284716) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424645268) (lf 9150621005030519259220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136353804878024) (lf 5903651732698609958920) (lf 136353804878024) (lf 136353804878024)) (node (lf 3391803) (lf 8191246182614638837816) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 954862083492184116) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 1130484879725854732) (lf 12685107381) (lf 12685107381)) (node (lf 134155788124324) (lf 6789068428839538032652) (lf 134155788124324) (lf 134155788124324)) (lf 3285391)) (node (node (lf 11476967587) (lf 8486529194683838267446) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1130504671874973722) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007221) (lf 747678905225494548) (lf 2007221) (lf 2007221)) (lf 1053944576715079738)))) (node (node (node (node (lf 1106053) (lf 128651921014848) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 9371846811632964010042) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789254) (lf 1130494776941264932) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577650871) (lf 8191246162823429537812) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 9150404801462079504412) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1117019159478976576) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 138001863475268) (lf 5839151171) (lf 5839151171)) (node (lf 3326231) (lf 90166933192740) (lf 3326231) (lf 3326231))) (node (node (lf 10537312403) (lf 9150503889449974857772) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322647) (lf 1035953265466703968) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 7305649318299359805448) (lf 14832853205) (lf 14832853205)) (lf 3195211)) (node (node (lf 1279039888305635348) (lf 837769590544482358) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866543) (lf 134699570495500) (lf 140200551866543) (lf 140200551866543)) (node (lf 199018786078794) (lf 720652913172807692) (lf 199018786078794) (lf 199018786078794)) (lf 819740903148535836))) (node (node (node (lf 1089541) (lf 1117009264881107028) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 9371981919621785370682) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1103489671985922086) (lf 13490495625) (lf 13490495625)) (node (lf 137455329837244) (lf 8191183113528157863958) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 7527046286980775231620) (lf 9150503880653881835548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 1053952271081799752) (lf 1466419) (lf 1466419)) (node (lf 186922681532436) (lf 6272523563778688778248) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162407) (lf 909818391173873702) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 819754092523339828) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 1130484879457419272) (lf 12416639157) (lf 12416639157)) (node (lf 139652943790294) (lf 891787497708060680) (lf 139652943790294) (lf 139652943790294)) (lf 3490135)) (node (node (lf 8117414157133615939724) (lf 100062001102902) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 134700107366420) (lf 4765294659) (lf 4765294659)) (node (lf 17114685615) (lf 828739304229896204) (lf 17114685615) (lf 17114685615)) (lf 98965106720820))) (node (node (node (lf 11074183301) (lf 126450683084811) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 1144026463994478656) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 134703328297008) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3195139) (lf 6789149501329412243482) (lf 3195139) (lf 3195139))) (node (node (lf 1433735) (lf 9371972895929856196636) (lf 1433735) (lf 1433735)) (node (lf 6863008549520194945170) (lf 9371972922318135263308) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068439) (lf 666607518621007880) (lf 135804653068439) (lf 135804653068439)) (node (lf 3375413) (lf 891820483057057840) (lf 3375413) (lf 3375413))) (node (node (lf 1237129) (lf 98962489475124) (lf 1237129) (lf 1237129)) (node (lf 105016045559963) (lf 1130507969201946632) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772442819) (lf 7453376393276635529224) (lf 15772442819) (lf 15772442819)) (lf 3506533)) (node (node (lf 53330676293661) (lf 9371900852629469298742) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 1103490770423824406) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635)) (lf 954863185621057590))) (node (node (node (lf 9740205138888510980100) (lf 8633850931400998748188) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 119853210615872) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1130525564609478712) (lf 121509793849485) (lf 121509793849485)) (node (lf 3260685) (lf 882793492458635296) (lf 3260685) (lf 3260685))) (node (node (lf 1543675923) (lf 837764092986343468) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 9150566962934502342742) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275530) (lf 6789095448238279049224) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522875) (lf 7305793463174249873470) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897477251082) (lf 8634040095779488186420) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058205) (lf 1130491476795719692) (lf 12685058205) (lf 12685058205)) (node (lf 56631493189671) (lf 7453151215494289850380) (lf 56631493189671) (lf 56631493189671)) (lf 3424627)) (node (node (lf 12013854883) (lf 9371981917422762115126) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1130514567479771162) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121147447) (lf 747678908983590932) (lf 8121147447) (lf 8121147447)) (lf 112155286831115)))) (node (node (node (node (lf 1597573) (lf 136348770959424) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 9371900854828492554298) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 1103483074781839396) (lf 40136939708425) (lf 40136939708425)) (node (lf 1693419988264484920) (lf 7010456384819777716246) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 81000833945388945089052676) (lf 918820090991345692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1144050653250650176) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 134703462809670) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 7010591501604692099110) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670547) (lf 9150539918246993887276) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 1117019159478976608) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 7010510420318724866056) (lf 14832803997) (lf 14832803997)) (lf 3375437)) (node (node (lf 88521223397525) (lf 7896044233139708969014) (lf 88521223397525) (lf 88521223397525)) (node (lf 139650796044462) (lf 1103473178103300116) (lf 139650796044462) (lf 139650796044462)) (node (lf 15772442827) (lf 7453232280287582666764) (lf 15772442827) (lf 15772442827)) (lf 85770967449628))) (node (node (node (lf 4630585349) (lf 117657073090646) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 963880277192015936) (lf 12416491657) (lf 12416491657)) (node (lf 58829174317131) (lf 134701583302698) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114783935) (lf 8191210135125922136086) (lf 17114783935) (lf 17114783935))) (node (node (lf 647185) (lf 8486457122796149047324) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 9150639012831959007304) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 7453115184498247565320) (lf 14295802005) (lf 14295802005)) (node (lf 3309863) (lf 828755796904312874) (lf 3309863) (lf 3309863))) (node (node (lf 10256777044239291965446) (lf 8043600170231632674868) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515701) (lf 1103469878763061256) (lf 1515701) (lf 1515701)) (node (lf 6510338081) (lf 7231952413996934955016) (lf 6510338081) (lf 6510338081)) (lf 3490139)) (node (node (lf 2214846487) (lf 1116992771199598646) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 1130493676490096662) (lf 13356277955) (lf 13356277955)) (node (lf 974899) (lf 8191210129628363997196) (lf 974899) (lf 974899)) (lf 981883683873701940))) (node (node (node (lf 1105927) (lf 136348770959456) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 1026937269984591936) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173196812426) (lf 138002265882672) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 3293443) (lf 7453250302382673575962) (lf 3293443) (lf 3293443))) (node (node (lf 2214731789) (lf 9372062967922403770396) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112869908) (lf 9150548947436481200212) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16711868629) (lf 6272568599774962565128) (lf 16711868629) (lf 16711868629)) (node (lf 3506485) (lf 7305766438277950718008) (lf 3506485) (lf 3506485))) (node (node (lf 1220745) (lf 1116991671687970868) (lf 1220745) (lf 1220745)) (node (lf 105015911276699) (lf 1130512367248523272) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603338648727339076) (lf 909801898499457032) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457383)) (node (node (lf 10625756967207516225552) (lf 9371909859828724056118) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289283) (lf 134700241584150) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056371) (lf 720657307461222420) (lf 2056371) (lf 2056371)) (lf 1116992772475125814))) (node (node (node (lf 1187977) (lf 7822230220953321111580) (lf 1187977) (lf 1187977)) (node (lf 26941055082509) (lf 1117012562409111616) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 1130512370872401982) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3244303) (lf 7305739403486046912544) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 900814488306450476) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1144031961552781398) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439179) (lf 8191047997842755108872) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309887) (lf 999903577860980798) (lf 3309887) (lf 3309887))) (node (node (lf 120409073885339) (lf 9150566944242804670516) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 1103475376589717516) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007367) (lf 7305586270103599759372) (lf 15504007367) (lf 15504007367)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 900822184887844922) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 1130494776672829472) (lf 47833655337027) (lf 47833655337027)) (node (lf 7986798679) (lf 7010591491709087449108) (lf 7986798679) (lf 7986798679)) (lf 117656804573248))))))
set_option maxRecDepth 524288 in
private def p28974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19541be8b2f1f022dca817c6250c4e40fc19d90028587177c2e9862705860df432a8353057e0aec5b98f81165e0e0c817903304720c944de502f8c5e172c2ef862712ba26f419a82e696e709dc313862b17ce1a1e0498f168cab0df4127902f206e40e41c1903b16e61a1c11c8b3d17ca2fac03080e51f06195435b5041884600fc03b4b7384ee40ec82082d90b96177c2ed85d30c4e2fac13d89bd16e60c74029822f046a088454a862317f615a454d858f086a291a820c5cb0bbe174c313895d137a085c18e8a8f046a2a543118bfb207b162c54d503b8c5e172c2ef85db0ba6189c5f1903d05ce40fc18e82350c462fec2b5903b1316263c2c58992a077189c81d503f8c4e26f281ec5cb0bb6189c2b589bd066a257481dc203151d40e6312862713f61894313833917de2fac1d28a9ca06f18943139034a05f1894313902f206b0e1c1bf8a9ca05f3e041be8b2f070640ba819cf810bbe174c3139030a05f3e042ef85d30c4e40bc818c31f137940be7c08b2f0c4e26f4313833b0c8e2a6a597c5df0ba6189431389fb063e0cec54e86938c9e2cba161c34f06a20b0c15f82bb049e06868188f7703411a1e11f8beb04f22f8a0d0c27717e22d5c8178b8b1f022f4c0748fc7034230240df81a3175e018c09c868d0d261e2c3b786870d7a40b47c18047186a08ec61150319eee2fc48198c091f762e2c06e9030a067038c818d02b00c201cc333878d0d1240b45c5902f84f63152816c0910c5218ac0d18baf022606340c341a3812218a431581a2a0570244314862b007200ec5c58baf034703f40d18188a0531a243c686669e4b3c9459e50278c52189429c50258bb6174c3128627204716242dc4c39890a120c61c43098c4a18ac18483a2a04303a47e3501f81fa3dea804c16f057640227d5c0cd1f561b1280ec78b0d85406e3278910a03318a43138c4b1e6e312280bc77f0d75405607280e11665404e35990118efe19a27ffc0651ffd30e661d8f371871403e03180cd1f9e0502806c6290c4a130c262853d1879402e33d86558caa1b3415a500985ba3d9c1a750078f221bb2802c0e701ca2d02801ca9b0c8e2a72800c25b0d8a3f5c1584fff807601ca7fec78d0ce53fee2b08f918b8e3e443a74ff981da014c0574ff784b61ae47fac78d0d893f367e686ba9fe701947f44ff1837a0644066809f1fdf19ec3c586709f8f023c02580ae8cc31adc35f86550cc219943868fc69fdb19fc066465b819a19ec33f86550cb619943848fc79f8e01da7f5c77f0e113fa60f582289f1f023c31486271f1d3f9e1dd84c5081d3f8e31486251fc53f967dd8c029fc7135429e4fe198be3cdc62d4f8181223e027efc0cd0cf6195436682b09fbb2fd479b8bf69fb7018c07280cd0cf619fc32a865b0cca1a447ecc073000604e27ebc78d0d9d3f5604a80d89f973f2c0664fd38efe1a427e8c0e707623dfa7e7c6911f9b1dfc33f4fcb8d023cbc09c46d58cc21b527e4c1c503922f727e3c00708113f16044808b17cd1b9e03182db066204e43738fc38f161a327e0c073019a3df67be86648d3f1dbc34f4fbf8c56189c0fa82749e6b3cd41574f959f2a1ada7dec1c502713eee0d08fa69f730ec41574fb78f161ada7dac78d0d353ece14981ef04e93ec63c587049f5f03347d6c69b1f571e3433e46af80ca0ec411381db0d6e1e2c3574fa983b603347be86ae9f4f18ac3148fa58122061a7d1c62b0c4a0e727d0c62b1f3f18941cf4f9d844e3e6e349876f0d793e6609c80731f2f1a347cac78b0cc93e4e3c686889f231e443b94f8781263e1a7c7c47108b53e3604a845e9f17198435f47658f1e1d927c4c6bf019a19843414f818c5618a47c04f87854a09c27c2c0911f013e0e0f582269f03040c0c54f7f855e03343668f7d8f1619ea7bdc62b0c523de6048818a9eef18ac3128f75855a0e7a7b3cf670dd93dce0fb81f90bcd3dc60a283209edf05bc0cb46d98f1e1b627b5c5ef1ed53db607981e2898f17fc20284c69ed70b141744f6983e200d2371c7910dc53d9e3c886d69ecb17b4163812b05d13d8e24984b29ec3146431b47778eee171a7afc6a70e571e1439547398e721e443524f5d8c0a34f62f486229a5734f4695834919ed3d6e39f874d0de93d663938f578f221ce27aac5c70e761e143bb4f53898e1cce39387910e653d4608884b29e9f18ac1b3836905a609ba7a6c2df0cc71b7c331872f09653d2e7a485e68db71e1436d4f49805e00c42ad4f4783fa0a9c1374f45854a09b27a1c2a304dd3d0624884b09e7f006c01883f29e7b0d9c1b5809303de0a941374f3b83de0a0c1364f39878e115a79bc095078e117a79ac6b71e671e2c366436b8c560daa37cc78b0df13cc63858f2f8ede1a4a0f9c36f058e0b9a0f8c1f103e6179a208c06f08213cb627886250a723c92795c0d103c53ca6488837114253c9e4878371142128ee31286270c5628ea22bc09508ad3c965b184f316cd3c8e2f782170add3c7e04a83c11e3d10ae037842b077e104a790c0690862104a78fc46d08ad3c762188410841b087c10680348bbb17742e78f1b8a420de431b4f198a4218da78bc2a704e13c560fa826c9e271e0c3a8c78f0ea13c4622084fa9e1f161c7834f0d82160612785c49d093e00d2784c2bf06fe0d32783c1f5054608da782c527092a13da212c4050849) (ReplayFast.packedGroup 6 0x23c5c8828f04f61eaa83ecc5f189618bc31580f301da303c83dcb91051e417e13d905ea0f318a4313809520e6116a832c62f0c4e18ac0499078a0c3000c03a4021a0c2008406b82ad20f63212010c6250c5600841cf8c848043189c315834920f63134012802104e941860b7817101120184832907d052a0ab41539061188e416462a80dd007209ec7f7809ca0fb18a4313907d012a116c22f8489004e036283ec62520ca13cc3159069873e3202832c4f30c52189c315834920d20094010802701ae09d4832507b8c5e189c315834920f63132839c48901b141a631786270c560d24839906920f7024c153907984e209d40f780d901da0a4a83bc62b0126189c1538275006618a422f50758ae21e3a839c34909e605bc0b8808900c218a431383fd090a41cc07987291896411404a845b01ba00e406c8461013e0a547f75073890a0ff4279808900c218a4313872918963004822809508b6038c01c84611fe20a6c62047298bb6174c312862701261ca4838c2a7204541be5d08c5aa0c332145c584f320c141166268b8109e64112836c65115011a1634280cca0d718a43138c7f190a3cdc2798c80a0d340642798c4ca0cf018409d506588be312a5d0c6250c4e2e8232dc42100c2196a831c67b019941867c78c80a0bf0eac1a488f6a0bb410c14d8c46a0b703347ef867b0f161b3481d8c4704f2308a7eec6290c4e120c2428fdca01703341d5900aa0b318a43138483090a320479b8c7ea0af278c82a4f8984ee0ac23c7cf8904511dd63c787750b8d1ece04e87b30d7d278e31486250c56278c1bf83851451415631486250c5626d45408387140d412e030904aa0a70d241c45051a0221b42827c06100f541360b081b4a09700f4039504981c60a647cc50478116021c0468b81208b3e3c6255043853e0a5c62a503f8ca207725d0c5870b71068e01c803b16fa068c5d0503d80c2410261cc6290c4e30e2622cc4705ea311281dc3ab056940e664082f518e53e660308fd90e921afc113800f000a3e627ecc0610cda1a547ec4fcd9f9a08aa4f1c6290c4a18ac4f18383134140de3b786fca06b315417f8bcaa0673f4c34e46c98e921b22387c7010e1d40c63a486a09fdf3fbc066502f8cfa03327d6c349019a3eb40b9502d98820d2462a502981261ca2809c3dd0419400680981da9fef018406e809d00ea3efe80886749f470d2412c4f7d892a149c27c4bd381160962394c6270c561ca2377c78f0ddd24ce03080e3037e076c09c88fb9fa61aca478c6c90f671d2433c472983ea0a8c13a465f8e92197a376c0cd1efa01d20c4c01b009606ec0c446e58ca22c92341c68301991b0e5f88f8117a51a263c787288cab0aec16f41a185760d3a0c3c1a11eee1a2432a86c318121ecc317862d0c5218ac0c58187005e008c07e81bb0dca1bb407680d88ddb315462382970116039c1558c3503d64002372c6270c561b3e15382748d871ecc32a8f8118aa18a4313862b0316061c7dd802f01fa06345c58baf010e0384020809d0ce619c43c6878b0d9e1b0c3728275052a0ac2372cb8b010e315431785cb0bbe174c3138c47051e0a5c12d890d03d607a461a8c2304720c7c63582e911e20ca447346559f02195449987b30c5e177c2e98325063e08c47df8239051623ea32ac7b30c5e177c2e988fb0caa0c9418f82311f7e1bb232ac6270c561952344cf770c4e18ac5f886e51f461956344865514753e8e7bb8bf10dca24ca799c6c31e660aba499c6270c5640a2372c6e517d63ddc5f8829b03420bc41188be5054e24ca47dc6250c4e18ac47d493380ca2f9c7e281eb1fee3e0a372cf7703423e8c5f887b30c4a189c3158fbf0dca08d481688fb91f624cc1c1890ca05b2fac5f8862f0b96174c313828b0472084c5f7862317f60e94547903d15291b965f58bf10c5e189c31586e5051608e45f783a520531a2450746e58c4a189c31586e511f51ece31786270126023c14787b29f472fac7bb8bf10c4e18ac7d18a3b141e0e141d289a906722fba7d1cf7717e2177c2e9868913f70ce418e46ed84720a2a372c933070e23c2344c6250c4e40d4312862713f60e0c4de42f98efe1aec7c141a183420be232ac38513510be651d86270c56192c50742db84ba1b1c362877f0f1a1aec36782c39f060e1415a41a19eee0682127c2bb05b9068632a8c5505b619545f88f8117a609dc5b98c47049e0b0c37687910dae09e413d8b8b03462ebc07b81a105760b74193903307623eec60442db8caa0b0c37887850dca1bb43c886d704ee0bc415f902f1f023e8c5e98b73188e1a2461a902918d60be416d5029847240a4611468985e23e8c13b8b73188e3e045e982f70d1240a613c8c5496e70244313862b16e51a26635809104ee189c3158c2305ba08fc5ab8c550d122e2c13d8c4703de09ca344c0e520563e045e981a3175e03dc7ff902920590b6e7c082f11f462f4c031809104ee172c2e986270c5630d4181832705b6308c11d81ed16ae09cc3118c552056311c072827b00e62e2c33381a30f1a2ebc34480f7205a0ca41958a9a85b73dec2ef862f0b960c9c10082e705e23e8c2e9862701fa2ebc16d895d065a188c4c9502f85e21954312862b073a2fc232ac6250c4e40d432a4b7384e62cbe0178f7a8cab19541be85df0ba6189c5978383205e2dcc7c09030965f)) (q (ReplayFast.packedGroup 6 0x28ec5e341518d8e0084314862517ee2fd46468021011a2fac072806102a22fe47ee907c87fb18bc31686290c561fac0488fa70316008c07e83fd0556036450cc0f301da06ea1fec7eb1f02278c51286c707fa0a9c50c8c3b16fb28ec5ed49e3804218a431289e2944b038c0728fe5191d28661dd8481011a1b1c314862b0122062c07a8f8100c2033433d867d0cfe1e2c3c6877f0cca195c34886bb143228945e1900d02752896314862b0122062c07e80f51f0201840f5801500762e6c17f8f82943318a43158091031603f45d18fff18591fae01086290c4a189c5f58bf7053602343f582ab0b7215c45fd8a1513c714e40a847eb80422fac31486250a7200845f2808d053605445fc907f17f50ff61fe90248fcf410c82e8c4088bf117c64047ab8116403a394c57517f51c167d8866482a3072c0e78bdd1f022fe2010cf77004101ee18e9056804301ec072802118aa054482b465b9f6a1c1a0a8c07b01ca196c62a83490c56008431480db191e023c3f380d90556038c60185df0ba6054203dcf7700f510fe1d58a0680f71c1403d872900da2e841559079087e31fc2408c80887f189c83c80210c5218ac1a487ab144a1fac21f80d909122862394c07b0c52189439489e320b232146468c7e93c7008482b85df0ba627ea394c7290e0a01ec3148625090a278c514c5391909278e03d8485090200841a49027049a18bc314862b19463e3c1478b9504f623e2394c07b0e520aac83790790902317a394cc5500f600842ef85d30e52316c7f0848318c63f8c19290568e5301ec242902718c51c261d590548e0b01ec1d687092032120c3824709890a1c168138c4c8cb70eb4620407b9eee01ea161c3a5056901ee834808900c201ec161902920ba033433e878d0d8a1a6c312862705561c1438485b9174215c463f865b19111c26155806d0042022431486250c4e18ac1a487eb02f2003c12c827b20f216e406c87ab0ae203b45cc8ba1142a2e3a382c2ab2052189431385b9174215c4624865b189d0b0e834808900c21c143849043019a19ec3c58665058631fc61a81eb192610ac63d904119110b0e0448061019a19f43c686c50d3601ec01086290c4a18ac1a48a290fd605e40bb800f031a096413b827b04f21ca403080cd0cfe1dfc35d867b0f161b3416147098e120eb46234709a0d201ec010808900c2177c2e9829b019a19ec3c586cd075a0ad481d89e3180205460a883248e0b1c14821807b0042022403086290c56033433e878d0d361b143848c3506921fac0bc8177001e063412c827704f609e4394cb7d1ff2305a384c67f0efe1aec33d878b0d9a01847c18fe905e215d415a89e319111c161fe807b0e521c2462381c720d61084627407b994e022403086250c4e18ac1569065074616e462082f10ae201ec8378c2f204e0a7463181c91f9901ee156907918be189431385b90ae2319c030842107761024382878b00f5329e62a81c7195640a4155906f1882329c2108c66995731540e380210112018431486250c561b1c066867d0f1a1a6c8418c5b075a42048168cab18c5420e62a81c7004202241fe8729205a05e407c80fb174e05345e54fe18c52189c7f050818c52189464650758eea1d72653c08900c2410c066867d0f1a1a6c33d878b0cca0934010902d194d41ae0448061019a19fc3bf86bb0cfa1e3434d867b0f161b343328021185a311c03b8003000a05e4113837f056941a6813906891f723ec0ef5069838e0724642407b8cca01ea830c06100e600141134fcd9f9a0332811c29d1f053f3e8138c849f930d24655c63b14511c5e3c6871688b7025422d4ca7a0c205e2650c061019a19ec3c5866500ee00143c7415182a20c7264ec0cd1f9e04ea384c5db0ba61894313829520450c26066867b0cfe1e2c3bf86650e120c242034c998c52189c7c64c97855641e25d0c2ab1741324e0309074991b133429e4021a04e008251dc2ff1f311b1e14d82a1185d0eb615390648613001c03a42db80720282010c08900c218a43138021075a0b6c04a8f3720ee117c64e8c4d0782324c01f841f1f1e2e5406e9079052a0aac6318c3d04f607ac12c807720221b1a16dc3ad004202240308ca306120a5415582ad054e318c61e8c85189a03940f581c7191a327464b844505b628ea64bc061019a1e3c33d85710f1610ac3328c93208232aa646c4810f1e15d46554309875a328c010808900e218943158c6320ca32ac6268c8d038e3f24642830907460c4c1244c8d852e039431286270b7215c40308a15193a2e8461e81eb1fd21e3c35d84450efe1b1c12e4a1581ca120432d43ad81120724834829505560ab41d6906b18aa30d483f8c88875b41a406a84f30392008404486290c4e0eb479b845b08da121c50a8c97191a108c6504c978842107c64b4c8f81ca03745c243ad85560a540308c5f187603942d88ca720fe32642158c8f007e108c03b86690efe1b441d6507f81ca12142ba865aa0fb033433d878b0d9a0eb61d682b4a0d313cc312862b20fa41a483cc6290c4e41e250ac6250c56285c2948a14a0fb13cc01086290c4a189c2dc857120ca41fc3d59079812a117c01390788f57419483e87ab01b201b403790248f57317c317862b0f5541fe27981c9011240648228c41189e121406e829b0cb54196313862b012609d401290648f57) (ReplayFast.packedGroup 6 0x31546448c23037e039c7bd81e7053202340b68187006203d407e8baf008e22643c782290886197a44cc5710aea3c8463f44479f02177c2e98325011a05b40c39057088a111c7c081510d8e1a0404886290c56062c07a80fd11322ffc5fe8b9d05fe079c02382270cbf005432f86be913318a43158091031603f47d3818d03961b1c7c081511132039c1d58fa8913305446178ba7183a40d40f38f9d08bd1a067c08bbd17962efc0e080e707563dfc13b827916e62f1a33ec02116ae2d3c339829b0d0119ce0468fa7033e06347dd8f81004218a43128b4f167640545998b370536018c0e5804111320274339878d0cfa0334241853916cd2266010827704f62dcc5a5470980ce2e845ec46819f0200845a7900516762d040e583ab203e2cdc07b80211f022cec031808d0c5218947d3818d03b61acc35a877f0ede1a44340813b019a130c241853d16cd117e07b81388313117c82b404d809a0244317862d0c5218ac0c44623874e1b9a22fc4410c46117c17a82ff1865117e22f89ae8c472f0c5de8bcf074e0bcc4d7415180c601945e14077804218bc3128077205205445f88b3d17ce2fac11e823b204e2fbc5f1828b17f20e9413c863b1221054603b9029004218bc2e586290bbe174c0a88b571902311c62a823d0476188c6358c2305160b9c13c870909e63f3a384c8e312460cbc482415180ee40a431785cb0c52174c31281510692226411e823b0c460a2c47b85390e1123de3158c5f18e623dc61347098bbe18bc2e582e7069218a43158949135213cc47c870913c709e461049a98c5631dc61588f7874a09e447b494998c6314c2798708913305441a4807720520084314862b169e252444c823916a60e94503489980422d3c31786290c562d14145889892930084796415180ee40a40a8802102ca2d2a384c6290c56281c513832f1291054603b90291f8a05446408c551812039c0de802116ae40a43f38ba107fa31fc033823b20b51a36587864b14ed054603b902900421a345b18c0f02a240a43178709133708ec145469b82860432346c0770d36409c346470981e218bc3168fc702be06d2346c2ab01e240a4036868d011e036234dd029004218a4313862b16962d3c5a0869b06920eac5d08a0f140e2d7c2208a0116d6121c23d89ff083a2d6a03dcfab04b901de31486250a721c2403b8bf917d62f945f885df0ba618944cd831d17de01ec1d282f3138214a44db499b8042058c59e470980ee2fdc5f886c717d62f844cd8bf117ca061c2ef85d3135212042228bf50e123f8c19249a9811a039c0e080652015266e03b8beb17c2039c5f881c117ca01945fb808d0d8e2fe47ee900a80ef01dc4cd802102ca2d5a4cdc0771902315460480e7037a30d414c8065133631ac1d88fcf011218a4313862b090613cc7bf8807140e29f413b82531e2e311a4cdcc35204e266a4d0c2a70b71266e60481bd0112321424183ad00422d5c62a80e700ca0a6411f905a88bf189422f8383139d226613c88f88fd701941144271812618bc313862b1f6609c2394c64911611bf607580d880ef0eb403b469b8c5e0a3c0108b4b0d362d3a03bc0770dfa00840b28b628dfb312c1a48c5f0c52189460783ab0a7218a43158a070c4a284c6518529141105466258c5f0c5e18ac83d407780ee1bf40b286290c4a14e4010815116cd1bf631486250a7200845a58c4d09e6058c03d40778c5218943158077185a30bc5ff83490756281c2798539187901de31486250a7201da34dc0210c562d0482f8b32887f1a04066407780ca1b1c0e380890c4e18ac21f868d0fd60d2444c872909e6304c1d580e7141e1114066867d0d021e343b7869b0d8a1bf403b905304f20bcc615823f18ed1ca62ef85d30e5122662ef85d318c613cc394c07b0e52415a3f5c0970bbe174c6208c01208a1c2403d872982aa0c92346c62f0c5a18ac14781b70d1a0d2439487eb09e6304c82f8b948fd718a43158a0711f20eac13d8b768e5318a43158c03170a318c0c884f311311a363148c41170230046268191075613cc452443f804218a43158b4b169e2d047928349087d01ee2ef85d300f5117e31486270c5626a44d0844113350be67f780a084b30be437d415189e6008431486250c563f245ab407784b2003c0f58179187613cc61e402180420ab43158f9f0043008431486270c5601dc5f88091031600c422f802100ee1b0c5f88629144a40ac312808d02a230d481487e707fa19ec0e68a288cf701847e043fd89022e8463f4151804201dc3618151039a3f3a0a8c07718aa00843618bf10c5218ac048818b01fa2ebc5128fff0cca1e2c346867b0532023407a80610c4a033409d8483098614f4642407782a2325c0a886c70c4e18a479b802100c241dc64c803107823dec5f98beb17ea2f945f3803f083e039403b86650f161adc3948fe883470eac0ed4151804218a431583fd02a201b41558ba117ea02447d3818b01b203f450c415193c618a4312853907fa05440488fa7144a18a4315818b004603f45cc82a70d8e01843f58c2d034630f40458c391f811fae1fe815101223e047d38a250c5218ac0c5802301fa2e6415380310d8e1fac5c78bdd17362df25eec42f08252e6e0f5808b00c215c46498fe909061afc5ee874905fe3f625ccca1901b12e3e51d8bd8943318bc3168a188fd7))) (q (q (ReplayFast.packedGroup 6 0x19d259bcf9b04552cce15d834c94fb19440ed4a29a07e076a512c5b301b128662668410942b0efc1f94a0f80660fd2500c5e90c6d278e26281408b8f1bdc2e349a985e20e6a4cdc2ad0735265e44c825c9293190c29e49238a3a18da482c1f1044123e632e86d691ef190c15683a091eb1cdc37348eb9f861b12471c0fb037a19d43388fd3009a04e40b982f111330d1c1cd47e787fa01ca3d9d01100e51e46076847b01651e3e1df83f684b7022c13c81e904b51e3632183a0835f3e5c03941ad835a06bc31b478b878a0f0c2f3478581e61232191c27704b10c6e18d85d90645033603280cc8d5f039c357425b852e096a17cc08705f11dfe032878e8efb01947e6477b81be3fc23bcc0e320c11dde0468a148ee70a6483f466180ce19823b8c08b1f451dbe14d903a8ed3120c7f34763810e3fda3b0c62b1e79117e0df845e8ebf06fc833475b837e412216dc08705b501ce030807280f3018403c407580c201d20b9c08902e5089e03282268143021c0504175811205d20bcc08902f1102e033840a8813019c204409d810e0272225c08d0895101e0338406881f019c207440d80ce10320bbc08902ed08b6032822c84570194115414180c6050209dc063027504f6031813c827f018c09f413980c604e2224c08d0891027e043809e84bb022c12e444d811a11323a9c7850eed1d363c287528cb31dfc32c46e98efe1ba2345c77f0d151c563c590628ca71e2c32947038f161c5237bc7030ded1b8638186e08d5b1c0c356473f8e9a1cfa39bc74d0e6d1cbe3a6872e8e4b1d3439247138e9a1c4a355c74d0d551d563b887688e971dc43af47238ee21c8a388c7710e211d263b887548cbb1e4432e47478f221d8a38ec7910eb51c06380874a8e131d243b046ff8ede1d1a375c76f0dd51ad63b786b48caf1e3432b45c78efa171a373c77b0b8d1b3e3bc85c68cbb1dcc2e340158cba005232cc6590029195e32b80148ca7194c00a444581c6018422246cb8692071c14f83888d8f019481146c581f6018c7de4443837a110a361c36f1ec91afe0498f468d77024c7a146b781263d1234cc0931e751a460378f1c816f023c05b40b3811e02ca2b5c5eb0ad50bae2f782ea85db17bc176468180da3c3a22cc09508b1117604a845c846f01b411b4275812609d2136c09304d909be049826e8cff024c78a4273812609ca1b3c62b06cd191631286448a1f18a428745a78c4e169a288c6290a21144e31485128a1b18a4286441380de104a0a4c06b029102c604780b0815f023c05740b5811e02d22b4c5eb0ad115be2f5856e8adb17ac2b644c18bda1302174c5ef05d10bbe2f782ee85cf17bc173436d8c560db21b4c62b06d10d9631583648cfb02447864185812206120c1c091030514563148514882b01bc20a441780de105a0f9c5ef03e519e61e384108ce701b4783466980422d9a32fc02116c518b60108b5e8c4700845a945cb80422cea223c2ad01b1096e799825a888b40040394443811203e40c781728833155c01a43fd8cd21dfc36882b4875b1b74159c7710d9506ce0728ffe836306cc31a81b084b30a6c073825884e33f5c362425987560aca114c06f0831062e29c853b0942144a0c4c7490dfd061e0728f9882c70a8403281c704b2414a0a8d0310d7d03be35d877f0df501de380871c809b1e2c34c4047804218bc2ef85d30c5601dc0b68f81008e0c7c0c3804d16c6320462f8c7317b640e41d2899701de40a4625825313360542077c5df0ba601dc7c08047063e18ac0268bdb2072317c6408c73074a265c031829b02da061c61d80ef181e3eec5c880e1019a312c153827081df013462f80471876177c2e980771f020c7c5ed9039190231cc1d2862b132e018c14d816d030e039c06683ad189503367c182531e69013603b8091004218a4315804d0316008c0668b5701de058c15580d882c701dc0268fbb019a2e2c7d3819f175e01040b686c300c631540238c6b0c5218ac048818b005e06340468627186a0bdc0b186cf188d058e14c80e11f0609ec3d941518c4a18ac47688eb070623d2066c077009a0594339404d811a01dc0b685df0ba63e04023831f0cfa01343618c0918d6315403181bf019a30d4814823b0fce311c611827907fa3f42066c3b102da1b0c0df8063011a061c314862b05ee0a644da8997088a3f4413b825316e6311a026c077008e19f4046816d0bbe174c7c0831f030e415c222804d205208ec3f381511ef6072c3f3816d0bbe174c7c0831f030e03d407e8163019a301c5fe8b9d074a0bd437340cd8396018c07383ab019a3dfc17a89e31889058e0e58c0318a630745d382f50c4505460468f810e121a02026c0770bbe174c7c08047063e19f40268446819b18ac07383ab1efe03344cb867f04a61dfc5d1869108bd01367c0816d030e062402680910c5e18b42e586290bbe176c3158fa7031600bc07e81bb05d202b4110847b0ad1011e03b8f810042011c5b18c8118be2f6c11e823f0d8e018c61d8c2705fe079c11386bf0e9219e40a88fbb1f4e2e440c6808701c209fc021809c82a301dc023802116c608f461d823f184e079c64086c71f022f6c03182ff044e1adc3c586cd0bbe174c1928c5f02da061c3158c0f01ce0eac4cb82af04a609dc5b98c4a808f19f411e823f02c63e040a8867d02da111c3618c351812) (ReplayFast.packedGroup 6 0x31bc7b041a58046005c0d2904906de04d284bc0391e5a027a59dc1951675394684b8e510326365284bc195031e362a84ac5eb0c6d424e01d80f7035e1d7a835c61320d54246011818520b63de21c0c49309621c9c7ab900709f2063c22181db07020d32334c0690c4a18a429c8668a11f41f4846c64d0ca2206a845c2ff1f9533268448cc9195a06446635089a11232cc0c98ceea11306540c78cb0a10f080c2b24b3b813e2cec08a4c89867632225e5c013000a2f2a842c5430abd2f3e1db8bcea10723e416e508198e6328a83fc22d1f3605027b0c62901a23d84246507da0de41f44308651104141f6324864b1011329e1bc8ca6a0f70dbc31b4f1986ee3c6283cc51b0c6d41d67e68654a0df0d147ae506b80de01b4834c5490b1123d62ff88f5098d2f6e0e08bdaa0cf0a64386506585321dfa330c6610fd5418e2f085e503fd418613a826f059a417e1b883669f5307041d38fa891e3141c7bc46a1869209ec35081730006003c47846a18d421a7c36486770ee2001404e505d815e02cc82dc3731e314166279817891e30a5c4785057838a03ec0a05055879e179a829c3ef00ae15b2824c1a5190141162f390438b3e0f3c22c50418eaa165a81fc7550e792b4e3a386d68e7315142a38ad283331ce40cc5039893240d630b85e6a0630f64816c5450abd40a60a2861709ca40a27a6c5bd0b7e3d32815c3371c4540a6250850d07f6136a813c3d70b22157a812c5490ad1408e2c685430abe119480fc7250ead319e36d874d18ce0b7a80cc545202b1d3c806c7470b2d0f9e1bc80ad051d0f761ee83e70069402e68e8ea1083e3a8a802c54520031584639cc730eb13ffe047809304360a427fdc0830495211e04a80930baa169a41fc6091a7920ee41d883f0a52211a757c6071a7938fe7718e3f05ee3aba7fcc6e71fef1cbc2584ff18ac23fbe3a486dc9fd30ae416f4e999b8209f474c4fe78a8a15827f2c4410b2d3f8e2a282530b313f8622084f69fbb025404885171f8d3f5e36f872f192d3f3e2a28253088216727e6c6e10e613f260478093051d3f1e24d85129f8b14943224fbd90be192443647dd8fba00a40a484e71f593eae12983530b323e9e3aa86f29b0f1d242af47dd9f4e361c32687dc97c712045f14fa3892630b43784f9f812a02446eac4a10a6614526c3cfab1f7a03541cd8fab1f4e00a40a480950122361c7e284a1099e14526c8cd911f45361e0b7808f0122361c06781e31c9a06540a68dd49b233e7c6f181931b213f1632788069f473e8c7264fbd8c9e1e727ddc64d10193ece04a80910942144a3eec80d06fe1f727d6c81f0ca2217a7d5c08f012205340a981b09f4f00a40a484e70fdb1fc432687ec9f4737540ca8d869f3f063c0c88d709f2f3e5c09c4f9d80aa02ca0fdc1fb03fa179a7c7c5e703fa0daa7c1cc7b06f202c27c0c4591f1a14646424f65811a120c38a4f4781c2039c6594f4586c2060a7a1c4a118713cf62a285629e773c8406c809106d52f1e5e3840687970f2c2bf84129e6f13cc22448f184f602744788bd29e6b161c11b4f33838a03ec0b94f2d8f6619d2792cfbf01393c8604982a501b13c7607b80fb1ac53c5e0848f78993b018c64e4f1584f607ac5e94f0f80b600d2786c0a7051d09c614b82af04e22f4a783c1030291399e26684169c470b141bb82e899570d84152839a8d6f0d8435b4ca78a4202b40dd434386860ba2651c5430ac1325e24884b299271c743a74c8f8a863fea646c12305d132263058d3c990b12842874c8181fa060a63fc2a507410fee1e3841287e30fc400f83fa98f703b40594c778baa15aa639c6e105b931ae39e872308d1319e2e1855e98c70b1c1b545c18d121d442af85c10961317e24d84c086a30e0c1a84c5b84360bb262ac21705d5314e0a28c4f8c2e136a626c72b096d0f0e2f0856b0ad2016c1e183f298970b141754c4987d215b2623cf670ca9311630b8145063d310628c84530a1930f628d8c3898771d1c38f4c3982fe143a61ac54f006930be044808d17f2124c39d8c2d8e5612ca615c12f0981309e2a7854d0069308e24d850c98430dc431b4c1d82620bb260bc1110335304e1ab8636981f0d4c604d0070d49301e803835298071c8c39e4c0185760d4a5ffc1ef04dd2ff60eb819897f71bd439f8bf890af15142ce481390ae19444094bf9892613ea386c0650e1a3fac7c58bf59fda002c3f546fd811e1bf25f9c5190a252fc61df842d08212fbe83a857a97d70154058439186920e425f2cbeb038a2f925f5cbeb1c3e07347334beb8396071c0e78e2297cb07240e38e3e97c70eec2108bca97c303cc06c4bdd9f8619c25edc29b07560e225ecc03f01ca108c03a4bcf807e107c5e5c409178f1c1403a4bc38206060a5dfc5070cf92ef617a8138975f0eac0e08444974f072c17f81389747133c0a44ba183063e94085850c8833156420c4b9d8afe160c2f34b9b8a3e18da5ccc3cb0792179a5cac08b053e3eb25c7c37705cd01ee045829f069201ea5c5c42f082d2e16217841096fb1d4c5bbc73b09ed2dce16282e696d73efc04f4b678a9615a25afc39f07420dcc5af416385e6058a5b1c0dd007201ca5afc2cd06d52d6e1bc829096af0edc2034b5389a205225a7c06b088d2d2e0ee809f1ffa1ac25a2c78b07ed2d0626a8416967b152c2d34b3b8d16)) (q (ReplayFast.packedGroup 6 0x108c34c867505b2372234cc0e300761eca24bc0d700de01ac6e18e411cd20b6407b88e30cea3bdc7e98ba68887043c20d806f00d617ac318879317ae322c5c681bb01ee065459d83d90f450ef6068841b091a01bc23d847d1f42322c2118c9e85fb034420d848d002a01bc0cf806d05fa367423d8eb108463ad217ec06b00de01b471780f701a2123423080e300760b6459d8675095a3f4c3af84c320fa13ba144c289083603442468461002a067c071803b00de0bf4211834b1b910bf6144841b01a212342308015033e038c01d806f00da0bf46ce834b9e5a0b6217ec289083603442468461002a067c071803b00de01cc3328667009a3ff416c834b1b8611b417e434b80de0d2c1a3835b0886362a1a5c0d700da01a434c824485fb038c01d806f00d6017c03986650cce3f0c7db8ffd05b235fc6e38da901ee1d7c22f829d19c23fcc17e8f65092e0ef447a42898c66034420d848d002a067c071803b00de01a431680d700da01ac02f8017004a11ec238884900e619943338fc3009a3edc7c98ca7051202bc82e8377035209b411085690a8232f47208eb11cd23b5c7808ec501ee1d7c14c8f3306963d947f98115092223d265ec03b00de01b4035805f08463ad47248f031d9203dc6694ca780da01a4122484981a2063400b80af031e038c01d806f00da01ac02f8023050e0a241b881831cd6395472e8e691cb238841dc904b01ee3384333401580d201bc0358ce7033e350442481671a1a06fc07b813b0d2a1b54797868f083601a40378d0d01a2123400a8ca70082012465e847b1a9d329e2308ffd00d201bc16c8ca71979334e1dc8ce0994f034400b80af04ee01b403780691a4634dc14c80e705610b660ca8cd2802b11847c98ffd00d201bc0358ce71a1a03dc0368d23021e035c02f8017004a06346538cd7197a11ec2388d4f1aae01241dc811319c2023400a82d91a5a079c1378d1716ce0882670c08b03d6195a66bc04119a7037c04f4cd18d161a725a5c1951695333e0208cc781be2cea428c5e109812126034806f1a8221241a2908c9093067c034806f1a82043c42488511ab6164483548498836034424684c3068a13bc334c51d07d213042f08568833f19a40cf806f00d2212469f8d40909319a40378069109205846684849833e19a44244cc599ca213620e8cec90932124034841d02c2333a424c06902c2335a419c2ff0eb519a641984230cd221240b0806f1c3121260cf806f1de1028613f80a0906701bc0cf86691dce058470747bf80d6390a334c421083e067c0378ef102c2384a0cfc19f0c47106c0d2c0d10919067e0cf816100d20694334806b0c46131466284211ba5188e33481a5033e188c2108623090a01b4035805f1bee374c23681cd1c36023484c8dfc8c4701a4230848500da01ac02f8023198a332c23c846d08f6334c1dd8cd70aea1da43838717089213c42798cc7097a06140b381ba897f094c78444bd80463de4123c3730309069620d806f00d218b40cf87930cd21494068806b091a11e423681611ba238540e68483034a12e428684bd048e212225ec41b0cd214940cf806f00d6034424681611ba207342368e15090606943c984790972143427584bd0c9a213225ec06f00d218b4123c4f3212237620d2c06f01a212340b0847b1aea0d14034806f19a2021c0358dd100da37d402f84ef098642646fd419f88361e4c1e9866900de01a401380170c4612f425f83f307ee11b40cf8e01048e069431b424780d201bc776852500da398428884f31066091c1008217096e1efc666c7310dc20b8a0cfc41b097e01a43348e05199a01a4013801707e611b46a1847b08c235141dd806900d633840e6806d1a3a121402f80230aea1da43838717089213c42798cf7030a067c6998f4720cd381633484850836009c00b84bf07e611b4036806b00be10847798e391d5202340e684c521323b3a25fc06900de12fc6668e010842381225ec41b004e005c25e847907e5426607282990e2a3274332800300e541ae1a2885a9f4301bc034862d0c6d3d867d0804690ab07ac3bf483d853a3fca41ac37103051e4e01380170bda17ac1fb4669a11e41f442d86691ec22154202858f0be620f430f87830d121e4c20f84e110691e4e8478f6110aa41f442d858f0f2601a40b08d44906b12dc41a4f618f26423c334906b20fa01a47b081611a7f351420e8d3e9ec3216c20d806902c212fc6a28f6109dd41ae83e841b00de009c00b81611de212fc277906b07ed19a684c87930cd201bc0b08ef0a137193c42d50998f2601bc03481611a813d862c7909a8cd341f43c9841b00de01a47b0816109de05743348d409ec312fc3c94e178db23fa23c9d08f0f2601bc70b8e1920fa216c2c7859110aa21442d7906b0a751e4e847841b01a201b40359099083e10847098e051bee374c3c9848d08da11ec70d8d7b090200e406e8dfd05323d8284cd07d213201a40368ccb211e216c66b85752137164442a906b10a142660348cd5211e20f429d84050b5e2152824c5490ad53c662f78f1894770a8451d4f619ec2059c6f44f6180be06fc7e04ef19ec2108c20f8ef09ec33b9c2108eea9c6b00342074669898619a4068806f00d638d473f848d01c63d8473080fb0ebe3cbc3358073007200fc6d9847b1dcd3d86068848d00de31bc0d2909100de) (ReplayFast.packedGroup 6 0x38aa0cfc2550042005420d819f083e10841438623053a01ac03485cb0c6d0a7603584791c85067e20d80d1091a067c010806b00d20a74657819503a2095408784970a4206ea14ec021002a01a4035841b0f46331212ac021002a01ac0348255083e213212ac7b302ce01ac0348021002a067c20d80d701a201b402f8025057a337466d825519ca12343d1846108da32bc6748041032a12041dd82d90ce201343818449089613c42ca84bd19b203e40de877b02e60a741a3827519bd0af6210806b02ce1efc715841b00d61e8c068848d08c2108401d80e30696360a143c06b0f262f5212ac0d700d601a4012808b010e022466f8caf19b20a1c1ad826c844b147426041b38b9e172426d41af892612c2089c0411695027e1008564804300540cf87b3004206bc0d9841b02ce027c013801707ee1384089822507ea118407b806900be1e8c65f8cb3011a12041dd81bf1972039c14c865f07fe0952112c06d00d21e8c65a4113802e106c01383f508c20fdc25680f700da01a40208113198e340a089c097002e106c01383f508c201a402f82251a1e12041dd81131a0e3d1c42481cd0396344468481a58c8614ea089c2991a0d027e200841b07a6059c0d2846107d2010404380f700da01a402f809f1a06346c69281bf032a037c16c848107762cec33a86710cee1a2c7e98659009a1c0c38a86b502260a2415e8449052e0e0204fc041012e03dc20d806900be08946838d0f1e8e0a6424083bb109207140e58cef1a1241f427784c3013e1c1c20785751a25027e034805f00463ff4670809f1a0a06347a2484980be08940208097010e03dc03480231f96095417f8ffd19c2342404f8d05031a3d1484442258082021c07b81bf01be089416c440182ce03dc20d806d00d2017c3d181a5197e32cc65a8461011a12041dd81bf1972039c14c865f04aa130c1ffc4c50e2e330422484f10a6906ce0d7841b0365089633a8ffd1fa6095409d80cb07fe089217ec509030906ce23681a4835f00843d98167033e03dc00a841b01a201b4034805f05fa06cc0d781bf091a118423884011a4234d465d829901ce065466b8ffd04a9100620d80d1091a11c423081bf01ee01a402f83b70092107420080cb017e09547fe82d919851006068848d08e201a466180d1091a1184036806900be089469442c189b613ba0d9c01500420bf43d98167033e03dc036806900be06cc1608481080234846858d351a8e0a640df80e721151006034841d1a2610740348d3b083a01b40348d2901ce06fc07b806900be0a647e582ff1a990b060348d51083a357a0d9c7b30802035c0d98849058218cc068801706e24172424c6350836034423f848c8cbf06fc0738c9c836700543d984010042059c0cf841b01a201a40d9848d08fe18c429085192122422424b41b388360344246847d00d206cc31b440181ae3d8217ec069004e023417e8c990cbd0bf620082fd011a01a4311847d08e22d8431b4401810e01a465d841d19850bf604480870116035c0348023004a0bf46588cb706b609b41bc818285fb022404680d100d2005c17e8f8308e233f212ac68f04aa40ba1dec2f119550b0619c839a84ab100409d41b396d210745ac41af80d2342c20e8d1280431ecc0b380150836107c2108021035e1e8c74741af8042005421087b302ce01b473880210f66059c00a819f035e03740728d8e835f106c0d2846102ce06bc2108e7c835f10840d982990cda1b541588d9704ee03dc0d986651f862e9c3338ffd084200ec012809f04f6064c7298e8b0d6e39d2010c0150842107c0cf841b01a20084246846108f211f40d74021802a108420f819f00be0954424802108361e8c76c40218836034424684610842107c01081af81c637140ca90968043038c01d81af08360344246846d0f26118402f8421004203dc144845f0ebe2e9c83e82f109860ffc20084ef044a12e46e685350a2618dc1de8dc084ab0054210841f033e106c0df80e3007603dc068806d00be123423088e317ae11b45fa8da11d6e0b6459d8481077619d433886771fa6196402687030e2a1ad4144845f0582112c224825507012fd6043808d1b3d2f5e0368eb291c70344246806d08f63aca424c1bf01c603dc0d982990cca40447e18fb70ebe10142008bf4906b11841f947b380d201b412442258082021c07b81bf05b2037c33a86711fa6196438a822502711e8e068847b09190a260e684c50275005603780150f463bc400a819f00de1e8c144803b08360344246846108f636cc06e80730cce3ff404f818d1e551e8e0b382888f3f108c645428980de0a2473c819f00de01ac1448e2901ee01b47378015004606cc14c8665203a3f0c5d38e870f3e06343d18d951ca23d140c18e73068e3c523d1c19f002a0a24037879f031a01b473781b30cda1b5414c80e501a2005c7c480ae8f3f01bc0358e2901ee01b473781b30cce3e4c7fe80e50076106c08a84ad0f3e3a342118e928f3f01bc013801707e6118423d809f1b291a660718072892f423c3cf4443a13620221dec0d706ae0e6a17ec0d10046005c0d48835015d0a2614481bf002a067c035806f01c600ec20d80d1091a118472484231c8201cc23d86671afe3ff416c4289802a067c071803b083603440378023091a118414482fd077a110c7d085210a3211e40c28e51092e)))) (q (q (q (ReplayFast.packedGroup 6 0x280404a8397072a3514035806f211a0a3c26d80970f92426c407881b0f32205c3e987fb0ffe151460b82b90bee124435586e68f931edc32787c88f671ecc3224d4795023c1453a4d459e1a0362411c6510c92208a604cc1718121efa617c111185d30863158c209a87189430785e69a833c145394d3782f606e2615c11b0d352bce2958af281af14741f58c2a802f005c06b8cef06f2148431586370b9234dc29083791a7f18ac31b8d2d8bd2166a239cf5b06a5035e67784731196035c5d6c621196d11ce1268d2d175a11ca349d0030c961a4a239c79708e6166e2cd8d3b8c9a193c669c6471515166e2cd864b0ca22c9a2cdca9f0c922a22239c3710c5610f4500847309ce166c3258651161e233c249811109661cb43aa88570b3a30042a085688b372b942488cd3114e166c7a84cd38c9222c4540811119a5166e39687550b352eb6126843d01ae16bc69b85f10c1e184469d864d0c9e26dc5358a87150a0ae42488547175934ee6998cdb0ca22c3458f89eb0926151c15c8bac99b729fc54b8a8914e626fc2498cda9a6f0dc412f8d070c8a0d7469ac4891e7534ce54d8651164534b655b80d71a47348c694c64d0c9e255a691c9870ca2257a4aec9930c9e257268bc0311f19343e197832b1371342608782de9a0f009c7c64d0581e606da681c72f0ead33be1538cee99fb0f3c1e0856899ef07f40f7856a99df09d40198f8c99db0f4c2b44ce7863e3386081818499b73c1415c85471ea9335e3c186d90d120b7c2e284b299a73c147ac8c96999b084c2b74c2d985a1d9a663c213052533162f4862b0bce417c30583a099871b6c17140d78bd23e341e683cf01ad32f601a82d5181f12942f34b2589262fe47ac84b095f714bc57d49858c8e22c22eec4a5028e313a06bc6050c56179c1ae8644808b11bc5004017802e011428c85dc808b02542278985015a0de40be8b25008a035a600cc010c96194458e4c01952619245414a13942619245044b2583de0a4a4c2c51902fe17762ee850e9197232c325865115d1232e52e864914cd005e00b88cb0a32143c2f085d7190a26145924bad8ea61d9c2ce4b25906e113c243841120e12b9653a864914d52ade5d689890c96255a4c2c5190a1e175c465898494570f647a049858c8a0a9413a802509123c823cbc7970dcb192c37240d784ea035c01a47978f2e2a1a4a5c95d0ca22612465c51910c3143c2e7862918411e9e1948fe88f2f192454e42f986563fa2141c3ed043a15b202fc7530ecd005e00b85190c52017c17c85eb0c6e0a0c236856e85f302543cb8c0f087a252c65e846d049a05b45e1883710c21e9c17c8487119628ac58e8647163528ae2a2859d0eda1bdc6008a2f0c8e28b2465cae511962c9458c8a2b156e2a1c08883d90706381a65ec0950f2e303c4a586451977183c65cc48709dd32de573864f14b932ce1ec90311e82163457d4c399572193c5214b9f8c9e2a1a4a5c0950f2e303c1b186290a162e7c30389a090c3252c4c189850a8a16743b686f706a60adc15f8941064a18443058c3880bf1464314837106c218dc2e4864504c606041b8801708e2113c04a805f0bd22182653c3d91e79323608884b71ebe065a5dacccd096d2e260eb81968c4319443268a64802f005c41b84710a3218a42438b890b9218dc141862109de183c32886490c9a2a7a5d9c647152518863108242975b194432489609713142c3148bad0c662e225d6c29303de2dea5cfc5e9171307ec5bdc2a704e920de0fa82a304e91f366ef83a51bc51e9e00d81828f2f034c13a802f03050d8e302864485f303f409a401788e214642278629012a09dc1b8818106c60d8413186370b92191400b805f806a01161088292802f17242f48461002e01ac0368135064a11b43e6883700de01b4034805f0bd22dec02281110f4e1e5c646832b002901165da8bad17622e7c5d98b35039e0114150848501ba0be25bdc06d00d62e245b68b7116f6044417f87968f9b1f3432387c8906f193441b4c8d80da01ac03487630f2e2d545a382ff167130e64c3864713112186430864710b5303e1528f45004603625fbc4b3064e171416f4bf58576303c0cd46a185361a825cac1c7172901ee0e3807a8227037c08942c385360b0a5f3c3d720450e460738fb8830f0a7c1c840a18532061a021c04301412f5e0e49058979717b481c4bbd83962ef23b8c29f0ee11dbe073876e8ed3019c3b4476380721d8a1c0c51707010b661bb8c8c8083010416c4bc785563cd25d3c51b1e85117e031845e85b7037416d4b4b811202345fb808b20ee2f9a59dc3751ffd23c6091902a8d7f168435f467f854619fa471c45b08b2126c1e084c0909b116c22c8033079a30e4139484982fe1f0e28785e506d51efe044808b18011ece2ec83648503080c140438182fe0e023d1c2cd06391e4e3e1877b8ca21ee2184c309000200345e346bb8a9615aa330c0e50ac919661158f9500e5188e163836f06cd02d607680b48b9709e412c4565979619822aac6430a7112f62998c84892f0f6c79e44019b8a355414ec03905390ffe08588f08703126c287435b8bce1e2c2aa803486970efc20842bd83ea1aea14ec0dd1e4a01ca143c10b0a163de212ac5090a71067e0f68236804340cc0bc401580d601a401087b3002a067c12a816719b50956210806b02ce) (ReplayFast.packedGroup 6 0x10f418185af101e1ce46e9872108ce21cc46088bf111a228445e887f0406151c440446786ba0c0c6e98721101e10f44388467123a2b044e98aeb14c6080c04d8e0f1161119e407843d10fa297c4818a4d1362080c04d82b908ce1b7416e832706563d74532487d901e10f443e888b0ca2246c101809b08ce1b744e888b185720ca416e489f85720ca410182dc9117151448988ef138d21f63288ae290e3374c39089510ca225ba390c35d06061ce440785af0e4221f443888b510ee236444a88d3115a0f6c101854305720ca4639856290e31ce421e8871115221bc45c889e90e310f440787390ca2222c2a28871116221d2445c739119121c62a28871111623be101888185720ca462682dc90fb1ce4424c87d0ca2220239cc51b109a17f2390c3030b5e0d7421e88490e721c84529890d151e2a541ed82030136150c472c469203e158a390c43d101e04443288b19159a0f6c492809b08d21c844f486db0f4d233e24788ce8e730d7418188490222203c21e88870e7223944778545135e240415c8203189a0b82472c43d11ca23be1ed88e70e5a12da473c72308c9239632885450c5610f448a82031a8a17a43028459079a0f3c2f38597056e1d9c46ec6db05c1233e1ab850e8e7310f418185af101e0d7442481110e72233c04d818d1ab611640198031003e088405b81351ace35ac13c8d6c919f24ac6af88dc8e731ce462688ce91c30c9c7ae48dd91de1e9c48448cf93961e9c52848878b5e362a424c5af087a21244b588e71316263c1ed809b0a8611a4390874d0e56157c2c5858d132625942718f4112ed212621e88490a8a221c1ed88cf013611a4806871e919f238432888e4910f253c32889689093256432889828f9311a4371d01f20590c0e4658da10bfa0c0c37188dd0c9622b2371cdd306ba36842fe83030dc61f2421e8849110e192c45488b98a8a22c61019015092d221e458887b8ca2233a424c8b90c96227a3e4c87b0c9621ba371c8870c9621f22fec51b06e62122181c3030f2d140e1e690548607374c18144ff926a19244934303956e04446d087c906ba10f46fa8919125e192456e86350a060da41b5837d056e17642f182cd1392026c27f8b1b13ca17f46fb82df0dba1b5c3aa86e31b9a0c0c58b82230b1127263248acf15ae27244e78545040617f436e86d70cba1d242488f3d158a0f642718aa095bb0d7455b892f123210f46fa8111031a32343258a51040621841ae862b15ba280422c8033003e0f3409a82210a1e37b41ab863b1bd5383e36e84678e46119a497c919087a2adc4978c8d813613fc600492f94ae19445684919887a0d746d08ab71bea044448c8c8d0c6a140c1b582b70bb224bc3258e058c92241a497c935125e0f6c6f18df7864e34f2646c35d156e10f46fa891902220634646864b12120f6c6fb4de39bc60b7a6fbc64b10c20d74315890f1402116400f83cd078204d42878e1106ae18ec7034c8d90c20d7448c8111031a18ac49a892f14020f6c4888459003e0f341e081350a1e05b41ab8e07075e323248cc9190c9624026fac64f0c8e37d452b809b152613fe10183db09fd37d6323901a9bc7268436f4ddf93e20ca45484dd399fa11626e6c5470b2d37262878dc58b9e18da4e7c9cf0c9227246e18914939f24644e78dc384060ae41704ad79596192456b4db38c2a1e8a6d0c35d1ab711640198799854e09ba285c05301610d761b880950a161e641ae8d5b08b2009c06c80ed051d36766aa8d978c9a193c4534d959fde0b826c7c1110ca22c7c4f58547065231347f44d8b822219343278d83936e2a146bfc2f91abf151c626d0410db9237e46f89858c9e26123acc7570eb21b843978c4d05c1356e0698459051e34ce00f80b0998b084c1454c4d8b8a12d25fbc0ed0161268639784b689ff125c80f846886bb142c1b884ff175a0d7446544ff8a161e641b8862b189a28041ae84ff0a0626843cb824d087a2adc60088570ece1cac6998bf7119e192c4534bf7887a093460088570ece1cac36d8111198a181c5fb8d3c998b044421e824d1802215c3b3874d0db6098c69f8cc50ce635344db8a4f1fd2356c24b4d4d8c961e9c4f64cc584be0b346624d3f879e156a699c6510c9222c452b811107b612da626cc67189a142c69f8799087a09342cd8d23101e19cc6998d550222357c3288b1f13d6151c15c83291a9a16726afca97137e151c15c859d0ece1b6c7f482e11ab70c9c10082429a6719343278a85114e26dc2a3811105f22b4c2ce4c4d849a142c3cc843d0b3616bc4078c4d18cf34cc5cfc64d173d31366918c671a8a31340888d55919a19444574c4d989a2a244f58b1b05720ca442b8d4d95a60b7a626c6511899351652a8651159d319e327864d1a462a0c45389b7150a293c42b83db02220cac2c58c670ecd237e46f864b115d31366268a9095bb29543258adc989b215c1ed8c4d0ecd26864d08d3f8a9215a444ec3c108b1218625481810a1d0d7631585e90c0a0d8c500835d09fe4112407c3950fff184432247c9878e11623ccc51b02fe2182285c3710a32005c4248477802e0dc423b80170a16341c3cc87c906e234fa3e9c8a907b222723e4c371012a0e5c6a2479986e20d942e88c2108ef11dc147450b86e218ac28c8a010b36005c28c8c210bd60dc42e883650b921f0c285816d0c56)) (q (ReplayFast.packedGroup 6 0x1edc52a890f0136080c47283d709d229223dbc0150f66151402287591a4610f43288927159e080c04d88e507ae13a455c47b38eb221d23d2c3390f8d1d660228d230c9e21f42cd864d0b5e203c4838a850eb226da181c2cd07260d92022c0150a2e17b461040178a2e126c02d8057098100563db8017060600542f4862b1f1a0f341e788cb0c0a01141b143558bd218ac166860b0bcd005e181801506aa166c3d98a650f760c0c40785af002a116c00b87a48f670c0c327865115cd198e166836c86ab198c181c303002a18ac3d985e90c0a0d8c7c6835508b5225615c90828f671ecc633489389262232444c88920592246248888d87b240c4444cff70ead221e1ed83569107124457b47b3802a1eec3d9487f87aa2c923d9c303002a18ac3db87b30bd218141b18f8d06ab0f341e780458bce0d5402247b3802a0c0c3db8d07012a1ecc30788bf0c8921d658d886f8ca22a423d9cd23002a0c0c3db8017101e16bc683843d1f1a00cc2d9826f0f6621fc2a285970ed61cfc441886f118a233478288c690df04446c7886f10ea2a5a441cd8b1b2d21fe43e887f165218044f847b386e61f5c3d985d11a6921fe43e8b1b0ca2336a43ec64d0c9e2a0a390c7230eaa125c390846890e341b458743038b3617a418187b70fae1ca2424c49307b212c23ebc62b20b51f4e02d83f68b830f6c2e047c7846a36ca23bc8e70e5a12c200bc477002e0f9a181c797002a0c0c3ddccfd1f190c0e3db87bb156e0444181864b0c9230042cd8907040621f4170887f0572182c4db43038f6e1eec55b848718020c0c439820310e20d5c1ec8a4a86070c0c48847bb831a005423b845a8f6f005422d47a58c9e240c52f8a6113621d66101858b05720cac840466392e2193c4a8435d8c9e19344834359849a215a1abc1110eb23cf2181c65112510be62af805f93421d5a00ac30306b2017c2d98095002a1fec839401586060d6417c805f0b66203c04a835706ba0ca4276801486bb02543eb907286af02541ab8329090e0056244801501b10d5e32789d485f3017c1ac83030b6602543dd907280bf0d6418185190b66223404a835d00be198c17c87a520e50be631585eb0c6e1edc407811106ae1f1c4de8a7105f22a6a3e3c1110c9e27e45838fd70f4d198e3e3907280bf146431585eb0c6e1edc446880f0b5e10f442487d30cc6228c455805f1111198e31585eb0c6e1edc40785af02220d5c437887514de2a5c17cc4910cc60be243ac2b90222151c30085970ece1b6c3a982f9092229ca437c9bb1366151c24889088fa7146431585eb0c6e1edc446880f0b5e10f443787d310e921de2a388c890eb193c46d8897118a017e2a386010572124402f486f8a32203c2d7843d11820d5e088862b0bd618dc1b18f5d06ae0c9c28785e10ad615a410083d31769212628c862b0bd618dc69187d386c60d5c28785e108da15a23dbc60f097a0d5c322435d860614641ac888d101e16bc1ae87b70fa6220c43b88d3115a236444a82030a8622c436e87490ac2163424388b28fa71464446880f087a212444885450b2e1d9c36d874d10ea21bc1018f3d090e1f4a43ac651110e21d2448c88d101e16bc31588d1112622a42a386010572193c2cb88d50ece0d8c50088cf0ea5221e10188b111211ede1ac8303101e16bc1ae843d0f6e04444438913122a243454a89bd0406150c30082b905c21b7436b87490cba328c248858d0b1629c452384e315352456088880f0a3218ac3288c6706c628041ab850f091e24544f44913951e194458c48878222146440785af0c56221c1b18a0106ae143c247891312322a344dc85470c020ae402fc05f0b2d244e088880f122624662a28908922704442d78913122b198c3d3491393de151c484cc2d0b2d23be15c88c98c021972443c1110b5e232447785450b2e1d9c36d8887121e370c4df48ef95222a346bf89b8919316bc460c64f1b1d1ede04a87b70f8e25741b188bf872e41ca3dbc5190b5e18ac04a8d2306c628041cb8357097a22fc3db9072917f194421e89830a8a165c3b3874d0e5632cc243896286b30d6446548258ade15ac1f68c34802b005441245fd85720b721acc30306ba0d6439483730a3205fc2fe850f0bca0d9c152826f11160094790487b8bc61d82404c2cd09ff18541904359812a18ac181851910c213fc2f5844f087a2adc2cd87970c6e044443d88c10c92202445f84a10c12321469e8359064e179c2a78549006a2a141f68dcd0ade1d9c1008cc2917f19242cd8ae5191212442fd89b709660ae439387310cba1b8445f48c190f6166c55b811109ce166c5728c890922325c4e087310e5e0ae430186e10dce22fe17088bd8a8222e6100856a90f7166c55b84e70c9619440888aff191212443318d4c89ff0c0c28c84ff111a1ca643d8729114d21ee325887a916b27ac44f8926911b18ac1b9817f1b91222e0528d0489ff1e5c1ae8303156e146469d8c0110e621c427f82030222166c43e82e1057222064e08649136d13fe315834709fe28047028f2890e3192c32889290406194432581111a9a1b743a48f3d07b221c243ec6dd0e923cf41ec887d0c92121c521487f9bee0b8a43ec6dd0dbe1d243978f3d192e0f6457284e3149521ce644859a90e3121c55d461d8c3a158239cc59120611c8613e885688cf0cec69e430386ba) (ReplayFast.packedGroup 6 0x22fc3d14ae995422dda568cb0f15a20d645744add961e24a42a289ed15fe23e44c44ad7958a297247cc2030572125430188f911612b3630182b911f12b1653b8359149d06de0dc815d036d2b0611b824495430ae43018752953b1c4c3ab4a959eaa3c12547c52114012a36087820105d929c652b8a81153a0d645334a618a8a1662426c17f06e6291c2f2836b0a762132529c62b1f1e22ca426c51b02fe21342884a478a7630f24e7c203200926f65fc89a1a07e165a255c0330955263e2c68ca292df147c0bf8fc692bb11042324925840617f2473ca51148a272454748b58eae1c4c214488986823d721acc44107b606bc592872d02da1d541ac836a90f72e6411442d587b622220d3c1a70b36069c16a876b11ce0dcc31587971196280428d868d092611dc22084ed10f605b4788873d0eaa2c941e9898f204a22d243dc373134217644724477949e192c56841a786e641bc23b82c70c5642544d081a712b920866a288178c9e293a401c87b1eb90b56473880311960b543b5880312de11dc32886490f2e21c452b89c909da292a401c2d520de11da3fdc5ff0feb12447fc42d591ce1fd446587f5148e1944324876b0f2e21c44108a5713920b5452547f58ca219343b588e70fea299430287fb13791fd63fa8a470ca219343b5908d18ce1db46a289c905aa29223fac37311ce1dac1638a47134205b44e789630ca218144de8817100624943fa4a4786e60b1c0bf89a0937b0dcc16389a102f6258c31582d5137924962208b2507a615a483e892493df128c6a142d586e60b1c4b189cf124a0b542b4856b02f6404a4f4c4a30bcd274e3b082e693a33d5c27c49cf825a087c17649bd8bd628040d383c305da179c2a6820c81d703ac02a81b892df18ac1b98477122b146c50048e5868a34f2469c5d91a79231e1b58c7f06cd21ee0b3904c8c170e54305447788ee146c472485b87aa3d0223bcd2308ee206e3b684d38c9a193c53b44778ed611dc469859b09a6206c32888e706e618846a28c67211a26fc40f849305aa110415c816d10b60f4c592485ba04a231c3008a969037166c26989eb0572216c42f88e706e6245416a816d02f626f439d86db05ba080440d856b0a9e0f7216ac9a110f60b4c16a83dc91a7166c63384d30ed6273c249864f0c9a0dcc4db88d3149e0ae42fb844112dd134e1b985eb09a5273e327864d11ce29724b7c8c707a625ba463c87b0ad205b42a08f551e2121de7e284f888ef348c3b589cf10ee19343b688c7092619443268c67088211dc52448c78c9a351243bc9cf0ed6231c47389d113d62b3c55c896b161a2c8c15c83d50b3606bc39385af10ee2c7a4e8c64f14ee193c52789b705720cac3278c67088225bc1ea8a4292df0dcc0d78b250e6205b4370896f11720b724e7c8e70c42239c65b49cb8f06187a4e4c493139111de1ea847693930f5422084768e471c8c39649c7892613e24decacf12d62c347888b2281d706d40dc80eb0165231e1b985eb0b36134e48688c70c220b34315880f0d7e14d426985e6934325bc3b0856a932308642b7498f95a20f5455d49258a9e1534492498b8a662e9a4c0c3e10ad925ee19789b09283255c196894092ef153c104856c81df03bc1c4496f8bc6153c459496b961a124c5734969896a2b9a49dc97112a20cb449d496591a62452133c91d06c9009601281ff04ce03624b1c091005622ca4aec21705d924d649a89810a4e25ea49ac52b0a5225ca497c36706d2024c48e492b8122024c1b444998932350a492c373123a00d40bd88b2923b0b4c16a80349237024404781b892333e3423f491593d60ca454449138bea17dc4ec490d859a0e5430888bf064924262f5862b05a6153c2f348e78a3e23961b985eb11bb18ac31b48d9891e171468484c090f715a443d856e91a70cac19789b691a310442c4476b8bd61f5a305c60b059a0dcc1b282bd0ed5233e166839506cd232612688c7859a0e541b240458782117200ac045002a13ac63348c18a522bca022c01509d6011245ac64b1b9a2a123b5c33d0f450116022876b08b51eee45a8a888ed7348c02280150ed612747c6476d961a194453f476b808a1db400a859b0a3a1eec21e880f10ea151478f84c1021e165c27087670ed61b6c39f88c1118e19446a048c795121e9c4f548c193c21e9c53f476d8eda348a45fc2bd06c922ce1b58367054a09ba456c51f024a13023dbcf571a8d1db6022845b002a14743b685450bda166c2d7880f1842193c3268a85120e26dc2c5820305720cac800476d808a1db23d9c52f15f11db63dd887c8d533c4c30f4045808a374c3d98045002a126c28b850f02da0e0421e83e909824094087876d12be22144c88547130e2e2482086a88edb00543d98045070210f43db876d1153194446647b78a2e0fa424d84c1021e409428785ed152e151c2cd87b7101e17544df859718920ae43b3820111b91db628b83e909361304087850f02da10f43289025103622a43b3876d0db61ab417183b5032d22a66e68b1e903708042b747c78a9e08242b547b3808a005428b849b087a1ecc1f484c1021e40943278d230c9a166c4078d828f6f18ac60986448f67374c022475994ae026c48840458eb201143db881b0f651ede328885b0f6702542cd85b320e5011600a83810eb2355400a87b30a8a01143ac8d23087a))) (q (q (ReplayFast.packedGroup 6 0xba252fc3c10069295e07b813a94a30a9413a4993932623a2523cc99008d274e1bb89d2948b0ab42dc4a3d858a40d2501c51b095205f44f2c4590a25220e0d3888315c1274e106897b023a0ba24ccc3831331273e08385e6932725341298992937b185c60749b18b4e16b4136499f823a00d24bdc2c9059600d24b1c2cf12c51e4602a879092d3034c2dc48038942200a4b1c2d10069244e7bb80469223019484c490d8c2e129416885e69207185c7b8431b828a0c6a473c12305dd238662984ee91bb0e0c1c2899e919323241d283b11d11232676983a71cf50c2603383088203280c1c389b081ff03fc08085e690af189c31b41e183c20362410c52108fd200e28d850c80f707ac03d47c38952143a3b5c37904ca1dac0bf851b0f860da4156864316bd1dae3b5854b04ca169c22b83c1042615b2391c97b0c320cac49d46e58a8a409a2cec24d0b391b760bf85128b3b10f42ce4641877e1052310c2b9139d137631182e68703124c2488a68836f0f6c0db41af947a06ba0dbc3d91545069e249849515bd009601281a7070206dc43e8b1a88ef40fc78843818c9a1884012c1b7004a319a0dcc6e505b90096391864f0c8206e4012854508ee0e0416685d1056e06dc4b289070fae080c41082dd10061b743a4902709ba30e2391c477036e06e41c082c7130e1c8c01241b98372009223bc477036e319a3ddc2031b2a3cf223bc64d004a138423b472187ae351223bc0250a8a0e0416685d1056e06dc3288a73137e1f5c6a281b908ee1db20dcc3810bca147c1b9817f0a26049428f84c1037211d4471464187020b1c4644381836e319c01283810e4219040db85450f76193c483820309c2200e3278a7711ba29ac24a88028f7700941c087210c8206dc391c4e1161a151457e88dd092a1c8a1c0c38110ae14cc2f68373093605fc42b8a530c2e1eea390c025036e1c8469148c787be1302320c64d0c811eee1b9817f118d190601284e10c8213c40db87bb11bb07f42cd47bb836e1eec3208c67119200942f681b70a8a19443eb8a73137e351415c8476919306dc6914895872a184445f488b94fe0ca44f04641804a147c0db859b0eda05fc25e864090af05fc320c37306ce17b424d8381148e190452947bb804a1c861b98131067e0ba2311c207042a00d2012c1b7004a166a24bc3db00be125a012c025034e21f40128621834e06dc43a43599f22328a012c6230c421eec31083590e42188c012898b036e0dcc633864f1a46151453b82030926200c48684cf101d200e4db89650bee22523ddc64f120d1c8631081b7196d188e012898b0c42183c0db8ae7161a25ac39081b71646151442f83730c46261c32285b30a4a3d3c0b684f90e761cf436d87550f7623242cc46238bde188c0b687d7137a2082390c621036e2c8c2a28025131625ac1ca89eb0e42261c3dd82b90dae197430085af163d1c8631081b716461514573802513162c3449383730bde1f5c410844107b6200c0b68bf90e761cf43a6872090070b1c4b58b2306d61d8412682ed0b3a043c3b3872b12d1188632681b7004a262c310876d0ca2124c54d8857111a200a42bc5af152e1634401c4e514911c0e38186708f6f19444874025836e0d640128c67196e348c2a287b712ca200c3278913120e29ac4db820309222252401cafd09221c8a3dbc373119e05fc0fe472393d62b343dd402586b206dc310908d18ce19343288d230a8a29cc248802514fe07f44df82b91542238439d84411efa35140b68722804b12441b9817f004a233c52a89bf07b60ae43018ff88e471f5c2e8852106e60dac1b3888b1e4118860db862083fb14d440740258fae17440bf851b06e6258c3b0836b11660af40fe888b00490d660db83730bde0b1c39187b718ce1f5c4108cb71006193c1ac8b0c909b0cfc16c4803958a2a1a259c7510d123f9c54684b28f6f1c8c16385ef036e0dcc310864d0ca21f5c53f8a9b06b22952391c3730a3617bc46e46e7887a215a305c60305721b9a23bc44111c106de2758477036e069c315837315062a3c5658c010c16279458c8ae310062c2422d84410e46260c19484ed156a0fc41ea87b68e4711dc0d38889180106de273865108ee069c53684eb034e194423b862b06e62a3c52f81b714f213b447341b7834e11dc3288a5f0c560dcc5478a5102fe146c27681b7148a025c1ea8f410e4611aa23bc4e708ed1ede1a28ee88dcb3fbc79e447789d61b9457587b706e641bc4268797119611dc34684930882240c16683589207151455b868d1206192c53589b70a5e2ba2481cadd15151b96163837313a6240c48888890dc92446481864b058e2bac3db8373122222245684903858e0dcc4e987b715d62a1c163837312062b5a51ecd031e79274e098834292230dcc481c17f13a51ede27587b688cb300c23248e18c06125454a47b78ca2192457588e11006240c8378a8114ae25843cb891113920f6c22085450406292c2b184e30f6e1d3a481c80315d619443248373058e2224538480395d60dcc0bf851b10062132470caeb0ca2232c5318a4d1206182c4d88af312a2080c15c8af714b628f447082dc947b110436e86d70e923d5c79e8f0507ae29642718a3c95ef232c1b9817f0a36200a579c88911952bae1b9862b151d274e163834113a52136273884c937b11044de48bf859a) (ReplayFast.packedGroup 6 0xb400c84c509e614c43a287431fd61c5c0c5c4070892106c20e846107ea34820bbc0950126169a04cc0990b5e03541d08c891f79056e0c881dc813316bc3168067012a023c042802d0032024c0488c631d5e0564523818b17ca056c66c8caf19be33ac67484f3090a0eec04c844908c2118c672843507e9026614f84f306921c6c38c80770d921a7c3428bd702ee0264007877082b73abc0ac8a47039615c40338095011e021404980910ed235746608cff1a6212041a4829f10721c1c7f58fb51fda3ccc06f81931a22056c66a4839812a35741dd8481005a0064204841b083a354c27583f68ed3072c2b88095005a00640498485098a1da4697829f1072103c20683b7083635441fb8fdd09be20ea41cc095011e32fc2428067010a3fac7f680e11a711da62b8808f01221da43838fb51072338c658834901f62f5a41cc7690e161bfc79784c5090a072c049809119e603ec279905710720e1c2984ce38ae21da47f584850396019c0428091053e353c7f680e119e9291e2b880950122352467c818b19c6353c6a5418b812a00b452380cf0122062c29c853b0a32138c2464d4f838a03ec262876919f71c2c797813a98c716bc7de4369812602441b8836890db024c048836f18c520e6049809119e6337c698865b8ed2196c5eb462d9072217c2d7862c90bf181c47248399f5a0d14745462d90da21943168095005a0064048885f19f6062c29c85191fba20c41fc883907b6353a67dc09119f602546ac8d570a56213c4218ead89421452745cf5d1a7a0354744c8470b710b5e019803105ad39f624a844115421d9c2cb48518a3a0fa44288c489cf700c4253818317e524be1b8892f04c6099a497c035030224ba59ec093012a2cf273ac375041e0a2a739c64d14d539c632689b69cd32cfc1d88b4c85b73efc16d49719cd225c2737c0f7039a04ea735c32b065e26ca734c3db12d9398672c8afc9cbb142429a4e598ca229ca72ac5c305b91c163828c8c9c9f3e442af4e4983ce0a643f54e439ffa01025f5c47b07e101e63828078927711ec5f547238e4624ec4ea832914c9390652b8bde923318c42f585cd0bda024c00c802d011e02540678fb30b4e0fdc48c848c9c7301443c74e318bd617b43c74e298ca22c7a711c9eb1c4319444df4e1f8ba218cc54087dc9c3708c4124422b953e14d2077c2a105fe03bc1154e1981460a4a70ac5ed06f22e6a709c4cd0cf10f361e685051f19283e00e8a0e9c23084c2b5495592aa00d2707c08304890abe157904a9857126c1668181185538162f686290a2e18da059c635051d012e02580b29bef3d042488f529beb0e1c15f834c9bdb12547f04deb8a3e13025b9c33516e5376604982a717c1373676f85751d3d37262f782e90c5e179a6e1c2a1045526ee54c8a0d070e26ea6d9c0dd00e9364e1eb855e9b1336240c9818f1b2536266c481951c9d36866ba8de7032237626c7c8650f6a080c3e5409d807202726c5c1fb04d9355e6ac84f31aad0abe82882ae9b073f4c5de4d7f8382387a6afc5750ac9351e00d8d469ab70afc1a74d4d811602246c2427183d209e4138425b9ada359c12d8d6a9a8f00c41fa4d4181160a5c13c8f7e856b0a5c15a4d359a6a3a8c17f8ede9a6b0bdc17a8eac9a131c342048d07801a340e009877e929f114c5f94939929e26bc1978938929f0cb4195894e99fb04447f44cf78556067a480c901122d31de1a0821718ed336e19f8cda99df25ec01a811905d1336e10b87c71e4615ac17583c500b2046401a4cc38262388a480c64f12012456314891498ef31dc69e4c0f8a8a1d243aa8c0f0ac12ff615f8bfd06fe1a94803834e996f14cc4014cb39eb613e2330c2990cc11bb603086ec959b00ec07c818f01c605d45668074993303c403480d8991b12041dd8406990b03e40de817493c707344f14c7f80822f7422f4c738876314e078848c989b03b423880b1003e115a61ec37d1f8930e6072807486cf05fc1b98366986b308401243e587ca15a2616c2f505e638c2609c4a10a66136a190c5e30baa0c8232ec2bb0cb9110e83e8442981f2984100824d0515300e0588292830f071c0c340a185ee0282410c0ad1041239e1bb88e68dbb146c36e4443a11a110a5dac62521292e9e2d18cee8087038402147c38a361f0a531c36f14c5095e0318fca819b095c06646af85321aba161c29b0d061b541614b77837e295a5afc6bd0cd601cc00287ea964b0ab41b14b1986ea083c1734b178ad21f1c1ee4b0f8222195257fc3750c6d2be602c83f295ef023c04a847e953f024404a8512864b0c7c11c832492ab258c4de4947928e27041958960927f24fc54f895495e7050c1904a9f865626d249fc32f065a24fa4fec5d70bb204321f6c3ed132126561298ec681d327f454f8329132902ce07480b295d315341f1856895c705940dd4add84a62cca350c0e10d4125064b2894095af15bc2b5854d07e5251e196832f128d1c8e391893a95a70fbc4c84ad18bc6175418f4acd9f6a199a2c2c5850bcd2b2e0b0815f04912b1624d849f1ef12ad62a7820b0ad52a5667b827493d300d40bd892e93a7185c4f4469b822e1a6a10fc21f13a52a3656985988f131b843c4861e950f0f8c24e84c095030244049836a94bf025452f47c382fa1f0a538c4a1206929b60c5851094d307bc1394a63858e)) (q (ReplayFast.packedGroup 6 0xe546588d6c8b0316042c24409806200a4011801b123a0d1c201829501ea00bc08384a9021612946b08f8d1ac635dc20485710b0e35d445c865b129235e245cd05f057a0db2204c2370b720e548308662880733646b4438f8c7e16842f3438b8b3e3e0212cc6391aca06fc17880db1ada0e2c6b783071ae209641d5838f0df6404411c8402871706fc17883b11fb206241c5877f02723cbc335904f081235ea3bfc1bf01ea000c78e8ce308891bae0fd82748813108c2108d731aea161c21542af81ce03943bf8d64826f32b46b883ab0536038c09b8d67007a0abc13b82791ad607d4340867304de35d42b885a317c635da201d04b1acd0e2681d8d6c826f074409b823902d50cc619885710ce6079e0f38d6a866310841dd80cb08121c3c33780bd209d096614d8d6c83cf0a5c6b641db83b6318c6b841db85ea05946b283a7037e10ec0ed8d6903ce0a8411386bd1e5e40dc09f838f0986131431c853b1af1076e17a81651aca0e9c1be8201026e0c9c6b681db0806178c0fc8ad105d623b449b8279040635ac4dc82a30d7609ba0edc0e705360bd41d38201037e09dc1468259049a1b4436686d31fa61ba437c86b50d8a0cc41c48bf503b5100e6bd82f5074e22e420189b9135a16443b783330dd61b4a201c0e705ea0e9c0df8235080635ac33f834717b640dc369876e8807019c13c8d4111fe100c4854bd3847a35ba59bcb37027d29c61a48178801f072c03182ff14e23fb48079017001e08b2538c009001641fa4e7c08b03d6419244cc1bf038235841898d70856b0c4c0a48105139d04f614b827911322f4a040c2a916de2db401781090102179c4de8613046d020607a8031005e024426182a900da2dbc5b68581046e0bc45388d6b027a1a5479786d50cd602042ee844701b635b415a8a6781e63592040c0910826036420d808101b6299a538c30f055207d41b082750b4229c44de8f7899d33ec47e1840d05e20c4c09f8d60881b1a043398d750ae228dc2064ce5801e1faa1c5c63905e20d1c1ca8d71074e0e2a671c18d0305337e0e0829b0e2933561d381c101160a7c21f8fa9206e063436583891ac60d1c0c14a2381160a7c7f647798d8e35aa282c157195a02fc065814500d62dbc5b686591aea12142408d791aee1de404a853b0a6a35a4308850506220aac2f38a2301b119661788b6f16da10bc5f88417082235cc2b88615173200fc18886591ad11de606480cb028a0bc466a8d7102a635940ac8d6f074e14ec31c838f0df6404480b877899bb10bc33c4cd9853235b266ac145090a332e0d28d78878f0f1c3484cc18f163c3a65fc06d16de2db482580731ace00dc0f6803f006a1e2c6b942b58ede35c432182b507620e841838d6e996b15d46bd4cb1853635c23bfc1651959004e03286850efe01dc009844c90ab022c42a4caf9ae63266236889c98c701a40788447185b02646bd4be5890235dc5adc09519312b062368d7294db01bc6bd80990b622f820a7c0bb039635840a78a67a09e32b2523ca3702ae32b251bc4211af528ce2238a238912410a50fc379014606ea505c0f1049527de308839506de16ac45f487590fa21d23dbc7b7124d26ee4dd8a3706fe27da4f9c9f315260dfc51949a5934a26e41c38a0a934b0e141c189a4934f26ec1c28383134d275e0cf824a934726dc1c38a0893432994457811112bd266626c85e690d3125427b44978406125a1fcc03303f215ac1fc486580aa38c2008c011080d211e1938c2d1c7d2106076847d091920ee1c18385134520e60848182905b0e144cc482793ae287c1bf8a669033288c4ef837f14e9205640a8a4b0ca22aea40ac64b0c92290a403c4e70a6d1fe601983f68fe7151c7f247ef864e09223eed04915811ebe09883770a3e246a3cec7af0f3a206440387f90fc61f461298095011e024c048809b1b563614220816f0fdd026604c87718c9e3eea3b4c51d07d22bda3a2c08f01262d6a27bc441134213da04cc0991f591d0e3148095012229b204cc02d013213b427384108e37211c69e434186823aba38cc23504911c1e19c824a8d93094c8038f08813302647d683451d5e03546448071005608dc124462d9ca2368204ccfad20de026459e80d50b72062e2a486070b12412411c8d3c8133062c04c43f586e20a3a0eec0d50735062e0ee88650316318c43341dd81aa41bc1a28d3d0c0e3a220c5c58d010620b207dc09301220e543314099813232247d64099813218b407d818b0aea21a432588148317035401582370126024468c8cf10b7205dc2f183a11a3e0db41a487e30fa20e143f940fb81f615d40c540fb81f6062e837886681f703540158237012233c407d8cdd031603e40a68cca831700a406a802b046e03ec66e814909861f741a3809119e2025469281dd0c86349c27981c90315077601480d5005608dc07d8cdd0292130c3ee886d00320da41108d1507ea13b46c740fb81aa00ac11b80951a4a12040478cb5012233c40498d190c72019c04280fb038a077469386431a3e0a7c1a486c9098614d427881790d3e10fc0708d1a8d93024467881c501f6025469283f5083633ec64643f5805a00641fa858d083a21944208d2109be0fda1fac82d09ce209a0c5c0951a4a0eec240809119e200b400c81790d3a1a8c7f58077031507760488cf1038a025469283bb0902) (ReplayFast.packedGroup 6 0xa40b88be501b203cc656875b1ac905c66b6813b1ae20abc0098d61038a02240828d75010203d480784c3098a332a09dc103020e35a40098d61004600a406c80f101e632b44198d6482070abc0838d69002635840e281051aea020407a8031055a0a9c6b88d6b05fe0d24081813b02f2121424084f11af235dc7c685b70a7105461578d6c820f041c1548949002635840e28089020a35d4031808101ea008c0148d7b01b2076c3328fc30e2a121432d86431af1041e0838d7a8277004c6b08089038a03d40408256820f04146ba80131ac2008c01482ab1292036407981db01e235943328d6d1f861b141788136820b06740838151195a06742b8810505e2004c6b0803105fe04ec6b880bb039a07146bc8d63195635ac41e8fb70cca413c20d8a18827735b40ce857f0b060204157813b0ae2054465688551ad6004c6b0810505fe35c40e482f10062006c0118029005e2dbc5b6839b195632f46b18411011205c20e4c2a51ada35ac157885482a304140098d610392004c6b081651aca06fc09d819d11da15c411982a51ada35a46b582af139d04ee09d8cad020a004c6b08151039335c417f82f517a635a20a8c13b195a008c01480f1088d04ee0e480bf019206742b880131ac2020407a8031209e106c20884c302763cbc0a841e791ee35c20e4c03101ea03240098d610cca3f0c09d84c31709067601889b8828302043398d6b01161bb2082c0131ac2020401881050822104c2618571028232b40b288ed1aca06fc1198b371ad105066b68031020a104426184130026358407a84cd1af207340a08f2f055e15c4040815196be041e2c38d68820b041c797866b086632b46b6842d020a35ca083c0131ac200c45b78b6d020e07340e28d791ac6042408584cd173a08a2083c0131ac203d409c410597b235ea081c69d202e07ac03dc2ff044d004e04080f500622dbc5b68103020a041c6b18089002601ec15682a7055635b46b88d6b1ad20abc1a4806502a206746ba86d31af20e2c6bb8bd709063eba0cec013055635a40ce82a71ad607ac0408cb50fd5067600982ab1ad201940818d63055a35c41538d6b069207ac6b682af00f6022404080f500621ae480b8ff51f6a3fb412e8179090216540e4415180260aac6b482a71ad607ac6b682af055a35c40818d63020e04140408b6f16da15c45ce8d75033a05443f541c989e23e346bb418782b235ba0b8c41b194101ee0818d63037a24da009c0290046036406d80131ae216046b480650206358c0448107020a02040188b6f16da061c0f38595060235dc0e4807b1332179c2d083a11ad60bc40a381eb0d8e1ae480b8ff50e2e3fb412e817105f501ee009807b1ae107265b68b6f020a041c0098d7103ce0c046bb8571173a07246ba43018b3e01ec2f341e7830e00a401180d9002635c4083810500622dbc5b68a450ae22e746ba81c91aee122422c41c98052008c06c80db0b0235a40818d63010212040f38a471a11061e014802301b2036c0098d710b0235a403281031ac602240838105010203d4018802f16de2db431c863f0c86179c6bc81c9030e35dc24184f3087e1a0c342869f0dfe3e2c03b8bd70a620d1c26182fb04ea35ac4d486c685f716542a8844d04520eec6ba41878b3e28da03dc63f062e0e82009c3890d3e25240818d63038e0df42c08d690112041c0828081005e2dbc5b6807b0ae22e746ba819d1ad623fc0c385950b4635e46bb848509e6004a0cec1c7010203d401881eb0692215441e817909021ae42788d771fea3e342ca825c830f23fc2d085b50bce184c29d407b8052008c06c83890d3e25240818d63038e0df42c08d69020e041407a8031005e266403d8d77137a23fc7c68d6b09e229c203dc03109b21b4c6ba89490206358c0448081038e16046b48065020a041c014802301b226643428077071240dc34f837d01ea00bc5b78b6d077601ec47f85b91ad618e431e8349172a061c2f38179071a0c0417d854109ea1d4c35383af033901ee0328b6f16da165422684f109ae179c2d0807a89af18f426b853c89b325240818d63011202040e385811ad201940188105020e00a401180d913321a1403b83890d3e0df407a802f16de2db46bc8be31aee13cc5eb83491ad623fc2d085950bce11341dd8d7509b208a25f1cd63137a28de7c684590a32143a4dec0650b2a168c03dc07b1ad526665b78b6d137a35e424284831aea35dc1c5c229071626624decb6f16da1b4c6ba89bd090235da4dec48908b2410c2d585e709ae14ea369c4d504510e2604089490052008c06c86d301e60e246b249b9885e104a4a4c0230052036c06c493782a63592485cd03081d23fe13a905f04dd16060a18b6d16de041c082802f0807160411b41e7837a299a040c29503ce00bc20180810b5208da32dc289027635e4261853a83b703c46568421209d020617880811aea100c06380bd01ea35b414d8d7106260c1c6b08d6f0cb632b411d81db1acd196e09c8f2f0cd60a7e51b904e8103100c32d82d1053e35c41898d610062161c11484a50102043214fc2d103ce100c0188b6f16da0a7c6b585870b4226f411448ed804600a407880d88cb7100c0178bc68b0b2f5c6bb440985a2040c18988b883cf0a54017840904ea079a204c029052a008c2018031003600bc5b78b6d123a10242c082370b72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b46b4829900d232b415780611af6026406c82a71ad6022c05f8fed10aa40442b88bd9085635ca05fc0071aea01bc6bd809901b20ab46b882a71ad601b46b480bf0382054420d8d650d8e3e540a740bf9ae2072c0e78d611af22d0426a85af0a75009e0038d7500de009c6bc84831aee10bc7ea85b107f5009e0138d61000e35d403484cd085e00845368416804f001c6ba80130a0a2d4a003c013017e03240138007098614140a440bf80da35a465a8069195a35b414c82af00d705046bd4007804e01ac05f8481000e35da05fcd6d00da35a414c82af020d001e0348cad1faa001c20d841f15821232003cd6d00da35a40348cad1af60a9c2ba8d6b107a1b047db870f0cca102c0038c38804f35b40368d69053201a465682af1ac202846b780270ae235ec0a084851af2059c01040279ac235b40368d69053201a46568d7b0aea108440986610eee1dcc6bb8d790042009c6b5883d1f6e19945ec80be82ab11b424640279bb2168c013882b090e11620a8c1cb1ac201b46b482f3030d01b6155806d1af6026406c414188421592066c2b51ae101a66b68d7b013201a407880d9055e05946b282ab054e0ab46b48d6b1ae20eac0a08d670486096c13880cd05fe05546b0414182ca35946bd809900d203c406c82ad1ae207041d582ab1ad20a9c6b581eb052a004c11f8d6f05e6058c11386af1ac61af40c69037026f04dc0c1413b8386359209bc34717b5040e6b5889905e235b41578013026e35c41d581410276040c185830d060a358465f877f1f2d040e6b681371ae2074417882af00c201c40098d6f020633520a0cd711ad602446b1866306921f8a09bc307026d04160e88071028204146b84141846a35b40a08813012608bc1188d6f113207440308071053604ec136827702d614147e84141812608bc1188d6f07620bc415781371ae20a6c09d826d04ee0e4436890110dd2413c199858f1af504ee44c82f1055e004c1a382cd17b61bec0c490111fb232fc18c8d60826f07440388105862605aa081c50502d502fe6b9846d086a1232040c1c31ec9008665680bf0192032c010806d1ad202046b888f705e23e62040c0bf019201b4011ca3b1ad100866168d65195a35b401180d9010235a40108d71020a09641788d65075632b401180c916de2db429d85390206130c30b84f109423c746b1813f0d1e1a547da81890daa05e436583471ad60c8c6c54105995a008c09b8d7a8207040c29d40219aca32b40408d690c8614ec010810384aa35dc24084cd1ae90086321853b0986008c05f80131e3a358c01083470ebe0e8c797830f062a19ac65f40818eb620cc17881e68043190c064853b0aaa130c27880210ebd008e15582ad1ad220cc6b8401396de2db401881051aea040c6b181090216004c24284811af235dc2848f8d0b3e179c31e82548027004c6b0808101ea008c014814102a204ec06c80f31aca197c6b6415182a205040b88d690026358404080f5055a0a9c6b88d6b03960bfc3d5414182a2004c6b084c3028235e40818d63004600a40ce81bf1aca2f84069853502fa078a0cec19d039235c40a08d7905e223da0cec1051aea05c40ce8d68839304146ba80131ac205c46b482ff033b067409d8cb5010205c43be8d68833b067404582a71ad506760b88d690026358403180811fda405c153877882e30aac0a08d791292040c6b181051aea004c6b080630102008c0148be11aca03640df80f1195a05c426185350a1235dc04687150cca076c6bd4171828235e40818d63020a35d40098d61010203d464e8309011a107c6bb8d730a123c7a0a0c1031ac6042c084802f16de2db40b88d6902820aa40ce82f1080506760b88d6902820aa40098d61039a04146ba84c50206358c0858109010203d40178b6f16da278c34b870f1292403c045808d001a35ac6bb840f06c215c441b82370b4a0c542f3414182a235c40828d7501ea004c6b0814113c63f4c0b88d69039a13140318081201e288c6b582a3027505060b88d69002635840e681051aea131404082f105ea35b46b782af047a08e40ce8cad1ace00f403a866f02821bb438785711c69067611e8d7b084232b20b8c1711ad904ee0818d63006200bc045808d1ad604ec6bb4171855e004c6b081cd020a35d42628081020f32d4083413b8b4609d40c08f8c820f1c34683840e820704146ba80131ac2018c0408089038a041c6b48d6d033a0abc2b881031af2131424286850e1e242a081c13b1ae200a4011819d020e004c0b689fd020a35d408184811aee28cc2c44103827635c432180291ada040c01182af002635840e2808902da018c04080f50062006c8178fb502e20bc41d18347123a05e408684f1094a14f209dc13b1ad906766b682af002635840e280810112018c0e486850e0240bc7fa81071ad2067417f8d7105e2040c47b8d79045235ac1d081071ad207ac0828d750026358426281c5010200c431c853109e213cc6bb8f8d0b2a265a114c1051aea004c6b08d6d0206067417881071ad20bfc6b888f71af21314014802301b20abc0e280810112018c0e486850e0240bc7da80f5006208a431c853109e213cc6bb85a31f1908a64b483a30b460d1c2c241c9802635840838d69033a0bfc6b882f11ada040c0828d75090a1e346bc419d9ada040c0838d69020a35d40098d610046) (ReplayFast.packedGroup 6 0x18cc29984bd074214345e19043189e121c1e543fd9a8e0e221e4c93912da295419489cc877b0aac11b43af896e3f3411343a39f9a0b821d0c4a1097a20e46a14391934a27ca1c6c38303410e2e2ec85d10bbe179437543898306144a036c52700d90d2e08d81290069056e0de815a869306f4566413f837e04fa19bc44f1cf50cce072904e8663071c35042b58b9a0ad2191c51d118d0c6601c8db2862f063c64243158a2e308a189c0871a990c3e076893a861b0dcc4f4430b9a1e377a184c5ef14790c161df83c909810c065548ab30a562aba17ec93f111625fa17dc0571ed1056e06f815a813b09ec04e42f58a123e32178c42f09190ad62ea85e30bb6053a11fc5430b1608fa157c14302d50aa654e84248547146c61a429f9b260f5c45a42718c0e41a411c9048847f08fc7a0425d86f2280212dc2b70ee9096611f8a2a84af0c7418f8ce11171095630888cf059a0e5467342478556092211fcd870e5907d60fa867306c908f608884b68467016c3fc822081d3251c074422985260a341b88b7a844f0aec17041f5855208da0f5c44108ee165a0f4c2bf0ee9079e29985192051078e10181df8ea21b6472a856083b710e41f841cf933619120e4c37f070e292a0cec4831e6d062606781e2830f16647d3834c82f30f5c2c686e308d505c6613821b0ad9058e07e818482a313ac2cd414f973210520a0c8dd136504f64a08965130d04ee01982a704d904de19f88e6823b2c5c3e38c2707ba2642083c5ad01b104161ba897b05d9040e1ed855e81b70fac11240d3858a0cdc09382ea81a30b1419b8902819b0dd462d40cb86ea083c5b940c7848e0d92001c0031b62366413c8dae817f018c0338dd080f72bd42958b0a80df021c14b827b1fbd01b622084651bd901ae0889075096d01a61ba82cb023a316a01ec6290a3217bc57f403786ee3072013c2531be9008e01a8f0b07be37aa010c47f002703b4057400d86e618ac2f68b9a800f084c824400585fe117c7cd8dc28007000c75d827d1d2d000e13f827b1d29000600682f1000a35a40348cad0002032c00380db1ada0a5c0018d6b1aea35ec33983310ae235dc5e785a3195d00360028d69001a35840348cad0046000400380db002635b414b829b000635ac6b88d751af607d4210904f004219944758d6280430d847a286b71ef2146c50f400599b20002001c001053635c414b8d6b053235a406580c7000e036c0678069195a004c5b78b6d0b0e1a04187831510f6130c65f8ce90cc9000600380f3000201a40108d771aca009c6ba800d1ac232b40028d69000619947e18fb7085e19e41fd84c30ae233943af4021801a358403484830041000e6b280051ad200346b08069195a001c00080271aea036c039806d085e000c6b9842b069615c42618b5f1e5e1d7a002c0370002009c6ba80051ace07b45e3400580d232b46b68037000e036c069904b0cca19b480e86d5007a35ac2e580051ae100f601b8001004e1a046ba4037800203240068d61000e036c0348cad05e200dc7cc8d68806f0bc40138d75019200346b0800701b601a465680371ace412c3328fc3027e130c2c38b8a806f001c11c8a6700d232b40828102804f00346b0800700d212140798021804235e2000c06f0001008e0798006800b07a409e4001804600146b480011ada00346b0800701b601a465680611f8200dc001803f007a095c6b98d6705e201ea000c00d1ac2001c06d80d300d232b40458089018200040048d6b1ac601cc1b086651f8626a409c4005804600346b08007004e01ac002406f800e00346b0806b837e299a002cd6d001a358400380db00d232b403087151fda3f044888665202e0014261904f0fd6106c2028571082e35d2013c00d1ac2001c06d8069195a022c04480c11ad6358c1de8f98804735b400380db00d232b40068d611ae2072c0118027001a35846b881cb00d232b4030800701b601ac38a866500da35cc0378037007a359c03dc1ed000e034c06880cf00d232b400982370ae200d452f83bf1aee35d43bb8d7a80df00346b08d71039601a46568061000e036c0358fc080db01a4656803f00d901ae6b8800d1ac20004004800b00d6359c03686651f863edc03d8d6904722ef46b7406d800e036c0348073195901ae0038d7114ce01a465680891ac602346bb8009000200346b081cb000e036c00983ab175e412c0c686650cd6060c17e86f91f861ad41a38d790ebe077c295838c804f35c46b680270112358c00482f1001a35840e5800700d232b400980f31aca0eac09c89330d2a06340c48136804f00346b081cb00d232b41788fdb1ad90036035802700de19946b6806d1ad20a6403584c3196a133c0068d7880df01a4656800701b60a7a036c06b004e001c06d8069195a01b4332829e80db05647d8806b028a35b42618069195a01b46bc848500de0a5c2068d6a80df01a400380d3001a15c44eb400d890a3ec400380db00d232b4030840f001a03cc09d871480db004c5d1406b800e036c0678069195a004c0a48d6d00d635a4189830b06320c446b88d6f05360e941fe8cbe80d701b46ba8cb51ada0a640348cad00da35d400981490a0a001c06d806a80db004c0a4800701b601a46568b6f16da10bc32c8d6d0822105c66c829b0aa618540668d68804f13446ba4007804e001c6ba806f1ada)) (q (ReplayFast.packedGroup 6 0x2a12415c3e90ad120962a08cec902708641048034901315342a781208eb3193c3ac89848e0f020c38345c5892612444b985c5092612441d188c2900712e42f3450b8a160a3a3fcc0350df21fd61f085688d8f02642b783e10d8d1fae24480d88fc7151c27b47b38c9e2eca3d5cf49121914162828b088f4f126c28b87a5871203f4289478d90062f0c756478987321dca3bfc5ed0c52126c2f3477d87a63d023bcc39901b104860998120873f0c6c40485af0b620e7a3bbc5af1a751dce24580d88047049401140178936005a090c12100691d7e1688af28a7f05f429f40178bda18a400b89048eb71d6c54140d3842a034a3adc32f130514be18085290a5e2aaa235c3790515072623589ad08d607244ff446b88d60dfc41689c48e930afc239c25308e518761bf861c8dcf41bc34f43158eaa0c5227dc7471f9d11ce220849502de11cc27d43158dce0c520ccc19909f51cfe30785330c891c363a7874714c11c0647183888887114c4b7402381ae008a148c379052103fe22180fe8b0b110c2c244a9888612a2253c443094d160e2218582881f110c2074415888610521a5c44306950416221810482e3110c0b841078886041a37fc4431fa91bf62218cc08047110c01146fb888624ba37cc443184d099e22182668ddb110c66d46eb888633ba374c44314490476221811c861b110c18641e18886078210fc443043d1b8e221897a8da7110c4b146238886188a365c44312391b1e221882486b7110c1ad43dd88860f72362c4431e411b062218f3a8d73110c37e46b788862f82223c443088d0836221820c81b3110c06c4035888600d2357c4431e151a96166839518891a86163833f16311a167b3889e8c3b094c0c345c18b82272a1a9c6850de20d4a171c20302223d8c39687310e921b8417082e30b861872130c5cb07ce07bc5bd844306f23f241f3826120e51a7e34c8a490ca22ae234cc64f0c9a290a148c0ad05211a1615f85f70ea512ae01784aa8b8f17fc2a185c68d07110c24481068d030fbc82984c08cff0dcc83c4663954a06dc55e4661872a1e9220cc4430831137608c84ad888613720bdc17b095904c6221812d133d00de09880370bca37aa12cc3d90a86096232dc5430fe919663a686a68c27145c62f45df86fe36422e5c379015a0a4a05dc0bb00e916f609883771bd6179417445b79a6a38f22d2c3d90fe9168669a8e3d05e638ba29cc49b0cf912ee3248538854f169c1538d8a85f706041bd40ff8bda03fc25d82fa8b2f0ce4622459185761b6412788bd0ee9162e0c883308a6324d4298897c836306c40128f78874708f408883a28b13021c0468d8c86cb0dc41b245859e1613022c1c9d312a916062c08e450906391a2c0c4850902392a2bfcfa50219159624a8a5a895318a42f384a78952129c01a4227930e089c5164559880a18b20e2c559038a06fc0e58e4c8ab315640de81c71c4d15666bf8e1c8aa70dc4132828e818f031c1b645518cfe3e1c18e453f8952043229ec35f107114e64e189e7080a2762298c9890a5e25d2282c7b3163913d629485271559135e2f68922896f005418a44b583860734715406580c6019471944ad822e06c222fc03b0d3100fe242841f007d083e1ba820f05dd01e604582971fd900fe5ab803f00f1113604580871b51103e2f2849d093e188c01b440d87b6017c081438d869e150c7c8434f8b1a150c6c942f9892a149c47a41ff8b1a0aa209fc3791aa901ae2ac81fe800f0de4003806b09ce22a4003840d09ce01ac22f83710c6a04fc5168b0d02de0be44b2861709c22b9c4b58111069e1bc437a872b0d561cfc25a8c1717f20f4c2318097087a11fc567434f82de06841c6837d074e2c9c3228f6f0a4a274435242f9869e2c340b784ad02222c3c25b86d70dbe27ac7ab90070d56185c226413f8ca201ae22f8007081a0de41b8806b141229dc4538a890c12137c52e8111081e34f2035c40d06f2117c26b8007027e29fc4528a7b09be296c0358a7905f2138c52042f98a8604442c683d905f101ae09f840d06e20de40038a7f09be296c3048a07114a117c66683d31a7a0c9c035422984261aec114413f800e139c09f84e114c904fe22f800706f209dc09f81111ec61c9c3988f570d5a13d42738f2689eb05bc7b7853f138d102e0b7840a88bf139c22f422986f2084c6668ab50451135e27384d4896f1e9c7b3840a88cb1944516444d83420e345c4837d164e2c344b58876869f1384573413f89ce22ba003c3791b2e193432784d7096e1194226840d06f20dc453b816f027e163c2c88a85000e2a0a09fca7719a604fc3078619069e0c9c4b2823506360df427081a11f4629721a7c2bb0caa13d436b85bd1eae401c27c8c3d069d04fe54285f30c32130c27a832b12ca3e940a28e251bb605740af8e531a0206fc07188fb027d13d63c4865489b30efc20944d78c9a110c30c864f0b361dc4521848b144913562d7859a896f0dc432684778c9e2822235c82d142d119630c845f86ea348a226c37906ea11346cb86190222348a226c61909c22eb221fc2130ade2ad435d8229861e08a221cc08f051904d6018801f026910ce6598d5a882b08141088034881f0c9c83a8f62881b0dc41bc83a109ce166a205c37f1ab50e86299860f0742073a201ca130c96194451743cb857640121d0c4a10c6a) (ReplayFast.packedGroup 6 0x5c210dc6190f4e19342cd8d9710fa241c50486250a8a0afc12986370a3229dc0b8c49302de0d4a096c069020a00f401380ab1a760dbc31585ef0c6e14641b7886d067e137453184a30fe9041603480ab0c3220842cd403d804e02ac0348007007a2cec10d8105024e04640b883e10dc60584173410584360bb408285e31301041610d8b3b05da04142f18282807b009c0558069007a0c9c3508b191cea0b245bd403d89c2001c2fb858f0c3219345d6887d007a29dc249861f0f06151412d84b280d3009c2c784e100d2186418a85f70c32187c3c186d9025901a601382f309c2132430c80250b36132c03485f70b1e186430f87830c9a2eb46918a771412124c2c844cb8c1e23aa264c0270156001c7e483dd8c320d662cd81038b661faa055c64f0206027c1ac80270c321934691813d09c202aa1acc103117a009c27081030bee163c30c864d0b36348c5d6813d0b5e187c5428dd30f02151c4778cb706b10e062f5907886b3124c53b432b8c5241e208ec7451c320362081c02705e6047443e85f70b1e18642a2864d120e293c2708bad020610342e0874f021e0c9c3a38a631fc6282208ec2f30b1e1864326887d149e15141958bad081a043c08e432b82560472179c58f05e61864326887d1a46241c09e8620862b193409e42f3804e001c2fb858f0c32193443e813d0c3e303c3c340278c9e009a174c33f18a90b5617b84c8819b0e042b240378a8a393a013c027019a00dc04f858f0c32193443e8699175a0a464488a6a806f009c01b809f8ee21bb201bc291064e009c361812b019a17dc2c786190d3e193443e877114d628242a28777041e0afc5428907080a094c01b87350eba15f417b82f30992132c1a684950a4a1bcc18a8a76806f04ac3a880370dca123c04f8a4e852303342c785f70c3e1e1c3a586190c9a166c34f8a6b0b5e2a142a384050af108361f4859d06460834112411d867e083a066c027019a163c30c864d10fa29ac2748bad09220b542438a4e819b1dc408e40378a8a17dc0f488c31411009e30c8069006e009c2c785f70c3e1e0c36c8619019a04b65d68d9719fa348a066c58f0bee187c3c387110f061b643c086190c9a166c691869f1fd229ac2d7810f150a151c477849514ee1ebc30940378c3200dc034c32b1a4500de013858f00d213a42fb861f0f06186469186d90bee186415c8bad006e33f445140ab8b1e17dc30f87830db218646cb8cfd175901a62fb858f0c3213a430f878300d2348c2fb82b911321d4430c8545205a1dd42578bac80d31a2470b80aa806f1a242488f41104a1dd2013c5f7006e009c32683270b1e186452e8a6b027a1244091837705d20bbc3bb88bd056e08045428a830a8e0d62013c0370bee163c30f87830dde04b4034864d14ba29ac24880cd004a241c504802703d22a2c2a385af1509033653585f70c3e1e0c3448a4310b6293c290861906f2238a034c12d006e193452e8a6b0922163c2fb861f0f061a243c086191e82325c2cd83d3021e16bc2b48a850a8223bc0f489571412009459d821b00d203342f182c907ba15b2096c0370c9a163c2fb861f0f061d943a88a5d14d62a0c2e084910a8a40b47f38a4f03d20f4c1008a0905220092055c951192e254a01bc51f024a163c30c8037064e1934406813d06ee16f409682e90d86083c05580eb07a62a0c15b8a09120e05b48168253180e1d3a01bc4e9006e163c3268a6b148617dc30f87870e22147c30c859b11c616bc1bb8a8512ae151c31187af87a610922dfc49b13c900de2c785f70c3e1e0c3b286d90ea213a43268a43150615148168fe70dca0f4c1008a4f006e0a44404412f85ba16fc30f412d8b7a1ebc1f1812c823f04bc08f86f89043189478c480992ae249448347f58c1e17bc16389028f4f18645d646fb8dce2a9a33fc6251c29188e3c186d90f022364477459d98921da4404885089bb0b1c26e42a18c5619fa04ec0dd013907b60f682a08b1300c4501449d8a9a1fd2207c0890b110c8e24e832280df0384037438f8c4a0e3a1fcc4211abd0da60738cde854300741fc400f8542003a077c1cb01dd05c659d817084cf0da437d421f9256099a096c21f02590a46148859d104104c622c87a68243179424f849d0c460baa04fc51d09820c8c04f40ab881e0c8c098409f82420f4c04f82ea80bb02ac02e46c18bca0c8c090c2c90242036c3714397872e1b022b2c56514b112b619f86e30dd600bc256411d842e23dc19f82eb0232047226ec33f06de137453144978222125a282c8c10a09243600e82051805242e4d389ba9207058c52948ff93ae092247dc5690bc2136a475c533039d14a62f988ea80f701ec2948afa91ef178c16482cb07ba15a247ac4931fc114f629e8c8105d104c60968215040e04c2096c377171e0bbc09686e282630ddc09886e305d123b63278e7091d717d42fb89da8ddb085c2b585e30dd9172e1bc85ca8a17142c14548e78222378a2e5c5cb052602a456b48e3976a166a463c5b3046d083624f820c91870cfc36148bd842e04da45ac30f1153058426048a58882094c04d8daa91331934541488b8c92270a43dcd0f12860cb44ac40c7872a031a401c5eb0ace200a43bc64f14dd21561148cc49073282c06c483384960c1c122458f8b1e34ec04c882d8b661dca2c7c7770c32193c326869f0b1e))) (q (q (ReplayFast.packedGroup 6 0x27c2d5819b058a312c17480d300ca222423940d3867e066c16282470b56083c04f80d3111210343b940d38b56066c162861101a60cfc62582071ed618d40db8201041e0ba42a88625013e17bc0a78b4511121b9c17381af059506de174833f041e189404f84eb081a04820cdc8890b56066c19f81b700ca027c1778083049611ce10083fd90ea0e1e12c834384761d5c5d6872f1e823982177c33f0b56066c0db806509dd0b2e5958a31125a2c045948253080a3b12032c4e90936145c0328612836f085c17482ef0bca178c16586350ada069e44e8388833716ac19f820f013e22241c8834308e6066c041824b04020e1a0cdc4730336069c37381b707fa12d2239cad5165628c446a89f1162224b43a48b008687027c2d5833f041e22240cd839109d20d0c373847304021c8425a823b0b1a1d3c51a8b2d16262b6427d893088e7027c19f820f081a066c17582ef056e18d426e83d3096a163451a8b2d11b62c0c5898ad908e624c225acd450eda319c32884410f92249c04d88cc86a70d4c01a434395aa28c446a89f116362c44496809b0685103643587a90fe21ed441887d1109d0ff632883d18b1a2c7a1c9c9ab13e223cc4f08fcf13f1069e4ea8ae115be2bbc5768a1d0726069c15f85c687272754578891f097e28721c5ce750b5616cc1c54387835e09666a283db175906be3b68bad035e319a11dc5631e7a150c596419b921e22bc4df8a5514e6284453f87491535058e1bf825881a338a454b409f813e032c1c3409f813e034207ec6bb004d03463bb833f070e0f84068886d06de03f430b88bf07261fac0cd40fd87c20e1c16280d106de0cfc0f9820714c61d8407e886d042a00d44fb819b004a058c28c844f094e0f420cdc33f070e03444fb83e1058a0dbc0f98a630ec205b408782010b1e08ec661861911be1ecc32386930eb23f9c32c819a81a30e1c1fe840d01a21dc411887ea881b10341fe86190b3604ac1f08387067e312c1038f6b0c5e147406982c50c221dc4090440d87c2163c20682918c3219343278bad18ce21d41488698881b121c1fecd3b070e0cfc11d8cc307c217bc162812b0c4a312c3088207070a3dac31a80d30242193c3ce423b9a760f841c3858f047640ac08786190c9a193c6338bad10ea293c2a2840c84770f841c3823f07fa0cfc26480d104760514373858f0a26043c25a45139eda05aa264c4e5047f1864326864f175a21d453580ab047e2a121fecd3b070e0cfc625810f07c20ff42c784e50dce12d630c820d98ce2eb4106887487fb0e1c30c870709dd0d4e253835287c316ac69d43df805a2bdc24383f68277106409d803485b30b640bb438782020c762d58026848f18441cc82310639048609085851b923d2412343859fba1dfc3098f490df90dd61ef85030683004c1f042f78a8615ea16cc5e1153d07262d58100838b0b6441d89a282c7058c4594101867e017a037cabf154611045584065913a0ff202fc385102a017c1b7859b1a7a176428982eb06ea14bc534821506ee0d0463b815109ce04041ce863503924084629823b02ca055c2308417070e019c29d8065083a0bdc1fb83c1066e2e846c881c509923b0477e8dbf1da6120403740659dfe12d403241c98b360d040e4452f8b3634f42ec851305d6081c02f836f06ea0d042ea89b10b5a2d6c0e442f79c0e3b746dc8e3b1d0a3aac17b8c7e870f38247438e3d1b7616dc63f40659df63b0c6e08ed500ca0e1c77f451380be0b94287c15f0495141657b84dc899301ec2c6850511ad0e4610b856b0bc60baa123c5ef0dfa0baa0e4c24711fd040608081c884b33a6476141018722242c264810104b2050226ec1210981132e7438ed107623b7a259c9cd0c9e26ba22aca1b14aa273448b84bf15b511462a185791926158209dc13b08a10b665178a8b06fe27b2025c04b15c5017e2cd805f11a60b620a0c14110310e1e242806e828305041c388dd14090f4629d850c80f701ec259438589da166a1c0c6090b35017e02f886d09ba00cc53182c70b3634f4303815f03ea09221a9c45507a10d0e0b78bfc80bf017c58c85d91a7a166a173c50f0a262bb2080c82702020e0c1c2899c80bf05442cd8c7706a613b469e85d906860b9c0878201180220543cb88cb07b2017c65343538b360d4c2658207042a0e0469e85d51361132e31382ef05ce049c2f285d90bc6132a1a9c59b06a614bc10382150e361baa297c8d305cd0d4e0a885ef0aae00cc4d8835310ad1456287898f1e7a2cb2289c3d507b22b52287c3d707b22b0a27ac7b504a61fc2265c5ef07020a9a180c50f06021452264c90b0b1a0e4215ec2bd0491114622885a680f701ec58a8527160912ce03d8b20895b122422341918c5a332420f8d89000212b40c88dd6895b379420f8de6894700c41fb446f813605e21f0c51d08fd0e0604a845109590d4e22a8522862b11e41f8430188de1162179c0e50fcd0bb64238e3f1c6e0bfc75342c98c2a27ea141c52f060213d455d425ba0323f9a10dc03b00720002106c3d900be40c20b8c629070104b60188182820b126c2df83c10a2502ae52783db14b901a64c584ca804f009c476403d8ed204ac1064027973e193c013809f00d1009e082803d004e02ac03484e10bde04b444c821b0c32166c1d086190a8a19346cb8bad120e282453b82bf04a6) (ReplayFast.packedGroup 6 0x203209ac771004219343278327026a07cc2708619175a348c2cd835d04061a9450482bb0422229c17183a314ee079c05542118c32166c16280d900fe193432786a514122eb427281e10d3207241ec810f075d079e30b81e70a3212f411a86610ebe060a0f9c02103e618642cd85af0422121c34f42118c9a193c30d81350b1e1864691835d150a29ac101840508a107ce0f9855d1a7616bc11f41f389d21ddc32783750d3104d60108777026a0a4400383271f9207cc1f387eb04620a9418d41f3852204d430c859b0aba001c7e484e1031a09dc2c785b30ee6036462983f103e6028c20041f38dce18e41658384826b1dc430c8359064e0a442708619055208442cd8145000e16cc2d580d900fe03b42458785049205ac147813503e620da148c77105210e2e01a86af070d0a461f0838b0b1e34ec41682908723189478d438b8c32166c27486e70b661fac1c5425586e2381412a438b8c9e0dd21c3c2d10286046c2bf4385870a0f641978966870b0f641eb8a4c86ef006401683f715ed0a462ae829086eb193410a8a85066a29aa0bec0930871035e2f6849b0886114c06b894f188205f420c863d054d09ae290862706e63714135436f9a2e3de2135c4530db9087e186826b043d0d0e24386e685530aa407e887c867f001c1bd42a9842a0084327833f064e0cb430c8d231b2e0d0c7fd864d14d618642cd858f0d3216bc1eb8a85055242121a1c6190b3616cc3b8864d0b1e036403f8ffb04821a6411a83d7150a42143ab872f047a138452e433f842a193c69d83e10b1e19345cf85af150a17cc19f86a920590cfe19683d70e0e1a6219ac3d703fe0d3a196c3e1004d0c262d5859a85df008469442eb9cd6254c196893c85d32cf434142e78a2e16fa172c5ed09310a9e31382a685b7008448242d79fde421a165c3db07ae1bea164c2d70a050b1e04880950a21095e1668395058e1dfc12b42c786e622520eec51b03b90b161cc823106350b061f183ef1fba1b4c2c486f90efd03f669d80fd0ee2099e2d98339107107ce1ca837104ce07ca10bc6110bd60b3407d880f0a6a126c615877f121204dc2a683ef040d08563268816841b145c08242078696184a082c181020907d6248865c83e70ce412a41dd8a6640a208fc5e1023e37aa0e4c16b028a13ba0b8c37902e106de0888f4d19ae187a0d7c2db16c5066e31a8292831305641604163814634120a7c4930ed904ee2558f72826f1be425441338ee23eb2095c5190241048e50d8441144d0486312863682331c347f3410194aa2a6c2208a7e81d7119450840cb8c9e26da02fc05f13ba17fc4fa405f8c02180c581404b963623540eb8a9080430084025836f058e017c19a823509fe05347b5405f80be040204fcae707b62b3a025c0210096017e2d780208097040416282351eea0b22010c0211912008444481008043012c19a8021019627dc2cd404b80960084080886d020500f62508d428043008401e88f1020100f602588210043166c19f819b00960cfc01e82c5048e0084087805f0b5603ac04f84e50dce1fac04c820c813f027c7d686ec81d7012c16285ab0c2218942f784d7179604cc17283750b3a156c015810280bf0084025812b1971008619f803d058a184402586250bde3dac62583910c6a081c10a80eb00be16ac3d58021005a0f7c2ad8bca81d718942d58337070a156c1ef84a880bf00f419f804b1f4a16ac65c8611058a1894025809f0bde121c373814f0242023c42187a910ce06242ac403d8096027c2f7803d00ca017c07581370b560464091809f042e1bb4363808f03ba1f7c3da87f102c6207a075c62501d504de19f839100be00f404f85ab0247139443a8bad0dce03442c680d38eda224c633405f89c200f601e8cb9009500f6025803d1fba040a01ec04b067e1474095850507d60f4c243803d0dce027c2d5801300be02440ee87df0f521fc440f81890bbd017e04f804b0d820bac100887504761d3c3ab90070e26319c2a2805f152e29cc2c6842480bf034c2c6805e804318d42c18035027634fc1e2802081d714641d0863680cb16ac343405f8abe319c328874f145a249c36489ea8097019402582c71099012e19f804b00be23c4032404b867e066c444806511e2027c0db8065026e080410b804b01d601a416588750a2a06bc3a790070e8e11546338651072628b425f892681d71384025c137042e080404f81b7009613a41fe404b826e085c100809f036e0b9c032833f02460ddc2de851f01d6012c783878502d504de09b8064836f0cfc2d581b680cb0cfc0db833f00ca0b1c58c81f3040e298c1b781c9112a07d456541c9867e01941638b1913ee0722173c20f068621d2090c2c51ed6312c3178635040e085c10a8120841f0b9c3314065867e01940dbc87300bd019619f806503370e2c58c406580ca183c312833f0b56066c29984a10742191429e8ead1f020f3c18481ce833706dc032809f0b562224206819b041e0b2e27286e6841f21d417381af096a16345968aef1626272456c41b789c201920d7cd450eda319c54b844117cd066e19f8217024f282c3744065911201940878127025616ac04f819b010606bc43a81b701060cfc12541b784020e1a0d7c33f042e092a0cdc09f03361b9c43a820d0b1a03420cdc21715ad034e51a88db1626102c4fa4065867e)) (q (ReplayFast.packedGroup 6 0x8c391422f804621ea114c02305d625e44ee832914e5089e21a856e843f0c1c33942178042348a02ec49500b908462a48607047223420fdca3f0ca22aaa0f9c253151a19520f0c21b00e9052e242814a83bb019c04684811fd9069e0ee81a7061107760128a68834f17a40f087d718a6069c0f085e9004a09a43eb800d0786152c1aa81dc83cf27b41948a8a834f069c0f0c1ef04da16b453441a79912069c027802504d207762d4819f0391050e0a1841d084634320e4c3450491069e0f780210441054610180211289052e072829907f105161af8f1680233f0c7d884c5090a004414441439d1a108468541358036128a098c50308ad04b60c288b282530b447a541279d46121475340238042008c6448fad0c9a079a092c4f510d5008e01080228243105414640238286008c708854f199a08a4109829300aa153401a86bb064e090c42a883708122b4464483950b3504162f4839080bb149c27b4023804620b443940238046322434f402382420174644832710e616cc01181450d4a049c06c820100fe1adc3f5816b09c2043c3278d23042a2eb450483d5075d008e011812100ba1d6c439841b1912041410b84ee820b0174090841b00461d6c4398c8909de1f1c2d586110c4a2b4c0828ae9071603f428f81248243193402e41178f8e0fb43fc406b826a153c415405d99120c9c035892710e616cc2d78b1f022e16ac09381450d4a2c8c06c8201145a151c03f82530d6e16640b58767021e017208bc06b1912008c58d88730b661844493841b0f8e16ac1378117020a13ba08bc023163616bc58f841b0f8e2bf420284ef161a2c8c2d7812115d204d410b8acf08ba28b42208994820b1f1c28b8ad315d204a47028207006a0414160837a80d7045c439841b191201ac09884a10a6616bc470880f07f6104c65b812d1d5904c6098806b89c2145c308841b02862b4c5da812900d62ba43e382e7040e00d416082fa828732240a1406b8a2e126c2f586110a9616d4035877f0d02105c16882cd0da60d4c1e082a6826332240d3412989360fa44bb8613115a081c0948130822f32246918c890eda3224193887302861f1c2d985eb0836052c0a881a7024e03640f08201043201fc0e4810f022e00d437c89ef056e0b8436f872f1ec62eb20d3c41b09dd05462d981510d4a0cfc06c8bb50912148a0a8c5af110619440688bad14e6268429384c70e663d8a0a5c3270f8e16bc308862508362b4c57486af006a1b4c0a58217070e147c092826682971844093814708260c942aa85dc8287008c43a4135893a0d2c3344125824a2a1c2c286d3100504c6227834082430ad43208568823714943e1853081b715a42b5805b0b05035e3098ae681a705bc4bf407d82de0682035c627059e08bc0f881fb00d5008e64481351f5a008c19380831c361dca011cc890046008409a855d064e035c03e80db10e616cc37386a507b2046c003810307e2348c0688d45069e1d3c80380d3151228b41da83b307520aec1a68e77049a1ae414740d38b56034a08dc6e707b20c9c35281350b56348c63380d10b1a40b43a7900701a62a244938a2d07522b72069cc6707b203442c6902d0eae1cbc328823d01a6077445740db828a08d41cf40d780463224277407d804632245d6401380a6004a011c4e90045017636d82268047008c081887280470c9c06d802300ba035c09a812110e61b9c644807d0242322412a86e70c221894010811b021e17b428b849b071204c40af8503056e351469183d7049608046ca823a8243322418440d789d6135202ec4e910e6040c19380db02421384011887304aa04d427586e70b560174309807c80bb157437383d31a8e052c0a1805d0ca2035a0a5c51709361c02090c615046a1d7c1218719082a01fc191848c81b7008c2ae832701b621cc308851d0bda008409085af06f60b341ca85ab0f460c7c12b822f0ab6053419140db804604d4193815109d213ac37385af01b616ac03ec07d02861b9a06dc0210aba13ac06d8611002e069c30882cd072a0c7c0a5824a834f1b9c6a283d71a46126c28b810f0c4a17b42d587a50262319c28182b70f761eda06dc6e709d616bc03e855d0dce036c2d581439a8a1db463383d7205a1d5c392895c81b7184431285ed0c26283c06d82cd0f1607cc3bf40db8c26351c24d85170b56069a011c4eb004619fc2cd40d794e6295454d806d14fd008e09a802301ae054203ec58d00f9035e27484eb0dce16342d7807d952e194402ec3d11571008e19381510aba049410886250c2204d4011805d0bca091c3f5405d8bda036c16d4023824a0c8c02e802306e600941ca821e8047049402e851f004622b42c2822f00ca418a011c4eb0aba01f4308862507a612e4092832300ba1b4c27085ed0042179c2a0855f0e9e3d5c80380d7004608bc19081570481035e0a1869b063e05b41be80d704623df44bc81a1144108c651681a1130d035e51381a112fd01f6092832300ba1b4c12386110c4a17b4309849b01ae1dfc118835b01b2156c03f822f04810176092807d07d60172118c1430a7d084609a84eb0f6e04d40a884eb042200842d5876d1a8a348c63382030882096a108c1510c2204942f680210aba0c9c00b84e90c26126c50786110c4a16cc2d780d903c201fc0b5824106221e2c2f381f38b56156a0f3c7c5065e) (ReplayFast.packedGroup 6 0x40bc3458717022a03d40c284f1016b09a422440b1805a0244750804d1d4a014424181c3011a099c6f880df08c6078405a401b9d42013475282671be207043098539030a089400d80f501620322093c09104ce05cc0938deb001a2b120b9c02d04ce37c40488ea10092013475280510906070c0468d1d01c619ea093c02d012201347528051090602341338df1038230cc246852108fe055c0d48e2d151e03dc74e84ef0986197a049ccd1062d00b60498d1d024e10ec0e084c3017a3a8c2088295005902f615b8050812702f41338df101223a84024805102e6106c03a8665085e024c751417381223a8411f8091024e130c14a8ea100a207040b98ea3082200b601680d882e7099c6f88049017a01d43328093802238b40498e9c824f02f41338df101223a84024804d1d4a049c71681731a3a05d40c98ea32016071a0c9c4d1047e07ea0bac2671be202447508049009a3a940288483083601d43328fb116ae10bc7514173824e0952049c1c105360a5c74f8e9b01262d3a093c04d1d4a024475082671be201445bb81271a3a068c6cd81731d3a0a5c74d8243050a069c810417384ce37c407b804d1d4a120c20d843102aa3a8a093cf2f0cd60b8a048c05104ce37c40488e2d024e2ddc797866b02e6117c68e4173812205ca0adc65f1d39049e26184c5024d024604881571a3a3aa42108ea309a22fc2093cbf11d4502460ad8e570122049c0c9804d1d4a01441338df10382018401d80e300ea19941488080824f01441338df11c5a05cc68e803b01c601d43328fc30022049a0b9c2c51b3611ec639415b80a2013475282671be203e42798349062e347434e8fd302ae38b4144812796ee3a8c2618bf08193366c2318cce816b390c817408f8ede0da43664051811e3a9c0288ea3016a05cc75040b59d4e02d40e0848d011e0144751847b1b3605d41238d1c811f3a9c05a82671be2070404780c91a3a00ec07180750cce3ff4246846108f60b2a064c1c1011e055c05a848d08f60652047c08f01ce3a72047c04d1d4a01447518481077602d40648ea1024e199c1338df10092019c04681c100ea34740ad902f052a069404780d8834b03241338df11d4201240268ea500a23a8c24083bb016a049c33380751a3a055c0cac2c51b35056e0df8254824f1c5c0268ea503821234230844909e21b9c29b40c980a23a8c0268ea504ce03246f840b5886a02d2064c4c3099e32340938e2c816b013475280511d461204033808d03823a8421d8d1d1d52038c81e80990cca0694152405184ce0704266842f091a104473385350a320c1475784ee809b0134217823d1c263a9a026c0c91b36013473682671be206540288ea1009202d4230815b1a3a402c15a423d809a39b40e0842f19ba02743478ffd059e12320f0c063035b0184716819382ae3472064c4710191049e7988b768193013473681c105e202d2026c1c1186230cc0268d9b08e2025408381ad1a661162026c165009a025c0288ea11a3a037406484cd1d4e0274797866b04d5032668e84c300a23a841338df11d46402c0f086651f623f0c5ab80c9024e295c11e404d80a20594026841b0cf2402a026c26700a237c41368e570326059468e8ea100920ad43b1846104ee0132136c0511d42099c6f881531c5a03dc72e8ea719ba3a8c0938289098a1a5c3878b5702e7107475441558512131434b870f16ad01461368d9b00a205cc21a815484db10d402a81c108ea02c47ce83c1186638541f9425186f2215a0e3c70500e905d60ab82c482e710b433c409d84ce37c426184d11cde38b2028c4350782130c1338df102aa027470984d11d4e38b40e68a570d1e3cbc7fe866b0632347402881651cda138441a804082ab11b405a87851cd9027620d81c102a901361338df11cae064c68e803b00c203e404481c11d420bc4751900b076e1d8c18c86650cce01343298ffd03ca02740ba817309e20d1c128845b0b5a09b474d409d84ce37c40c981c1038e3a7c362809c858b099c6f8819501be38b40df82e108c2010408986770d6a29f20dec1c10919068e1338df103822ddc3478ffd008211842318ea1086e12320adc2671be211c41678d9b0cea19dc7fe808701be3f4c35a815b1cae068c0ab83c71c5a130c5bb415b81be099c6f88195037a29f40ad41a384ce37c40d185090a6a130c26782c196ee38b20d1cea300ce0704753812703860b0481740b5838202d41688d1c816b0b1475182671be2070403882e30cca19ac7d886b5034606340ca8d9b0162313418780b5003e1424750900b08b23a9c09383b70022101c71684c317863c1c37f826506e20c0a0d1c1c1034a068c37f42e384ce117c6f842c584ce37c472b80f9031e06f41708d1d0076038c17186b30d6240447da807502ea0b1480542e385c2347407182671be2395c0de818f14510b860e082d188761232167c2671be2118423882cb8082366a0d1c2ad1d3a068c74f42c589e23c7a0d1c0e703450b0614a86fe856f131412a409d9d36027474e42b5863203745b5426784ce01c412442a58e2a0a4614a80d884df4044135d03d1d5109a6230848c84cf057c68e425784fe06ba12ac1571c59091e2108ea8847f108c75441c181e209220d2c1c3038206fc7538e9f1c5a133c0d2423d899e38b211dcbb9176e18da11cc26b004908d616685968463)))) (q (q (q (ReplayFast.packedGroup 6 0x2b619d80ac83270de448a4151900221141c187e4815b008c6da40a981120234054884b017a02440878bf91eb61efa054c0ad0152194440240a9811202340548bf8815b19443fe40a98ef61d0437b87bf014719443f04047808e028c04286e8808f011c5a580ad06f2385448a8193032a02a40a8864b0fed05460d18c0081532d2c70a80a9015a0224046808b0ed6054472f8285044e2b5a0d1c089011a021c324884b01222fe41ed8c6a8327064c0cac82310c5064e1bc8915008e2d2c70a882301120234045880b109602f40488bfb06a1063e7c28f390c120a1c26d41839016192c43141758e4a1bd2023c1ab06f217a41288637011a021c3148b4b008e05d45c8404796962cbc31480ad208e013422d804682eb345c7bd4147988e1efa097c6490f9d0476069835c81b71864010864d01f1034e196864d0042043c10180230b1e078c3c180c98b1e008c30f812f0b763fc2063c8b714aa075c56740b3845e04744c6406f9c0a0612029c0d31299014616e810e809f043c12780bc802b05d4308817f0b5e03242d580150ad215bc02d85e3028e0144192401582fe1ba407980ed0b561f1c0c181750c2218942f580b30f320054166880f0f1614cc27080c6802b1384308817502fe16bc06485ab0306374c06d87c70dd203b4059879901e603c4644802307863cfc470804f1ef2190c0c681b102c200542c7818f00a601bc0808d2b084206467658edf075639fa0c7cebd1dc23b346da83311cc5036e299878d182502ce31285eb000e020484a820b0166159c06d82cd16f5013e01086250a46013a063c0210c4a3cfc57c81b10a464254063837a80a3014447d418382fe040a092cebf0ee204920bfcc89026505d641684e3026505ce5d48bab0c6d058e16b892480ab0fdc02a829282b7192c5374155851a20dc12240cb819627aa0a8c62b04ba146c22d41438b120dea04ec143013903f610080fc827b008c1e440e9804603a209bc2151a890476011830a80d71da4035405f8a52017a089c02305f900a601484ac81770de408e40938226409405d83e30125049e10980fc8247222c4e240b5887e084c70a80b4822b080480441138c0e34f4824849d0421043e55b8d2920de261a07cc0230279035e087811101ad037e101854504a62a3412740d5864e1682064c41309b215342b440bd880611dc8378a2c81773abc1089048816b10fc11385ca814f327c20f8c94813b3a4c747841f1a25025605e88f280b715bc2b4854d1025015e6448cf680a7048c51c404f86f6425200cc0d50b7100567728e651d063afc767858b1b6d004e053823901be005400983cd0192029c3148519016a03e404e82f50032044c05d81031eda025416d805700a6016c02784871c2620540c88728822707bc3cc4013802a029c07c8019019218a428c80b5013a004c00b8103070214ea00ac0c9014e18a428c80b501f2027400a84b70027121c3e9801308fd03e628c80f9058e218408b40f9814e032410487990a32086407c85e50a0e129c1b686430e8503e624e80c90432146454f86cb022e0604256836c8193146406485eb05d215ac2b783ed0bc2178c2ea854f153e04dc0c08c9917e5038e0468481011d006628c801881bf146416c86828193146406485b30fd6006600c8fdd07bd032628c87430fd60aac12183450b3502f60a889f0812b005404a85d906da01442d887ea817718cc2e8836a816b17bc83d40a78a320dc431486371f92280405a85d106e20a3c1b280a7072e166a05ac25f0fd502c60bf851b184217441b38163072d02be2f0856709810276019801f0441024e3039025209234f4138805b142902465d6906f11950206003829280ef3734772407583e215aa028c643148901361b08a50805b01245ab870b0e1e3cbc33780bb14ad006e00d8e6d02ca092200dc0510386013475282671be202447508049005a006c20d843b085e347475180e300ea40440ee401b805a024475080510386013475282671be2006c03b8d9b01be118c02081130cea19c42938fd301022ddc0d64077805a024402881c3009a3a941338df100ee3a8c05881dd01263f4c064900a80ef01dc016804d1d4a099c6f88051090602340e08c31186602bc26184d11c5a03dc0ad4093805a099c6f880911d42012402881c3009a3a9405881dd1fd6404405a401b80ee006c016804d1d4a024475083b904ce37c402480510906070c07c8d9b013a3a8c05881dd01263fac808871708920f5405ac075191a02f468e409d809a3a9424181c1186230cc057809d0d1e1c5c05a40f98772118c0208703089102be208801f0062123423e86370352060c61080ae812700b40268ea500a2120c0e1808d00ce02c48174077809a3a940488ea1077201441338df11cae13cc18b86a300ee067423081bc8037099c6f880911d420124028804d1d4a006c72b80f9031e13cc04981148227118c08940c982ae0adc16040b181223a840268ea500a2120c1338df101c634740ab8e2d1d5203dc20e8154803700b40488ea1009a3a94028848303860234093801b019205cc0588d1d00c209bc7f640b18162366c016804d1d4a014424181c3011a055c8108e2d04ee018c7ef8e9c82e7074c0ea8a5c8193049c048801b117603240ec88a0819302440f0802d009a3a9475083b904ce37c402480510906070c04681c11fda) (ReplayFast.packedGroup 6 0x360c2c040cf9bfe37e46f08e0301c63802064c0c90f8e32245e381c88193062c1a2824900ae092a062c5ff03e902be0578087810e166a05ac2130ad6176c05a40c384561ba2057c62b0169026e1b8806b1c22178c2ea854d013619141cb80ed198d026e1b88a810bd630842d98ab50aaa1dcc29a87eb09c221042918293043a0c3200ccb3d003101b6285890d16f501ae0b8843e80d301a40ad906f160901a643b80d0802b005404d4027824e16ac01a802680b716ac01a802701a2388c2d58035004e01ac034806d042e1edc02d80758b56319a02dc5ab07a615bc10085fd0dae15a42a685410bc201ac01a802711de12bc249876d1f3e14cc02d830103e60604075406d80d601a41e985690a8215bc10080210b5600d40138d230bfa1b5c47784911cc101ae0058bac80d316ac01a8027042e0ae40348c670a8e1fec73040698b5600d401382170572239c035806918ce0ae43008547029e3fe2035c5ab006a009c6aa4035991216cc00a8023001616ac27780830672122c01a82bd01b20264092404586ba1eda01ac48b0b6603ec06c400b89c213a4035800b0b56008431285eb15d21234067806d09363814022861307de030c37c8075006901b6035848d01e216cc00585350c8a01b42b5854f10661f72036c06b0a6a123407880cf00161e14574841109d616ac31285eb15a61f1c40986af00da179c2a08567023e1a7c04e8045015e18d40628339055d031601381cf018e1d843b6816d1cc212540f58c6680db1b4c36581ce808b2ba41a5854f0ad603fc2b4400b8c1a16ac2ea83e510562ba42b4841307a60314022860d0c0a1844307863f004e03443c2876d00162b1c583895d18761fca005c0270016319c2028547026e21a40368859092a07ac279852d1db63be40048e90801707ec55f8547001503162ea8ae90ad615a441585ab00423f747028813018708340a140c18b1e008c323864f0c9a2a2c01085b3021e030400a8a8301a6241c2708091019206dc10080bb1b2d0306326858f0046193c53585f50c3d023e4558a0d06e634da004c009011d02e6004867a815b002416140a98012195a051c0091fd9026e1b88bb5014a07f2046c8710c921a32045c2031fe222c2044c87109a61b9c276876c810f21542d98a94810b194405e406580ca09f413f8c3e80cb306413d8c1a80bb15c42c78592808f3bd42ba8eee806302cc1ec8230801f25b4442809b11d100364a5896d110a25fc4a688a511d1002e5518ab1157e017455c40098012193c405864d00130024005906f0061002600680090ca21ec2006c02100160034087906f025d00360058345010a194400784eb1a7a0ae4194800d012217544738ced10a5003e64487da801b021c0458281075a227a004c00b09d60084006800901120234043800f0f821ee43ca810f00ca124c0eb8198801f0214005800f001a028c01180470122044461781470fd1028e042800d012230bc051880506521f62051c089010e305c61786a70fb21b6c67e404789ce07f2006c00d00421e4a006c047001602240438085001a1f841b88e050ffa305c08886a70e56325c2738800801b1944005800d010a0224043880b01521b7c3558c17014502a61948cfd014713ac048400d801a0654023800b0bd2028c05e87db06e2029461040a3808e028c00585e906e2308405286510fa9029646784fd101d021600487a1001219443cd40478012011c04286510f41021600584eb010a02240438021021e302404840858ca2011a032c0210f79011e00580090112021c3cd80210f721efc37a86ab182e13ac3fe400d8c9618e401840098012002e40e865110b9002600583730c5617a45cd800d0012002c2768aeb0ca20224046884b012220a443f882e801b002c2f482a08013002c2f4800905422012004c0090f5a002c012802101120234043808b0f7200343fe8bf90e761cf439582b30502204427388010efa2d9a018c8231015002e005800f9046060a005c00f0016002430285e90112022c01885ab008e189401082c90626021422c80a50dd1011e011833b1cb5003e0058009001e00c62d18686801f002c00785e90062142472e83ff1e2e0dbc2cf8d428063021c0458363164a06941cd400b80120224046808b0016019472f400b8012002c007c6250bd206a40d58636801718142f4808d010e022c6d5840f0d0e002c1b183ff0d7e0a9a005c087011a022c6d5840f015a32aa004c5e9011a021c04580470326068c05481051b56103c0048363164a3de40a2802f02160e3c13a40098326068c0238105081e3e14054808d010e3dd46de80090c12002c26d84a51ef1002e261808d010e103c7c28d810016138c20980311ef1002e05c80c5011a021c2b88587001e367a004c047010e023408281a3081e3dd46de81931f0a36040548dcb02a213146e3800909da105a004c087011a002c00480c1018615c42c38d9f05fe08b435e8f2f0271041605481a30326011c2f480870116069c5c08313031e18140828363028a04c20c7c379010e022c5c08f751b4a2a3c045808706263e146be8dad1e72063c22684c502a1069e0d18193174d02a60c981a30a6a137c01080a883472bac0c981a320de201a0d1c1a3011a021c0238dcb011636ac1318265081e01341b18dbd0c7606520d1c193008e068a0d2c023067a368a0d1c55308b5)) (q (ReplayFast.packedGroup 6 0x10bc63c8c6f013212145a7800918d1015e018803b180a31d401f804300aa070c62880e500c218c42f586330bd217b4277814d09a224640b98c6f083e31b41f8846d08c2023c3f58c7100820a547b286708077054c01f4031807e008c70f803104920aac3b940318bda010c01f80310bd6015c1f8815318ae324460581c3076200ec0a68bb0807717bc2f480230bda00ec222818d0179015e01f80310c6217ac31985e90bda17bc2e7805718c2315c0a6813508da11ec0a9850d18ba06ec089818509e62fa202bc03f029a010c01f80310046387c3f580570076086c23d8bb080af0a541d982f28063024c018848700a900fe01f81b3085e015403b8031007e06cc21780550086015c03bc03f036610bc02185eb0bda01dc6288c6d10ca0efc1f887d3170e118412b8c1e80ef010c01f81b300ee10bc0588c5700462f540e680a1014e30da058c03f036610bc2f585ed077e1f4c1254077885e01542f585ed18c231d403b84610062324443283bf0fa62e4c051c257185100c62f785eb0bd217b4018407798ea17ac2f683f1014500fe01f8c7500ee121c21a80a38126324201fc03f179a010c0588bcd17be108402a8487086a024c5ea403f808600fc26280a3016317a42f684ef090e10bc21a80931915028e637842f17e2028c02a403f808617a42f782290bd217b4277842f086a31bc01f8c6c814731b402bc42318f1010e5b280b11672073402180770836121c217843516ba2d64262848516ae1c2c7978a57166a05840498b50808702c45b281b3085e01542618b39039a17ac2f485ed0bde028c5a88057167e05743c28b3508c2295c3478ffd008600c45ac4043969a17ac2f68865077e1f4c59880431685015e5a880550bd617a42f685ef03a205ac04880b307b2015c5ac40a3885e07340318b4d02ce058459f8b3501ce295c34a8fd30daa3e2c5a680a30ae216a42d88587168e0a64724883d05622d0c5a4827717fd028e5a6841307f600cc5b08339178e120c5a38299014502260448b68816305645a880230c6218cc2f485ed0bde05340a98b351cd202c478381b5017b0cb44d040b18bde17a42f580b30bda08c47348b350c6218cc272805501b60f644d08b5917d606ea055c02316a101960328b8316f209e45bf40a78b0e2f1c0198412813f039406e8b82812717ac2f485ed0bde02cc11883db0279023e636847b170d01c603880a7011302243cf8b5c811310742108b5880f72e5c5c68421166101de2f485ed09dd016632480e880af01643c740558dce205200ac015063901460878b33017900562d58014809f0de40588395046a07f200ac05101821e0c3a8858f0c3219343278bad18ce005443e8739205a1a7c24380aa802b193406087830db2008c010801501fa013a028c03506ba034c43e4047808e184418e404780a2011c2eb8519153e040a023c6050c22011c4f586050c223882023c6050c1e015457e80910c1a03442ea8047163615a42d583d31646151c03b40478c0a01543078afd0122011c15c860d01a2150c04f87fa80ab01543028bac80ab015402386050c1a03442ea80570ad216ac2b583d304023d0439886e1116201dc2a38a9a80af015402b86050c1a03442a1825900ef124402382b90be23fe202bc60510dd0156302860f1cb1014602386050c1a0344308860f0be21754441805100aa2b7c4ee82b900ae3fe42a385ab160d015e56383d307b615a4580405580a2181430788830c22175402a89d513d627844e6852700ae12c43938f5711ea16ac4fc405787a60f6c2b489f080ab0144302860d01a218e402a805701120cd456440578c0a183406880550a86015c02382b900a2183c44185f10a4e2df430285ab0ca2040202ac605175a18e403b80890836015203bc60510ea181402382b90c1e220c03b86050baa183406885f10ad20f4c7fc854718cd01de302804700ae149c15c860f1106183406886110be22d9c3e383d3077a3fe46fb863d0aee15cc75c4057808e0144302860f1106183406885f10baa024456780570a8e16ac591405785723fe41e983db0ad22c6a02ac6050c1e13ba028c6051975011e01086051a4500a6312813b0779006e326805080331f4c02a4005a0de0014273853a800b02d40108c89019201c421d80f102be123433484e7068a41bc472816502ae127404986910032175c2e985d5022e15ac2b4802900ae0f4c3c8846d08f24254286801b000a0dec0838046800b05ec002401b811e024406684b10e5a1c4421380bf05063bba002c06701aa006c0678005050601ec202814100ed035601080d501c60bb444040e3850601ec2028ae481ab2324141811b00f6101419484bb13bd011e064843b01e223942eb848d0baa15a423684790a1a41bc1a2816502be176464484e70126006408b8029016a1e441e9856b00ae08040ab810d02da1274348866900e200841a38025008e0242047c4cb03220e941d38e78808f1714258872d0e4e1cc438886ad011e038c00d80050506035421340059dc63a0471b80470009038e25887271eae1cb438880bf01aa232417684f913690356141807b0a6210a42028573022223bc44740bf81aa109c091408f81ea02fc06780eb01c6379c6f481970f9a37742ba808e81d738247068e0b1be615d403d40e3817e0e9c0718dcf1bfa37bc6fd857501dd038e3b780090da2) (ReplayFast.packedGroup 6 0xac0cf867302420c3c45a850f044900b602b88750b5e033c02e84e900aa16342d9823703f207dc172805f0c4a16ac63385430042088c3bf803b091e2fbc17b875d0ea21d946518a6100c60104024802c80c7025415c80cc80bb16cc2d7823700ae16ac63384870c4a011c01d848f10ea16bc06780550b1a223404840578b5e1f1c463404985760212021c00710e9004e0388063008623e404740078092166c0108d230026080410180450c4a001c01c884101010136328808c8027166c00985af019d004e0098011009201544c787570e5e212427080908027166c0108d23009201542d585330e7e319c2d7801306fa033c042898f0b1a1d3c12d9007087a06840b68dd4809301742cd80211a4613540678543014600442d585330e7e319c1be8013010a0aec0c38253008a13840038bad00ae013409b88871b39004e63380211a46012400984b701a63672051c48709d2135406785430b36017409b80c10ac61d3c3a387f300e9025e2748bac80bb166c0108d23040601140038fc91059014626184ef0836150c101859b175a03143a785630686030200ac18d026e166c33f80bf00ba011c5d68011092616ac63380a3088200541be8051016a21d2028c59b004203e431280391a46021415d8137018206e4100819b0516025c126846902ea0142051c6510b3619fc5d6818d00ba004424980211a4604dc63385af019e151c05180af011a21d447780c10e3e2572051cc670162063402e801113920154249867f008e1e2400a4085810a028a029c49f00a5034e06083571759027e5f380ce80c340b43ab87250e5e2574424809e802b0054030405d802a0172016c0150059003600a800c801f005400740c7802a031a04ac0150129034600a80d68097005402540cf802a0342066c0151325032600a89708187005410740c1802a096205fc015027d02f600a8f26817300543e540b3802a1f7a058c015103d02b600a89dc8157005451040a9802a2bf2052c01512f1028e00a8a1081430054544409f802a2b0a049c01514a9023e00a8878811b00544df4089802a2752041c015124d01fe00a87b480f7005450d4079802a23f203bc015135501ce00a8a1c80e300544574067802a226a032c0151241018e00a88c48087005444b40278b1a015200dc611072a1ffc2d782cd0c4a0dc482f809b007e2efc05280530309005600a887d004e34ea00ac0db002a018c00d82a90a3e04741bc80431c2a381422d891280370804196858f01821e0c3a885610b861b64010801a802b005469d4063865a03043c1858f05de018c10081de80c704740be83dc80c316bc32280d10a4a1f8a02ec13f0099016653580290c9241bc53a40299ce629ca000c0010051015e000812a80a70004094403d800200f2026c0010655012600082a28087000442b404180023c6a01fc001184100ee0008f728073000431b40318002179a016c011021e22144af894d128a25e4029837f0a4e10ca00fc01d003e156a00cc3d900a9004640d906f0119002621f800a800300240b480008013004400480010c6217ac2e685d10c6617a42f685cf02be036c00c8a9f15023f241bb81771236103200cc5e9000200242f780f900fe1ba402c40098002020c004401181060002004cc790bd2015400086310bd618cc2f6800918de1074636815f09de05940ab81db02e6130c6028bcd08c2023c5bb8bdd008100262f48c51000218c431985ed001231b40af801909de05940ab80f102e631d42618c05179a123402480e70386018c07b8b7708c21a3c34a8fd30e2e3ff436a8041170e11c4638876f0772120c2258c690152067403c859503ca2fb40268c42801300042f585ed1c710006696800909ca18c400080090916173c0614009802200b402a8089002200042f585ed026a002459c84cf029205640554009802217b42f5863107e20ddc0168b5d00ce2d34236847b09122d845988447090203845aa81cb015a00245a88167167d0046008802d800200662f485ed099a13ba008c01100aa17ac2f683f100e1004602a807108c217ac2f685ef0022316423d8b8d035e09dc13f8233184900462f485ed0bd618c41bb80550842000427784cf091211b423d809f18ca01ec5ef8ca5088e00e42408c870536072c05c4001802217b42f5803b0062173c2e485e907e206241df87d308f611b421585a90f1e00743198019026a18c428685d102ce05840dd812d04e60194021821b09de130c0ac809f08c200b401f81c300e606bc3328b7100023f0c52b403f835e2dd201dc01100aa010c018803b0846059c60a80310022058402a80430076108c3188633047600b40e180110bd217b427784c30062056402a80430076108c22f86651f86390201dc1670bd217b462b8c0b01ca13bc0ac84c302c22f548498bb0805b00440218ca918c201542f585ed0842108c64d8c9110ca0efc1f88b930fa6118405140118062010c21a801118c232446548bd9013219b436a816718221dbc01f8c82802310d4217841b02b205840b3803b005a0ccc04c866d0daa1c2402e8011181a1dbc63e803f855a1dca008c3330cda1b54808866501ca0184242814b00222f045dd81c30ede01e45e8821f178900b63188633193e32545ef802d047500ee62b8c5917922e94016c485098a00b2018c043007e00c463a803b180a015c2458c5100c2))) (q (q (ReplayFast.packedGroup 5 0xfc24680ed07ea066c126820120de033c63388750b1a046200ad06f002900360c2867d0212003200ac02d004a00743b980550fd616bc0678c67002a21d40228d9d08de04da016c01d01e21ba200ec01d06e23f2200ec0fb0b5616bc010801d20de00a604c80cf18ce21d403f80b9016202cc2a3808a803b001409940158b5e00143f7805a801f02f404181d7011d00367a48030800f189401d83bc800341bc03a800d010a085c00780010b5e033c0228875002a007400380510051007643a8203003a1d344c784e900a90076129876714c1005634284be801f021400080211a46002c00680450b5e033c30082bb0a8e094c5d6861d030e16641be87670ea6124c24880110e7e0162000c0210b2a021c43a800f00aa121c24580011c1e080400a80bf1a4604dc4438096802b165400a806c801f16540438875000e16bc067802d003a1014007402d8b5e017c2ca808710ea033c2c68625007200b404282bf00660e3401b83d9026e14745d64033801e21d42d780cf0b1a224424a80111c0a0242016c58d015a0cd444884b30a3a022200ec5af00be16540438001001e021400680211a4621d42d780cf0b1a151c15f85a5017e00744778aa10c1607a401b8c8f0dae1bc439b875d07a608042be82d505be00b405080d106fe01f4008402d857e151c17c803d0022126c048401d90ea16bc067858d0a8e0afc2d283790c6a00842478495002200b41948231066a024c19b8033153e00741028206805b123c2c68547057e169431a90050402024401683d3003900b62c6802c807b18d42c6854701220074019c3d3005b07fc2af401d8982057c0b08240801f016432880a8801b013406540018b5e19cc2d9819f000211ac0c6802d00ae08dc01586e90007007463d85ab18ce16bc06788750a86122c02a858d0006240414f829d02f1000601685af0b6608dc019802f00560074339800117ee0482000c02d0b5e0084312800d008e003c0008523067e00e2009c0c30b1a0182007c0210b5e19cc02b88750b6608dc0fc85ab005a007405b800d03da003c31280470076123c63381f7007a017c009400f819a03240078da68027004c03d806700f2125c03940138b5e033c2a182bb0d9e1d547f18044801b16bc33985b3046e07e42d5805710ea07dc172802106f6381400880cf0a8600b400e80b700661174006801318ce010403d80771cfa02aa020c2bb02de3eac022402d8b5e16cc11b81f903ee0084312805d09ae0b9401685d70082015c43a85af019e13a402a858d00be150c111802104c222b41e990850e9e1c742be8405014a019402c808b015901061bd85af0a3a16cc11b8033005e) (ReplayFast.packedGroup 4 0x16cc3f587730a6a01542708012801f000c0008023000e004400685ab18ce002c43a80210b5e033c3bc878901da03c402a858d001208040aa400b8006002c000400d9f9205f43f68115017d002e05a8034801302141e58d22800f000c0058007000200d40b88008800f002c27080030002002c7ee85ab0c2218942d780530dd216cc3f585170936001c70a8389091603cc0788b8b087a11641e08055013a13ac063809f0095001e001800100163f7437486110042005c003400b80060004005806b0069002e001800100163224021400b800600040bf8003000218442d9877308ce13ba001c5af0042189400a801b000618442d9803501f60e5416685ab101e22e4012800d0a0e036401d8031003e0884003c3391415000e00d8015068e16bc33985ab004a002c2d983bd000e0b4c02b801d0b5e0ef40158057033e16ac33986e90fd61dcc35b80f100aa029c507809d20de033c63388750006031c237800e803b189401c836b0a020032005c0150b56181401085af0ce6176400d8047001600a401285b3046e067c017802d0c6a011c2eb87730fd6283c260815f003a092a016c06f06d5006e01685b306e200542d785ab003619cc0cf828a805b16cc00a85af0176013c67b401d808e175c45440158b6616bc00e87730fd601542d580150136)) (q (ReplayFast.packedGroup 3 0x19440018005163a001c013885f1641001e00184eb0006005c0028b1d01220064010810f000e32244f68163125200fc1a283151dd5005e0018021021e001c64481c5073a0d1477240158572180400c865a8027322400140118bf217ec034400f907e000a006ceaf0005002e00280028013101402a40078046079a001c59b0003000c0008c890b56000c000802318ce002c43a8007042e021406f8044800f008469180030002001c1be87ff00120264009400980060004003837d0ffe16ac633800b10ea00840118009040205f40094007800e004400180010046003400787ff0027002c43a85ab18ce16bc06780070022) (q (ReplayFast.packedGroup 2 0x400380110036001402c80090c922a145418015136d0026010810f12b625642958009003237da007c0170121001632580018002006c002801d001e016200ec00d004200740008a9912c22a4c15c85430036005c04880190ff5007600089c080070d14001401b89da000a00bc4eb0005001e2738002800b) (ReplayFast.packedGroup 0 0x6004c005800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28974 : (runProg 6 (evenMask 217) (s28974,get4 s28974 0) p28974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  intro h64 h76 h79 h84 h96 h104 h108 h112 h116 h119 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u103 := (R u119 (R u104 (R u71 Z2013 71) 104) 119)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u118 := (R u120 (R u119 (R u104 Z2907 104) 119) 120)
  have u128 := (R u120 (R u119 (R u104 Z2912 104) 119) 120)
  have u88 := (R u120 (R u119 (R u104 Z2914 104) 119) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have good : Claims4 f s28974 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4435 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5510 u96 96),Z864,Z864⟩,⟨Z1770,Z6304,Z1770,Z1770⟩,⟨(R u57 Z3033 57),Z7130,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4945 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5631 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3386,Z7450,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),(R Z5236 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,Z5805,Z1359,Z1359⟩,⟨Z2328,(R Z6777 u116 116),Z2328,Z2328⟩,⟨Z3613,Z7797,Z3613,Z3613⟩⟩,⟨⟨Z644,Z5396,Z644,Z644⟩,⟨Z1555,Z6056,Z1555,Z1555⟩,⟨(R u119 Z2652 119),Z6911,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4466 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,Z5557,Z915,Z915⟩,⟨Z1828,Z6364,Z1828,Z1828⟩,⟨(R u108 Z3107 108),Z7181,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z270,(R Z4981 u96 96),Z270,Z270⟩,⟨(R u7 Z1146 7),(R Z5656 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z6648 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3447,Z7589,Z3447,Z3447⟩⟩,⟨⟨Z476,Z5283,Z476,Z476⟩,⟨Z1391,(R Z5846 u112 112),Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z6810,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3674⟩,⟨⟨Z680,Z5423,Z680,Z680⟩,⟨(R (R Z1604 u79 79) u96 96),Z6120,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u119 Z2758 119),(R Z6969 u116 116),(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4600,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5590 u96 96),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1879,(R Z6452 u88 88),Z1879,Z1879⟩,⟨Z3256,Z7265,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z308 7),Z5017,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1250 57),Z5713,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2187,Z6728,Z2187,Z2187⟩,⟨Z3506,Z7657,Z3506,Z3506⟩⟩,⟨⟨Z519,(R Z5320 u112 112),Z519,Z519⟩,⟨(R u84 Z1435 84),Z5972,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2507,Z6841,Z2507,Z2507⟩,Z3741⟩,⟨⟨(R u7 Z713 7),(R Z5442 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z6182,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2945 57),(R Z7007 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4283⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4670 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R Z5612 u96 96),Z1053,Z1053⟩,⟨Z1924,(R Z6522 u88 88),Z1924,Z1924⟩,⟨Z3326,Z7355,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z337 7),(R Z5195 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5766,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6754,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3570,Z7735,Z3570,Z3570⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5351 u96 96),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1487,Z6006,Z1487,Z1487⟩,⟨(R (R Z2582 u54 54) u58 58),Z6884,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3799⟩,⟨⟨(R u76 Z795 76),Z5486,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1744,Z6236,Z1744,Z1744⟩,⟨(R u121 Z2961 121),Z7072,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4371 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4442 u96 96) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),(R (R Z5514 u96 96) u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1788,Z6316,Z1788,Z1788⟩,⟨(R u121 Z3047 121),Z7138,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4953 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z5636 u96 96) u112 112),Z1119,Z1119⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6596 u116 116),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3413,Z7458,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z430 65),(R Z5241 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z5817 u112 112),Z1373,Z1373⟩,⟨Z2336,Z6784,Z2336,Z2336⟩,Z3645⟩,⟨⟨Z650,(R Z5402 u112 112),Z650,Z650⟩,⟨Z1574,Z6066,Z1574,Z1574⟩,⟨(R Z2663 u116 116),Z6924,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4487 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z5565,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6390,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7195,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z290,(R Z4985 u96 96),Z290,Z290⟩,⟨(R u71 Z1172 71),Z5672,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z6702 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3455,(R Z7595 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z481 76),(R Z5297 u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1395,Z5855,Z1395,Z1395⟩,⟨Z2404,(R Z6816 u116 116),Z2404,Z2404⟩,Z3708⟩,⟨⟨Z686,Z5427,Z686,Z686⟩,⟨(R u64 Z1613 64),Z6130,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u120 (R u119 Z2852 119) 120),Z6975,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4622 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5596 u96 96),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1893,Z6468,Z1893,Z1893⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7276 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5036 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),Z5730,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),Z6733,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3524,(R Z7671 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z545 u79 79),Z5332,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1461,Z5982,Z1461,Z1461⟩,⟨(R u121 Z2535 121),Z6850,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨(R u7 Z720 7),(R Z5457 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z6190 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2949 121),(R Z7020 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1064,(R Z5617 u96 96),Z1064,Z1064⟩,⟨(R (R Z1949 u46 46) u54 54),Z6534,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3353,Z7370,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z361 71),Z5206,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1337,(R Z5773 u112 112),Z1337,Z1337⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6758,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3583,Z7742,Z3583,Z3583⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5366 u112 112),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1497,(R Z6022 u116 116),Z1497,Z1497⟩,⟨(R (R Z2607 u116 116) u118 118),Z6888,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5490 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,(R Z6250 u88 88),Z1755,Z1755⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7080 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4447 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),(R Z5519 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1813 u103 103),Z6338,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z3057 121),Z7149,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4959 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5641 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2086 57),Z6618,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3425,Z7468,Z3425,Z3425⟩⟩,⟨⟨Z459,(R Z5246 u96 96),Z459,Z459⟩,⟨Z1381,Z5826,Z1381,Z1381⟩,⟨Z2345,Z6790,Z2345,Z2345⟩,Z3656⟩,⟨⟨Z654,Z5410,Z654,Z654⟩,⟨Z1579,Z6080,Z1579,Z1579⟩,⟨Z2680,Z6937,Z2680,Z2680⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),Z5575,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z1851 104),Z6410,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z3205 126),Z7224,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z295,(R Z4990 u96 96),Z295,Z295⟩,⟨(R (R Z1205 u20 20) u56 56),Z5685,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6715,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3470,Z7605,Z3470,Z3470⟩⟩,⟨⟨Z485,Z5305,Z485,Z485⟩,⟨(R (R Z1415 u12 12) u20 20),Z5954,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2427,Z6826,Z2427,Z2427⟩,Z3715⟩,⟨⟨Z699,(R Z5433 u96 96),Z699,Z699⟩,⟨Z1623,Z6138,Z1623,Z1623⟩,⟨(R u120 (R u119 Z2858 119) 120),(R (R Z6990 u88 88) u116 116),(R u120 (R u119 Z2858 119) 120),(R u120 (R u119 Z2858 119) 120)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4650 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,(R Z5602 u96 96),Z1028,Z1028⟩,⟨Z1903,(R Z6494 u88 88),Z1903,Z1903⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7300,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z319 71),Z5042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5737 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2224 108),Z6741,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3547,(R Z7698 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z578 76),(R Z5342 u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5990,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z6857,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776⟩,⟨⟨Z758,(R Z5466 u112 112),Z758,Z758⟩,⟨Z1706,Z6198,Z1706,Z1706⟩,⟨(R u121 Z2953 121),Z7046,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4316⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨Z1073,(R Z5621 u96 96),Z1073,Z1073⟩,⟨(R u104 Z1954 104),Z6546,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3372,(R Z7421 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5218,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1341,Z5784,Z1341,Z1341⟩,⟨Z2295,Z6766,Z2295,Z2295⟩,⟨Z3593,(R Z7752 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z615,Z5380,Z615,Z615⟩,⟨(R u126 Z1535 126),Z6034,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2613,Z6892,Z2613,Z2613⟩,Z3830⟩,⟨⟨(R u65 Z845 65),Z5497,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,Z6260,Z1759,Z1759⟩,⟨Z3018,Z7097,Z3018,Z3018⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4456 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),Z5534,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1817 u103 103),Z6354,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3071,(R Z7156 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z261,Z4971,Z261,Z261⟩,⟨(R u7 Z1135 7),(R Z5646 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6632,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3441,(R Z7537 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z469 76),Z5267,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1387,(R Z5839 u112 112),Z1387,Z1387⟩,⟨(R u126 Z2382 126),Z6806,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3666⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5419,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1597,(R Z6096 u116 116),Z1597,Z1597⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6957 u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4584,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),Z5582,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1859 108),Z6424,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3211,(R Z7255 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z302 7),Z5011,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),(R Z5691 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2164 108),(R Z6720 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3500,(R Z7630 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z514 u12 12),Z5316,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5962,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z6833 u88 88),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3733⟩,⟨⟨Z703,(R Z5437 u96 96),Z703,Z703⟩,⟨(R u1 Z1666 1),(R Z6164 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u119 (R Z2877 u103 103) 119),Z7001,(R u119 (R Z2877 u103 103) 119),(R u119 (R Z2877 u103 103) 119)⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4665 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5608 u96 96),Z1044,Z1044⟩,⟨(R Z1920 u103 103),(R Z6506 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3321,Z7325,Z3321,Z3321⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z5047,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1288,Z5745,Z1288,Z1288⟩,⟨Z2235,Z6748,Z2235,Z2235⟩,⟨Z3564,(R (R Z7710 u88 88) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5346 u96 96),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1479,Z5998,Z1479,Z1479⟩,⟨(R u121 Z2551 121),Z6866,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩,⟨⟨Z778,(R Z5474 u112 112),Z778,Z778⟩,⟨Z1726,Z6208,Z1726,Z1726⟩,⟨(R u121 Z2957 121),Z7061,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4339⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4935,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1077,(R Z5626 u96 96),Z1077,Z1077⟩,⟨(R u104 Z1961 104),(R Z6562 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3378,(R Z7437 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),Z5227,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1351,(R Z5796 u112 112),Z1351,Z1351⟩,⟨(R (R Z2318 u46 46) u61 61),Z6770,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3606,Z7776,Z3606,Z3606⟩⟩,⟨⟨Z625,Z5388,Z625,Z625⟩,⟨(R u126 Z1546 126),Z6046,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2634 u55 55),Z6898,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3839⟩,⟨⟨(R u65 Z853 65),Z5504,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z6284,Z1763,Z1763⟩,⟨(R u57 Z3029 57),(R Z7118 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4428 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4438 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5511 u96 96),Z882,Z882⟩,⟨Z1771,(R Z6308 u88 88),Z1771,Z1771⟩,⟨(R u57 Z3034 57),Z7131,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4948,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1107,(R (R Z5632 u96 96) u112 112),Z1107,Z1107⟩,⟨(R u7 Z1992 7),Z6590,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3388,(R Z7451 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R Z5237 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,Z5809,Z1363,Z1363⟩,⟨Z2330,Z6780,Z2330,Z2330⟩,⟨Z3620,(R Z7821 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z646 u79 79),(R Z5397 u112 112),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1557,(R Z6058 u88 88),Z1557,Z1557⟩,⟨(R u119 Z2656 119),(R Z6915 u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4467 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5558,Z917,Z917⟩,⟨Z1834,Z6368,Z1834,Z1834⟩,⟨(R (R Z3119 u116 116) u128 128),Z7185,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z287,(R Z4982 u96 96),Z287,Z287⟩,⟨(R u71 Z1167 71),Z5661,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6664,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3449,Z7590,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z478 76),Z5290,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1392,(R Z5848 u112 112),Z1392,Z1392⟩,⟨(R Z2396 u112 112),Z6811,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3675⟩,⟨⟨Z683,(R Z5424 u112 112),Z683,Z683⟩,⟨(R Z1605 u79 79),Z6124,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u119 Z2761 119),Z6972,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R Z5591 u96 96) u112 112),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1883,Z6454,Z1883,Z1883⟩,⟨(R u119 Z3257 119),(R Z7270 u116 116),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u7 Z309 7),Z5021,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1254 57),Z5715,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z6729 u116 116),Z2189,Z2189⟩,⟨Z3517,(R Z7658 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z522 76),Z5321,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1436 76),Z5974,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2509 57),Z6842,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3752⟩,⟨⟨(R u7 Z714 7),(R Z5447 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z6184,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2946 57),Z7009,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4671 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R Z5613 u96 96),Z1054,Z1054⟩,⟨Z1931,(R Z6524 u88 88),Z1931,Z1931⟩,⟨Z3337,Z7356,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),Z5200,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5768 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2276 108),Z6755,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3572,Z7738,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z589 76),(R Z5356 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1490,Z6008,Z1490,Z1490⟩,⟨(R (R Z2585 u54 54) u58 58),Z6885,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5487,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1746,Z6240,Z1746,Z1746⟩,⟨(R u121 Z2962 121),Z7073,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4372 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4443 u96 96) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5515 u96 96),Z897,Z897⟩,⟨Z1789,Z6318,Z1789,Z1789⟩,⟨(R u121 Z3048 121),Z7142,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4955,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5637 u96 96) u112 112),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6602,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3415,(R Z7459 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z431 65),(R Z5242 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5818 u112 112),Z1375,Z1375⟩,⟨Z2339,Z6785,Z2339,Z2339⟩,Z3647⟩,⟨⟨(R Z651 u79 79),Z5404,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1576,Z6068,Z1576,Z1576⟩,⟨Z2668,Z6925,Z2668,Z2668⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4494,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z5568 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1845 104),Z6392,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7200 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z291,(R Z4986 u96 96),Z291,Z291⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5673 u112 112),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2131,(R Z6704 u116 116),Z2131,Z2131⟩,⟨Z3456,Z7597,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z482 76),Z5298,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1398,Z5858,Z1398,Z1398⟩,⟨Z2407,Z6819,Z2407,Z2407⟩,Z3710⟩,⟨⟨Z687,Z5429,Z687,Z687⟩,⟨Z1614,Z6132,Z1614,Z1614⟩,⟨(R u120 (R u119 Z2853 119) 120),Z6976,(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4623 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5597 u96 96),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1894,Z6472,Z1894,Z1894⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7280,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5038 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),(R Z5732 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2214 u44 44),Z6735,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3531,(R Z7690 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z574 76),(R Z5333 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1464,Z5984,Z1464,Z1464⟩,⟨(R u121 Z2538 121),Z6853,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3757⟩,⟨⟨(R u7 Z722 7),Z5458,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z6192 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2950 121),Z7024,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,(R (R Z5618 u96 96) u112 112),Z1067,Z1067⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6536,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3355,Z7377,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z362 71),Z5208,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1338,Z5775,Z1338,Z1338⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6761,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3585,(R Z7746 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u76 Z593 76),Z5369,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1498,(R Z6024 u116 116),Z1498,Z1498⟩,⟨(R (R Z2608 u116 116) u118 118),Z6889,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3808⟩,⟨⟨(R u1 Z823 1),(R Z5492 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z6252 u88 88),Z1756,Z1756⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7086,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4451 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),(R Z5520 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1814 u103 103),Z6340,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z3058 121),(R Z7150 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4960,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5642 u96 96),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u57 Z2089 57),Z6620,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3427,(R Z7472 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z461 u12 12),Z5258,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1384,Z5830,Z1384,Z1384⟩,⟨Z2346,(R Z6791 u116 116),Z2346,Z2346⟩,Z3658⟩,⟨⟨Z657,Z5413,Z657,Z657⟩,⟨Z1590,Z6090,Z1590,Z1590⟩,⟨(R (R Z2691 u20 20) u56 56),Z6938,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4558,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),Z5576,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1853 108),Z6412,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z3206 126),(R Z7225 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z296,Z4998,Z296,Z296⟩,⟨(R Z1206 u56 56),Z5686,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6716,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3471,(R Z7610 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z486,Z5309,Z486,Z486⟩,⟨(R (R Z1419 u12 12) u20 20),Z5956,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2439,(R Z6829 u88 88),Z2439,Z2439⟩,Z3716⟩,⟨⟨Z700,(R Z5434 u96 96),Z700,Z700⟩,⟨(R u64 Z1624 64),Z6142,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u120 (R u119 Z2860 119) 120),Z6994,(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4651 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z5604 u96 96),Z1032,Z1032⟩,⟨Z1905,(R Z6496 u88 88),Z1905,Z1905⟩,⟨Z3317,(R Z7305 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z321 71),Z5043,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),Z5738,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z6742,Z2228,Z2228⟩,⟨Z3548,(R Z7702 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5343 u96 96),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5992,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6860,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨Z772,Z5469,Z772,Z772⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨(R u121 Z2954 121),(R Z7051 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4318 u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4927,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1074,(R Z5623 u96 96),Z1074,Z1074⟩,⟨Z1955,Z6548,Z1955,Z1955⟩,⟨Z3373,Z7427,Z3373,Z3373⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5220,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1346,Z5790,Z1346,Z1346⟩,⟨Z2310,Z6767,Z2310,Z2310⟩,⟨Z3594,(R Z7757 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z620,Z5382,Z620,Z620⟩,⟨(R u126 Z1536 126),Z6040,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2616,Z6893,Z2616,Z2616⟩,Z3833⟩,⟨⟨(R u65 Z847 65),Z5498,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z6264,Z1760,Z1760⟩,⟨(R u57 Z3020 57),Z7098,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4462 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z5540,Z908,Z908⟩,⟨Z1818,(R Z6358 u88 88),Z1818,Z1818⟩,⟨(R u64 Z3078 64),(R Z7161 u116 116),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z267,Z4977,Z267,Z267⟩,⟨(R u7 Z1137 7),(R Z5648 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6642,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3443,Z7568,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z470 76),(R Z5270 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1388,(R Z5841 u112 112),Z1388,Z1388⟩,⟨(R u126 Z2384 126),(R Z6807 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3668⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5420,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6104,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6961,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4592,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5583,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6428,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u64 Z3221 64),Z7257,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5014 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),(R Z5692 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6723,Z2171,Z2171⟩,⟨Z3501,(R (R Z7641 u88 88) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z515 u12 12),Z5317,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1429 84),Z5964,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z6837 u88 88) u116 116),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3737⟩,⟨⟨Z704,(R Z5438 u96 96),Z704,Z704⟩,⟨(R u1 Z1672 1),Z6174,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),Z7002,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4666 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5609 u96 96),Z1046,Z1046⟩,⟨(R Z1921 u103 103),(R Z6508 u88 88),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z3322,Z7333,Z3322,Z3322⟩⟩,⟨⟨Z334,Z5049,Z334,Z334⟩,⟨Z1302,Z5748,Z1302,Z1302⟩,⟨Z2241,Z6749,Z2241,Z2241⟩,⟨Z3566,(R Z7712 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z584 76),(R Z5347 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1481,Z6000,Z1481,Z1481⟩,⟨Z2556,(R Z6867 u116 116),Z2556,Z2556⟩,Z3784⟩,⟨⟨(R Z779 u12 12),Z5476,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1729,Z6212,Z1729,Z1729⟩,⟨(R u121 Z2958 121),(R Z7066 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4936,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1079,(R Z5627 u96 96),Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z6572,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3382,(R Z7441 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),Z5231,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,(R Z5797 u112 112),Z1352,Z1352⟩,⟨(R (R Z2320 u46 46) u61 61),Z6772,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3609,(R Z7780 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z631,Z5389,Z631,Z631⟩,⟨(R Z1547 u96 96),Z6050,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2635 u55 55),(R Z6899 u116 116),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3840⟩,⟨⟨(R u65 Z854 65),Z5505,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,(R Z6288 u116 116),Z1764,Z1764⟩,⟨(R u57 Z3030 57),(R Z7121 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4430 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4439 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R Z5512 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1773,Z6310,Z1773,Z1773⟩,⟨(R u121 Z3045 121),(R Z7135 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z194,Z4950,Z194,Z194⟩,⟨Z1108,(R (R Z5633 u96 96) u112 112),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3390,Z7453,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R Z5239 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z5810,Z1369,Z1369⟩,⟨Z2332,Z6781,Z2332,Z2332⟩,Z3642⟩,⟨⟨(R Z647 u79 79),(R Z5399 u112 112),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1560,(R Z6060 u88 88),Z1560,Z1560⟩,⟨(R u119 Z2657 119),Z6920,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4474,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,Z5562,Z928,Z928⟩,⟨(R (R Z1839 u40 40) u44 44),Z6374,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7186 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z288,(R Z4983 u96 96),Z288,Z288⟩,⟨(R u71 Z1169 71),Z5670,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z6666 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3451,Z7591,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z479 76),(R Z5294 u112 112),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1393,(R Z5849 u112 112),Z1393,Z1393⟩,⟨Z2401,Z6812,Z2401,Z2401⟩,Z3677⟩,⟨⟨Z684,Z5425,Z684,Z684⟩,⟨Z1611,(R Z6126 u88 88),Z1611,Z1611⟩,⟨Z2764,Z6973,Z2764,Z2764⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5592 u96 96),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1885,Z6456,Z1885,Z1885⟩,⟨(R Z3260 u128 128),Z7272,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z5027,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1265 121),(R Z5718 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z6731,Z2207,Z2207⟩,⟨Z3519,Z7660,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z529 76),Z5325,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5976,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 Z2512 57),(R Z6846 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3753⟩,⟨⟨(R u7 Z716 7),Z5453,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6186,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2947 57),(R Z7014 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4688,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R Z5615 u96 96),Z1058,Z1058⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z6526 u88 88) u116 116),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3351,(R Z7360 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R Z5201 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1331,(R Z5770 u112 112),Z1331,Z1331⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6756,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3575,(R Z7739 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5359,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1495,Z6018,Z1495,Z1495⟩,⟨(R (R Z2586 u54 54) u58 58),Z6886,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3803⟩,⟨⟨Z811,(R Z5488 u112 112),Z811,Z811⟩,⟨Z1752,Z6244,Z1752,Z1752⟩,⟨(R u121 Z2963 121),Z7074,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4444 u96 96) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R Z5516 u96 96),Z899,Z899⟩,⟨Z1790,Z6322,Z1790,Z1790⟩,⟨(R u121 Z3055 121),(R Z7143 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4956,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5638 u96 96),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R (R u104 (R Z2078 u103 103) 104) u112 112),Z6604,(R (R u104 (R Z2078 u103 103) 104) u112 112),(R (R u104 (R Z2078 u103 103) 104) u112 112)⟩,⟨Z3422,Z7461,Z3422,Z3422⟩⟩,⟨⟨Z436,(R Z5243 u96 96),Z436,Z436⟩,⟨Z1376,(R Z5821 u112 112),Z1376,Z1376⟩,⟨Z2342,Z6786,Z2342,Z2342⟩,Z3649⟩,⟨⟨Z652,Z5406,Z652,Z652⟩,⟨Z1577,Z6074,Z1577,Z1577⟩,⟨Z2669,Z6926,Z2669,Z2669⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4508,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5570 u112 112),Z943,Z943⟩,⟨(R u108 Z1846 108),Z6404,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z3198 126),Z7217,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z293,(R Z4987 u96 96),Z293,Z293⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5679,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨Z3458,Z7598,Z3458,Z3458⟩⟩,⟨⟨Z483,Z5301,Z483,Z483⟩,⟨Z1401,Z5864,Z1401,Z1401⟩,⟨Z2412,Z6822,Z2412,Z2412⟩,Z3712⟩,⟨⟨Z692,(R Z5431 u96 96),Z692,Z692⟩,⟨(R u64 Z1615 64),Z6134,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u120 (R u119 Z2855 119) 120),Z6979,(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5598 u96 96),Z1023,Z1023⟩,⟨Z1897,Z6484,Z1897,Z1897⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7298,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5040 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1274 121),(R Z5734 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2220 108),Z6738,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3545,(R Z7691 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5338,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5986 u88 88),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6854 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R u7 Z723 7),Z5462,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z6194,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2951 121),(R Z7034 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4310⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4732,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R Z5619 u96 96),Z1070,Z1070⟩,⟨(R u104 Z1951 104),Z6538,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3357,Z7413,Z3357,Z3357⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5209 u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1339,Z5777,Z1339,Z1339⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6762 u116 116),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3589,Z7748,Z3589,Z3589⟩⟩,⟨⟨Z599,Z5371,Z599,Z599⟩,⟨Z1499,Z6030,Z1499,Z1499⟩,⟨(R Z2611 u118 118),(R Z6890 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3809⟩,⟨⟨(R u65 Z840 65),(R Z5493 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z6254,Z1757,Z1757⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7092,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4452 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5525 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1815,(R Z6342 u116 116),Z1815,Z1815⟩,⟨(R u121 Z3059 121),Z7152,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4962,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5643 u96 96),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6622 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3428,(R Z7510 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z462 u12 12),(R Z5261 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1385,Z5831,Z1385,Z1385⟩,⟨Z2347,Z6793,Z2347,Z2347⟩,Z3661⟩,⟨⟨Z663,Z5417,Z663,Z663⟩,⟨Z1592,Z6092,Z1592,Z1592⟩,⟨Z2719,Z6939,Z2719,Z2719⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4562 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),Z5579,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6416,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u126 Z3209 126),Z7250,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z297,Z5008,Z297,Z297⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5687 u112 112),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6718,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3472,(R Z7616 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z491,Z5312,Z491,Z491⟩,⟨(R u84 Z1422 84),Z5958,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6831 u88 88),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3718⟩,⟨⟨Z701,(R Z5435 u96 96),Z701,Z701⟩,⟨(R u64 Z1625 64),Z6158,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u119 Z2862 119),Z6995,(R u119 Z2862 119),(R u119 Z2862 119)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4654 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1036,(R Z5606 u96 96),Z1036,Z1036⟩,⟨Z1914,(R Z6500 u88 88),Z1914,Z1914⟩,⟨Z3318,Z7313,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z325 71),Z5045,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z6745,Z2233,Z2233⟩,⟨Z3550,(R (R Z7703 u88 88) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z580 76),(R Z5344 u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1474,Z5994,Z1474,Z1474⟩,⟨(R u121 Z2548 121),(R Z6861 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨Z773,Z5471,Z773,Z773⟩,⟨Z1723,Z6202,Z1723,Z1723⟩,⟨(R u121 Z2955 121),Z7059,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4930 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1075,(R Z5624 u96 96),Z1075,Z1075⟩,⟨Z1957,Z6558,Z1957,Z1957⟩,⟨Z3375,(R Z7432 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z387,Z5221,Z387,Z387⟩,⟨Z1347,Z5791,Z1347,Z1347⟩,⟨Z2313,(R Z6768 u88 88),Z2313,Z2313⟩,⟨Z3595,(R Z7766 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z621,(R Z5383 u112 112),Z621,Z621⟩,⟨(R u126 Z1544 126),Z6042,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2623,Z6894,Z2623,Z2623⟩,Z3835⟩,⟨⟨(R u65 Z849 65),Z5501,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z6268,Z1761,Z1761⟩,⟨(R u57 Z3021 57),Z7100,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4463 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z5549,Z909,Z909⟩,⟨Z1821,(R Z6360 u88 88),Z1821,Z1821⟩,⟨(R u64 Z3089 64),Z7173,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z268,(R Z4979 u96 96),Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5649 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6644,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,(R Z7578 u88 88),Z3445,Z3445⟩⟩,⟨⟨Z472,Z5273,Z472,Z472⟩,⟨Z1389,(R Z5842 u112 112),Z1389,Z1389⟩,⟨(R u126 Z2391 126),Z6808,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3670⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5421,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6112,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6964,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4594 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R Z5588 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨(R u119 Z3254 119),Z7258,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u7 Z305 7),Z5015,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),Z5696,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2173 108),Z6724,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3503,Z7646,Z3503,Z3503⟩⟩,⟨⟨(R Z517 u12 12),Z5318,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1430 76),Z5968,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6839,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3738⟩,⟨⟨(R u7 Z707 7),(R Z5439 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1678 1),Z6176,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2940 57),Z7003,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4275⟩⟩,⟨⟨⟨Z87,(R Z4667 u112 112),Z87,Z87⟩,⟨Z1049,(R (R Z5610 u96 96) u112 112),Z1049,Z1049⟩,⟨Z1922,(R Z6510 u88 88),Z1922,Z1922⟩,⟨Z3323,Z7336,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),Z5053,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5752,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2270 108),Z6751,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3568,Z7733,Z3568,Z3568⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5348 u96 96),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1484,Z6002,Z1484,Z1484⟩,⟨Z2560,Z6871,Z2560,Z2560⟩,Z3786⟩,⟨⟨(R Z780 u12 12),Z5479,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1741,Z6224,Z1741,Z1741⟩,⟨(R u121 Z2959 121),Z7069,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4939 u96 96),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1082,(R Z5628 u96 96),Z1082,Z1082⟩,⟨(R u104 Z1965 104),Z6574,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3384,(R (R Z7442 u88 88) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),Z5233,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R Z5800 u112 112),Z1355,Z1355⟩,⟨Z2325,Z6773,Z2325,Z2325⟩,⟨Z3610,Z7784,Z3610,Z3610⟩⟩,⟨⟨Z632,(R Z5390 u112 112),Z632,Z632⟩,⟨Z1553,Z6052,Z1553,Z1553⟩,⟨Z2637,Z6905,Z2637,Z2637⟩,Z3841⟩,⟨⟨(R u65 Z856 65),Z5508,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z6296,Z1765,Z1765⟩,⟨(R u57 Z3031 57),(R (R Z7126 u88 88) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4431 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4440 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),(R Z5513 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1787,Z6312,Z1787,Z1787⟩,⟨(R u121 Z3046 121),Z7137,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4951,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R (R Z5634 u96 96) u112 112),Z1110,Z1110⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6594 u116 116),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3412,Z7454,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5240 u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5812,Z1372,Z1372⟩,⟨Z2334,(R Z6782 u88 88),Z2334,Z2334⟩,Z3644⟩,⟨⟨(R Z649 u79 79),(R Z5401 u112 112),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1566,Z6062,Z1566,Z1566⟩,⟨(R u119 Z2658 119),Z6923,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4480,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z5564,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6380,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7193,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z289,(R (R Z4984 u96 96) u112 112),Z289,Z289⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5671,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 Z2126 121),(R Z6668 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3454,Z7594,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z480 76),(R Z5296 u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1394,(R Z5852 u112 112),Z1394,Z1394⟩,⟨Z2402,Z6815,Z2402,Z2402⟩,Z3707⟩,⟨⟨Z685,Z5426,Z685,Z685⟩,⟨Z1612,(R Z6128 u88 88),Z1612,Z1612⟩,⟨(R Z2770 u118 118),Z6974,(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5594 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1888,Z6460,Z1888,Z1888⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7275,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z314 7),Z5034,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1268 121),Z5723,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u44 44),Z6732,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3521,Z7667,Z3521,Z3521⟩⟩,⟨⟨Z535,Z5326,Z535,Z535⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z6848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3754⟩,⟨⟨(R u7 Z719 7),Z5454,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z6188,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7016,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4298⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4704,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R Z5616 u96 96),Z1060,Z1060⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z6528 u88 88) u116 116),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3352,Z7367,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),Z5204,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1336,(R Z5772 u112 112),Z1336,Z1336⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6757,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3581,Z7741,Z3581,Z3581⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5363,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1496,Z6020,Z1496,Z1496⟩,⟨Z2596,Z6887,Z2596,Z2596⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R Z5489 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,Z6248,Z1754,Z1754⟩,⟨(R u121 Z2964 121),Z7075,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4446 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),(R Z5517 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z6328,Z1791,Z1791⟩,⟨(R u121 Z3056 121),Z7145,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4957,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5639 u96 96),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2083,Z6608,Z2083,Z2083⟩,⟨Z3424,(R Z7466 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z440,(R Z5245 u96 96),Z440,Z440⟩,⟨Z1378,(R Z5822 u112 112),Z1378,Z1378⟩,⟨Z2344,Z6787,Z2344,Z2344⟩,Z3651⟩,⟨⟨Z653,Z5408,Z653,Z653⟩,⟨Z1578,Z6076,Z1578,Z1578⟩,⟨Z2674,(R Z6935 u88 88),Z2674,Z2674⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4527 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R Z5571 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6408 u88 88),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u126 Z3199 126),Z7220,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z294,(R Z4989 u96 96),Z294,Z294⟩,⟨(R Z1203 u20 20),(R Z5680 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2145,Z6714,Z2145,Z2145⟩,⟨Z3469,Z7602,Z3469,Z3469⟩⟩,⟨⟨Z484,Z5302,Z484,Z484⟩,⟨Z1407,Z5871,Z1407,Z1407⟩,⟨Z2413,Z6823,Z2413,Z2413⟩,Z3713⟩,⟨⟨Z693,(R Z5432 u96 96),Z693,Z693⟩,⟨(R u64 Z1616 64),Z6136,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u120 (R u119 Z2856 119) 120),(R Z6980 u116 116),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,(R Z4204 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z5601 u96 96) u112 112),Z1025,Z1025⟩,⟨Z1902,(R Z6488 u116 116),Z1902,Z1902⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7299,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5041 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5736 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2222 108),Z6740,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3546,(R (R Z7695 u88 88) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z577 76),(R Z5341 u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5988 u88 88),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6856,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u7 Z725 7),Z5463,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z6196,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2952 121),(R Z7042 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4311⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4924 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R Z5620 u96 96),Z1072,Z1072⟩,⟨(R u104 Z1952 104),Z6542,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3359,Z7416,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z365 71),Z5216,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1340,Z5781,Z1340,Z1340⟩,⟨(R (R u108 Z2289 108) u112 112),Z6764,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z3591,Z7751,Z3591,Z3591⟩⟩,⟨⟨Z609,(R Z5375 u112 112),Z609,Z609⟩,⟨(R u126 Z1533 126),Z6032,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6891,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),Z5494,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z6256,Z1758,Z1758⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7096 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4454 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),Z5531,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1816 u103 103),Z6352,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 Z3060 121),Z7155,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z247,Z4964,Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5645 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R Z6624 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3430,(R (R Z7520 u88 88) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z467 76),Z5266,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1386,(R Z5838 u112 112),Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z6799,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3663⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5418 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1594,(R Z6094 u116 116),Z1594,Z1594⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6944 u116 116),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z4062⟩⟩,⟨⟨⟨Z35,Z4582,Z35,Z35⟩,⟨Z969,Z5580,Z969,Z969⟩,⟨(R u104 Z1857 104),Z6418,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7254,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z298,Z5010,Z298,Z298⟩,⟨Z1235,(R Z5689 u112 112),Z1235,Z1235⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6719,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3498,(R Z7621 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z493,(R Z5314 u96 96),Z493,Z493⟩,⟨(R u76 Z1423 76),Z5960,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6832 u88 88),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3722⟩,⟨⟨Z702,(R (R Z5436 u96 96) u112 112),Z702,Z702⟩,⟨(R u1 Z1663 1),(R Z6162 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u119 Z2866 119),(R Z6999 u116 116),(R u119 Z2866 119),(R u119 Z2866 119)⟩,(R Z4262 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4655 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5607 u96 96),Z1038,Z1038⟩,⟨(R Z1919 u103 103),(R Z6502 u88 88),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3319,Z7322,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z328 71),Z5046,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1282,Z5742,Z1282,Z1282⟩,⟨Z2234,(R Z6746 u116 116),Z2234,Z2234⟩,⟨Z3563,(R Z7705 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5345 u96 96) u112 112),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1476,Z5996,Z1476,Z1476⟩,⟨(R u121 Z2550 121),Z6863,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3782⟩,⟨⟨Z774,Z5472,Z774,Z774⟩,⟨Z1724,Z6206,Z1724,Z1724⟩,⟨(R u121 Z2956 121),Z7060,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4330⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4933,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R (R Z5625 u96 96) u112 112),Z1076,Z1076⟩,⟨Z1959,Z6560,Z1959,Z1959⟩,⟨Z3376,(R Z7436 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z389 1),(R Z5222 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,Z5794,Z1349,Z1349⟩,⟨(R (R Z2316 u46 46) u61 61),Z6769,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3596,Z7769,Z3596,Z3596⟩⟩,⟨⟨Z623,Z5386,Z623,Z623⟩,⟨(R u126 Z1545 126),Z6044,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2629,Z6895,Z2629,Z2629⟩,Z3837⟩,⟨⟨(R u65 Z851 65),Z5502,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z6272,Z1762,Z1762⟩,⟨(R u57 Z3022 57),(R Z7105 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4464 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,Z5550,Z910,Z910⟩,⟨Z1822,Z6362,Z1822,Z1822⟩,⟨(R (R Z3095 u44 44) u58 58),Z7179,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z269,(R Z4980 u96 96),Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5652 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R Z6646 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,Z7588,Z3446,Z3446⟩⟩,⟨⟨Z473,Z5275,Z473,Z473⟩,⟨Z1390,(R Z5845 u112 112),Z1390,Z1390⟩,⟨(R u126 Z2393 126),Z6809,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3671⟩,⟨⟨Z679,Z5422,Z679,Z679⟩,⟨(R (R Z1603 u79 79) u96 96),Z6118,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u119 Z2757 119),Z6965,(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4596 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R Z5589 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1874,(R Z6450 u88 88),Z1874,Z1874⟩,⟨(R u119 Z3255 119),Z7262,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u7 Z306 7),Z5016,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5703,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),Z6725,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3505,(R Z7650 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z518 u12 12),Z5319,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5970,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u64 Z2464 64),Z6840,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3739⟩,⟨⟨(R u7 Z710 7),(R Z5441 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z6180,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2941 57),Z7006,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4282⟩⟩,⟨⟨⟨Z88,(R Z4668 u112 112),Z88,Z88⟩,⟨Z1051,(R Z5611 u96 96),Z1051,Z1051⟩,⟨(R Z1923 u103 103),(R Z6512 u88 88),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3325,Z7337,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z336 7),Z5056,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5759,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2271 108),Z6752,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3569,Z7734,Z3569,Z3569⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5350 u96 96),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1485,Z6004,Z1485,Z1485⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6872 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R Z783 u12 12),Z5480,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1743,(R Z6226 u116 116),Z1743,Z1743⟩,⟨(R u121 Z2960 121),(R Z7071 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4942,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1088,(R Z5630 u96 96),Z1088,Z1088⟩,⟨(R Z1975 u118 118),Z6576,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3385,Z7446,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),(R Z5235 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5801 u112 112),Z1358,Z1358⟩,⟨Z2326,Z6776,Z2326,Z2326⟩,⟨Z3611,(R Z7794 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z635,Z5395,Z635,Z635⟩,⟨Z1554,Z6054,Z1554,Z1554⟩,⟨(R u119 Z2651 119),Z6910,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3854⟩,⟨⟨Z859,(R Z5509 u96 96),Z859,Z859⟩,⟨Z1767,Z6300,Z1767,Z1767⟩,⟨(R u57 Z3032 57),Z7128,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4434 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28974 ok28974)
