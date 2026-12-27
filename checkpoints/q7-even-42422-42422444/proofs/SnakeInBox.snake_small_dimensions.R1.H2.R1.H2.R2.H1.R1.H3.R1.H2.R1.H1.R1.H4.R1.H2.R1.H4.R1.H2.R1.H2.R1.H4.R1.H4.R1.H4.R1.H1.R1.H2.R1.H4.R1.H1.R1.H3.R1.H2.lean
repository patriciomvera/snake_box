import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s38947 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244303) (lf 8560199058696801173524) (lf 90117)) (node (lf 10625473221738958618640) (lf 1080980466318344203) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1679437) (lf 136353669906516) (lf 1679437) (lf 1679437)) (node (lf 15772459235) (lf 9150611998930776129622) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3227975) (lf 8560262121186212380714) (lf 1155085)) (node (lf 11544125602) (lf 963853888912801816) (lf 11544125602) (lf 11544125602)) (node (lf 16174948557) (lf 9150539918246993887276) (lf 16174948557) (lf 16174948557)) (node (lf 66528037642341) (lf 1103473178103300116) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013756563) (lf 3162479) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 810733698457960476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 954875276826345526) (lf 118211661586583) (lf 118211661586583)) (node (lf 13503516619794991923246) (lf 1103512763743715396) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84122774184073) (lf 11543085067) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377182341) (lf 9150638988642703196188) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510321749) (lf 1080987063388209210) (lf 6510321749) (lf 6510321749)) (node (lf 2007253) (lf 7969660049559096819724) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1335431) (lf 3490077) (lf 6272631657866327261206) (lf 1335431)) (node (lf 2617548835) (lf 1080989262411497479) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871749) (lf 128657893703776) (lf 130305886871749) (lf 130305886871749)) (node (lf 107598678076773038304280644) (lf 9150612004428334268512) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 918828892453732493) (lf 3260753) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90673421238059478307602444) (lf 7896161310237346398232) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 963869282075590708) (lf 14295916739) (lf 14295916739)) (node (lf 59930564976683) (lf 1103496267982045206) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 117110136283283) (lf 3375481) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104750433446215706) (lf 1026906483658768412) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332287348761) (lf 1117009263874179126) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129722695729) (lf 1103509466953613406) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 50031738724379) (lf 15033171979) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466157489704943750) (lf 12080070708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8265136760400524181660) (lf 8634031101774372962380) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8121147497) (lf 7969687071156861091852) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 8560262110191096102934) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 9150287705672744402968) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6376005711) (lf 7822230229749414133804) (lf 6376005711) (lf 6376005711)) (node (lf 61029942616135) (lf 1103458883646619656) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187857) (lf 3440987) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 8486511163792654336024) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 8043699249423435006004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1062978719843958954) (lf 1103478676735262756) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1237015) (lf 1105931) (lf 1237015) (lf 1237015)) (node (lf 6644359235) (lf 8265060165114212745244) (lf 6644359235) (lf 6644359235)) (node (lf 136904298930389) (lf 1117015860944044086) (lf 136904298930389) (lf 136904298930389)) (node (lf 1085498367919390896) (lf 7231799291609604079624) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143888187405) (lf 1026915279751708683) (lf 18143888187405) (lf 18143888187405)) (node (lf 15637979273) (lf 15033172022) (lf 15637979273) (lf 15637979273)) (node (lf 14967070935) (lf 8634112166567665778764) (lf 14967070935) (lf 14967070935)) (node (lf 892989) (lf 7674638245168773726220) (lf 892989) (lf 892989)))) (node (node (node (lf 1237127) (lf 3506485) (lf 7674611236765148987428) (lf 1237127)) (node (lf 56628540137507) (lf 7527046284777389129752) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714439) (lf 1116987273641377836) (lf 16040714439) (lf 16040714439)) (node (lf 131407143526567) (lf 1103509461182251016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 3424613) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 9150566944242804670516) (lf 52232775720983) (lf 52232775720983)) (node (lf 15906726061) (lf 1103503965637296166) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143619768329) (lf 1053925882802143243) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953940565910645915652) (lf 8855401011470265925660) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 122610379350219) (lf 1117004865827602490) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007251) (lf 7453250292487068925960) (lf 2007251) (lf 2007251))) (node (node (lf 720662262378037388) (lf 123151745237003) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233317385788735498) (lf 116561923440716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 123709890961617) (lf 8412724220483030745172) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293443) (lf 7453178241490100633620) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 6272586621870053474326) (lf 155659)) (node (lf 88521223381137) (lf 1008923973335646294) (lf 88521223381137) (lf 88521223381137)) (node (lf 42336231399437) (lf 126458199326806) (lf 42336231399437) (lf 42336231399437)) (node (lf 15504007363) (lf 9150639020528540401750) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 8781695123058330501190) (lf 81000834017446539126980612)) (node (lf 15704875170) (lf 1053925882802389016) (lf 15704875170) (lf 15704875170)) (node (lf 132505178579089) (lf 9150593961442522431532) (lf 132505178579089) (lf 132505178579089)) (node (lf 1621361844068098148) (lf 1103500665894404116) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 46730922074131) (lf 3342703) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691307031) (lf 7896017197248293535772) (lf 3691307031) (lf 3691307031)) (node (lf 135804116066455) (lf 1026932871938015286) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194343) (lf 1103509465343000646) (lf 16175194343) (lf 16175194343))) (node (node (lf 119307280507017) (lf 442375) (lf 119307280507017) (lf 119307280507017)) (node (lf 12027664488512300269574) (lf 11543199788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6241820701) (lf 1080989262411497530) (lf 6241820701) (lf 6241820701)) (node (lf 8121147479) (lf 6051207673089068548108) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597603) (lf 3244321) (lf 7674593214670058078230) (lf 1597603)) (node (lf 11476967587) (lf 1117021358502264843) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323533) (lf 128658162139236) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474425509) (lf 9150666047623862812768) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (node (lf 130303739125901) (lf 8634031073187070640152) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 1035926877187260468) (lf 14430134419) (lf 14430134419)) (node (lf 109412288176133265261412394) (lf 1103503964563554326) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117108257235077) (lf 3473785) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124061) (lf 1116978477548355612) (lf 4094124061) (lf 4094124061)) (node (lf 66526426865689) (lf 1053959967663112246) (lf 66526426865689) (lf 66526426865689)) (node (lf 13577312605488510992432) (lf 7453115184498247565320) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10470252690) (lf 15435874315) (lf 10470252690) (lf 10470252690)) (node (lf 13356277897) (lf 119858847760436) (lf 13356277897) (lf 13356277897)) (node (lf 53332690001999) (lf 9150548943038434689100) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531563521933528) (lf 7969714092754625363980) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11074117765) (lf 3440941) (lf 8560009910810986151962) (lf 11074117765)) (node (lf 125906229436579) (lf 10201022488) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731147) (lf 8633886968994110799916) (lf 7449731147) (lf 7449731147)) (node (lf 61029808136231) (lf 1103466580228128776) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3162463) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8855473066865280729112) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 9150503893848021368884) (lf 117112149942421) (lf 117112149942421)) (node (lf 7315742821) (lf 1103496268921569316) (lf 7315742821) (lf 7315742821))) (node (node (lf 84023517438318590189256710) (lf 83571943850008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235326147) (lf 8855355975473992138780) (lf 15235326147) (lf 15235326147)) (node (lf 136903762026649) (lf 1117018059967332406) (lf 136903762026649) (lf 136903762026649)) (node (lf 1007735) (lf 8191029983444245594120) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 98959670804487) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638143113) (lf 16107044918) (lf 15638143113) (lf 15638143113)) (node (lf 1843297) (lf 9150666036628746534988) (lf 1843297) (lf 1843297)) (node (lf 2007261) (lf 8560262104693537964044) (lf 2007261) (lf 2007261)))) (node (node (node (lf 9739988966106397196292) (lf 3391803) (lf 7969786163542802956324) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 9150359763266782461976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62128917192783) (lf 1080958476085575724) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407143297191) (lf 666609718919331852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 3408231) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 131951865233436) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907479) (lf 9150620987438333214772) (lf 65427317907479) (lf 65427317907479)) (node (lf 15906676941) (lf 1103509463463952426) (lf 15906676941) (lf 15906676941))) (node (node (lf 48929945346057) (lf 10470088732) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289283) (lf 8486484144393913319452) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245001371) (lf 1026937269984591930) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023603) (lf 8560262102494514708488) (lf 2023603) (lf 2023603))) (node (node (lf 990879889489035404) (lf 136347495383051) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 120410282221763) (lf 125358016593996) (lf 120410282221763) (lf 120410282221763)) (node (lf 1013431976714698912) (lf 9150593983432754987092) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3293463) (lf 8559982887014198624278) (lf 548883)) (node (lf 123705863938193) (lf 1026940568519524363) (lf 123705863938193) (lf 123705863938193)) (node (lf 100344827939109294114947084) (lf 123159932829786) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8634112179769926238370) (lf 8634085152666482901082) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 3391821) (lf 8560289168072744091736) (lf 112710479126669)) (node (lf 26941055131661) (lf 963853888912834584) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 8634112148975479734316) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175145191) (lf 1103512760522489876) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120606745) (lf 8855247889082935050268) (lf 8120606745) (lf 8120606745)) (node (lf 9076770979996205891734) (lf 1117004865827602486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 131407411994831) (lf 1103500669920936016) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 119307817394313) (lf 13691314252) (lf 119307817394313) (lf 119307817394313)) (node (lf 98531217821735768159698950) (lf 119858310889516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14832853197) (lf 1117019159478976570) (lf 14832853197) (lf 14832853197)) (node (lf 7986667575) (lf 7231799293808627335180) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 7231916392896497319958) (lf 1409359877)) (node (lf 12013854883) (lf 6641530511643681980440) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 131956831289446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474179749) (lf 9150666049822886068324) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 647179) (lf 3539285) (lf 647179) (lf 647179)) (node (lf 130303739076749) (lf 8265105198911463276568) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 918833285130829876) (lf 1744981) (lf 1744981)) (node (lf 130307900137643) (lf 1103509462390210586) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450145) (lf 1008892084880883740) (lf 1450145) (lf 1450145)) (node (lf 14564384981) (lf 1035947767908483126) (lf 14564384981) (lf 14564384981)) (node (lf 132507192074449) (lf 6051198663690790535176) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14631002258) (lf 16107044875) (lf 14631002258) (lf 14631002258)) (node (lf 15638143175) (lf 128654940913716) (lf 15638143175) (lf 15638143175)) (node (lf 12913153249393488019486) (lf 9150566957436944203852) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 136905574121688) (lf 8560027917512914272268) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 8560262112390119358490) (lf 13221798021)) (node (lf 125906229436549) (lf 119856968712216) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027448523) (lf 918828887084285996) (lf 14027448523) (lf 14027448523)) (node (lf 131407277777123) (lf 747672313188892680) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288604689) (lf 3408225) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 94568469331996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 8412670159695316156468) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194637) (lf 1044925281758674980) (lf 7584194637) (lf 7584194637))) (node (node (lf 83573018345606) (lf 954846689523597323) (lf 83573018345606) (lf 83573018345606)) (node (lf 14161633475) (lf 8265096193911231774748) (lf 14161633475) (lf 14161633475)) (node (lf 9150593986187843240088) (lf 1117021358502264886) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1007715) (lf 7674566185375712411656) (lf 1007715) (lf 1007715))) (node (node (lf 88521223397517) (lf 1116991672695062580) (lf 88521223397517) (lf 88521223397517)) (node (lf 1044953874094915720) (lf 14362001466) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 53332287299617) (lf 8634040113371674230868) (lf 53332287299617) (lf 53332287299617)) (node (lf 2023663) (lf 7231799298206673846292) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1188963496839159814) (lf 3522875) (lf 8560262118987189125158) (lf 1188963496839159814)) (node (lf 15436406918) (lf 7896017195049270280216) (lf 15436406918) (lf 15436406918)) (node (lf 12396716465226540220432) (lf 8633995055385167888428) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8781695141208057757862) (lf 738667312957390860) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812127763) (lf 3309929) (lf 1812127763) (lf 1812127763)) (node (lf 3557187605) (lf 774704901707366428) (lf 3557187605) (lf 3557187605)) (node (lf 122610110882003) (lf 117653516009526) (lf 122610110882003) (lf 122610110882003)) (node (lf 1957999) (lf 1103496269726875696) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 954848888546885643) (lf 1677893641) (lf 1677893641)) (node (lf 15369609413) (lf 8486511165991677591580) (lf 15369609413) (lf 15369609413)) (node (lf 999920078253801626) (lf 981902372551442490) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1108019663920054450) (lf 6051198665889813790732) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2080595991) (lf 1080976068271767563) (lf 2080595991) (lf 2080595991)) (node (lf 129206509461699) (lf 136353133035596) (lf 129206509461699) (lf 129206509461699)) (node (lf 6913040483) (lf 8855491114249139077204) (lf 6913040483) (lf 6913040483)) (node (lf 3260681) (lf 7453223277486374420500) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 7674566193072293806102) (lf 1204357)) (node (lf 15100813465) (lf 1053965465221333003) (lf 15100813465) (lf 15100813465)) (node (lf 121510062301387) (lf 131956025983066) (lf 121510062301387) (lf 121510062301387)) (node (lf 57731139264549) (lf 8855491117547673960538) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 112711552966797) (lf 3539277) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 1116976278525132824) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 9150666019036560490540) (lf 6107619411) (lf 6107619411)) (node (lf 16712016101) (lf 747680009770287126) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321931657363) (lf 3424627) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064422427) (lf 954848888547098652) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348821) (lf 1026937269984591926) (lf 53332287348821) (lf 53332287348821)) (node (lf 1974385) (lf 1103503968992739416) (lf 1974385) (lf 1974385))) (node (node (lf 972861642219094152) (lf 14362001419) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14430101703) (lf 128654404042796) (lf 14430101703) (lf 14430101703)) (node (lf 15101304989) (lf 7896161338824648720460) (lf 15101304989) (lf 15101304989)) (node (lf 2023655) (lf 6125012663782550487052) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 7674728322658879438870) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 7895909108658213191704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898083468) (lf 136355548954736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9003056068993060733092) (lf 134701181263908) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187975) (lf 3490135) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 8855401009271242670104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1008905279020417076) (lf 48933972254741) (lf 48933972254741)) (node (lf 129207851638955) (lf 1103496268653133856) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230220957885309074) (lf 3473789) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 5033730115) (lf 1116978477548388380) (lf 5033730115) (lf 5033730115)) (node (lf 123709622509721) (lf 1026943867054456886) (lf 123709622509721) (lf 123709622509721)) (node (lf 132507057856689) (lf 5682272789415183171592) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537319477275) (lf 918828887084204043) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638077637) (lf 13690830902) (lf 15638077637) (lf 15638077637)) (node (lf 15101321435) (lf 9150593979034708475980) (lf 15101321435) (lf 15101321435)) (node (lf 1007725) (lf 7674611223571009454092) (lf 1007725) (lf 1007725)))) (node (node (node (lf 188423) (lf 3326257) (lf 8560181050895361425440) (lf 188423)) (node (lf 1026919682161262724) (lf 128653061865496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893198023) (lf 1008900880973873196) (lf 13893198023) (lf 13893198023)) (node (lf 131407277777063) (lf 1103492968507588616) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 112160655638556) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 8265105214304626065460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7315497005) (lf 1103489671985922086) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 1008889885857349643) (lf 1253401) (lf 1253401)) (node (lf 55531042021443) (lf 8855392004271011168284) (lf 55531042021443) (lf 55531042021443)) (node (lf 104576584825608357357961290) (lf 981896874993221690) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 679987) (lf 6494001586253917896712) (lf 679987) (lf 679987))) (node (node (lf 88521223348365) (lf 119855827861558) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829174317131) (lf 15435874362) (lf 58829174317131) (lf 58829174317131)) (node (lf 12986944727638820388896) (lf 8412697198885266473044) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162371) (lf 8559964871516177481748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106507) (lf 3195205) (lf 7674755355251759988778) (lf 106507)) (node (lf 58827831894059) (lf 8855247886883911794712) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595533) (lf 8265096202707324796972) (lf 132505178595533) (lf 132505178595533)) (node (lf 1908841) (lf 1103496267310956556) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3441003) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 8412490002516081475612) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 126450682773558) (lf 135804250415303) (lf 135804250415303)) (node (lf 13503521126143666995278) (lf 1103512762401538096) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5972959257) (lf 1080949679992307723) (lf 5972959257) (lf 5972959257)) (node (lf 15369543813) (lf 8634103132980131954716) (lf 15369543813) (lf 15369543813)) (node (lf 6510321755) (lf 1008926169741606970) (lf 6510321755) (lf 6510321755)) (node (lf 958549) (lf 7231790286609372577804) (lf 958549) (lf 958549))) (node (node (lf 53328528793629) (lf 1008922873824018516) (lf 53328528793629) (lf 53328528793629)) (node (lf 1053955576194228418) (lf 125358553464916) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 6913024035) (lf 9150566962934502342742) (lf 6913024035) (lf 6913024035)) (node (lf 3244301) (lf 7453250299084138692628) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 8560262109091584475156) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1117009263874179079) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921925) (lf 119861129461846) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369789635) (lf 8855473100950141190230) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 3260743) (lf 8560262124484747264048) (lf 42334217805837)) (node (lf 128654404575394) (lf 1008889885857595416) (lf 128654404575394) (lf 128654404575394)) (node (lf 14027432081) (lf 9150548925446248644652) (lf 14027432081) (lf 14027432081)) (node (lf 1621357445551800420) (lf 1103478675661520916) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14161240211) (lf 3244399) (lf 14161240211) (lf 14161240211)) (node (lf 134152566636692) (lf 810733698726395932) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804653068487) (lf 963882476215304246) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192090855) (lf 1103496271203270726) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 119307280507029) (lf 12080021511) (lf 119307280507029) (lf 119307280507029)) (node (lf 8412670172895966150788) (lf 9150666010240467468316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321741) (lf 1117015860944044090) (lf 6510321741) (lf 6510321741)) (node (lf 2007221) (lf 8191020978444014092300) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597575) (lf 3522845) (lf 6493992586751244533782) (lf 1597575)) (node (lf 2885984291) (lf 1080989262411497483) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 131956428636256) (lf 112713566560397) (lf 112713566560397)) (node (lf 107598678076773038304280612) (lf 9150621011627589025888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918828892453707908) (lf 3293521) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390292645) (lf 8265096191712208519192) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 981883680853508148) (lf 14295916691) (lf 14295916691)) (node (lf 61030076604459) (lf 936831194120192022) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178115550791936065562) (lf 1035913683047727132) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882073) (lf 981902372551442486) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129722499121) (lf 1103512766159634536) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85232590831888008332066826) (lf 15301927012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14027382981) (lf 112162266251316) (lf 14027382981) (lf 14027382981)) (node (lf 1826911) (lf 8855392030659290234956) (lf 1826911) (lf 1826911)) (node (lf 8121147481) (lf 6125039685380314759180) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 6125039693076896153626) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 94568200896536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449747535) (lf 7896017206044386557996) (lf 7449747535) (lf 7449747535)) (node (lf 61029942616103) (lf 1103463281693196296) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1140957193) (lf 3473755) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 9150593950447406153752) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 8265060178308352278580) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1071985919098699946) (lf 1103489671851704356) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 30238650343447) (lf 702645106632753163) (lf 30238650343447) (lf 30238650343447)) (node (lf 13356277955) (lf 8412634117704157593628) (lf 13356277955) (lf 13356277955)) (node (lf 123709622493337) (lf 1035953265466703926) (lf 123709622493337) (lf 123709622493337)) (node (lf 1085498367650955440) (lf 7305586267904576503816) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 33537319477269) (lf 1053936877918584843) (lf 33537319477269) (lf 33537319477269)) (node (lf 15638143185) (lf 15301640246) (lf 15638143185) (lf 15638143185)) (node (lf 14967070927) (lf 8855473095452583051340) (lf 14967070927) (lf 14967070927)) (node (lf 761917) (lf 7969786150348663422988) (lf 761917) (lf 761917)))) (node (node (node (lf 1368199) (lf 3522869) (lf 7969759141945038684196) (lf 1368199)) (node (lf 10846928735012479320070) (lf 7822194189957278826520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 954857684640153644) (lf 16040845519) (lf 16040845519)) (node (lf 127008828350631) (lf 1103512759717183496) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940553) (lf 3457381) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 125354795368476) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 8412724202890844700724) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177957) (lf 1103509463195516966) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797335) (lf 1080947482513244184) (lf 2214797335) (lf 2214797335)) (node (lf 13758931139) (lf 9150548916650155622428) (lf 13758931139) (lf 13758931139)) (node (lf 121510733373595) (lf 963886874261880890) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007219) (lf 7453367386077380771848) (lf 2007219) (lf 2007219))) (node (node (lf 990879889489084564) (lf 125351036928011) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 113813212455107) (lf 117661435084876) (lf 113813212455107) (lf 113813212455107)) (node (lf 123709890961569) (lf 8486511196778003169364) (lf 123709890961569) (lf 123709890961569)) (node (lf 3318163) (lf 7969687075554907602964) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3162391) (lf 7231817313704694988822) (lf 286731)) (node (lf 10805813401) (lf 1053959967663112203) (lf 10805813401) (lf 10805813401)) (node (lf 59928820162629) (lf 128657222615126) (lf 59928820162629) (lf 59928820162629)) (node (lf 15504007331) (lf 9150666042126304673878) (lf 15504007331) (lf 15504007331))) (node (node (lf 95117487743109) (lf 3195211) (lf 8560262138778398425162) (lf 95117487743109)) (node (lf 1417261) (lf 1080947480969265176) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 8634103141776224976940) (lf 16175079633) (lf 16175079633)) (node (lf 132506789404901) (lf 972858891627593748) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 46731190509587) (lf 3408241) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691421721) (lf 8043591149838238384156) (lf 3691421721) (lf 3691421721)) (node (lf 9076798002144061571270) (lf 1035940071326974006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192058063) (lf 1103512763877933126) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520954912905) (lf 1105974) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027736546106338197510) (lf 112161729380396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6241755165) (lf 1117018059967332410) (lf 6241755165) (lf 6241755165)) (node (lf 8121147447) (lf 6124994649384040972300) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 873787397950718084) (lf 3277089) (lf 8191102048734865047574) (lf 873787397950718084)) (node (lf 12013838499) (lf 1117024658043895920) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 131956697071716) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497681061) (lf 9150621013826612281444) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 647185) (lf 3424597) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 8855392002071987912728) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1053941275965177908) (lf 14698569923) (lf 14698569923)) (node (lf 109412288167125515646877738) (lf 1103509462121775126) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 954848888547131420) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769369) (lf 1080981565829988406) (lf 66526963769369) (lf 66526963769369)) (node (lf 13577312605488510795824) (lf 7674476113383164837896) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119857237680274) (lf 15704580202) (lf 119857237680274) (lf 119857237680274)) (node (lf 14564335815) (lf 123157382692916) (lf 14564335815) (lf 14564335815)) (node (lf 53332690001951) (lf 8265123241897275113548) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905708437736) (lf 6272631652368769122316) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 6272631660065350516762) (lf 13221601413)) (node (lf 99517413499013) (lf 112160387203096) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989319) (lf 8855247897879028072492) (lf 6375989319) (lf 6375989319)) (node (lf 65427854647335) (lf 1103469878763061256) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214731785) (lf 3277151) (lf 2214731785) (lf 2214731785)) (node (lf 62125695688749) (lf 9150620972045170425880) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510599237829) (lf 7896161325630509187124) (lf 121510599237829) (lf 121510599237829)) (node (lf 7315742797) (lf 1103500666968145956) (lf 7315742797) (lf 7315742797))) (node (node (lf 84023517546404981246148614) (lf 83566776221707) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13624729795) (lf 9150503880653881835548) (lf 13624729795) (lf 13624729795)) (node (lf 16711950553) (lf 1080990361923141686) (lf 16711950553) (lf 16711950553)) (node (lf 974947) (lf 8559964864919107715080) (lf 974947) (lf 974947))) (node (node (lf 85837127663780156267462668) (lf 98959670804491) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1044953874766020804) (lf 16643981366) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 53332690018385) (lf 8265105231896812109908) (lf 53332690018385) (lf 53332690018385)) (node (lf 1941725) (lf 8781695091172493295628) (lf 1941725) (lf 1941725)))) (node (node (node (lf 9739988966106397196292) (lf 3440955) (lf 8560081973902582349860) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 810731499434704920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192781) (lf 1116987273641410604) (lf 62128917192781) (lf 62128917192781)) (node (lf 135805189808295) (lf 675616917771436044) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7674638256168252833928) (lf 3457383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170899) (lf 136349911810076) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 9150666023434607001652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15906676909) (lf 1103489672657010736) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 774704900767711243) (lf 5972893719) (lf 5972893719)) (node (lf 125907840311491) (lf 8634058096983858167836) (lf 125907840311491) (lf 125907840311491)) (node (lf 120410684874907) (lf 1053958868151468090) (lf 120410684874907) (lf 120410684874907)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 981896878013235276) (lf 2214846491) (lf 2214846491)) (node (lf 129206375243971) (lf 126457528238156) (lf 129206375243971) (lf 129206375243971)) (node (lf 1013431976446263456) (lf 9150611997831264501844) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178761) (lf 8560009907512451268628) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548899) (lf 3326231) (lf 6125039690877872898070) (lf 548899)) (node (lf 15100813469) (lf 1053962166686400523) (lf 15100813469) (lf 15100813469)) (node (lf 100344827939107644646129676) (lf 125358956118106) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3440973) (lf 8781695132953935151192) (lf 112711552868493)) (node (lf 33538124898341) (lf 981868287690752024) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 8855473077860397006892) (lf 1728595) (lf 1728595)) (node (lf 16712016103) (lf 1103469879702585366) (lf 16712016103) (lf 16712016103))) (node (node (lf 46731190509573) (lf 3506545) (lf 46731190509573) (lf 46731190509573)) (node (lf 171527438237720) (lf 9150395794262824747036) (lf 171527438237720) (lf 171527438237720)) (node (lf 9076798002144061472918) (lf 963886874261880886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16040943823) (lf 1103503968455868496) (lf 16040943823) (lf 16040943823))) (node (node (lf 720660063086346376) (lf 13690830859) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893165251) (lf 123156845821996) (lf 13893165251) (lf 13893165251)) (node (lf 14832853149) (lf 1080992560946430010) (lf 14832853149) (lf 14832853149)) (node (lf 2040055) (lf 7453160222693544607756) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 7305703369191469744150) (lf 2483101701)) (node (lf 15235080355) (lf 702645108377616408) (lf 15235080355) (lf 15235080355)) (node (lf 8707800064226900869260) (lf 136354877866086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497435301) (lf 8855491124144743727206) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 8412679151501408124952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369477) (lf 954862082686664756) (lf 48933972369477) (lf 48933972369477)) (node (lf 131407411962059) (lf 1103472079396962336) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 1441952) (lf 1026906483658801180) (lf 1441952) (lf 1441952)) (node (lf 136903762043093) (lf 1053962166686400566) (lf 136903762043093) (lf 136903762043093)) (node (lf 132507192074417) (lf 7674512142180183867400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (node (lf 14564253833) (lf 131953475846196) (lf 14564253833) (lf 14564253833)) (node (lf 12913148743045081579550) (lf 8412724216084984234060) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1007723) (lf 7969741114352389636108) (lf 1007723) (lf 1007723)))) (node (node (node (lf 7231862348606289805445) (lf 3211569) (lf 6272631663363885400096) (lf 7231862348606289805445)) (node (lf 810742502000967812) (lf 123155503644696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027448519) (lf 954857684640120876) (lf 14027448519) (lf 14027448519)) (node (lf 128108608643271) (lf 1103478674856214536) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436088337) (lf 3440993) (lf 5436088337) (lf 5436088337)) (node (lf 1369155862660497424) (lf 98966515908636) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834406084) (lf 8486457135990288580660) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194605) (lf 1103512761596231716) (lf 7584194605) (lf 7584194605))) (node (node (lf 963853893275631750) (lf 963853892201398296) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15235375299) (lf 8412670146501176623132) (lf 15235375299) (lf 15235375299)) (node (lf 1794139) (lf 1117024657037197366) (lf 1794139) (lf 1794139)) (node (lf 1007699) (lf 7969714090555602108424) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682651) (lf 1116991671687872523) (lf 121506840682651) (lf 121506840682651)) (node (lf 1044953874766020744) (lf 14630469690) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 12986944728738600517712) (lf 8855401042256591503444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2023647) (lf 7305586274501646270484) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10268778629) (lf 3350935) (lf 7453277332776530870314) (lf 10268778629)) (node (lf 126455045701766) (lf 8264952076524132401176) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396716473473078771728) (lf 8855355984270085161004) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9076843046387410583718) (lf 1103478675124649996) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 4094074901) (lf 7527046286976412385308) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748167) (lf 119852807700534) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856929895) (lf 1103500667773452336) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5972893717) (lf 963856091224653852) (lf 5972893717) (lf 5972893717)) (node (lf 13758931077) (lf 8634085118581622439964) (lf 13758931077) (lf 13758931077)) (node (lf 990912328639266970) (lf 1008923970718318650) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2007157) (lf 6124985642184786214924) (lf 2007157) (lf 2007157))) (node (node (lf 6375596059) (lf 1117004865827602443) (lf 6375596059) (lf 6375596059)) (node (lf 129207314800843) (lf 117661971955796) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181475939) (lf 9150639019429028773972) (lf 7181475939) (lf 7181475939)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 7969714098252183502870) (lf 1335429)) (node (lf 15100813457) (lf 1117015861950873696) (lf 15100813457) (lf 15100813457)) (node (lf 130306155323595) (lf 136354072559706) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930162520133) (lf 9150639022727563657306) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 774704907479523460) (lf 3178833) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90673421238059478307651620) (lf 8043699234030272217112) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151171) (lf 98959939256372) (lf 5839151171) (lf 5839151171)) (node (lf 16712081641) (lf 1103489670912180246) (lf 16712081641) (lf 16712081641))) (node (node (lf 99516071190675) (lf 3473779) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439015923739) (lf 963856087936057372) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 1035944469373550646) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129856913489) (lf 1103509466550960216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972865490711134344) (lf 14630838362) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15503843527) (lf 131952938975276) (lf 15503843527) (lf 15503843527)) (node (lf 14832804045) (lf 8043735291414593568844) (lf 14832804045) (lf 14832804045)) (node (lf 2023639) (lf 6272586616372495335436) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 7674737329858134196246) (lf 4630683653)) (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 810742494550982700) (lf 1695823) (lf 1695823)) (node (lf 9003074083391570215076) (lf 134701986570288) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 3277145) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 9150548914451132366872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995510293) (lf 1053941275965210676) (lf 51132995510293) (lf 51132995510293)) (node (lf 1071986469458690250) (lf 1103500666699710496) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7822230218758660702340) (lf 3506557) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6644342851) (lf 7822338307344378200092) (lf 6644342851) (lf 6644342851)) (node (lf 16711885015) (lf 1035951066443415606) (lf 16711885015) (lf 16711885015)) (node (lf 132506789224625) (lf 5903633718300100444168) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15944730714125) (lf 954857684640038923) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027366537) (lf 14227767350) (lf 14027366537) (lf 14027366537)) (node (lf 15101321431) (lf 8634103159368411021388) (lf 15101321431) (lf 15101321431)) (node (lf 1007709) (lf 7969759128750899150860) (lf 1007709) (lf 1007709)))) (node (node (node (lf 319495) (lf 3375413) (lf 8560262115688654241824) (lf 319495)) (node (lf 8412526040113556504708) (lf 131951596797976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972619) (lf 1035922479140749356) (lf 14966972619) (lf 14966972619)) (node (lf 135805324288199) (lf 1103496267042521096) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456909) (lf 3539297) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 116558702215196) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 9150548929844295155764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175177963) (lf 1103490771497566246) (lf 16175177963) (lf 16175177963))) (node (node (lf 18143619768341) (lf 1026904286984699928) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042086981) (lf 9150539909450900865052) (lf 55531042086981) (lf 55531042086981)) (node (lf 104576584825608357357961242) (lf 1026932871938015290) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 111830139851395718072385586) (lf 7231871349203642138632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506840682645) (lf 123151745204235) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979623499) (lf 15704342586) (lf 58829979623499) (lf 58829979623499)) (node (lf 123710025212065) (lf 8486484175180238897236) (lf 123710025212065) (lf 123710025212065)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 221195) (lf 3227973) (lf 7969903260431649685546) (lf 221195)) (node (lf 90067113590792198824411146) (lf 9150395792063801491480) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206735) (lf 8412670155297269645356) (lf 15101206735) (lf 15101206735)) (node (lf 62129454243941) (lf 1103509461450686476) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 8633850931400998748188) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 128649974464566) (lf 119311441649815) (lf 119311441649815)) (node (lf 110620845065368920025317422) (lf 1103490773510832196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972893705) (lf 1116978478555529244) (lf 5972893705) (lf 5972893705)) (node (lf 125908377247941) (lf 8855464061865049227292) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869909) (lf 1026940568519524410) (lf 6241869909) (lf 6241869909)) (node (lf 958517) (lf 7305577262904345001996) (lf 958517) (lf 958517))) (node (node (lf 53328528793625) (lf 1008922871206674443) (lf 53328528793625) (lf 53328528793625)) (node (lf 1053962173398221003) (lf 126458065109076) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7181459523) (lf 8412724221582542372950) (lf 7181459523) (lf 7181459523)) (node (lf 3260685) (lf 7453367392674450538516) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 8781695095570539806740) (lf 286725)) (node (lf 10625756950164884619280) (lf 1117009264881107028) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921869) (lf 123159664394326) (lf 44535388921869) (lf 44535388921869)) (node (lf 15369789603) (lf 9150621006130030886998) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 8560226107782356140102) (lf 80999653353768227677749252)) (node (lf 15704883371) (lf 1026904284635512856) (lf 15704883371) (lf 15704883371)) (node (lf 132506252353741) (lf 8634058105779951190060) (lf 132506252353741) (lf 132506252353741)) (node (lf 1621361843598311524) (lf 1103490770289606676) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405351) (lf 7527082315773431414812) (lf 3691405351) (lf 3691405351)) (node (lf 122609976533143) (lf 981896874993221686) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175194347) (lf 1103500669249847366) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520954929289) (lf 12080701492) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630279) (lf 98967589650476) (lf 1630279) (lf 1630279)) (node (lf 6510321693) (lf 1035953265466703930) (lf 6510321693) (lf 6510321693)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3178785) (lf 7231871356900223533078) (lf 1335443)) (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871693) (lf 136354475212896) (lf 130305886871693) (lf 130305886871693)) (node (lf 107598678076771388835266596) (lf 8855491120846208843872) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 139275) (lf 3342673) (lf 139275) (lf 139275)) (node (lf 130304007577771) (lf 8412670144302153367576) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698602707) (lf 1008905279020384308) (lf 14698602707) (lf 14698602707)) (node (lf 109412288176133265261609034) (lf 972859990736568342) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124085) (lf 1053928081825644572) (lf 4094124085) (lf 4094124085)) (node (lf 66526963769429) (lf 1026938369496236086) (lf 66526963769429) (lf 66526963769429)) (node (lf 62129454063665) (lf 5460866824533992112136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897410068490) (lf 15301640203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14564253893) (lf 116560312827956) (lf 14564253893) (lf 14564253893)) (node (lf 53332690034775) (lf 9150539935839179931724) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121032793) (lf 6272613637970259607564) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 7305631313796454940698) (lf 13221568645)) (node (lf 99517413499043) (lf 98966247473176) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302214727) (lf 8043591158634331406380) (lf 5302214727) (lf 5302214727)) (node (lf 57731273252903) (lf 1103464381204840456) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3490139) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 8855464059666025971736) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 8633995059783214399540) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941613) (lf 1103490771363348516) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 10201653272) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 8486421093999130017820) (lf 13624713411) (lf 13624713411)) (node (lf 16711885013) (lf 1053967664244621366) (lf 16711885013) (lf 16711885013)) (node (lf 1085497268139327664) (lf 7674521149379438624776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85837127537679366701088780) (lf 1080958476085461003) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14564335753) (lf 15435874358) (lf 14564335753) (lf 14564335753)) (node (lf 14967038159) (lf 8855491109851092566092) (lf 14967038159) (lf 14967038159)) (node (lf 14020074998952721350716) (lf 8560081960708442816524) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1630343) (lf 3277113) (lf 8191120070829955956772) (lf 1630343)) (node (lf 10847144907794593103878) (lf 7895981166252251250712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8781650092566125297862) (lf 981879282807029804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135805726941383) (lf 666609718516678668) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 3506533) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 126454307012636) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 9150593965840568942644) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175177933) (lf 1103512761730449446) (lf 16175177933) (lf 16175177933))) (node (node (lf 48930482233367) (lf 1080947480969019403) (lf 48930482233367) (lf 48930482233367)) (node (lf 14295802051) (lf 8265123215508996046876) (lf 14295802051) (lf 14295802051)) (node (lf 122610245066955) (lf 981901273039798330) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023651) (lf 7674728314962298044424) (lf 2023651) (lf 2023651))) (node (node (lf 990879889489084556) (lf 128649974464523) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410416455883) (lf 119860458373196) (lf 120410416455883) (lf 120410416455883)) (node (lf 1013431976714764496) (lf 8634085149367948017748) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326211) (lf 6125039689778361270292) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548875) (lf 3227927) (lf 7305604289999667413014) (lf 548875)) (node (lf 123705863938201) (lf 1117010364392734806) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388872717) (lf 131955757547606) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772442819) (lf 8412724223781565628506) (lf 15772442819) (lf 15772442819))) (node (node (lf 112709673787525) (lf 3342667) (lf 8560262142076933308496) (lf 112709673787525)) (node (lf 26941055131685) (lf 1116976278525100056) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 8855464070661142249516) (lf 15101206673) (lf 15101206673)) (node (lf 15638257893) (lf 1103503964429336596) (lf 15638257893) (lf 15638257893))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120623157) (lf 8264952078723155656732) (lf 8120623157) (lf 8120623157)) (node (lf 8191327264458147414166) (lf 1053954470104891446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194319) (lf 1103496271471706186) (lf 16175194319) (lf 16175194319))) (node (node (lf 119307817394325) (lf 442379) (lf 119307817394325) (lf 119307817394325)) (node (lf 12027736550504384708614) (lf 116559775957036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101305051) (lf 1053968763756265530) (lf 15101305051) (lf 15101305051)) (node (lf 7986798679) (lf 6272568601973985820684) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3293473) (lf 8560036930209727168534) (lf 1089541)) (node (lf 15235063971) (lf 1117024657037197323) (lf 15235063971) (lf 15235063971)) (node (lf 130305886822541) (lf 136354743648356) (lf 130305886822541) (lf 130305886822541)) (node (lf 125909316706469) (lf 8855491123045232099428) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253963) (lf 3473749) (lf 253963) (lf 253963)) (node (lf 130304007577765) (lf 9150539907251877609496) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1080962874132054068) (lf 14698569875) (lf 14698569875)) (node (lf 131407546245323) (lf 1103472078994309146) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 963856087936090140) (lf 4094074909) (lf 4094074909)) (node (lf 12691900407449987498008) (lf 1117010363385823286) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 13577312604388730732592) (lf 5534689829625983565832) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14631010459) (lf 15704342539) (lf 14631010459) (lf 14631010459)) (node (lf 15638077639) (lf 125356405981236) (lf 15638077639) (lf 15638077639)) (node (lf 12913153249393756520526) (lf 8486484170782192386124) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 136905708437720) (lf 7453223273088327909388) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 7453250302382673575962) (lf 11074183301)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 9150395803058917769260) (lf 7449731143) (lf 7449731143)) (node (lf 108203214782563847118798918) (lf 1103472077786349576) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473609) (lf 3318163) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227842879504) (lf 9150638986443679940632) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510599237781) (lf 8043735278220454035508) (lf 121510599237781) (lf 121510599237781)) (node (lf 7315742765) (lf 1103503965503078436) (lf 7315742765) (lf 7315742765))) (node (node (lf 84023517546408279781031942) (lf 918817895927611416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161600707) (lf 7896161312436369653788) (lf 14161600707) (lf 14161600707)) (node (lf 15101272217) (lf 1117019159478976566) (lf 15101272217) (lf 15101272217)) (node (lf 974931) (lf 8781325793804024987656) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736230924) (lf 963869285364187188) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 972891882010476680) (lf 13690830906) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 53332690018337) (lf 8412679184486756958292) (lf 53332690018337) (lf 53332690018337)) (node (lf 16376496348) (lf 5903633724897170210836) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 1188959098322862084) (lf 3473723) (lf 8560262117887677497380) (lf 1188959098322862084)) (node (lf 11208507526) (lf 810731499703140376) (lf 11208507526) (lf 11208507526)) (node (lf 62128917192721) (lf 8043699245025388494892) (lf 62128917192721) (lf 62128917192721)) (node (lf 9076870068535266394310) (lf 1103464381473275916) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 3178857) (lf 1204243) (lf 1204243)) (node (lf 98968060313746) (lf 6641602571436743295004) (lf 98968060313746) (lf 98968060313746)) (node (lf 103367511432038939215151126) (lf 112155286782006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15906480301) (lf 1103490772168654896) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143619751945) (lf 85765531074571) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182403) (lf 9150566931048665137180) (lf 125908377182403) (lf 125908377182403)) (node (lf 999920078253867210) (lf 1080980466318344250) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 1026932871938015243) (lf 2214846487) (lf 2214846487)) (node (lf 129207314784459) (lf 128656551526476) (lf 129207314784459) (lf 129207314784459)) (node (lf 1013430876934635680) (lf 8855473099850629562452) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 7231844335302459260950) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 1080983764853276683) (lf 10805780625) (lf 10805780625)) (node (lf 100344827939109294114897932) (lf 126458467762266) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930430972003) (lf 9150612001129799385178) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 112710479093893) (lf 3457357) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 1026904284635545624) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 8855491092258906521644) (lf 5839167571) (lf 5839167571)) (node (lf 136905372803301) (lf 1103472078725873686) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 171531867439128) (lf 85765799723036) (lf 171531867439128) (lf 171531867439128)) (node (lf 9076798001593970114710) (lf 981901273039798326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16040911055) (lf 1103509466014089296) (lf 16040911055) (lf 16040911055))) (node (node (lf 7969714099905612644488) (lf 14228185172) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14430036163) (lf 125355869110316) (lf 14430036163) (lf 14430036163)) (node (lf 15101305045) (lf 1117021358502264890) (lf 15101305045) (lf 15101305045)) (node (lf 16712130791) (lf 7674521151578461880332) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 7305793441184017317910) (lf 4630585349)) (node (lf 12013887651) (lf 702645108646051864) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132620) (lf 131957099724906) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9003074085041039229124) (lf 9150639029324633423974) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 647215) (lf 3408215) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 8486466127796380549144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132995625029) (lf 963869282075623476) (lf 51132995625029) (lf 51132995625029)) (node (lf 131407411962027) (lf 1103489671583268896) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1597507) (lf 1053928081825677340) (lf 1597507) (lf 1597507)) (node (lf 119311441764505) (lf 1080983764853276726) (lf 119311441764505) (lf 119311441764505)) (node (lf 132507191877809) (lf 7969660047360073564168) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888236565) (lf 16643981323) (lf 18143888236565) (lf 18143888236565)) (node (lf 15637995657) (lf 136351522422836) (lf 15637995657) (lf 15637995657)) (node (lf 123710025195735) (lf 8634085144969901506636) (lf 123710025195735) (lf 123710025195735)) (node (lf 1007707) (lf 8560036924712169029644) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1105927) (lf 3244337) (lf 8560036935707285307424) (lf 1105927)) (node (lf 1026919682631049378) (lf 125354526933016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14966989007) (lf 963864884029079596) (lf 14966989007) (lf 14966989007)) (node (lf 135805726957799) (lf 1103489669972656136) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5436219409) (lf 3473761) (lf 5436219409) (lf 5436219409)) (node (lf 1369155862660481040) (lf 10469425180) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834406036) (lf 8855392017465150701620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7315693645) (lf 1103475378334548006) (lf 7315693645) (lf 7315693645))) (node (node (lf 117657945956486) (lf 981868290710913048) (lf 117657945956486) (lf 117657945956486)) (node (lf 8338874188302428700867) (lf 8486457122796149047324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909905995) (lf 954875276826345530) (lf 52232909905995) (lf 52232909905995)) (node (lf 811091) (lf 8191075019440519381000) (lf 811091) (lf 811091))) (node (node (lf 86322065875085) (lf 112159246352438) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874766004360) (lf 15033172026) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 12986944728738600517664) (lf 9150548947436481200212) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958111) (lf 7674521155976508391444) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10268844169) (lf 3547567) (lf 7969786166841337839658) (lf 10268844169)) (node (lf 1400875) (lf 8412526029114077249560) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 9150503889449974857772) (lf 14027448525) (lf 14027448525)) (node (lf 9076870068535266164902) (lf 1103489670241091596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 7822194192156302082076) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 123151745237046) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856897071) (lf 1103503966308384816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214797321) (lf 1026906483658555403) (lf 2214797321) (lf 2214797321)) (node (lf 15369674949) (lf 8855446047466539712540) (lf 15369674949) (lf 15369674949)) (node (lf 999919527894007962) (lf 1026938369496236090) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 991349) (lf 6272559594774731063308) (lf 991349) (lf 991349))) (node (node (lf 6375596055) (lf 963886877550231636) (lf 6375596055) (lf 6375596055)) (node (lf 129207314768067) (lf 119860995244116) (lf 129207314768067) (lf 129207314768067)) (node (lf 7181492323) (lf 9150666041026793046100) (lf 7181492323) (lf 7181492323)) (node (lf 3326217) (lf 7969732111551181389844) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 8191075027137100775446) (lf 1597573)) (node (lf 1008894837687255184) (lf 1117015860944044043) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114912724082829) (lf 125359358771296) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930430971973) (lf 9150666044325327929434) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 918820095555379332) (lf 3211601) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90673421238059478307651596) (lf 8855355973274968883224) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 918833285130797108) (lf 14430150867) (lf 14430150867)) (node (lf 1117024664621465828) (lf 1103490770423824406) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 117108257235091) (lf 3506547) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104750433446281258) (lf 981870486713974812) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 48934106603545) (lf 1053958868151468086) (lf 48934106603545) (lf 48934106603545)) (node (lf 62129856913457) (lf 1044953869060997208) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972865490711117960) (lf 14630469643) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15503909063) (lf 136350985551916) (lf 15503909063) (lf 15503909063)) (node (lf 14832803997) (lf 8265096220299510841420) (lf 14832803997) (lf 14832803997)) (node (lf 16577781975) (lf 7305604284502109274124) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 7674755344256643710998) (lf 4630814725)) (node (lf 55528894341157) (lf 8412417942723020161048) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 810742494819418156) (lf 5436465227) (lf 5436465227)) (node (lf 9003074085041038983332) (lf 134704134053968) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1695879) (lf 3359067) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 9150566928849641881624) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632900) (lf 1116991671687921716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1071986469458690218) (lf 1103509462792863776) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5033746499) (lf 7896125283639350624284) (lf 5033746499) (lf 5033746499)) (node (lf 14564384921) (lf 1053965465221333046) (lf 14564384921) (lf 14564384921)) (node (lf 1085498367919587536) (lf 6124994647185017716744) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 33537051025429) (lf 981879282806915083) (lf 33537051025429) (lf 33537051025429)) (node (lf 15638143173) (lf 14362001462) (lf 15638143173) (lf 15638143173)) (node (lf 15101321423) (lf 8855464088253328293964) (lf 15101321423) (lf 15101321423)) (node (lf 1007677) (lf 8191120057635816423436) (lf 1007677) (lf 1007677)))) (node (node (node (lf 581639) (lf 3424565) (lf 8781695102167609573408) (lf 581639)) (node (lf 1026919682631049348) (lf 136349643374616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16040714443) (lf 1053936877918666796) (lf 16040714443) (lf 16040714443)) (node (lf 128108608413863) (lf 1103500665089097736) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 117658213859356) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 8265123228703135580212) (lf 1761367) (lf 1761367)) (node (lf 15906726117) (lf 1103492970520854566) (lf 15906726117) (lf 15906726117))) (node (node (lf 13745439023113) (lf 1026904284635267083) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953868503918561476612) (lf 8043744272225569259548) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 104576584825608357357895706) (lf 1053954470104891450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023669) (lf 7305658325498614562824) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682637) (lf 131950455947318) (lf 121506840682637) (lf 121506840682637)) (node (lf 99739700883462732043010058) (lf 16107044922) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 123710025179345) (lf 8855419056655101018196) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227907) (lf 6125012668180596998164) (lf 3227907) (lf 3227907)))) (node (node (node (lf 352267) (lf 3162439) (lf 8191264189316566958122) (lf 352267)) (node (lf 90068884478223274941366282) (lf 918817891968008216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948559) (lf 8634031084182186917932) (lf 16174948559) (lf 16174948559)) (node (lf 66527500755045) (lf 1103512759985618956) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 3506539) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751396) (lf 8855211860285916020764) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976631495) (lf 131948912001078) (lf 122609976631495) (lf 122609976631495)) (node (lf 13503521126143666798638) (lf 1103496271069052996) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84628054144109948558278664) (lf 1116978477548142603) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 117111747289221) (lf 9150611967044938924060) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869901) (lf 1053962166686400570) (lf 6241869901) (lf 6241869901)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053))) (node (node (lf 53328528777241) (lf 1026937269984591883) (lf 53328528777241) (lf 53328528777241)) (node (lf 1053962173263995074) (lf 128657088397396) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7181459491) (lf 8855446079352376918102) (lf 7181459491) (lf 7181459491)) (node (lf 3326221) (lf 7674728321559367811092) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 6125012669280108625942) (lf 548869)) (node (lf 10625756950164750401552) (lf 1117009263874179083) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 59928551710789) (lf 125358687682646) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772475619) (lf 8855491115348650704982) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 3342663) (lf 8560262136579375169606) (lf 81000833945388945089052676)) (node (lf 128654404575394) (lf 1035911484024471576) (lf 128654404575394) (lf 128654404575394)) (node (lf 123709085556881) (lf 8855419034664868462636) (lf 123709085556881) (lf 123709085556881)) (node (lf 1621361844068098150) (lf 1103496267847827476) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 3691405335) (lf 7822230220953321111580) (lf 3691405335) (lf 3691405335)) (node (lf 135804653068439) (lf 1008918473160097846) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192090831) (lf 1103503967784779846) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119307817394327) (lf 12080021515) (lf 119307817394327) (lf 119307817394327)) (node (lf 56630687948871) (lf 11543167020) (lf 56630687948871) (lf 56630687948871)) (node (lf 6241820749) (lf 1053967664244621370) (lf 6241820749) (lf 6241820749)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597587) (lf 3211553) (lf 7305658333195195957270) (lf 1597587)) (node (lf 11208532131) (lf 1080992560946429963) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301325) (lf 126459138850916) (lf 121510062301325) (lf 121510062301325)) (node (lf 107598678076773038304034852) (lf 9150639026026098540640) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 8486457120597125791768) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 1026919677798301748) (lf 14430134467) (lf 14430134467)) (node (lf 109412288176133265261609002) (lf 1103500666028621846) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 99516071190661) (lf 3449251) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124077) (lf 1080949679992520732) (lf 4094124077) (lf 4094124077)) (node (lf 53332287332377) (lf 1035945568885194806) (lf 53332287332377) (lf 53332287332377)) (node (lf 13577312605488510992464) (lf 7231754255613330292744) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (node (lf 15637995717) (lf 117659824472116) (lf 15637995717) (lf 15637995717)) (node (lf 53332690034719) (lf 8265105227498765598796) (lf 53332690034719) (lf 53332690034719)) (node (lf 13872496543863466164312) (lf 7305631306099873546252) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 7969714100451206758426) (lf 10000375941)) (node (lf 125905692565667) (lf 10200989720) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 8264952087519248678956) (lf 6375989323) (lf 6375989323)) (node (lf 56631493189671) (lf 675614719150833672) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473613) (lf 3539291) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 9150611964845915668504) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785989) (lf 8855355988668131672116) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584194667) (lf 1103492970386636836) (lf 7584194667) (lf 7584194667))) (node (node (lf 84022336846697872777953286) (lf 774702701744422923) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161584323) (lf 8633995046589074866204) (lf 14161584323) (lf 14161584323)) (node (lf 14564368537) (lf 1080989262411497526) (lf 14564368537) (lf 14564368537)) (node (lf 974965) (lf 7969669054559328321544) (lf 974965) (lf 974965))) (node (node (lf 85837127663781805736280084) (lf 1116987273641295883) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638077577) (lf 15704342582) (lf 15638077577) (lf 15638077577)) (node (lf 1008928926708973774) (lf 9150639015030982262860) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 2007277) (lf 8560181039900245147660) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1122313) (lf 3359035) (lf 8560054952304818077732) (lf 1122313)) (node (lf 10847144912192639614982) (lf 8264916047727113371672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712209) (lf 1053936877918699564) (lf 1712209) (lf 1712209)) (node (lf 135805726941351) (lf 1103463281961631756) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 3539301) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 128653330300956) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 9150611980239078457396) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175177901) (lf 1103478677137915946) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677910025) (lf 1116976279532273688) (lf 1677910025) (lf 1677910025)) (node (lf 15369543875) (lf 8412697168098940895260) (lf 15369543875) (lf 15369543875)) (node (lf 122610245066907) (lf 1008922871206674490) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023635) (lf 7674755336560062316552) (lf 2023635) (lf 2023635))) (node (node (lf 990878240020267148) (lf 131948912001035) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206509478091) (lf 123158993305676) (lf 129206509478091) (lf 129206509478091)) (node (lf 1013431976714764448) (lf 8855446078252865290324) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3482023) (lf 7305631310497920057364) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 7453178242589612261398) (lf 286739)) (node (lf 10805813393) (lf 1008926169741606923) (lf 10805813393) (lf 10805813393)) (node (lf 100344827939109294114947140) (lf 136353804124246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772442787) (lf 8486511200076538052698) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3375437) (lf 8781695128555888640080) (lf 95118293082253)) (node (lf 33538393350187) (lf 954846689523875864) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174948497) (lf 9150611975841031946284) (lf 16174948497) (lf 16174948497)) (node (lf 136905372803303) (lf 1103509461987557396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120623129) (lf 8412526031313100505116) (lf 8120623129) (lf 8120623129)) (node (lf 9076798002144061571222) (lf 1080976068271767606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16040943847) (lf 1103509465611436106) (lf 16040943847) (lf 16040943847))) (node (node (lf 119307280490633) (lf 1105978) (lf 119307280490633) (lf 119307280490633)) (node (lf 12027736550504854511622) (lf 117659287601196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 14832853205) (lf 1080990361923141690) (lf 14832853205) (lf 14832853205)) (node (lf 7986798647) (lf 6493929530858903093260) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3326241) (lf 6494019608349008805910) (lf 872488965)) (node (lf 11476983971) (lf 85772107743256) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 128658296356966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307766132901) (lf 9150639028225121796196) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385035) (lf 3490133) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 8043744270026546003992) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 1116991671687888948) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 131407546245291) (lf 1103489671180615706) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 981870486714007580) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 1008926169741606966) (lf 123709622509781) (lf 123709622509781)) (node (lf 132507192107217) (lf 5903624711100845686792) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119857237680274) (lf 16107233392) (lf 119857237680274) (lf 119857237680274)) (node (lf 14027382921) (lf 126455917625396) (lf 14027382921) (lf 14027382921)) (node (lf 105784551419033653416149022) (lf 8855419052257054507084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121531563521933528) (lf 7969732107153134878732) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 8560226083593100328986) (lf 13221666949)) (node (lf 125905692565637) (lf 117657945423896) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 94561892745260) (lf 7449862223) (lf 7449862223)) (node (lf 108203214782563847118798886) (lf 1103473177297993736) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957257) (lf 3342687) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 9150666008041444212760) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 8265096207105371308084) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584194661) (lf 1103509463061299236) (lf 7584194661) (lf 7584194661))) (node (node (lf 118207768879251) (lf 954846692946640920) (lf 118207768879251) (lf 118207768879251)) (node (lf 15235342531) (lf 8043735265026314502172) (lf 15235342531) (lf 15235342531)) (node (lf 16711884953) (lf 1080992560946430006) (lf 16711884953) (lf 16711884953)) (node (lf 974899) (lf 6125039683181291503624) (lf 974899) (lf 974899))) (node (node (lf 88521223397525) (lf 963869282075574283) (lf 88521223397525) (lf 88521223397525)) (node (lf 1044949476048404616) (lf 14227767354) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 53332689952801) (lf 8486466160781729382484) (lf 53332689952801) (lf 53332689952801)) (node (lf 16577847519) (lf 6124994653782087483412) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1188963496369373188) (lf 3506491) (lf 8560226090190170095654) (lf 1188963496369373188)) (node (lf 126455045701766) (lf 7822230218754297856024) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396644407632502292496) (lf 8412634126500250615852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9076870068535266394278) (lf 1103472078054785036) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 3228009) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 774704901438930972) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 116553870164022) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8855504637150434525356) (lf 1103492971191943216) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214797333) (lf 954848891969896476) (lf 2214797333) (lf 2214797333)) (node (lf 14295867589) (lf 8412724189696705167388) (lf 14295867589) (lf 14295867589)) (node (lf 999920078253867162) (lf 1117009263874179130) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 6375612447) (lf 1053954470104891403) (lf 6375612447) (lf 6375612447)) (node (lf 120410416439491) (lf 131955086458956) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859683) (lf 9150621005030519259220) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 7305649324896429572116) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 7305631311597431685142) (lf 1106053)) (node (lf 123705863905425) (lf 1026943867054456843) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912724082885) (lf 128657491050586) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731139264581) (lf 9150621008329054142554) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112711552835717) (lf 3490125) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538393350181) (lf 1053925882802421784) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107603027) (lf 9150638997438796218412) (lf 6107603027) (lf 6107603027)) (node (lf 16175145189) (lf 747680009367633942) (lf 16175145189) (lf 16175145189))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487963) (lf 918820090991263772) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777753) (lf 1008922871206674486) (lf 1777753) (lf 1777753)) (node (lf 1080995317913796814) (lf 1103512764549021776) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972865490711134356) (lf 14362402902) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15503777987) (lf 126455380754476) (lf 15503777987) (lf 15503777987)) (node (lf 15101305037) (lf 1117024657037197370) (lf 15101305037) (lf 15101305037)) (node (lf 16712130775) (lf 8559964867118130970636) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 7453367393773962166294) (lf 1409392645)) (node (lf 15235113123) (lf 7822122132363240767512) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 136355146301546) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9003074085041039229092) (lf 9150666053121420951658) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81605370723245044590002182) (lf 3424599) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 8634040080386325397528) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 981883680853540916) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407411765419) (lf 1103490771094913056) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4765294659) (lf 1080949679992553500) (lf 4765294659) (lf 4765294659)) (node (lf 15101272279) (lf 1117012562409111606) (lf 15101272279) (lf 15101272279)) (node (lf 132507057856721) (lf 8559955857719852957704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888236557) (lf 94561892663307) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335813) (lf 475190) (lf 14564335813) (lf 14564335813)) (node (lf 123710025195727) (lf 8855446073854818779212) (lf 123710025195727) (lf 123710025195727)) (node (lf 1007675) (lf 7453250294686092181516) (lf 1007675) (lf 1007675)))) (node (node (node (lf 73735) (lf 3309873) (lf 7453250305681208459296) (lf 73735)) (node (lf 1026915284114751620) (lf 126454038577176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040730831) (lf 981879282806997036) (lf 16040730831) (lf 16040730831)) (node (lf 131407277777095) (lf 1103490769484300296) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731940489) (lf 3490145) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 10469457948) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 9150539922645040398388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7315693613) (lf 1103478676869480486) (lf 7315693613) (lf 7315693613))) (node (node (lf 117657878806662) (lf 981868287690473483) (lf 117657878806662) (lf 117657878806662)) (node (lf 1613893) (lf 8634031075386093895708) (lf 1613893) (lf 1613893)) (node (lf 52232909840411) (lf 963882476215304250) (lf 52232909840411) (lf 52232909840411)) (node (lf 811059) (lf 8560009900915381501960) (lf 811059) (lf 811059))) (node (node (lf 121506572230805) (lf 116557292929078) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 15301640250) (lf 1663051) (lf 1663051)) (node (lf 12986944728738600452128) (lf 8265123246295321624660) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16510730462) (lf 7969669061156398088212) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 684626317392527492) (lf 3178821) (lf 8560081977201117233194) (lf 684626317392527492)) (node (lf 58827831877675) (lf 8486313005409049673752) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085573325) (lf 7896161321232462676012) (lf 123709085573325) (lf 123709085573325)) (node (lf 9076870067985174806694) (lf 1103490769752735756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3391851) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 8043555121041219354652) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 125351036928054) (lf 122610110881943) (lf 122610110881943)) (node (lf 61030076833871) (lf 1103509463866605616) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 48930482233353) (lf 1053928081825431563) (lf 48930482233353) (lf 48930482233353)) (node (lf 14295801989) (lf 9150593952646429409308) (lf 14295801989) (lf 14295801989)) (node (lf 1810525) (lf 1117010363385823290) (lf 1810525) (lf 1810525)) (node (lf 958565) (lf 6493920523659648335884) (lf 958565) (lf 958565))) (node (node (lf 1318945) (lf 981901273039798283) (lf 1318945) (lf 1318945)) (node (lf 981897982156300482) (lf 123159530176596) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 6913024067) (lf 8412697199984778100822) (lf 6913024067) (lf 6913024067)) (node (lf 3195149) (lf 8191093040436098662420) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 8560009908611962896406) (lf 1204359)) (node (lf 1335331) (lf 1053967664244621323) (lf 1335331) (lf 1335331)) (node (lf 121509793849541) (lf 126458870415456) (lf 121509793849541) (lf 121509793849541)) (node (lf 57731139018789) (lf 8634103170363527299168) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828891648401540) (lf 3244369) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238057828838834188) (lf 9150503878454858579992) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 954862082686631988) (lf 14698586323) (lf 14698586323)) (node (lf 1925227) (lf 1103492969447112726) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 11585104750433446281242) (lf 1008892084880850972) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 66526963769431) (lf 1080980466318344246) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856716849) (lf 1103512765085892696) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 12080037940) (lf 127008023044291) (lf 127008023044291)) (node (lf 14832738461) (lf 8486457149184428113996) (lf 14832738461) (lf 14832738461)) (node (lf 2039929) (lf 7453178237092054122508) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 8560226081394077073430) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 8633778871607937433624) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465223) (lf 7527082324569524437036) (lf 5436465223) (lf 5436465223)) (node (lf 1892455) (lf 134705744666728) (lf 1892455) (lf 1892455))) (node (node (lf 13825605766) (lf 3391835) (lf 13825605766) (lf 13825605766)) (node (lf 3288719399) (lf 8412724187497681911832) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 7822338320538517733428) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1071986469458493610) (lf 1103473179177041956) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 5570617411) (lf 8043699236229295472668) (lf 5570617411) (lf 5570617411)) (node (lf 15101272277) (lf 1080987063388209206) (lf 15101272277) (lf 15101272277)) (node (lf 1085498367919587504) (lf 6493929528659879837704) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537051025421) (lf 1008900880973791243) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564237449) (lf 14630469686) (lf 14564237449) (lf 14564237449)) (node (lf 122610245099727) (lf 9150611993433217990732) (lf 122610245099727) (lf 122610245099727)) (node (lf 893021) (lf 8560054939110678544396) (lf 893021) (lf 893021)))) (node (node (node (lf 1122439) (lf 3473717) (lf 7453250307880231714852) (lf 1122439)) (node (lf 1368103) (lf 774702702415675416) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 1080958476085542956) (lf 14966972615) (lf 14966972615)) (node (lf 131407143526599) (lf 1103503963624030216) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715081) (lf 3391845) (lf 10805715081) (lf 10805715081)) (node (lf 131953275011216) (lf 119857237147676) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232775721031) (lf 8634058110177997701172) (lf 52232775721031) (lf 52232775721031)) (node (lf 15906726093) (lf 1103496269055787046) (lf 15906726093) (lf 15906726093))) (node (node (lf 1677910037) (lf 1035911486239457304) (lf 1677910037) (lf 1677910037)) (node (lf 11953940561512599404548) (lf 8265105201110486532124) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 104576584816600607743361050) (lf 1080976068271767610) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007267) (lf 8191102041038283653128) (lf 2007267) (lf 2007267))) (node (node (lf 121506572181645) (lf 112155286781963) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 16643981370) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 123710025179297) (lf 9150566961834990714964) (lf 123710025179297) (lf 123710025179297)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619)))) (node (node (node (lf 614411) (lf 3211591) (lf 8560199070791429079082) (lf 614411)) (node (lf 129204227498147) (lf 954846689523843096) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206733) (lf 8855392013067104190508) (lf 15101206733) (lf 15101206733)) (node (lf 66528037642343) (lf 1103472078591655956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 3539307) (lf 14161207443) (lf 14161207443)) (node (lf 134152566751380) (lf 9150359765465805717532) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976631447) (lf 136347495383094) (lf 122609976631447) (lf 122609976631447)) (node (lf 13503521126143398363182) (lf 1103509465208782916) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 88520954929301) (lf 11543830572) (lf 88520954929301) (lf 88520954929301)) (node (lf 125907840311429) (lf 8855491083462813499420) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241869853) (lf 1117012562409111610) (lf 6241869853) (lf 6241869853)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269))) (node (node (lf 53328528777233) (lf 1053958868151468043) (lf 53328528777233) (lf 53328528777233)) (node (lf 1053962173398212802) (lf 131955623329876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15504023779) (lf 9150593984532266614870) (lf 15504023779) (lf 15504023779)) (node (lf 3162383) (lf 7674755343157132083220) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p38947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c88351e9808247a203bc15900ed4816240842ea407009c1c1520180520e0a8ffc22704ad47f61ce85109007117c33b40b7900602da8fdc54d0bd947e607491f788a602fa8fac495216d47ce07491f188aa02fa8f7c1890a1547b624585eca3d7054400c916aa3d3060403b51e78e3e11c28f2c87d0fd5455e1619156a3c7162c85b488b81d202fa440c87f101b24bc445480185b602fa3ffc0b7101a0522035c0b70ffe2004496891f0fd6220403580070711478629b85eca3bf434423951dd80c602fa8edc71908e5476624180bea3a347441ff51d7805e0222422d1991089460621e80572301475602b838aa3a702dc3ff892d113611c28e8c023017d473e02b800700d5201e40380b6a39b015c0b08148a397466444f47df80ae1f7a8e4c7ff016d1fbe3f7891f10aa0b4a8e3c05700e1471605b87ff125a1fac036425d84ba09928e1c167104d43de87b82d2922f24d448b875aa38308a415d51bf80ae00cc03451bda33221528ddc16101960afc41351b980ae01aa8bdc057006a01aa41ec5cf08e5209e02b917b119a20f4131800f000a209a8bdc0570fe620448bd51b78e760b7a8dac06109ee054a43dc91f10f546ce11482b6910f21cc44351b180920a9c8d7c22904a5466e8cd8200a35b015c061808500d646ae8cc87f8a35315e424c85a50ab509ee03e827a90d324d443451a7914a21cc3fe518f81b60aac8c74a3f947e04340888b56947f2aa408a8a3ea34b1f1449189351265468e28a81870a151fa63f488ae917f24d445f4925924e2492402c805016d22a649a88a8995719f46c34a8995120c4465551a18666453e06c914ea2d7037c8b5519f88ae02fa41ac0d7106921064968840a33b035c03b4839923e20e28cdc8292333247c3f7519782c208028cac059016e20340a64867927e219a3edc27d10821f6c8b651939086214c16747f7925e1fda85bc75b0f8a42dc48a51918c46456e3ad915b11b9463e024809aa30701f402d8225230609f441b918d925e210a8c5c213066545d602d9182906b00fc04d47e3906a20f43ed87e30fd622148ba5189900202da3efc0b70ffe20043ed87df0fd622048bad17500d9461e48f8880a30b20f44668884a30708941325181867a0e2a8bfc33d09ce0e428becc3504ee2f728bdc0690006051a168c2d1016d214e4978852a2f3114405f5177a2ee02da406c80d123e20028bbc80321e2051a168c80505a2215e3f18856a2eb001c1c5514f83b2453a405c92d101545ce02c8033019605848b8c06922a302dc8a887ea9033241440c516f83e2051a8b6c851059945ae0c28076a2d324b441a516780be01da8b2c229051121f6496887ca2c710fc02e81f3016e1ffc40087db0fbe226c440846f0b4a0e228b0c0d10402457e05b9151104945760798150901f203c482883a904f051c0348809901624b43f541178402045c413892f1011456e49f8914a2b31f8c41e48f7926a23da12ec83d016e1f8c402425584aa006c12e5157844a098a8aac0fb0361454e16680b710a2454649687fea29f011c04d514d80c6089c136490f8e521f9e3f3890ea29700740148252a293038416f514788ce10ba874c78106de166c26947ada1d2219a299c7810a661eb28a2c23104661dc288cc59f2231450e3c9877d0a8a1eb23f4c7e9125545060fb8332a27f024421c51358342071a2ebc7c50bae44d4499513da1ce00aa89dc5d50ef2125446988ab097d44e60248256a26f174c4549135926a2342899c781093a14d42ce812509a943a649f885a90bb1f14874885ca2631e5c29d912f8efa1eb248cc9190eb544b62448740903b2074455c927115544ae0738332a253231446c886ea24f229c45ec93f117944963be869b0f51448e10985eca243156c3ad88c1124e2462459c93f1165447e3088770a23b249c42e511b85ba02fa308c025004e184288cc20f0122079288bc7910a42051427651158ebe42fa889c59b0dd20dec21751118dbe16441f6842ea21f1e9c2e9910d924a249c469510b8efe18d43e584d2a203117c88051098a0a13f4082510780be038403b51058b2a0872881c2fb01ee04d2289c34b0a25440627a85c6a1ff11641a583fe85fb1e0c17e50fd82fe03cc09a50fb826a009412c50f9859e43de41a892d10a143d605d821ca1e7220c878c905101d196e329865b0ee143be05e802aa1db1ddc31390eb8f8a2384874c927126d439e115822d0ee1439622d83fea1c701943d487950f2e0e82870c73d21bf118c05f50dd81f212ba86dc7950f5d232649688c8a1b303cc09b47b18a961ec286bc6ed0f9943563be87b0a1a71df43c987aca1a321f4496889aa19f046c122802a8a2711641fb450d8a261d9c28650cd8bb61f32865c345082e432622883f6a18f129c254876f0ec20bf4862c251049200aa861c6ed21831d8485fc59f0f9942f62be87b507b61b2c85dc55921731f1445e90b7927e24c2357c6af050942d61178280a1671ed436583db0d5142c649188df926a237a857c7c51096244449c50ad8ec242ae37690a98b2e1f32853c7b50afa0f6c2af50a58cd209ca851c5790ab5428623d848d017d427e08181aaa13b1dac3b3826d0ce537f684e8de70a3637f284ec51f0a4a374a84dc4a1094600aa84cc6cd186909ce1178272a12f15e43da85a50932156284ac6d10b06103a3d3c7750f4d) (ReplayFast.packedGroup 6 0x1fc03c858b038a104444a881ea56b016c442918722b246240058264a56701fc22488d8a563036405f52af8032094a956d119017d4aae2c88572a553193c4758914a54f012c04e52a58fee21fa7e0c0cf018603347e052a3867a4a861c5929fa3ca01b2941c45f09fa4a0c2b382110b8d43ce07391f0927f0164273893f21e6053294ec7830efe096294dc0352533033403652978c0e1aea94ac59903d14a4e01a838b252347948dc528f807e0272946c0fb24114a2e2df9289894a15b2943c0fb03514a163768436a507159c84f52818a9a17aa924d24905bd49fe3188383077a163c26a45b5894a16342da856ca4fb05440ab84f7033949ee07a81cf035149e612a825724ef0ba417f4089819200e42068088a4eb1e94343520b8dba482a939c1a9035a040c2b65193851a088c8c9520d806601b2332c60f2419197e32f86650ee149c62cd926f8f021f32936c59d0f9949ae1d083cea4d316ec2f25267869e0d343b84427884e077404e52658e1a1f5a931c45f074149868d58086a4bf1fd44528472a4bb07743e6525b8dbe1b0292cc7130fad495e00c9166a4ab180431a52538db61c1435f52518e660b7a927c3c9032d493603080bea3f347e4414524b818600bc8dc52498dca1f32923c59b0f9908061008084a48b04dc09f80f705f9490e298849d21d149062e8846ea47f0cdc1c4523d8e0e02fa91dc873107d48e60798156a46f01848cf523584ca48ce009838aa2af0afc321871d0df50c4e1899156a2df0c248b7523185ca0c72917c40d010d400680083c11ff548b632b83a08e6f1cdc3e6522b81ba077c213809ca453219c49850f991b2201c3f5888721f1489e8738256a1f301b40038388906f0afc321871d21f209921b0c265106e20fc43c888711e60d841c6851b0d0948961a183a0a4471c7c1695221866e0e2a90fc453074148763cd87d6a43703cc0a8431390762194189521989161d1290bc461017d48562408744a3270af48c9827ca4271b7c3e65211a1d6189245cc8b90eb51fee45e855884031fec4158200a41f46648e351f9a33246e2034c1eb036a00c403451e98dc20ada1a4c07d051a0d228ebc17123712116073821c8fb72114036434984461f6a1a3c349068e1dc28eac1f311b147363cd85bb0fad0ac615887cca393037c0c591bb8082459a8d6c93711ae174a8c1c897126d45fe0219166a2db45a48b65173a2b21fcc03650ab808e0764855516382b2471a882d18507150c563d28314a1f74664036407180ae01c2871c07b22c51f6e15e87da84bb016c12e47e380ba1f8a867c1ed22e5428e09390cea12b033c237483d888220f249fc44722fd24f603c91ac92771df487149398b3a441249ac04d21f524ce03291f8925f07b48e6492d83da46ea493c43f23a9247e03c91d692330b0c8c147b18efa1ec2036c05700d901be02b806e8d531ecc35446ab8f661aaa353c7b30d4d1a963d986a48abb1ed42ae45598f6a1562312c7770c49098e02d8262811301e4044427d80fa09f20d1c07b0345069603d81a4871b01741c6438b80ba0e2a042c07901090f7e03f83de871301741c4439180ba0e421c7c05d071d099e02d826684d7016c135426580b60992134c05b04d1053602c814c829301640a4414b80b2052a0a3c059028d0f7603f83dc810f01e4043491188d6425217cc77b05f1130e3bc84c289831de426044bf8ef212fa1f0c07f07c10c763db831c8abf1ed42af455b8f6a156a484c7b521450c8e3db832286431edc190431f8f6e0c7a25ec7790979189e3bb86268c431ddc31046238eee188a3d4c77d0f51241e03091e8920b249c48c48b7924e22da470c92711c1240649a8932912324d444847dd923e1f72477c91f11dd236649691c88fb324b43ec4889925a240243ac92d111121c643a887090c721d4431484f90ea213a411c8751045205e43a881691af236446b48c591b2231245cc8d9117122be46c88ae912f236444b482191b2208247dc91111f523ae48888ea912b244444a48e39222238a3f2c93f0fc923d649f88f490e721cc48448f390e623ca467c873119d229643988a4919b233448348f1919a23c2419c8cd1065232e48288ca9177241445d4865920a2192415c905105521e64978878906324bc41847c5927a1f1249bc93b0f8924ce49987c4926324c43e2491d92721f1248dc9370f891d6e48e875a922b246c3ad47e5922a1d6a00ac7e500291f863f080148fbb1f7400a47d98fb20052034c0cb00ae01a28abc05b22ad45be078805922dd46a63da91a8a2d7017c8b545338f2e14ca880c5df2201436e3be90daa207013488146378efe18da180c7830601429603190a484db018c136426f80c609ba138c06304e113563c084d482a301840a8415580c205520abc06102ad054e03081528c6b1dfc31a463d8efe18f231cc77f0c7118ee3bf863a89b71e0426d44d78f02135a269c78109a513663c084d885ff1e0c17f43038f060c0a3d5c77d0f551ebe3be87ae84e7018c139519b8dd21f32034d19b00d14576030817f22b94836306802a90972444425520b8c021b02855c0d9013a026c855821ca41301840c28150a3d71bb415a47a98a761e5c3d4485380c206148f5484390a6210a03bc05f00ed467601f805f233901c60668070874301941d051c3819a470a413c309104d2236439888ca40f)) (q (ReplayFast.packedGroup 6 0xd74237913b0b024f6aa35c159203151a63c987aaa8cf0964a32c6eb0f99518e24a84bca5270cdc949546180ca018424e85109d473a8c869545f82d63cea815cfcd205605bca2ec1631e5940ae0308fcd00be3cbe79d815f1e5d3f360ba817102ce3f320a6c26b101e05327afc06300c2017c7af81672055516e03280630e1219d2a2cc5930f993a8e2a787930a2e1eac29d86930d320f0c2a2898b00c2265c4ca89a71346515c4c787910ef212542f88ea309da0b9c45c5457928a265c0a2898aa8ab1bac1269453a6460bf280cc98b128a0c2c4c24f5180c2017c80c8f4502c63d4280cc17502ce4062a28c6eb0c79513e2ff86728d0b088443f888510624564478824304ce0c34342544da2ce512e00d826ca39f1fc444191cf0711209e0b38826a8931f8c13254478ed61dbc11c54458b2607a2a21c22128830b1c132543f88de43ee87d889ea87b19749c042a5845e0a9414186db05bd50ee1a283f6a873159c0d854378b8206c2a1ad14504d906962ab81a4a8670d4c3b8543181ee006c1748134a85f15a4289542d809e0e0c26783d2a85703fc2808156a853075409f528b8b220f949455427a14217aaa12c21b090e17a2a11c1e5252a508607a81b0a83f1174359835307f14b462dd852f0bca1274968850aa83b0844a084b0f91f6230a51ecb0f283a28f40888b52a83b043408a8aa4961f29d4587810f19a1506e49188df0c4144862bf87b505ce068489053f981060cbc9fc54198e12505e3cc87d6a82b1e1c3d3521f87a2487c1ea54138be61882a08c5990bd1503e3aa84b70c49501e1979406a81b1f2ca05c1e503c6011c04f540987da10da9f7c5ff27dd501e36c8083123a225420a540585d6048418054038b06460c48854018de617d435253ff82ea05ec2ec53fd8dda026415b53fb86ce0de401553f9839a207426052038032480a9fbc04b01454fd60838302921b238448647958f2a1a4c3d553f3916613b29f8c589021e4eb29f7c68d0c694fb63c785f5216d4fae28b90d2a7d3041c25f53e78f264f9634d87aaa7531b2c9d453e38be21ddc85b50398f26153c8974f95a0723e542018f90a07310142049038a7c31e543d553df88d646b29eec2df06654f6e9ac85d4a7b3150486953d78f26152c89753d58432065a9e9c21906654f463ad93cf915e12f29e6c4bf279722bc3ad53c98dc61f329e3c54709a94f16303870f0d854f0e3b682fca783238c42f53bf8f3a47f29dec5950a5e4c129ddc7c51046072a9dcc58d04394ede2f98622a74b06849d253b587b61a929d9c3db0ab14ec629393af892e12fa9d6c4950a3a12fa9d5c27707b6417a9d4c5f304ee0f6c35553a790c622c29d2c27707b64132328c6510ee14e8e48e87e70e4d4e8647d886ca73f243c48e539d923a238c310539b91f61a9a951c44525454e6697286a6a70b1edc1939384a71b14e49c653978f6e4e12914c1a124520c7a9cac5bb0bcd4e4e01791b92356247a9c8c7e9097d4bb6976891aa71f4c8425e538da39a16ec2f5873506654e2e3ba87a712464e2646f89010ea2188a7d4c1bb1f514e1e025809ea70b1b3413b89312707219c18e4235846a08dc3b85381844e09ba9bfc0e909214df6224833d0c920e429bdc649071d4de603f844711b108fe110823ea6ef039405f537585464dce1148280a2ff037c8bf53718d9e4d029b3c06126cd4dbe2f98624a6db10142018f78a6d71f9c4945291a5220e220b4cf8102d23daa9b4c6c30dbe0fda00ac88d00294d9e032850ca6cb11843eb536381ce03647bf529f887e4a7c1c753618d46464a9afc04d02754d761ed8f9ea6b719a41374085a35602129acc8d7126d4d5e87f851326ab1b7c35e47ff80b21ffa421c2d70dda024c15b427b857a0b34421827aa6a70af4111828d04f94d46226864107154d3e07d8156a69b0abc9a5c0db013d4d262cf809903d14d1e5d98bb50d022eb29a1d34306654d1610c859526594d0e8f985eca2771f0c28c913aa68317c4311533f892a146425f51918be2464299ec12305fd4cee09582fea67316543e653378b2a134a99ac4a50add04fe07a81a8827304fc00c8138a667127c8745331893e134a997c6db0f994cb62f685e723e60cca995c8e111f14ca63718744a5e74bcc2095327923a1f9c396532581ba027a991c76d0c754c864578936a63f15e42ea531d8b1e127c26a531b843217b298cc3ed0b694c562cd9314a62f1b24961531586de1362989c8a911be18843aa84bca623127c26c530f8d2e18d2986c6cd126223d4354530b86ea4c2624e84d6a60f0dd426d5305893a1352981c8f5108d4c0629f84d2a5ff0dec31d52fd8f061f3297dc8ab10d54be630086baa5ef16441f6856ca5eb208449b52f391ea223a978c53d0a1d4bbe46885d2a2170dd488552ed915612fa975c87911394ba623586d1082104be09784d8a5cf1814301802aa5cb23d449852e3893e15b2970c75d0f994ade2bd92b68423084405f52df82620c0296ec12509a94b6e3be87cca5b304540e552d791324b56427829ea5a714fc2f252d18746134a967c2d906654b3649882e510ce0c8a8d2d1a50f4d4b2e16c8740a5930b9419152c78a8a4492962c22905054af603f807925794b0e03f807d25754b060988302a57f249447c52bd88d6104295dc5f30d554ae622e8716a56f125c2af481f80f6) (q (ReplayFast.packedGroup 6 0x1aa437087cb00f601f429f85ed09b64cdc8a7849f29463e7c3588f9a92bb0a744ae489386b6224a4f1c07f1416425c50941c5930e0a7442486c5038a268635492bd1132225442786c513c2268437089e493c31dec3db8325123926864d089b7864a0cac4db49a18ef61b1448e87b713ca1b744bac07900fa278c4f789b6903f0cb419589770dc225aa17bc32d065625aa0e2c987053a21243e586c500f601fc03c82f70bca179c23381f701ce084c10c84111132208c40f89a1038a25dc19681c8838b01fc03c86c51092119c2088899109e208c20087cb00f601f437086dd0142278408381c512ea25ac19589ef847a0a7a4f0c07b00fe01e426a84db263a427c8658f9e903f10044c386c5096204e440f86e10142277c08881151285277e03f807900fa3dd43588f7c903f25dc51f881e85ef0a7429f89a105ee224c36e895d8a9615344b048938a961534512831112b90bde28b88490ef61b1403f807906b6104c449889511c222ac26184bd0ea6503c17b891c934321243e586c500f601fc03c807d13fe1b8436e89bb13fa0cac11e829f109a208444b841108ce17a40fb8213039225c24b0ca2906222582354c8490f961b1403f807900fa286437086dd137e285c195823d053e211c42688bd112e104c1ab835b13f61aa426989df0a8e287418889588d5301ec03f8493093e157c507429d8d520c943628849053a268437589b693431aa4192832d10921b1403f807900fa27bc35588fd112e231495e841108ce26844f049f1842650424f0c9e10f9617a42f2854b042608644be896d061e250a4d0c07b00fe168c2ae89a10b7226724f7c5f313c51aa63628849053a1dec03f807d13de4b0c35494010d561bc44d48755282e27c42d187b3123a42f444a8a11257a16e450b49f1a82e168c3d986c50dd6247485e8895137a4af42dc89be93df1b143d989ed8ef64b924efc54b142e0d6c2a289fa853b1ecc3bd807f00fa0cac986807f00f201f4857829d0e3e26e648e8895082121263bd86c500fe01f442486dd0dd61ba44f789b90f660cac97286ab0eae4e144ef484990921dec36289ed0dda1b7c4e08a1f06561ecc97287b300f601fc03e86ab0eae24c4433832313c52126362807900fa21249f089f10dca1b7c51389c511ff4b0c11e832b25aa23fa4f8d3e10d8a01e403e89f113721b6c11e832b13de4c0e14f930325854f8637386ed13e1212642489810dda264a424c77b0d8a01e403e823d06560a7c42794db0d8a01f403c823d06560a7c42388f52586212447086230cf219ec34089a927c228a436f89f2a9c304449d654df83ee53761648332a9b71d443e254d98a62134aa6bc53d0a195356012801904b101ae0358001001a4a42a69c309129153463678620a99f1db433954cd8c021b7431b5369a6d21af2a65c0cd2891532619b838ca98f055491c819ca98b037405054c388ba1adc38b5449a5425122a60c79b094a170428554bf8b824cd2a5ec04d02792cfe2bd8b3ea9771a0433f8d84a08f0d6c9b74df19be2411c36886cf1b75411e6f88e2d0daa37126f8c6c70d961b246de4c7d98fa1b4c6f84b3f8b12161c59f4fa9865a0cbc6264fa19f423ea482354b98b2a1352a5bc1731e592a765628a9d06b62aaaa5ac0e901ca17aa486c6cf0c4e24343945439820650e2a59c5d108e54a3e06b928ea9630a8c31894af8452095aa56c49f0add44d62bf9134868f1dc41a394ab8c1600aaa54c33908060f72a53c22f05055296081856b0361528e0e7909ea94305d406591b8a93f1964138549d807a187c1af549b95a22b8c11e8ad2a773074c9dc81aaa8fb1664a3e4fd7a28a09ba79acf3502ce3f5aa4cc51d0a42148c6f44a098daa18824fcca0913f2147c4fa4a098a4a146c50454418c925102a4bc59f03d152562cd84d8a9271d843ae8514a923074404e548f8af6125c25e548d915223442ec5359a6b21762a45c5530b8d17862b481aa840317843e640c5838203141005489932a25a408a89849f4307040da8fa0a90f07d42738148886b164421a40878382031404354858c6a520e3b584d8a9031dbc3b48514a8ff089412e5175858645d2a3ec6e70f9951ee0b281ed04093d9e7b384091e554ebe2bd93aea8f31f9449054779106461c878918900120522a3ac5f30d92188aa39c5ff0c6d51c63b587650a2141163c190be8ceb17c431046718cea1d943384fa783da3daa7cecf9d208a06ec7d34f9d838206d47ce546f87da1aeaa36c6ed013210e2a2dc79928b551ae19e83dca8c31e6ca3052a180260014950502b88020e0a1acd0d30a9e0d644a24ea38b224bf274bc06100be40aa1acd0d30a8a51a474b83590d32434c29d8693132e26544cf8779092a265c0ac806100be515c4c589a3134e391c3c891170be20c1445c43599d4651a474b869921a6145c02a80cf22621a4c4cb8995092a267c2c0946b006a25044c589a3134e01b488b835904c21fac45a87d91152042499f546b892a160425e88a71166445c4c54e97a1a614ec74b52a58fd621f41c44f8ba54a021a74bc15900c6018402f8e9728ae3cf27afc6cf27b53a5e7af80bd0b8e434ca348159077a018c28b8ea300ca018400f8017019e51ac0b390271d323a5c812843f02e205d401a83371f9e404c09b81d90366164c7c5922f25fa10343fc87fd0d8a461c43d88a50712) (ReplayFast.packedGroup 6 0xffa832c4670e4d41862cb92daa0bf1e7428550578f3217fc33b50538982412e45788e4a08f1e6433b4ff98cfe50527dec76b0eca142a7dcc37127dd3eb61ab86349f5703ec0d54fa591ee242c3934f9f89521dc27cdc497256e449c25e4f61a23a2302790c45d0e813c661ce94c0997714942614aa1a98e066a51fc325259128f616b82ba944f44342ec4a1f920a23e43554a19845218ea50bc5f1279528561bf8a13849e18ea508c4810d2e0dc41e74a0f8eea1de466b4a0b8bfe1a3431b4a0186e218ea4ffd32b0c4527ee3638e3093ef248c3d349ed861a279e1888a4693cb065c1df819293c708bc14449df875a19dc34e49c5851200940d449c38a3e2a824e0c6c70d922dea4dfcebd1e42173c78a49bd864a0cb459549bb864a1edc96649b99c6e1b3c71749a193423c424dbc7b70f6632ea4d8c5250a32336a4d0cebb0b9e3c624c0c58927f125e6067943e92ef1664a1149758b16501a4b8c05124fd25ae06794b292cb033c8e7496181aa488a4aec0cf253d24fe0fa893e928f0afc8e1493d8d92411a48fc329226923fe01891d691fb15ec9d841a583e60692461c591281108fe019823e913311349bd4893819248ba426c0e9236d212636892bc908f1b9490a406982da01a241ec0d310791cde017893c8e5f165498046a980a252c22aec43d2951021e01b8086884f167ca3642f78d924dba158c79b25a10aa63639400853b19ec9b842038b024cfa0eac0d9084d0726061891e838b0c944b240b18dba4be2057c0472455029605286db038a1b74511898700f21b1403e86e1138a0cac11e829f108e219c4b289e6814b07144d880a5015e01e403f86e70dc6261c05882551f5902c637186e7118502be0e289b10dc6261c0e2829d0d5202943e5807900fa02bc14281c908a202c403c807d1f7201ec7cd8fbd05ea3dd40e78fa50bd2173c4df823d142d0726052807d00f2261c4248401053a071435482850dc60fe4014801d03a902be4c381c5053a1aa417b80af014a01e403e8987038a0a7435486e304aa07220eac25b0393230c7d540b184aa3eaa057c987038a0a7435481c9109210043e587c70d8a01fc03c807d294e02bc233872f0e6e114420883f9111e0d2c05840af930e071414e86a90392529c4248401050600a41fc845d08b21b140ea87b30d8a01fc03e87390ce202ba0eac7b300fe01f43a18691015f26a44f680ae816319c447a89a9015f17d435540ad8c925122052c987038a0a740ea89b1014a03743e580d90bd2072405786c500fe01e403e86e3050a41f483c90570b9e26fc47f8a16814b072405788490d8a26dc200809f008e00fc05081b30f661dec0528001015a01ec03f807900fa02c483e904d1ec23fe40e8905702da46e43f8882b0406173c4dc40b18802027c00d8282815f21243e587c70d8a029400080b1015e01fc03c807d05161bac37382b1055e0aa4511907d20be41cc96188fd059e225c42a8859082610448cc88a50c3e01b4239907f1ec2172c1e4907a83ab261c0e2829d0392212420087cb113202ec06e83fb07f200a400e834506a215bc449855d0146075426c89b1130e212420080a3136e1b8c12d884c91271dec373808f12f20cb44494899909210043e586a9270e028404f801b003a01244b083f908a20a0c4db89b1109b21243e586c500f601f4371884d1186412c832906103a217a482985cf142e0d6c4fd484d80fe01e4209888f1132219c427896512e91aa60e4877b0dce224c19289e6839321243e586c500fe01e403e8a2703921b8c1958a1f047a0a7c423884d117a225c209841106ae0d6c23389ff128e1aa44ae84d3093a127c4f1496580f601f49644961803a011c98883fc928f1f2c969455d81760a0c01483f8853b07144c388490f961b1403d807f00f201f42d1829d128e289c0e486e3143e08f414f8847109a22f444b855d0826284c1ab835b13fe127c269895d8a8e15144b04947930e1dec0e285a3053a224c4d886e30d8a01e403e89a513024c0c461c9a5047a2602449c7b30d8a1bac3738a2325ca4b0a14ec32d0656072414e89790dce25aa14ec8490f961b1403d807f00f20a744e286e313824b0c47e8897118a104c2ae835706b626f44dd849f09b2049426989470a8a0c444e3429d90921f2c362807b00fe01e437586e714464b0c47e8897118a104c2ae835706b62854500849f09b2049426989650a8a0c4451641c9944e1b9c4e141c5930e0714449829d00f601fc2d181c90aba2684509481f88d6174a0e4c29d10921f2c362807b00fe01e446188c7112a208c95e84110d52119c4ae85ed03ee084c40f81c912ed224e4c388490d8a01fc03c807d0dc21b744b888930f6a27dc4de8a1113ca08f41ad829f13be104a4fbc987134207124f2c9710dba1b84362807900fa26f450889f7047a4b5c4f249df909e22624d0c29d10921b142dc89a092e31b844db4893930e07142d1877b0d8a01ec03f889321721572449c9870ef61b148c186dd130e071414e88490f961b1403f8079257a104c20886a908ce27944b882130bda224c2dc89f692e31b143e5898710921b7403c807f08260a7495e86a90822119c4f289fd0dc2100409c8a0b0bda086c05089df147a0d6c4b8810d12a1282e449854b12a20c4450349fd843247ea4f2c07f00f21b14424841108ce104c1ab829d257a)))) (q (q (ReplayFast.packedGroup 6 0x4eb2ad9c6e525b556c62f986a6ab5f1ecc87594129bb316042bc8dd8a73724742f9939aab5b0dbca9755ab8b860f942b84e2d9c5a13b28ecc5c50732143223ac47523b12c3e58786a4ab53019490b55a7805212baad2c3990e2d5636195938ea9c75634484440f87b6103a99fd33f12354cae3bb94e29b774cac6dd552189321694a9091a8ab47499c1d055a18eee4a7aa7cc35b29f1567e023813a94031ba4500559d894e48aa84bce2d212d451e1eb9146ab37129c1ca8354a17b15e485e8558ab33116c1fd559788a20feaacac8ab2b1d564e1eb8357085d563eac784beab2322f42ad558f820e0bfa89bd137291d563646088ab291d244e46b8912ab1755a402581e6ab1312642d29116ab0f1bc4a0355858d3251a2ac1c3790c7156061138672aaff0dc4217557d8b06160465f557b88b60fe2abcc4670b46174aabbc5ff259155d637887d6a61f1b8c98748fd822223f2ab9c70d08fa1cf26ebc79d1bad55c61ce83d290ef0c345df47d98fb221dc1af556f8bfe18e2964c39d25911a2e371868aaadb1b8c31e4dd7873a19ca6d5cdab1bad55ae25e9371912a22b2662ccc50db21b2c62e4cc59a1a1b346284c49a6e233146244909892e2422ab4c1e303ce036404f50a7892e429a6ebcdd70b0615e46cd4dd79b3a15f46eb4c7f8e9a4e3a63ecc7d0d8e1b3463f55678eea1e1c2fa94791ff155963c587871a35558e1868bbaaac30c345e0555f8b0215ec7094cbb8b0232ea7cdc57b1f354236846905b0b9e4242aaec5791bbd556e030805f0331556622d845d280d555e2fa86f30d4d337e3da87b319bd55563c587891941554e3c591a4aa9f017c03280b9017a553aaa8d55114e6148c66c55518a56147c538554f89220f3aaa6c0492a974d34199554981b60b7aaa3d34f0325331636c8cc4aa8b160c2bc8cc09bf32af42908df8aa87127491555418176171aa9fd0ff2a392a6e2c18579153554f63da87b31c3554ee3da87b31a6554e62c185791a09460e8c18436a7bf160c9ef5537868a0fe2a6cc49d0b3a5362a9ac49d29b1321e2d290bd212d31c663886cb0d9a1b1c6394c85990a38643668c86990b1b1c3698c84992b325436686c7193154cea9986cb0d9a31d2a99cc970db2371aa98c6cd0d8e317a530c31114c154be2ce81250a8e136aa96c49309a54f263bf93c89f731ba47dc552b8efe1ba485f55299a5e15f46835527a1ce094aa75c7b529d5104623580830821371641a83ce992b38dc3698c96868f1e641a34c7198e2371436c8c94aa4b16142c18b46944f289c3d3552383fa4f6aa90c8c1116e445a638c6d10da631c2716c8b71181322e71686d30d9e322a716ce2d0dae3252a8fc69b079554760a8851496d716142bc8b6aaa372de436b8afaaa3312642ac5517aa2e15f42bc8db8aa2f384c2c18db0aa2b44743ab82f8aa270cac57f55118c161dc2a87c04701b6026aa86d50d1c2615fc5bb550d8af216145b64cdd998615f466e550baa162c342bf8cdcaa1715e42c28b0aaa130c34542c3111509541e3c092478dca491aa82d0b10f4d46963ba91a4a763447447082f927621892a81c79d0ee12be636486cd15f14ec61ab810709b136ce6d98b4b0b062dda6d9c58b0b0a36e25a1cdb30b0616145a14db39b66162c5b74ddb8b1e127c028804d09b10d4e37183529b3f376c2be8d9e94331b8c9d8428394320a0aa80cd150af2345aa7fc23d17f14b2e37392caa9fb53f42bc857f16a153f66eb8585169d53ee36b8900a9e315eca7854f9a8264f3e9e788e4a9ef125ca7ac4951bf153ce244913e96cb16245b2513f8b3e44faa78c35b1f35488e91187a694eb0c3c53a4a198c0a286230bc617216d53be1ad90eca9db1b541ad938e96cb15ec2c08b6485e324dc85b88af05e212faa75c497271d53a61ad9312a9c70caca7154e785e242da6d5c57b0b0e16046d554e5803a459aa71c23d253d53863ae875f0cd950462cb9410a89b0384a2654db89164a02a63c8f111091d663ac82f8a5cb4b9447254b18c1609b2a54c581163d528e475864ca91b0b8c3c787e4a8db1e1c654538f8ef24e3aa1fc779126e22bca705433890a17a2a11d11b0665504624285e4a81f1e741ce850aa8131204348873ca80f1e4c3eb54018a9644929fcc8e10c4619e43d553e18092028a9e5c35128654ec634a873ca6f7146c2928dfaa6571b249954353805200741a953718d9a1b2c61f536f89161cf299fc8e11279387e2e78e1e9b7736ec36b86d518e136ee64586d91b754cae36686cb18dd4c863b3856e853f42bc14f530d810624dc44b841286a70d4c1a282530c754c0e34b863696832d049818b3b0b062d42981c5850b1636725a0c5870b0216245a053018092027297cc6cb0d9236fa977c0dd01394b9645784c2a5af5234261468b8bfe1a2c31b4f2188a23c8296ad3fb0c694b4622883f8a59b4c8426152c98f3a19b2961c34b08b20fe295fc3cb008a0f4a95ec497092a37da95dc51b16bd4a7e3d985f30d9249fe8758622a45f0f0c269522b8f361dc2911c923117e425a90ac0bb07fd475e3ce8676a39f0aa495f8ff8a3870c3456a51b7861a2f228c1c3ff08a210e2886c5d5221a1e9a097c59b06fa04ba89ac7750eee339a893d27b0bcd432e8948322a17b22fc977509f91f641e283fc01d04b141f6253802aa0f31b2495d507386a6) (q (ReplayFast.packedGroup 6 0x178607d85e0ad9f180435e56cd8e0a1cfab65c33103255b2638286bca95b163ca5656c7ad6e5b164c296b513655ade81c90188a931524869554f8dda1b9cb5b86932a9d5b0e1ba86eb27dd5b063f891b8a8071b44a0149f9933e14ac28f851713f24b744a956bf8b062402b5ec44d0442441296ec59d25b95aee35b83f892df16042c2896e903f160c40f56b9834246a2b5bc0bd0dc21b9c38b53c78b3a4f1a4eec2e5064a0c7a4eac9dd08d62752b5ac30d13155ace23383ccad630dd498756afa1d628227abc79b00ca018425285c10a2905762c484c282b705740ad8f56ad5b1edc17287e4ad570b843f253678a764d9ab54c49527234e443d356a7a9fa08ec13a82b4ad4b164c04e56718dce0b6439f562b86ea4fba50dc4dd13f2281428c8a1aac471f1c8554961858225824a3c309128d4c0e36d9302ac130264b1555b18d925822ad5c5912b5553f636495b0a40b166c9024b6596ca53f250ac6ed1429504e3649412a5ff1ba497f48c38dbe230a424c583109151de2c99622a7db1bacb3853318b1e4cc289ac77b22690ac62ca82b0a5231ecc9f64f5f8eee3d7a8bbc05922ed10ce02c9476886310cc3e58430a20b1924882944092cb46e40028264925f05844b290f1125e00440019290ad47010c89e54fb8eee53eab50c39d0a7a0f4a9c4c77727115a7e16b80bead3b15f448d56838b1a5a0ab4dc7890a461e9ab4cd1cd08ae02fcb4bc0e906655a563688900ad270bac17f569181ce467ab47c21b017d5a362a194b8ad17122c3a056898e1a02fab10c67f2c415a1e1f2856c903b15fc24b810f097e207448f56858cfe4692b41c5b90bd138deb418e370da2371ab41c6c70d963722b40c289057159fe5268311174928f60478a3cacfb1af485a8676acf743842f256798ece1da4082554581ae027a66ed54519b9418e301836d0c6908261049062a9d715eca755547aa8e0782b3bc213252959d61078332ace7127c25181b0ace318141238636a6bf07a40f280f526bd59be027813aacdb1814834566b894e0d52b21c2512c8559a613b90b2853709dc14d566786f610e2643c579190d59961b684a109b14c0e38186bc9f3f1e747cf5075a0ea37a42c18da4a0eb16042c38db8a0d31b8c9815063836207927e1d06320ea3f0c14a9068a0c7418c14682991f75418e7d7829120c5598e5e68587179d59862c085d8ac47069cb11565f84ee0c72449c0510c6900e601c88929e6b3cd40b8815f1e8d597619391a4acb703ec0a852af804a4abab2cc3450055595e16c82baacab118428a5231864a48c2b29c6a304f959461a883f6ac9f018407f907d02ad59363b782fe941f1dec507564b895e03e417f56498b2612b40d396492af615cab24c5932c5215bc1fc81a721dd53d6afe94f51bbd590e862963f2c85591e1729384ac8b03fc3b85643823e0bfa9e1d3c30c6d590608f802aac7f0ba4175802aac7b1294b14563ba80a0c04174802aac7329242958bd493771dec4dd56378a4a33bab1ac2ed0ee101ae02e806aac6712546b856318b324b6ab17c0f701f21dc2b16c209017d58ae2cf92848e6f3da439b8fc8ac53164c2b6562781fa1442b12c08f03c9084610880bf011e25dab11c4ad0add588636891a4ac3f16643e64ab7811e0b5c15b4aa99552146c2948ab69ba3148c5554c779bea2b3c28e8e0a94cb31dc28d852914c931de63b852314c52aa66e885231551587624b857b1169586e1ca83d2ac333204641851d14d1585e1858a5cac2b05442885613a69e078ab08c27507ae1aaab07c23d1739583610685ecac171da489756098be61a92b03c30f14b158161868c3eac070c3c52555df892a300aae6c57b0b0e3412ac8c5372bbd368e6ee857d1b454fa62a691ec916b564449844ed8af612543c881452b9a13b40cf88b503c622a49f45601ac0215ec2be8da4ac03377c2c38db0abff456c14e51fb88fe47ea8fac79123e957f624b84991ba957ee33d86f30525121e24395f988ee02fa6fdc59d09a92afe55f85231bf557de28f95f6a27308a489c4ca797862a161868bac94eb29d45428ca694eb0c3453a55f78a562acaafac51f1b9957ce2bd8d2ea78f04949e3553fab3254faaf8c79d0ee252ae30494aaa40b1b941b79204abdf229c25f55ed94a60c3c5e0552d86ae54b2af5c36909b157a65cf95e7861e291253cc30f14f14fce9f98920aaeb168caba55e58d9242c2557c51f0a562abaaf1c531260938b624c8e2cabc30c3c52654098dca5022aefc39d0795577625386092a05576e36b86c9192d469e8d3846eabb31c24a0c873f23e61cf29dbc8bd12110a5e2e287d685271b5c3bb8293120224c494f890b11ea1ca414695b085270a5c48588df11ee4edc14995b0abaf19f460f55d5861a34a299fc7770f664cfaae9c48f0e8551e6a3c87a6a1631e9c85893b6956314a428d8ab0ab77237c45493b72b7612faae8c8b31241573e24c85a508d60f6c85e4e2d8f22051471655cd8f225732716c5a51c5957360a28e2d9c5a156a3fdc7fb11b9572e05b88cb0b5d572604a9496ab8f238414e55c5916a13b2ae1c2e30f222412ae0c19f03c556ce2cf95b2ab7f17c448b55bd8cf2436aaddc10704760c023cbc7970a764492adcc46b26b127fe11d82fc852f17cc394828f052e27fcad84c8b99161b1c36686c9191956de17f95b5820e) (ReplayFast.packedGroup 6 0x1cc083819700be1f1c0e081b51d620f0473a8eaf01364a3c7d5842f07ca49a2758c5170f9217b40b9807500e6041c0cb805f2c1a3c5473d8eb10ba2026c9478fab139a4a2c934d69f066505ce0b99268af0f1e045fb53958f9207a48ce8e4aa4d31df452e87810f0659fcbc3852514a6145cbc687c9239a49a4b489394af73084c2f3515ba2b61882bd1c77d0f025e8c6f957b7858e0afc77c57b584425ece15f8264af63024c15d57afa3ca01ba7c5c4230705032606496d1080a3e2abd6d6d1066a0d141c4843f1e194e762f8939caf57033c8bd57a78efa1e0cbd357a9af1a25caad7c6c92b5d5e9e66d877d0f02375408a8b62af4b171493257a38efe1df43c08773253e37aabd0c7c70e7a5e343ae876121c202fc230850aaf3f1f1c22a90e0a65b5e343e4932caf3b378c2958aa6af371df43c0878319ae2ab40868b5a958314942948ac0af2f2d6c0888b1299d31dfc3be8ce902222b3c33d8ac6af270544012826eaf1b1d743b0806100ca1442bc4c20b033959ee3e3847d0e7a11841e9560d8cf2145c3e4877f0efa1f1cb068cd92f0e265c6078c070a4a1a046028c0d16be122cb3d4ab38a522acabc3c77d0f02293c5f98529181d583633c85170efe5e24bc985250a525e34b068a550d0219f452d978714ad5e36bc486790efe1df43c1978d022a4d1c5d697870cfa2ebabc6c6790efe2b8c340867d15d25e1c572560d8f925e5cb0686790efe267c60e978d2bad5e5e083875d0ec25e5c28880610cf21dfc3be978d2e8e122cbccd5d718395e5e3e4877f2f2e08342f38505075e0652bcbcc1d073a575abc9c5172f1219e4083877f0efa1e0c5da89b30222045452e8aeb2f265d1cbcb875d0f8e1d8405d839908fa438428557978efa26cc3e3962d017e5e562478744af271df428b97890f062ed408a8aeb022229744d986792f1b041c3e4875f0eba1d841ce85110a165e34336579182222b3abc3c75d0ebe0e7433687610a16118c28887c72f0e4932674c77d0f062b2c0888ce8af1f0e64231850aac5b1f24b1680bf01b607a2515c6790efe1d7c3ae877d0ec228acba3839d2d42142c336807521bd5e36231924d2f1658b40f4578b81ba035c1e957898cf21dfc3af875d0efa1e043e38761132a2fe460086810cfa2ffc5fd839d0cda142c23180bf2f0f123c3a280e107a533663c08bf296bf1f2424689f5842e17b24e6c7810f062d7c66c81151b9525ce3c0878313ea25cc08a89ccaf0b0b94bc1c27706455d6637086070d79286636d87052eb21cf234ac6950dc62864bacd7590e7d5bd637996f505515e06303870f0d795dfe3c0926c89e319dc2789434aefb15d49438514aef74534136823105f90d461a8856507fd5de62bb87ccaeef04fc955429b864e0a6abbad31313ed5dcea1a8676aee31c3c336576f808e028abb6c2e905f95dae375824d28e55da63758636aecf037c10e57658b360dec26957638f321c3c337576180ae016402e8f42ae5f0334392972eaebf1f2c0f251bda37a46fabaec7812eb7163c3e65759a3e6501a887c7890b4a443aaa2c7cb056d00fe01f95448ff715ec24b85f306b628241ed87faa76712649d953038c0e4c0ababc73329855d56374863c883b10740239324aea7167426c57518e064a5aba7c7c903c53e660e081b51f3153267028acb0a3a37ba8c2c269230a5322ba6c3e906a95d2e22680ac9fd3030c0364fe78b36136a7f2c7790b1224027efcfdf1ef53f767ee8f729fc73e047f181b71fd13f7e7f381b71fbd3f767ee81b71fc95d267bc8f731ef61134110833722095d1eba18c2d187219ec6195745985a583c5da5743ae8630ac33f8c26ae8719f43408c309e8f058c0ba81791e8d5d06b178134ae7f116ca1d573d8cb209ba0d5c55303555cee11a8280a37b46f41665739867a11141c557378a7e52e2b9ac0ff02ad54de2289536ae670b9c18f545d82de07dc7e6945c84b70144015836d04b50d267bb8f7106923dd2b98c07d057a0a348a9572f857a0b4ab96c04304b2094cb95c6eb0c695ca6117826cae4f03ec0a95725808204eab91c45906960e82b90c643288620fc47986828d0b1914342838aae3f4ad41c5971d801a004c12e571b868a55eab8cc44f0886174ab67c6dd2d9d1576393855d2b615c5e37382b4ae2b0fb495557138b1a16e42b7571181e6054ab87c2c90e595c363ce839d0ced5a6610c85bb2d3217aa98fc5a5263d5c2e384866c94c3298461f5709887a11c212dc05104b55c1e2c293daae0b58fc015811b05fd5c0e2ca848b25a55c0634086cf2dff1ddc9c5874b0e9249fab7ec12b0a8e135ab7dd65b0a2931e63cd87d70b82299e22d83f694c731e4533852514c55be66408c890a4e29a263cc52b0a5231e2b0cca652c315bde36f92daadeb100c39356f38c0e19ba790cf210e0e1aeab78c4a90a215bbe1948900addb0c345e256eb81aa11048a956a78be6238c47d96a70c453e967d286a4add30144b2c56e78b8258f22add1290ab54e6e3bb939aadcb1edc0fe832926b14dc62c3851912224dc4a3154cb857e532ab71c6d117d95b8636386cb17dd5b7e36292f90d765b7671786d51b8d479e06a91e6a38b015c8e256db81aa0b3c23888a510b15276201949cadb3112c91f56d7887e5b56271923eada7038c02f91f0ada3111419e8388846f0a1414082370d75))) (q (ReplayFast.packedGroup 6 0xae406d809c91ff181412392fe90132dac5b9857f1c2116d62e0921c886b0cbc2c2890083a31f2c39e4069941a07440b98069086a0bd447f830d0b6a04545de81070f92202456a4207a3f2081a47fc1d10666283421a811505ea01a40e88173020e1df460787c90efa2bac404c1e90c4e14f476546278efe1e0c73a443583a20ccc03484350c4e5eb4070805f0eba1d8405f87d712e611848f7462783a201a4083819d0a7a5eb221ac06903a2041cbd68435033a13dc0c9443581c2017ca7f406983a205cc21a806902e205bc1888ebb1c960ccc9038eb307923af43bf8783077e3ad430f8bac80d307441998783148a10d40e8806905ea041c3e4877f0f021e0cb3f8115145e07a48ce862680d310d40e881070f921dfc3c0878300d259fc12a8115055607a451740698062019c21a830d05ea07440b98eb31d963b2403480cb29423ab440487f12e4e13dc4158ecd0e43173c0f782048c4f39d47264435886a1df452e45b583a20cca21ac1d102e205bc725843505ea3acc25dd207066510d6083877d0f021e0c66b810f272a2c4a0e8c1730efa1e043c1833111fe1c844e684350b6a5e4425d8cd714f6057c0b8810f1626074478883c91cb507463be878304263394236846b03a2397406f897a83a31df43c18cc90f921f1c3b083b107920ef47298e451cae3954213843909ee0cdc62681d11cbe0b2c724856f21c6338225dc17311fe1c8421a85b50c4e0bccbc881f70efe1df43c087730426259c7888e3d07920ef472d8efd02e22ab45638ac309761b3c9ac496791fe16d4313820f04260cc44b381730e42273421a82f505e65e4433c877f0efa1e043b9897b07620f241de8a2b140a2ab45638ac313a2160494f8acd07ce02fa502c77d0f02044460049678efa1e044b38111140928ae47f84350b6a5e443e4877d0f8e10bc4e881711caa3964bd48e5693a32b0c2358a9e92f71d743b08ef32f1a1c7cbc780be8c4f1df4bcd8111022a29022dac435139a23fc3be87810b6a189c6fa811504162e0a313c9cd0a7a05cc19889cd1e223bccbc6871f0c4e3c7a2dac2150efa1e0c4e880bf073217148d14435939a23fc198877d0f8e1e0c3a0843513a216d4313c21521be02fc23091a28b6b1e043be878319ae1f1c3a08a7b021e2c4c3c1877d13a2083cb44443591fe1df43c08c0111fe1dfc3be8111022a10d4563820b16f910d6515811502220bd419887c70e821bc44e687210cf223fc3e4877d0f021d843df85810b0e15ec25d862711ba23d466c897b2b620f5c2da955f20ea2ddc21a81d10ae516d610685b516d933665618a9f157a4c642da8acd07ae56c2515c11502220bd417983310f8e1d04390867911fe1df43b9929f12f6259c5208acd041e48f24bdc11506621f1c3a088ff0efa082c4bd8b81042a48f24e6c77d11fe1e0c66c8cda8e4323fc3be87810f061c846ea97a319b51c8619887c70e8a1dfc3be97a7139a1c84b5097468e43273447f833103ee05cc3bf877d0f021e0cbc887211de2394c018817114f62b1c556867b19d225741ce8eec8e431df43c087830e4a1c847888e3d1cb614dc0b88a7b155a2b0c2c08eee939b23fc19881f702e61f243bf877d0f021f1c3c1805f01be28ac7888e3d1de214f429b83bf2f223bf438e87211e2e02fc22e842f20ea3bbc67389cd19ad3bbe3be87810ee60bcc9ac8ac3022237a2515c8ff066205cc777853d1de61c945154eef91fe0cc40b997910e4a1c6c77c8ef301be017c47f83310f921f1c1d983bf1dda02fc22e842f1dde3bacbd4c43f0efa1e0c01d8337071221fc43c840319922a7c088835caf231df43c0878319d65e446fa57a791fe05cc78d8f150a7a14dcbd380df07660efc7848eff066e10fc1c4821d10fe06cc3fb8039233a39eabd3c77d1cc205c452e48099c9a202474a578faf1e3c7ab2ac3e70d75468e3ae8761234525ce05e875d0ec2437cb2a48ff91fe25cc29e97a692e723fc1058215066205ccbd497a712e60c34506811515a925ce7798f110f8e1e0c4b990df1e3e1d0438f8bb292e71d743b08eb10a1523fe4b9878306220c3c5cf480991fe03bc404814aaf4f1e0c66c8ba6af470444bd34cd999b25e8c08a8a4f04162b72bd3c77d1576082cbd357ad8f062e9abd1ccd90f0604445d3560d876214524e6c35b199125ce3be87830b7f29144f68a5c82e71d743b0851702e616fc4b989cd042a3ac428594ff8b8a02fa758c399017d28363be878118021e04ab187810f062e924fcc45f017d27362df81730416336475889cc92e73ac428b877d0ec25e344b989f914194cb61cc8510939b273429297a6a4d315a42e3502b819e03347784fab9d921cec76042678442099a758c5bf043205ca2dfc1730a2e041c2df819c9d5f47941c74e7585560952417c82f0f022e32417c77f0f0253fa2dfc1732c1a145c083805f032e39d403a882f06ae336499687c90ebe1d743c087c70f061d8492683990a16115486f85bf08b610bc35d8dab174a1e0417982f52ac65e8a73ac4b9105f583441783bb078e3bfa417d60d1d5e05cc03981590efe1e0473a8eb11dfe3c541d485d101a63c2421f8207105220bc8c388a52f5a40ac2374eb18efe1df41da83c11df63bf421f85d101a6081c414882f230e22941c784730c7e1c6434e4eaf9d7a0f0475a4e758366145c3e4817300ea) (q (ReplayFast.packedGroup 6 0x461cb6884dd2fae07b4beac1eb2fa95f663ea8f86afaf5cf402e807f087a034c46c889b0792034c21e8f812fae4902b9ec2bd057e0b047ba8f731f0e08bcb9e57d787824db2be8c05d1eee0354019806d0fd621f4be88f73057e5ea47c3846308ba3e0c7be93792da207d40f984dd2fab3dac9a78f6cafa33ddc06a803300da1fd445287f310ae1fac43e97d10c7e5f4c7c3846308ba3e0c7be96d109ce137c7b58f81030e5e4abe9cf7701aa0b0438f8273059e0a347ba57d1887603548c08f7d08ba3e1c38f828f851e11cabe7c1571ed55f362218f86af97089c7b897c723b95f267ba8f711eee0acc1468b94af8f08cc1178f75047603847bb82b3051a0ed41d48f850c72392c5ca51578896455c7c157c5a93a3dcc1e483c11f023de415f816b06120f1c7bf96d71106221487891590296003c131549da93a5f0ea4f8f86a93b0cc47bb80df07823de492b844d00be0f247c083c7247e3dfc8c3871f01aa227c23884731ffe172c7c192eb88b602fa92bc4dd25d6495c7b552eb89c61a1292bc0df030a495c0a9468587923e02296c3370a5a1a147bb80d50e4a5f0422e8f7d24024baca4e57c181be531e02f80be9177033c036468580ee3e041df8f79066e064421f92071ee2392c01e8685289a3dca296c0771f020efc7bc833703223e1cbc3871b1eee481ca63407780ee0e1428b867908ce0f2a03bc0df00be011403b833d1efa14b422e80be8a5b011421f8f870c8214b41c784e322d63daa296c71b0c8214b203bc0771f0e19049a8871b0a5b2214478927480ef037c21f80770712138c26f8f6b1f06118c926407781be017c05f88831176037c2318f8309be172c3d280770a595eee06a872508e525c67c083bf1ef10a3e226892723020e3c1478f7d0b5625c47c154c78c82392c9a894c70d050d4622d8350a8ff01f4a3f48ed878e3e1438e8649089a0f147c087a50d0e23b443e91692f755efe1e38f7e92c35ef442a8960af7b1924226918710725eee1c597ad80265102bd4c0d52da70b1cba55537882e54da37dc0d103de1bea8abc43f2da63dfa87bc45f00be02fc06f8f6f03da3dac282934e906f087c11282891ee91fbe38e82bf22ae110c2278f7f1f0620dc00296d30fde3c9241bc71d0c860afc87b82648df71c7432182bf2f4e01f40058f75106e0994145883f050a21cc34f86faaf4f0afc02d825d05a2087c112828b05023dd2451c0b31efe5e1c7bd806508b2228cbd380be91470d2c22c871d0a260ffc200869f08e2455c46688a2af4f3dfcbc38f7b0de20b2433c87430e3a5e9c7b681eb03e207cc7b78f6b1f061414b918155030e085c86d8f81263a37f461c57a78ad23e0c0fa81ef1ed63dbc07d97a3841e06a2bcdc8730dfd5e467c3978f8faa3e0abc6c0eb21bd48ee4a38f6aa3cf471c79251d382ae50ac07e865e92e310fc8e989031112461c44d838b23ce0cd40098337080225c47bc51d385821c7c21f86fea32708540a84971af0e3e14160871f087e5cfcabd85650d3e25c47b891931ee6192437d923b04c9464e38f80d523261bf6b948f74851f0034160871f01aa10fc02e880723a6229443984730dfa160c19e83370682003406a843f00ba399473486cb0826223c44a88f5123a1aac14782d0af0f258432082c10e3e10fc42888890dfd5dc644287f326a2001c03647ef8fde01b2b7cc71b0e3a3dfc4998f768cab110c067871f24be471a328c6550ca15036372940ca8bf02fcb44926508aa1d026bec7b31af928ee51b8a3b0a4a29029cbc04d026d465e294852b1bc113e619382e7272d13ce27c84f30ee1406e27e850322893d4e8cb8f5302ce406a8cbc17b28bd408e7648ec3081a39ba7c7c0cb232d3e267c48295051a3e3a7c4cf890522408a531ca632df15d5628487709afb1ed43db8d7c9ffb4db47fe4fffaeaa3ffc2048f7eaeab10342018f7ca1f7033c87d92009d2b3b2c74a8ec52cfe39fab85c45b085d396672a889d1cb15c263bf8783044e0962a59c43f29655bce2de9264a373110c8dc567f89c605ca9c9c05107053e2e0619392913b012c3bf87811f15203620192010d460f7e44e880d07bd56e6027813c9f170d147c555118c8a3afa900c4032e11472e3bf8781003648028dcc0cf08e6472c8dc550582e61df4a8297870a363092a82c77d0f02146428f8c00a9ff09cc9c082b8a99f1c0cb7954838ffe10cc0088388a8bb09c4b949302a72b329462c823d1a713f362c0858515b53cbe08081a894333f34a2e8f2e8bbb1b6c86a87051432501c39e85a30bba0d6298cc37119c94a7e1b89754a3f31e6433951ef8b0656e28d1c76b0ece5c2a871c46b0bb132ee1ad8cba9fc7125428d84be9fbf125c08784be9f433e847f14fa386ea54d27cec5950a7e4c1a777c4810dca1cf2587c3db0d962c3c2ac4ebd8dda42fa75dc1bb1f453ad67ce8fde9ceb1da4a6748f38d0e23cc41f4e4b9ee2187c7bc4e49a30e0e2a71ec7990c0e5dc2708c4a50ae933a6014802705d93396374863499b31b2c3d9877b09320f6cae188f90d492dae2cd837b29064bfa5a9c7b30d96162c4804b318f325442597cb2f166216045954b2f8b0a16246b34a2b804e12ac0d492aa94275414a094a0596b616045bb49d18b0a16045a949cd939a35e42c28b2e939b15fc2bc8b3092f70f942db856c92e71bac1c08a1292cf) (ReplayFast.packedGroup 6 0x7bc41e97bb08de1c7c7c284011f0e144c32b85532e4613742d751b99ef21744b9083b52eaa3c947c3803502ee1c7c8dc57218ba23e14bdd84432e423e1abaac1f708ce019416483b52f1910f606984671efa3ffc21e846eae430194b9083b503ee119c164978cae43019440790deadb31184bee56d7907e45a444387eb0716001c0375653889a0174162807d22bf034c1988f6f03de457c1b0549d85be10fc22d827d1efa460444288cd293a3dd416286a30e01527622d8f7d2302221c3fa80d3054648347b8544d9eea087c3edc2c52ca509f6069863f289a3c94a4e8f73270209cc8ee826f05be3dc47ba846308b6087c14580331f0e3df416286a30fb609f2a4ec6492fb151360058f6f11423df422d97dc886710cc1c4544b858250aebee8f76a4eb05947c050dba38e1fac405916e81a7033c06990daa4af0eb47bd484d85462132920c2350511461630386b70cdd034606880cd21b73dbc0058f24a19f3e147c38865858221924b8c1671e4925ae22091c48b63137cb6c85b11196220a497c1671ed523ce273838e91df0a8c16f48658e3a0b4a42cc065017d20ee163843b0dfd1f760128e67046608c4113924d1ee2055c0a8843b006613740ac87dd1ef650acbaa47dd8c825ebc1c74721845e3dd41138f7109ba00a401082c51f0e105c86f8f8309ce3dec33486f988c20e8220bc2c51f0e0af47bb8417125d1a2631f82708a5b116c7c144f781ca49321e2c43f006622ec3fa88a50fe623c43f5888910fa033c1e28f870e3619049a8847308e21a0c8c083370b061b54209888f11ea1be437f82c520f10f1601988bb0fd621f422e84631efa3e0c8c096d109be139c7c08f6b0c7e00cc45d87f110565e4c0c38f6f06c3033c0ba8720862b002c7b788a11efa1bc4069843f070a0f241e08f811ef25d2419b83152966490438c871f08023ddc8a4800b1ede1744069843f04e218fc1c5888310565ca4136944d2eb200a40ac957b040a07bc7c14315807a0cdc21f805d113e461cb6b923f07163dac26e863f04e63dd403e82230fba03b40ab414d9f0a173cbdd4077867a0e2a005c00b1ee614b47c280df029a3e1c03b8f77062a481c8b38f71008a392cb90871b2e920ebc7bf43158a5a3e1432182c702b206440c28f811ed60c2418a826880ef14b47c28643058e1c741e28f8100ee06147b587a5061223cc134407780ee3dec2968f850e3a45fc1d48f711c965c820a6cf7306623ddc03b814d1ef50c5641d8865062901de2968f85078a3e0415f80770c8a3dfc1dd8f7906c206147b584e3061246121b0c52d1f0a0f147c080771efe0eec7bc83370c8a0afc06f916722fe00b47b88e4b04420d821e2c52d1f0a06441e2917f1efe0ecc7b884f71ef514b61da8f7b24ae0cc47bb97c510a63daa005c00b1f0a0ed4a4e8f7a8017512c06f916703223e048b58f6b00be19e400587a51ef6138c03b8f7f21e60eeca6b914d04e2392cab790db1c0113de296807712e1002e02f80df017e114c7bf84611f0e1c6c22f8f8308760cc47bb80d500161e942e58473113e23bc34492750c7e4e041d48e4a829b1184be0400b87663e02004c0090016053220bc07d0cd23dec02e86591f0a030405d84171e4a038c06f97dd1efe3dbc7bb843f0e4a0af414682d1059e07bc42c8f83114a13dca598f80882f088c11d86691ef619647c2863f018202ec019806d25461fac3f687f31efa21044b5883110ae3ddc15e828d26a60904167869f1c961c941a28f7f082e0fe24b5c0e91efe25ac21f84431ef619a47c3496b81ca3dbc0748f7f018200cc31f807d1cce25ac7bd895d09ba433c1628f870cc2199ca3d8f6b2c8b139cbc7547b82ae03f4b2250cf80ae433cbea88d892d703947b780e91efe00cc45d863f04761fac3f987f522d223c4452947b1ee619a432e8f871f0a1c6c341896b1c960e947c0547b84460b0c13251d381d23dfc733843d087e11042218f7d1ef63e0c7c3850523a65c8a497c0e11e4a03947b780e91efe0304bf38f73125e5fa4137492f8182038479280e51ede5f9c7b9892f1ef651ec137492f81ca3dbc0708f2502c207b403e805701d23dfc060892f09ce46fc7c187eb11b20b14bec547b8182038479280e91efe03947b797e71ee608c4119802902c202ec73383a109e63e048df85d10fe220aca3d57e99cce10f421f84411efa3dec7c1901b2e455f9e0f682c3104d5f960ac81612fa305447b551bd857a0a348de57cf89ba139cbe7528d83ea07cc0f78f6b1eda3dbc94697d11e495f8e43e90a504e63decbf0c63f071d203e7c287250592119c0fb80eb00ea0ecc7c085d102f2203a8f6c8271ee5203e52d8a530e8a1f2c8f641498d3e0a22008c011002605244078264801f220c44290f122b205240078264afbf0ed44508f7aafbb017c07080be8bc34a542f057d7871647948e3488b857e222c7bb572780ea067227bc1ed03d63dac7b6818909ee5c9a450c0d300ba10f403f88a11eee5cf4beb889f231207bc0f681eb1f063dac7b680fb2fb652cc8dacf81031246d2bedc71f2fb12286069843d07824db4bed88a103da07ac7b58f6d03123e04920889f230e5b4426e934e91435f6c0ac83c126da1a14069843d0ba24904450882b04095f6e1e0936d1ef20384069843d0792459c7c080192482227c8c396d12dae13740a98f6aafaf))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc40988a500160ebc1d483b31ede3dfc7bc8f810ba210f48dc8f7700025b64be64147919e051c0364149a532051e002826281ff02b47b58147016607d40f681f11f063dbc7b6800b0202040c79280ff1ee6052c0a4936310b1052e0568f6b01da137427a8169029505260008f77119e009c73383a10c7e197c1348f87107e1c7cbcd4147815a3dac076814712e2002c1d992751edd00060568f6b119e03b400f80bf2fba03040728f251ede05840f6814722ee43c400096c081ff007c05f80ad1ed6009473381f503da07c47c18f6f1eda4a0c080866304dd02de9ad8f86815b03ec7b680ff01fa009c00f8e6712d63dcc05680bf0182068c7c380b71efa06947bd81491ede039c27b8f7704ba07cc7c185050742228c32d8f8484bb007c05680bf02923dbc9b181a31f0e13dc7bb871f088603044b58f7301f63db403d825d2f4d05260d28f7b016e3df40d18f8712d6052422191510cd63dfc30383ad2ec5052607d8f6d03d609740d18f87003e02b405f80c112d63dcc02d807b119e009440288cd28fe1c040a48f7484bb06947bd80b71efa068c7c3896b1ee603ec7b6807b01fa233c31f86432e463e1427d9109074e0eb41da8f811f063de47bf82331e4906960d18f87003e02b405f80c112d63dcc07d8f6d119e192422681a4816f068c7c3801f015a02fc060896b1ee603ec7b688cf089202dc7bd8649034b06947b781eb2e3d0696060800b2e963c9205bc1a31f0e1124056896b1ee603fc07e88cf004e399c05b83a10c7e1e643b886070ca63e14b7c86ff120620e441b8264816f068c7c38449003e02b405f80c112d63dcc02d80fb1eda01ec07e88cf09ba44247c181f30aae02dc46585b28347007c05680bf018225ac7b9805b01f63db403d80ff01fa233c01380251cce1f443ea87711f0607cc0d18f7d088e4de42ab80b7100e2144465888d0b6613740d282891eea51fc31f87170e32446c1698f76834b1a7c30383e10df20cf47bd41a38d66572a056c96b1ee621cc0568f750876016c07d8f6d00f6233c0d18f7b08be11642308f831efa3e1c0f9855725661a8c40387eb111a0ce20d1c96b1ee621cc0568f75044a10ec02d80fb1eda01ec46780ed1cca39a484a8f8708c611747c18f7d03e6155c19e80b72312201c12e8819230e2234323864b034a068cb6883e107ba0c6418d84e50d42478a84ac225087603ec7b688cf2882192441f947f110e07ccbc98f83067a116c7be487392d603ec07f80d324663dfc22a84510aea21cc707cf25019a032c7bb8b6986623dba439cf6d01a63dfc2288f7d08aa3e0c2ab84531f0e002c0f08873078e19c2439c00b1ede3dcc0698f7f08a63dec3248b6903fe11ec70740ad887625ac7b980fb1eda233c43981f303d63e0c7b7846308be002c7c38f7b015a3c92439c43b12d63dcc02d80fb1eda01ec46788052312201c8ac9187111a42547c3887308b23dec32497ad2f2710ec1c5487381f63db403d88cf087625ac7b9805b100e223484a802505123df47c3843b00f6233c02d8807111a46248cc91870d3e0ce42ab8f8308be3dec3248076867310ec1f0833d06723dec7bc83a9074a3c9443991c6a12b10ec012846108c611747bd8f831efa155c19e9094ab970ffc1fc85910add4d5e35987cf0ee148ce00f80c101a645ee05f84571efd09ae919826aa2a303f407d844f089a11247c18f7b1efa4424b91466b804e007c21d844307f211d47bf46638cc619ac3b8509582920f8270fc85710c9233e467896b804a09b2467cf73057e3ddc467801f017e0b0c7ba802505ae0a02467cf73058e3e1c1618f75004a1c4c144488b858e3e1c22b888a8d6b1f4435a877091931f5c3b286ba90e705ec7c045af8b96110406988a5119e11bcbdd84011f0a144c1d385531ef20b142d744f39e4a172c06991c70882034c3f587f511922294279846e8b5b530c7ba42c580ca172c06981f503e607bc7b58f6d1ede03ec0bd917b0fea229421e834b08b24ddc7bb82c509ba172c22080d322f61fac3fa88c9114a4254279c4010a26154c2d642c58742054c32b81590caa3e1a119c0570b96145c22080d3231223648cc889b22f6425421e815902d2100428985532b9613740aa42318fba399c80d8f83046208cc2798f810b963e1c1178f75058a01f422180d3074e0ed47bc8f2500ae0f7c9ab84a5228a14247b5816903ea45448bd43df8886119c7be8fff087a1a8c19c83de8fbb00a41d097230df202ec21d845f1efa3e1c7c1807f10e63dcc11782331eea1b0c35187dd07620ed41d38f811e4a3de49b685cb06720f7c84a47dd845e3dd416282271ee208cc7c180d31f0a387c792803312d607d43ee8f6a9c3f3e147c1846700160ea41d98f6f0bd618e47258e1e90e7117c7c1843b043e5e4c7c2871b1077190c1638265107e21cc41d579387620ed41d38f811e4a3de49b685cb006a25e2bc6c69d2e8e3e12baac443089a3dfc4998f7a8b63173c0f78f7b087e5d5432085b0aeab173c0f78f7b066e10fc1c59187113e20f438d85b19f0a0f242d88f80ae43116cbee845b0faa3e1cb908f6f1ef63de479297550c7e1924bacc2711ee55d5621f80d302ea4a4ab90cf7b087e034c00580e51e4a47747b98649058e51228dcc8cf110e3de406991b91ef610fca59923f0e3e137cbc851b98ba2034c8dc8f830882) (ReplayFast.packedGroup 6 0x3dbc37d942a83d7002c7b7843303d643dc7b6443382ca3e14a2597dd1eee034438e843300b6017c000885510a220e4959826528863df410f8f710696010c015443381a20b4a0bcc2bf087e1914bdd889f230e20e491a416589ea16cc7bb973d02f23dac1e38f7f00163dbc0698685087e07b40b284e308660034a41443382ca10ca2d9c5e10b663e1a2f0c3c71efe002c7b796d90b5e3dec4508f7c8b670f047bc83c71efe002c7b783b51ef616c44508f832e423df20bcc1792f7d16b6068820482f316b40058f6f000205e40f781eb1f063db42828f7b11423df42b481b082f316b40bc8f77078217842d98f830a0a5c822f0c00b1ede5f7c7be45b382f23ddc2d78f87076a0f047bc800b0b623dba2d7c45d2fb916b6005800102a606247c083b5078e3dec7bf83150b5a3e0c2f584df180916b61e38f7f00160ed47bd8f6f11423df427b81791eee0f04b9044f79ede07bc0f58f831eda116c2f0926882f305e427ac3b51ef50c560058f6f0002173c2e891b51f0505e61e4800b1ede22847be843f00ba5cf40698f810ba205e418a82051ee620a441688252f7a215c46c971f05a63e1c03e863f0e3216b218ad14d1ee20c54be1443383da138c21944e1887e48820a6c00b1ede10fc22e84631efa3e0c450814c86733dec7b982bf00ba034c21d800112c23e1c22e84631efa3e0c03f833d067200040f781f51ede3dac005800f1e4a5b4444387f5087b471c1c4c15902a10d261648f8708ba3df42318f83067a01fc02e80d308760004113822f1ee23dd415e928d067346248c397cf071109ae7bb872501a2118422c8f871efa09bc113822f1ee24d847ba426988be399c13483a1203609ba134c02904dd08c6907885483474e047b84169a4fa3e0a0a5d1bd1ee9051e06880012332471c0ac815102d102debdd80b682071fd44529723074e13747bc85af1f0614147b597db128e02cc0f881471ed902ae300863a815306a47b6401180223ddc0688f8508ae0f1c1d683c307723c947bd8f811ef205ec8e387eb10fa02ac07391dd1ee65a4492680a91ed602ccb6a40ab9f0a00443988457020602ac7b941039f0a0f0c1e3819d1ede00447bb8f2500025f44184892c81573ddc068865927021c5c34f8273069102a602f8061014f48ec79240119f0a0f0c004805f00c2018c7928f6b033205a4a698f72801f000426e84df02a6061c7c0400381a23ddc0698f7f12663dec05580a91ed624bc00184e71f0647cc0318f730c8a0c24b6b8268800724bc7b580d11eee034c7bf89331ef602ac05380a900063e0c8f980631ee61914008800f0715000e4978f6b01a23ddc0698f7f12663dec0558003020623cc03186451ee5000e441888721e21fd4a43800300dd040e06080d31efe03447bb919f1f0e24cc05f8f7b08a24d4419e8f7c80ef210437880771eea1a8c0818f7b0cba50f47b893531eee09bc11889331efd01de224827310fa18fc32e80771ef5040e224833d10fa09c431f838a81db0e8c7bc8035075a3e142298065017e24cc23a80c11eee4b0c036869f0fd622243f740ad8faa3e0c2258f7b07563dbc792816102823e040ca85cd14a50026074919e8003399c01380011ef6068c7b681010206002421d844d089611147c38f831efa15a49ab83fe801300247c180ed00023dec0568f6b12d63dcc0048f83119e052c0f68f6f00161f54792974b1f0d052e0568f6b12d63dcc18480091f065f644b58f7300023dec0568f6b00b2233c324814b2312461c41c826a829700047bd896b1ee6192437880091f06068c7b6802700fa01fc4d48f751efa116c2b483ff0d72411a07fc167238d03b600f80c101a602fc22a8f7e80130094004826d1ee5002607f80011ef60ce47c38649015a3dac0fa84e7119e03b40a5800923290ce619c8f7709c22da491980ad1ed607d40008f7b09ce233c07684f4867302b47b581f500023dec27388cf01da034419c8f2500163dbc21e8f8709c213d60b187fe89c3009403e807f1eea0f747be443d81a202b47b581f500023dec27388cf07c3192412e433981a20ce21eec6b705110ce60568f6b119e07d4413425da56a5c741c841a384ba068c7c3896b1ee602b47b581f1119e48cc19c97dd104e3c9219cc1a31f0e02b47b581f100f600047bd8059119e10ec22e8463100e3df47c18887067a139c1c4425d815a3dac4b58f7306123ddc4b58f7300023dec0568f6b003e097421d843f22ae02fc9b18f25125a3dba12ecf7701a2068c7c380ad1ed607c403d80011ef6233c07696452329068e0008f7b12d63dcc32480ad1ed6068c184814a834702b47b5896b1ee60c240d141a5a3023df20d1c0011ef611340568f6b03e2233c03d8059100e221c402915912d63dcc324826a829700047bd80ad1ed603b400f80c101a602fc7bf845508a23e0c49f8f7c82930404081866281ff02b41848f6a800300040568f6b12d603fa0a3c03501a643ec2388f7d080250ba07fc3091ee500060568f6b00b2233c07680010876117c22c845308c23e0c7be8f7f1f0e07d403f80d3100e465445284e11f020e941d88f791f0a1c6c9004001815a03fc87887f102963c940a38f7300023ddc0a48169074a4a6c7bc414981a2471a05bc3a71f09000601280012eaa02da0a3c14b1e4a03fc87887f1102245644678149028e3ddc05580008297)) (q (ReplayFast.packedGroup 6 0x6947c3846302ca3e0c1528882834b0b1c0d2423380163c941988f6f019610ec05e8057000200448f9845111163e1c7c18f7d03de01fc8c491872f9e4df20d2c00b1e4a034cba5416580163c94008845d034a3dfa007c2330f9653fc0018f850cb23e1c11982d90516014c0058f25001e3dfca4e9416801f10ec05e91f308a23e0c7be8165001d08ce001805308763e140058f2524a20b7c7c387190e763dfc06987e3254251047b9914d1ee200cc4ae88bb0fd61fd443e88a5230211cc7be845b1f06173c27382331edd090600180531ef63e140058f251cce09047bf826724a211747be9181110e1fd445d80331ee20ab43e6426788763dec0058f2500a609047bf80d30fc64a847338f8728823dcc1338f7d08b63e0cb29827d1ee90a96415836084fb0a943e642679ef6002c79282411efe3e1c0018f851cce0f5c232949d0e721f32120c00300a610ec05e8f8500163c94008873b23e611447c382df1f063df4120803507723de2120c28b001e3dcc1208f71109a3dd43518918801f003c3f5884104cd003e19e800f072221fc8c6826784da5ca4a26400f80163c942738f6b001e52847b74241867a5af2119c00f1ed505e62e5925f1175014e3448f7300063e1402987330e763e1c7bf82c70c923dec03280bf08be11647c18f7d00fe08ca029c2df0d123dcc31f80031f0a05e47bf82411ef601940298f7500fa0b0c11989f91f0508ce1d38f7907623e040058f25058a08ca029c0031f0a0e9c032800b00020a8c05f805307260e643ee90ee8483000c3448f7302f23dfc069863f1f0a002c79280010c9210fc13e8f871f06099cbc682411eea5d5c1518f7d1ee200cc03687eb10fa5b4426e84e709be3dac7c0854f02a509067c1800b1e4a015c12042679efe10fc145800b1e4a015c30981eb1ee20a8c7ba824180fa0b0c8af41eb844200cc45d824103a320cc3f941799f0a00447c3864924ad000e001863f2eb2000c32186451f0e56a47bd406f84ce003601991728007000c031800b1e4a3dcc0308f6b02ce0c24b658948800700347c3800302f23dca001c1d1001a3e1c0058f25000247741cd8f7b062a3dfc2288f7d067a4d4444387f5229a3dc401981eb00de0e24001431581a607ac02e41d183a25d620f5c00b1e4a00cc9518f7d08a20f147bf41d1801a3e1c0bcc0bf058e002c792843b02f251247bd89331efe1c6c41d82251eea4dd41108f7082f3002c707400d80163c940048f7f017e11747be84611ef6460444387f501a600320b2c00b1e4a0536019805da29a3dc2006c00b1e4a00048e397e516d1002e1a1863f0016003419a8f76801b002c0e88f8700be45ec00583430c7e07ac7bd81d11f0e017c21f80bf08ba05347be889f067a3922005c34303a23e1c0bc8f730cce19840b28f8501c23ddc0718f7f03d63dec21f863f1cce002c7b583152f76227c8c3838f09ba51ea005c1791ee605947c280e11eee038c7bf81eb1ef610fc06083430c7e01740058f6f00be00040f683b32f76227c44d9187071613841c7800d067a3de446c8f7d008a1c84b2c43b383a23e1c0718f7f00163dbc2e7978e82f307ac7bd81651f0a038c7bf843f01c23ddc06083430c7e002c7b782bf076605e21a1c1eb1ef605947c2800b1ede09c47b986450686030407080e31eee3dfc0bc82bf087e0ece18a8fa72e3d0d0e0f58f7b02ca3e141388f730c8a07447c3800b1ede017c1a183b31eee00242d78f7f017e3df421f8463067a3e0c1c590d110790ece0f581d11f0e017c05f845706723dfa1a1c1eb1ef605947c282711ee619140e88f8700be0cd47bb872522f50cd60f58f7b03a23e1c0058f6f00be00242d78f7f017e3df4069843f08c60cf47c1838b03de173c44191871056227c102846f02b24db4111c04522cd07ae0b281d11f0e5b647bb81eb01c63dfc005880f1edd07ae0e88f8708c2531a0e8c1651f0a017c00081d10c7e190c3208f731ef609cc7ba83af1efe034c221871b03d63dc4021822700560cd41a1834b1ef220347be41eb82ca3e140e886411ef6190c7b9863f03d65f1c13741eb82ca3e140e8863f0c823dec1d78f7f0c863dcc1398f7500163dbc1d483b31ef23e042e883df08b247720e8c1d103d63dfc1dd822308665d247b8443383d63dfc0e88f7b089a0eec7bc8337071622148ac82231ee6038c02f88ed1eee10cc8ba8f74886702fc151847d05bd088e13881d102ca1bc4338914d0de205940e8867103d63dfc1dd956f2e5205947c281eb1efe0eec7258f7103a23dec2268f79066e0e2c43f918d01c63dd4be4822323ba114423e8f7d05be0a2c3ed41eb88663e040e88f7b02ca3e14bc38f770e36034c0058f6f077e3de427085b1230e3e0c44f972103d510ce21989a903a23dec0b28f850e36034c226805d00163dbca59889f114a461c1c5838f067a137426f84e31efa3e0c7b584f708b6512c403443383a23dec0b28f852f0e3ddc070871b01a61134378800b1ede19c48ee84331ef20efc7c094b3113e461c1c5838f067a137c2968f7c886707447bd86f102ca19c47c297871eee03848ee871b01a6002c7b784e10b62461c7c1889f08b607ae9008f7c83a31bc40f581651f0a114c7bf871b00163dbc22f8f8308a63dfc2e78165073630c460f81d10bd107ae0f58f732f9609b20f5c1eb1f06113c0b28f850016) (q (ReplayFast.packedGroup 6 0x1bf2000c0110002002c7b681a9002751140d8400b800a3dac001800b1e4a00447b781610182436a008c00f000603947bb82bd1eea0b047c382bf1ee602d40028f6b00223dec00987eb2c8a5f8a009c00300163c940028f6b018203fa008c00f057a3dd41608f87057e42947b9400f800a3dac00180c100163c9400780b30022014c9b14011801e002c02b800301d601747be8f6f00223dec0028f6b1e4a004c7b9848d01da02b47c3405d8892111cbc84013800a3dac0058f2502c2015c7bb800f00223dec00180c100ba3dc4113943d26b63e147c38231002501760028f6b00163c940b080571eee000c06091bf02961fcc42b80571eee003c0088f7b0006030413990a50cba433a02bc00f016600147b580030182002c79280e91efe014e8f680111ef611042218f831f0e19a41344013800603044324011889a112cbc8400f800a3dac0058f2502ce00147b5800f00ee000c00780051ed607c47b680012f45003e0078f730022000c060800b1e4a015c0a6917080230004733807d00fe01ec7ba8f7d1eda08bc14089e303621b842b187cc801f002c79280051ed6059c0028f6b000603040058f2500ae3994734800f1eee00443f587f10fe6004c41588571ede0b3416981ed1f1e081436988d90b0a0cbc03d93ba8027202c0028f6b00060004107916f0151004600180c10016479a007c0051ed6000c060800b1e4a03947b781ed104d0016001800b1e4a00140728f6f02ea068c0078f7304e21e74009400f80020544001800501ca068c0058011001e21f4001800501ca3dbc0748f7f03461374060800b1e4a000421f88992da20e3c7c38f7d0c7e19147c297571eea0b0c03581ef02d1004e007887d000600140d184dd1cce09c431f94350a023dec8e9838e8023067427d8f7a801f1fac0074005834600447bd85051f0613ec7c0800b1e4a3ddc0028f73000603040a38829113e004c7bf84410b9611bc23980b72f764db438f8f791f0a3df47c381790cae040a009c1a300223dec2828f8309f63e047bb800b1e4a000c0738f6f02ee07bc2e685ac80233ddc0028f73057e068c26e800f0fd621f48b4805300220994009838c80a7002c0018001232603aa007c00b1e4a000c06080010879001600081510346399c0028f7b0a021424a1a400582b2000c060800b1e4a00143f591bf00b9001643e81a309ba00147c18689089621f41c7400583461374001800b0002399c27f850724fa45149b1826f087e5f82001c00b1e4a000400180051ef6034c7bf800f01a2117c2308f831f0e07bc0fa8f6f1ed6069402980a71f02172c32a4053801e00147bd80d108be3e0c0fa80531ed5069600780051ef6034422f8f8303ea3dac0058f25000205640bd815309f63e020d1c00102ad034600288591ef5014e26e80d31efe014c0028f7b000603440058f2509f614147c08f8302f6172c27981471efa227c23780b726d9003e02980051ef60194001800f1ee60afc0058f2501a2015c0d1918900fe3df422c80be8347002c792800301a63dfc8cc81791ef200147bd83a5028d05e601a88ba81a700147bd806523ed01de0f68f6e80a700147bd8065087602fa002c001000a02cc029807709ba055a002c00f1ee600147bf801100060afc0058f2501a25122053c18702a50046324801080ef014c03080a7088a01dc7be40a7800a3dfc001800f1ee60afc068825d07c2004632280111f0d01de00291791efd014e001800f1ee6002c0534005870a000c0078f73057e002c79280d12f520ce421f8f87017e01847b580531282015c46c9189238a43e43f58839000a471c0a2826280a707d4bc7400f80c6003c7bf91791efa01dc0298f7a80ef003c7bf806323ed014e0078f7f00c6014c8f88f8280a7111403f800f1efe018c00180d100163c940298f8500223e1c16080770fbe471431f8033034501de0058f25000207d47b5807702a21fac8b14053800603440058f25017e115c7c38e1f2ee1003e03180030592003c7c280bf00a609ac7bd9787069209ba029cf8500a60e6c7bd40538c7e002c79280030e4a0344bc38f8708ba1c447be9181110a215cb9782d51eea0a2ca53400f8006003c7bd80530c7e19647c382c10e3e034c068800b1e4a22ec0168007006a00cc4938f791ee22214318822710ae095c14582ce81a71c7c21f800b1e4a03443f587f510fa22941474053801e3dec00182c900163c949c08f71006622ec3f988572fa609bc1a491dc801f000c068800b1e4a1974a1e82691ee23e0c0198441001e3e1c38f817907623e02007c46123b9000e7bb80031f0a003c0298f730cba09c2029cf77001e01940298f71034a3dd405f82c300fa034c7bf8f77001e002c79280570876117c8af8f82834b034c7bf8f77001e01940018f8500163c9405f88ef0d52116438c8f791efa00d487d405381a63dfc7bb800f00ca014c0d287eb22d2510c90b8f86834b002c7928165806622ea069cf77001e000c1d68f84801f000c7c28f7b001e00447c381a51ee60ee47bc8337089a4414b5e82251ee221347ba400f801e3dec0298f7f02ca3df405f800b1e4a460444387f501a60cc474b91c6834b003c8ee41659efe003c8ee8f731ef6014c0d28f87017e00840b283dd1ee9059621f800b1e4a034c1619448801f3dec12080530006002c792800f1ee60cc47b782331efe) (ReplayFast.packedGroup 6 0x29b27c7c10d021e32ca53dc49d266d29065209797021e043466b4a41955a290408a8a7a9f1b160c2c58b749f1316045864f879fd6056c80f4f859e5e447c0d44f838ef21dec5d24f8197d21b3c5f74f7f9c52149c6fa4f7d97ae1b245ed4a359efa2cac0888a349efb04540868a8e9ef33de45d84f7b8c760e9c31b4f79966a04546b54f77894a1704a5f879b250e143a7bacd470d92353a7b9d3a705f13dc639f83c70e813dbe38285b49edb1da43b1876f24813dae2e29364996b0cb41948cb481fb03f40ab4f658e1e4da27b1c1a90ae53d5608081ae965b0c945964f53abaa2ec2275c789093216943d395d109d53cd61ed8c869e670474094802a8e73181c39c482b8daa20aa0e3c32d038d3c962bd8fde875b1e741d64a2b87d228aa14dc6cd05353c862be93b29cd31b6c7904971804a25c24a3c32b128d24b62c4892c888b1114a3548658a8e219210bc48d042d0e462cb839084cf17241334e678dda3a8a732c2a72271392e2cd95ea92f716344bd4e498c0e5d8a70fc2d92e2d383e0c0921a9bf300bc7f44b5f8a9a2d7a6edc6db2d91372e298930a98ff1b9cb2b4b698b2e5092560c58f25c50f760ec83dc95631b7492a4aa38f365e92502c6db2ea113b628e84ec93f31e1cb1049ef80be5a8a4f1c77927a1270e36494f885271ecc14949a98daa4cfa208c585082126062a1934492e30064b2449618f6657ea4a4c77b2b85251e36b89ee927f516caec492f955e37e2496c32d25b1247e10c938c9233165c8fd49038b064ba2479c0d9254d23b606c949091b3013489e400585560012467c5970dd211fcabf48118be219f428d88108ab3160c1ad85252ee9101e3ba8525092e24dca7588c5080e1562466c58118fe0d82465c59d024a151c98348b58b82163ca6092c325c5228e2c190e2914317c432a867b20960b0a2fcc5f10bf21f6244dc79b281e569428548999262219cb99488d85ba1b8c34b97949117168c88648898b864992442c1f7259d20464089462910746a40dc931e90ff46943d38751283521ce1ea922507a52196094837709ad0cd6368833490b31de49764851ae6a48e426a484d8b324d0a420c36509a520ee9f987a6906f15fc0d088b490671664891482d820e5702415c58729d1098e3bc82629053043c9c848278b325ee2412c7c12e1e0cca40cc77f28c9204e17392289023412c310480f8f024ce2406c5972865202e10d85ec900f0d6c24a810f1301201624f8ddb244d057608a815c838f04542c481c68fff188c9e086fa8fe31e7428847ef817e170c38987e38fbe1f2c46447dfa4e615c23eec0bf0fb7170c92c42a1865e020c2c590af05411ce638792970d861b8485a473181fa0bb2390c6010e230dc498747018b36134a283c5071f123e3237fcce924cd1bf628880f32c291bee172832505f11ae62c295228d53582c17e46a1807e064a347c8c5117e24dc46881c30ba91a260f480db249102ae36e80aa8d0b0a3c35e44b3896642da335c7b705ce245a333c5c1094a4bda330c215066511c621f84708cbf147c858465b84ee28fa32ac5190165194e2ce81e88c8312342f645e1893e0fb4bbb84d88b671e642de85b18e2a1f5a2d7c32f065231aa2d6c779259914b67b284051ec514267ca90368a0f02047c49021053240ba282c01b004a04da08fc12d023e52aa27dc0d9014113de3db96ee89eb10e42c883ff086113ce34b94cc88e7144c86483cc880f100c20391ac88df22ec21f92a488b3079402381e2889309dc0a3444781f241f2221c6a727420c7221ec6e125b510ce373975c882f4b9c12680fe87c30ca497a891e87bf011c97743dd81b2011c04e41698f9605a41e2d32306010ece25684ab21890eb629e91fc87271b7ca3743918eba435a1c6c02905010e261f6925286fb1a3caec43618a4a46921a4c6e728190d0e012801904ad0ce69738638866b11ac39343158dca42a216ac6c927350b4e37382d90e890b3eb1f8300858b18e43b6830085870d6c50442a586fa525214fc5ff0d1a560a14ac607003609b433b428f84ea0c72133c2670f121e2c8e68d2284fb1d343a4858925d909a61ce944e84cf099c60887150f121e2c1348d2284d716542f642698f1616ec4ec85372d1e509a10bc2172501098e2c4826284cf1e1c3c58d3084c7043c976425d804e007409a4233a93208cc294852b1b950906560979c8007000c7e28fb1051a3efa119d4991bfe52642938dd4846308c47ea81711e8908c60af81671e6508161028ac3155a146455d4205840a2ac455142058a4a270a0f8c1f1203a059c7aa41f182ea058c7a441df858651fa0d2cf471ea5068e17286c9065a08f4bc2827713de06ec17c4177a516129438b85c125ed05a61b6838109a258ea0a6c32f0db24c320a5c32f0db2020c2c5829e828f1b1caab410386de3f9a07fc6eb0c7503b63b287672215034e37896ce81a31b8435d40c18a3602ca05bc59d09aa0edcba940b3892a0d6c2c384bc815b584c0c940a983a60554b3c40a78032047cab4407787da496a035c24b02660c0202eca050b1216146f44057aabe55746f4405381ba026a008c7b50ef25872007c2fd060603dc02381df013a166c09b400b9e6a05ac0bd94b6800b036c024809f217e463a001c00320ee0a54835400385320a44833400180023dcc0028f6b001e000c8a68f71082e)))) (q (q (ReplayFast.packedGroup 6 0x263a19dd6c5067619d44cf89b3128a4ecc233929b256625a47e689950a4a262c1db853d132e1e2424a89a7228217624d3c77500ca018c46888d3124a56543d3876d1cea263c4d384f70cfa1b1431a89a293170194030805f07a206640cd8357020e07dc96b4945933e119c030805f0cf20f0c1dc93bb1316251494d91b503363f344ca81f70a4a289a4c5c99f0172018402f81590a5606947a387a7043a24ac94b88d72cc2265233ac6751365250612682ba8fd31ba42fc433b93660cec33ad33f276517e62cb92fc8677017c032833b07a619e41e6899f2d8a26cc03085f9132a14942c08675033601540fb94d70b464eec8864675933e26ccb62833b00ca017c1e683d30cf217e44ca858106ae251433a899714361fa4b4d4675933e26542928f568bf30d5c1ba836f236a268c4c889450daa51844cf852b132e1e24b4d8a13124626ac46f867524ae269a19dc9b3067614f49d9433bad8a0cec4cf806100be265c2fc89450aa2132c1ba836f099e2644181823126a211ac4d745f993661e24b62833b077a0d5c28b899f00ca018c94d85471f9a265450d88af12561e9c2fc9329135e3fe44d386710fa2513a2fcc023002e268c9da83828677145cb6289b300ca017c1e789d70a8e14f402ad29b0cf2267c3ba806100be01544a08995132e25a47e68789092a1e9c491892b1152235c1018a1b020e00ec0858193131607dc4c785d909ee19ac205861b067617e497289a293af5b144eb80b9252e087419949d78a2e26cc2a8936313ae0c3c4a753639366017c03283cf2d8a3d5e9b184971eae266a9b1c99f0b0219e49dd87a7124622a419981f7221a168c9b153bb8f16262a9b1d3632b1d4ed63408847135d4ece4c5830f12894e9e29c9322a73714d4a30538d8d964ed29bec81f2aea0cd29bcc8bd2d714db624a866aa5d34ba4180536982624b7c3b79752a6a3005c010935124fa095a9a1c0b9002e008497e8333055a4d0c16f536380ca0184a405361817a008c37086ed07f14d6e194855aa6a3005c010935104a54d5e37086bca6a71b9497e530da61a0c029a8c01700424a74a3353458a52043c87b5343a792095a99fc54d26454a6e030805f04164a6a991c06100be08640cd5315803e15d4b1481a8a62316843e64a1b9436518a986c76f29714c2e2c79310a5eb45a43f59298a5df154c1fb52e98ede1362972c68d134d4b8e36390b6a5b31ed4b4e52d581321bb415d52d38d9a4a42966c51b256b1eccab345598daa1562928c58924a1185e30b938ea567151c095955aa54b1b542f896aea543018402f853d03354a6e0918192a52f04c4b269752a51b265c4b489950b123f8a941c01f002e58c409b527d8dce4bf293ac59525a549ce2ca85e4a4d317d422152678d9256ea92fc6c70de61c9a92bc06500c64956303870f208d17de2fb85f8a4a3146ca31523b893e4c5291cc20f2c4948d646e88e710ce213c43181a2a4671f2c90b51d58b4a4752914c32706522bfa912c7870f162f12910c76d0ed21dbca1a8672a3fb151c8dac12b2ab64cec3b791fd2369485eb9d86c0a41f151c0cc46a1a69e1a828dac8652e0a0d948da51fd85d24cea8fdc6e906f6166ca4247af8d3215143d751578de6455c393510b8eca1d9c2a2910aa3ef18141138636a3e3437c97586ba839310140e451ed8f8e1cf24ddc1a11375479e3e485e4a3c7213c14d51dd836207828eac499106d15962b2845b2ca1474e1ed94f0a37f1ddc3bc8deaa37b14fc2ca84da8467426c26c4205846608128dccf3309ad197e3c4865e87c30ca41f051b5a1365bf281ec7711f2b12b4255802a9f2714945ff45099f2a14247c9840d207946a6903917f0665032601b81c10191467e28d85251809417603e807f20f5416610c85eaa0ab417482c864920a92c3e2be85f50de62c3a2f3c5e72d2217928cad4bd2b7218ea8c9c5870a3627e28c6c42b254d45ee1948325162545de2c1858b15c13e36370860f04fe1af26e8c06d1bf200c40004db78a3637425a4cf8d169216146db517388ba5aea8b8c07b23a945be34e83b121a5457e1998215017d4566306860f1e65177634d85dca2af102c20186a4a2a34444abc92f6a27b2bac33e8ae4a05b016402d902c95e30c94578513982320782022c0450705448e3b387650ade1f2c35e511f861a29ba884c04324f13f960de8fe498c70cbc6314f9781063e5a882d10522122a3428d8a80a21314742948d2ca20b29fc68985231a41004e00981e0a1f72f045e585251775220622288812da143e6b478332a1ef161c1ad92e5058543c63b4876d0cdd43be8778dbf0db2323a877c6d70daa31d2871d5db191e1b3471750db88ba50ea868c6d11261433e2518134a17f5d943b592fea16b0dbc2f050b18a8e040a857c5472665429636786c716fa02ac5c050958d9e4f8a83ec1fd0a4e207265bc7b50f6e32da83bc7770d9e13da2e6c7772b5d071e435886f1156208446293af038e173448443e1892e06843db801125da17341f0506b892e4e42833c46b0e5940de3819408a05f1a4449f502181020aca80fc525275d40768738258a0371c3c94b4feb85ea5c024e0c9c116fd3fa62ff80fe9fbf0dc40554fd588ba0fda663c6c70d96331a7e2c6c717613efe9f692d48ab716240d084970ab65cca7d3cc9b162a04546774f8f8776066a51acf8f146a) (q (ReplayFast.packedGroup 6 0x3d9c201840d1e5116c63cd85c50b614bee0d881e6a5db5b9c35685b4a5d73da40b3904095832b040d852e78b7a0842972d12f23154b5e2d2910ca21f15e488752b380a249e2958c1312c994ab685d82fea543125430b45058a0a0c0294dcaa3017d47c606d80a0801f003c8f84233801e08ca81ec00f20793e560078f948bcf003c2f351b9801e46e28afc00f22bd4566007915891b3003c46c4f33801e3cca87cc00f21f13efe0078fbe909b003c42647dd801e1f7219cc00f06710b3e00782ce8767003c1d94417801e105a946c00f25d5111e0078446a507003ca0e525d801e52aa92cc00f2be1047e007811e82d3003c0b4437d801e0df291ec00f247945e60079178a4af003cb744009801e0022929c00f28bd3ac60078eb0a473003c973520f801e58b28f9c00f2f3d1a56007869484b7003c12d51e3801e5a42897c00f2d3d446e007968ea1e7003cb4c50e1801e5c1286fc00f2d11431e0079658a18b003cb2150bb801e58fa243c00f090d428e007963a8423003c1084475801e11d2850c00f28450d1e0078346a13f003c9fd509d801e4dda4c0c00f130120060078800a137003c9585065801e4ab2825c00f21e5406600790de9eaf003c8f94f51801e446a7a3c00f21c13c9e00790a29d2f003c8624e75801e431a05fc00f017d289e00790a08057003c0154a1b801e426a508c00f21392826306959c93d71bb497e49d9892a146caca49d7a58627561fc8515004e05423f7c79113c50e2624a878d0be2278a1aec00f0dca1c141f6835d0712200489687ee87131b9438283ed046e0e224d9c2e12709107600785930e0a1b6c997875d0ebe22243eb86bb017e15a416e820f2e9e48e40f2841d0e810d7600780bb06b926be1ad88108c3b1e0c99746178be21e34aff46158c2e185430e89e2935717cc33549a78de2168ca0b49a38d021f0c1ad89910e961d349e794d0933f003c2d980be93371bb496d49978b0e0d6c2ac874b0e9a4f3c5044995801e2da4afc89f0932320ac4fb42098b3e0244104498b8eda0ba41408dda930b003c16c86e50e0a1d042448479017d25fe303967c92df167cb7b468f812206c407a9676837b068479292fb2e6506e62d281bd275e44ec45381b9276d06f60de868f121125564aa947492d319ac30d948e92c716f44f8495f8f160d824adc6ed01320ae24aad1e311cd254e11b87572e750d6692983591bb50c6e193965e816717cc1ed849706b615f48e980b313c622b418d909e9193003c36d87050e7a07648f988c8929f003c05f969f2ce9253608395ee9227003ca0b85b30de24194a0e488b804a569a3abc7672ca2159492c46af865227e2354c1a108d6413a332c0a327ee011c26c452d8b220fb43ef443d801e19921b4c2c3209602ca1aec3f30fdd0d663068a66843b164490941d98db65b3205ec913066902e637087cc80c31704287405f8f321f5c378831d0eae1a9a02ac70f282d008e3da90ba80430da4380401f801e04b4b2040178a5a3c9a007c055003e003cb63854b0d51003e02a96b700aa0d642d19367003e018400b83030d520bf42a785450ed249143d583bd001e076c0ec92fd280e0cc4aa786af12fe515c283400f80aa007c35483590b464d9c17e87690f560ef434d83c3002e0c0c2a78545248a1e544cf80bd0172008c19987d705be008438b8427043a0fdc21e8f51001e2754030805f061214244c8421d80aa0d644cf89530b4a2552010c0551cce007c17e876f0172008c00b9407262a4d848b992db2d4a0ae200fc01f00aa44c44cb401f803e01542a2888a803f25a480c896900aa0d744cf83590b4a222c010821d12d2007c00b8e97026e4d0c2c9899a843b267c02a83590b4a168c3ca80bd129e257c4aa940728d24f9c38b83bd07861a644b1911112b622844a64021933e01541ac85a50b461e544b480bd0172005c010821d131625bc4c28954931701543ca80bd002e00844ec8985a80e51a49f385930e2e1a6421e825692df02e44b4821d00aa267c1ac888b0b4a168c3ca877d017a0184011801700420514a03946927ce0f0c38b83bd0d32095caa7843d084e49742c983f70a1227aa1aec96900aa007c00b854b225e0d743b48213026e0bfa4b4c0550a9e222e869805486bb015489787692646406402a82ff26861f2c2ca928280c74dac3d3405f80c6018402f817502ce404a02fc06300c2017c79e81631e9d0cee2dc87d680cb0cdc1ae405580aa4ecc4d9405580c2017c19d86791366019499f899f132e1e2428f87a7124622a402a820b0326041c0928203132901564d9833b0cf24cfc4cf8065132e147c3c487a7124622a402a8107251a04acb5a898480ab26cc19d8679267e267c03289970a3e1e243d389231152222c94680552911222e030805f241d01969d3939b132a267c4d9833b0cf2019403085250b024eec95094d703ee222a4a2c7490ea64e4233ac49510b10cee4d996c7067646d4991899f132a14948da929b2646267c4b7806500be0f4c233898a86770cec05c85172d8e4a6c99f92b30a7a267c4b78995132e25a424a87890cea251416f898f849a1bac9e149458eea0cec164806500be0b6450886e312fe26449e186d904760a843db898e8ceb4a6c4b487750676005c01089a30cea26bc16c897f04ae0cbc36b8303020e263c3db92ec8ceb1a043d3892320ee) (ReplayFast.packedGroup 6 0x560450849a9865e1dd449b88af177232ec4d48bc2997708ec1818bb917862f040838cbaabf70cbc1948c3cabf32c5c2c18b1eabaf54945b955758736171aa7ec54726611d6608a832d1236527488e8758a9f753ec680858b163153ee2c48587162d4ed6a7e858929f509a63ce826893a327449da8de09f9b55d47e68bf682bb05745e34faf829e4962542c679156a57d412a8775150a0c345d88ad317461ecc04187c5126e3ebc41188970c3e104c1eb83db1752127c2c795d72639526e3d2815d93ce1ecc3ba95f5123622ac47082550cf205745dd8547156a2b545cf8bc3177208f40418fae956b531455a415d82ba526c590893d162d05765cf8bc317720d6c0ae55f586560cbc56950cb85ce432aaf8cae50b162faa6c6c7b70f663632af5c7890f16349aaf3cb97065e2b92aedc311150d418e83182b4abb3036415b55d78ae6041c0cf81caabab518498e55d18dda49c253cd5d1061a29e2ae8ccad15170c4454555cb8b3a1a868998125041607a435081e2a60303749804fb784ee020c7db465b8342196aae1c58b0afe3412ae0c9e72b770c34af355afa7a20bfa4f3c9e7173d569e3bf86e9215156963748ea2ab1f12a474b4d938f6e1ecc6c9558382720002abfc589293955e668a857d1a0155d62c4858115c155a69c785ad092a0454650502185ce40820a6c3db02993dce1968f72a9531624a54556786520c9c568439f842a4282093c2fd0606049c1cf555f861e29521cfc7830cf248841cf90baaabb1be493187d6aab75b3c90595578e260fda84cd62f026d3246648867f21313e26024804d03d138ce4fa85bd0bcd324e7c48b070b0a333a648cc91192537066e0867f2dc230d26e0cdc11c661b2c6e15289a512507c2da554f86f63392944c5c125112d4e1968b529f5b14fc42642f1892a146c178938f0bde3eb2178c77505e1324636386d31921370636386d11b81548e36e962aaa07523c25e8daf8b0e36ba8bed17d173553fe5fd867f17fd53f65f0858b15b553ee2c38ad892831bac4a054f9975e19fc5d9539b8c7218f43b5939aa90f3e4c33f9487183d3e4e7c98c22858b19e431c82c50c0618149e854f18dd63efaa75ca570cfe296aa74cbaf064a2f628f1d1e3079d534e2a88872a9a350bc33f94c7983e16045fd542f984616045ff5099a1322e6a649ce330d9a324a8cfd19f285d44ae9bf912b092152fe29b9570a9733cccb464da78a4a146c6d354b78cf2427c91c8634a96752cca135449a89216042c18be0a89351245fb54b38df21cf2a55c52b1499373e1ba85471b9d4cb629e932ca94f358c28f8d66a9430ea49fbd14d289d4aeeb178198a3f74aec5a851e3ae4610c2831d301056d373e33c90630c6a1dac30291b89b9b4b3c33c8ab3ace2478c16944898cf2418c1bd91fb0c6a18147994479891211e405f4aa5954a2acc6e64ab5a7ee00fc1ea4aa7956a373c2918aa6956b14a428d8ab4a93b0cb408a8858a93316343e654259afa19f4a358beb17b230bc60a942517f55256a4a867d2bae14ac52b549594aa14ac60e54918a4a2fe2a44c67d2bae521e2928bfaa90b00a400e8256a907006404f53e984324fa26c3c7b71b0d4f6e3ba93da98f729d433e8baf0622295a14dcbfd1ad20a6c63d5481893a1452a3fd4ad08b6518289ec79f0eea19f489e8beb05422e5aa3dc5310732509aa37cb430cfa45dc5f5546b8cfa30228cbd19714a908de11b86bea887510c19583251711519e2a1826b843209aa0cbc547032d51967a8915ea8c3127c2c7945f9ec603d42b9545b8176459aa2bca1b0ee151362bd858717c9512eb1e92871c2151262c0858717cd510e5d08327170901162538044a883083c0f1543d8f02127c3b844db86ee0f5402084daa87711f424780bea8730d5ca314663872e12bc3315433abea3782a17cbf30a3e2fdaa16d42d079d50ae8ce83ce8e8b1f1c3a2542787a64afc8b354258f1202ca9e8c13327a1508e305876b0c123ccc26a541d8b16292aa0dc2b526860ada045c6e70116092c15c540d96a64b645a74ccb8f961cfa538ca7114de148c6654a718a3614a4538470b8e1650261cd86709f1316247c4480b944e202c05f53fb81ea06ba9b1c7b726c54fce2dd85e6a7a3048401549f58a9a289c4fa53cf8b1a4f2651385ec954b148c28d8aa4a787153442653c18b6e15b44bd89f107de0fcc96853bb8e2a02fa9dbc6d123dd361e3d98d86a16b166c85a4f73892a04547b984bea76b27442c48b6ea7671b1c61453a7888e540a9cdc7cb09a54dde253925894f703d409b48298a5220a2297c52f14f525a624b8968a213082c0918303259e44240ce536b8416048c18192cf2212064a9b3c6c92d4d4d8e19394faa56304c495894b8a6c31b9482249eb8b2e27aa426c213109a209a810c27720414d462d29120a687012412c533f846a0a1a1acc7050db60d62896c2dd22591aae2d28499224110262f986d710d621b4470884b11f618944a384090d55475619491d4a09b09dc82650cb84ee287a810c3db09320684865855e92a71c1439e435992a60d62716c1a11c5907360e6827520414ca646e88f529f927d64fa80be8bcf179c3eb51278b2a127c98e97130b72449a991c46b27454c5626c92e909461284125824500553d9e2e280be958350e45604f2989ce2202201c0eb017d005e2848167002e))) (q (ReplayFast.packedGroup 6 0x3ee49da9489061a36dc7dc96530542366c3ba867915aa2eec5e381150f66246c4558fe3177a1e94ac883570b5936dea6994888eb3086448c44899b6e374c2948ab8854305743ac949b29ca0a84a7c96c32bf50a86a4d815d29f25944a4d8bb10d8e1ecc6cd875929ca12243ba96c32c561f2c7d18bab17462b4c5c28ba708d6147c15054e5a9ca526eb28867f2dda526c3ac962b0f963ee4b28956113da3e8c1ba854726621e941868bb9177a2f1cae78bbea8730f6ca01475982ba59043ac8ad328721d64a4ec329174150e63ac815d0f3e50e47dc9346a87359443ac8b71293a1e94a1c8ad2abd72eac2928ba4a8732ec436387b30eea246c455867917562e945d195eb170a1bac87893ef28722e9aaf5cbb10d8e1ecc3ba846b054347bc0fb82a0a93b53943acc7591f330cb48e1475982ba59043ac8fb929351d660ae964129362dc4b28867f0cf20c34b29879f0eea2f045dc8bc715aa43ec5dd846b0f660c448d68759293a291c2d184930a7a503a68bcd170a4a14ac53f448986ea19e4921859b1f721ba4889843909123e6299ac5c12df64cd2543c30d150d366e513815d1b3653e46cd95eb2c7e366e23a815d0f3258725bac57f1b352dc60ae8b4116e22dd47dc868113a1596e1868bc6854317fc5d887b30eea19e44ba83570c7208eca6e82a0a8d71edc3d98cfa9bc71a045e1447b88f651aca374b7196ea19fc6f185810b122dc26f1cde30b0a2d5265fccbf160e161c5824cbf8b12162c65f4da19b422d5c2c38b469b4316242c58da0aad304547f147598eea24dc4579569022a1d641ab8fe3047655bc6935657acae59661868bb2acaf46dc65656538d8e5b8ab28c15d29122ecab20d4f92c1646dab1fc15d236e53e2b0ed4b32255582e33f937aabd719fcb7654e582ba1e7c9a35495873a1e74a4a549ba936534e340830d178552ce22a84570fad526e0ae879f29124d1aa4ace11281e145429e965aa91305748db4b7596ea2d642c28de696eb16042c48b74a8df1c5c8e6546b891a0e742dd91cd0a6e48dc286542b8f121e2c692535d8f121e2c69550f1a7da410e13682689fbb0674079819a9f335c8ca154ebb8a624c226e2c3752ad9341e1b78438950b1dbc3b4943521e1210650d8841026a00ac1b282329083151c26a854710823cca49fc679131d200637386791002437c39f415d9b9a057214dc763244105760ae829b2efe1b9449f434995460d2249fd6251a0d0a6e33c893f053627d249fc93f02ba3aec33c8dc52f322a1428f8517292a2ad47cc80eba536123c10a82dd00ea03aa7ccd46b180d3aee33c946c995755cc05f4a858cf224fc0ae8dc528de24fc5428cab2c892a1633c893f02ba37142a391fd15093ad604181a126b9191675a86451fba3e6475d904282bb19e40ae946d8dc655cca19c88d017d50963db87b317b54deeb1f8bc486431b8c240929f06e21c44423918f0c0613d20aec15d0642122c33c89f10faa16f46c6cf510e850c861909645127e0c84655c67d14ae0c3c5e24349a536083c8504321927e057465587750cf244241059643288636346dd94490f8a21c419982dd1ea255cc1a4819f06425cccb054d8d8cf21b944238d0baae63d424d4c74d0f161e1cab289a91a1532ae3db87b319563632902d37b286544f63c5946c8bf308a4282429b891655cc2de870d0f9658742f4415d853605742fc95ff0ed231eeb7989f5a23642822fcc67927d251943e5957282bb24fc14d85f9276a1e9463d815d27d2247c186858d284a2eb22fcc6790dca165c2fc957313ea31ea4d4d4ed1a85213e3c395ea853724fcb2187b7296626a414d830f28ca590214dd4b3168236ec3ba893f2f32590c3db920529361f14427891b291219e423e8aa30e1a1d0c164829b0ed21f5c44485a3284a304c5f4840717f10a6e6dd96430f6e0bf411d913d0536276460352059682522490254b3927e1e7c33c86e50902211cab982dd253659442a894d329ca52cab28c6790dca55cca324d17950614a468b56498eda0ba4175930fa13e4c3ab22ca55061e2f0ab21cbd70cfa2f62b0dc53d2c35590652a867d14ad48160ae830d2c7e19f45d64dc58dca1204921859b06de481421c97231b8958fe1868bae950b36ec0ae830d150a2e120aecdbb02ba2e1ab1ecc211a7714945fe4d1b9a76149468d55fbabf62b4aa4dd5e70cfa52465ca832f15c526a66dd8b41178e2e1c5dd8ad51352526aa44d48929225e62b1dcf2f027e0bfab18c59d22665472b16ccf50a3e33c2b12c131252e588617f961586ee0d9485d557daafa0c9c1928c3aaafb313c1958c9aaa3b1e741ce8531093a1bf4af14d07ab965702661d57d199e161c6614d019a02341c2c38d169a03160c2c08d00a8ef1294a3b951ca6d70d6c4f144a7804e129cb0a51a38ede0bacb0a412d85fa0c0c09690ba823f047c17f493f8cf21e6449f87090f8e1c2ea1d87431ea20e6c38591a32869442699e936b221214f407e401fa176007c17f55f9abf216142c58d06a95352a468b8585163158761988742ac27160c56c4faf8cf20e74252853d24424afc7d783aca2ef45dc5f3858515b15076a0e8a2ea3ff1e0c33c922105fa0bfc1a1804d23fe4974339560b976e2f1c13b8b86abff0bf417f8343272d546e2948b5095f32be4a8d5581a8761d0c7a8977b0e15141617485049977) (q (ReplayFast.packedGroup 6 0x2f045238bc717722e1c2fd91ef27be07f42d18ad513b22edc5de82772aee0e743ce86f128ee42cc5df498fabb632a23f0c7e1024e279a3f0c149037e19fc09387e117890f664268a8a829306fc3408bc3024f05240ae879f2442049c8fe83d8854357dc55f41df8d02557a056c20b0159049e093814902ba1e7c91041278542077c1ec917d024d25d6304839706c612acba643d9837e1a040a4955e8543077c0a481bf0d0205741878a2314a9077e0a4815d2e8505260a483d903be0a8446595ba83bf0f640ef87e18cf20dd4ab785ff0efe104c12485fb14361f821ecd42507b1225e124850487b3077c7dc8679037e19fc22381490efe1dd4a24893111ea0f648cf8269073a55dc878829b0de209b400d8025044e55bc92c8357094a225c2928bfd17c250e45fa489797ce2e4c6108bd52cd230421ecc1bf0cf219fc223814903be3ee4a2483d92b760a843ba830d17622e94105889721e22e1427c8ba0912f2eac7dc8ba30eea24dc46b881f115e2e9c10194630b4a041c1ab8ba9288a4fbcaa6956e87b3077c20985fb037e19fc223814907b24cf409343d98eea246c2ff877f061e293417f82fd13b209249d38a4e83bf06fc33f937b02ba0c3ca7581df1b9e07e62a3812b0f964c1a0efc1bf02ba19e433f8447029230bc3d9830f29d61dd4a68948729fe24dc48d889711ae263c5cb826b0f4a26cc604853d1cea4a545cb8c2f0f66307c2238beb156a1044451881f08d60f6c04183d707b207fc0fc85a312ea30542b6835704e21f2c7d9828303be3eea4d9c67f0eea27644d98bd8888f1b1c6178fb92ca505260a4814d1f5a05240a693c3088e05240a68679053d111e0a4960b037d05266488149058b0dd47ce872f058a04842508e9682930574223826b088e1dfc0ae8679061e53ac2ff8148888f057433c8447151611ec8fc4447888e1eccb03444782ba111c9da8fb90f4a1624a7f45fd84d209b48a68504888f1dd448d830f29d6293420985fb13b20bf417f8a4f049204dc2238537073a03cc3f841bf82ba2f242fe81bf1b8205743cf91b524430c349a351b58f3e5d1c8bec1230f0619e499e820b060648842fd839d00860124aa345fd82ba59640df8dc102ba09ae33c8123267a082c181898f05d20bac12894b70f960cccaa481e8837f46d46e0814d04d617f48fe81be8bfb0574ba1826ba36a37042fe812704d517f66e091fd029909ae33c8dc1029a32442fe87b302ba1e948da8c230b0a1e2ca4394ff186217d44c7826b181a39d48be929586e2339494f86050c060944870517d8a7a05745cd87a5029a19e45f78ab501061e0c3cd917d267e3eea135c77504d536be2bd8daea4a304ac9de447b8a9a51bc23d839923b20f4c0c291ff8b7617aa8dad1b51b8243ce2a690f2a36b46d40a693c31b8146d66e092510a9a46d48ff525182ba370433c91f8841b15342cc820d123259dc0f1934f032a206401f51ff8a9a05743cf884d15165d1a8fcc54d04320ccc550898f22913ebe29f92b084d71254135891a9f3716e42d992828cc72f241878a5a853f16647dc82132316198ca39829f269a4a540f280f50275198e9af8f8905570aac9a541498b321e646fe85b30426289c8c580bf13e25a0c3ea80db150a19b433781e50292198a7c9c5ff0efe1e64793c771069a431417e434d80520d345084dfd8a6e4fca6e0c15d1bfa2f22648c15d0cf23c9c6e08c91049a4a7a793cfb92ed631c26fec30f02ba296a6cdc2eb213d331e24e85310f3a0e7437e91a305fd2dc636292711be12a2e0ae814d1446049a2d6c5ad16f5288e2a686790432288c5508a27297d288e9e9867900e617ec17f82fd0236453492e91f900ea0e5c79382de944308645504127829a049c20985fb0cf217fc3c182ff05fa046c1248e97072e28443f0c7990ee117ee3c186790bf51a0e3c58bbc8c2b092417e441384a20a7a093cb71029a1e0c3ba8679037e1a042098c1d18522fe43d9891b0c2a1e741ce812723fe0a6c122824b05fe284408d92588c2b22ac34087830cf2301c4ec82030ede1da41759221020e0e6c1cb830301fa02fc4f782150325104e34093b2837f2dc40a6815d0bfa1ecc7c9841315d206fc1ce867905361e743ba891b0f062ffc8ff812705fe565412582450236125c92e903d183106fe0ae8dfd0bfa1ecc5e4878b0c7e2ffc0df8c0c8bfb057461a441382ba104c61545fba442136e1cb90ba882705743648c3484d7276417090b6837f1dd448d88ab02ba12544ec8fe305c2042c08990b70c2a17f42fd8a2314421a0c47887e0829b09ac0ae94f904d62ec41508d9b02ba1e7c33c93470efe3ee42ff8cc715a6136c65f814d065e2e945d18b8521e21bac5d393ef0f9a146c1ab858d24a22ea445683db112a3e6c0df841289b71dfc29f85951f3a2a2c07684db2e8105361358ad32bd209ac3cf815d268e3ee465f8bb1198e1dfc3d982a11b361dd433c8ba5174652245d390f12b223ebc5c28357029a2ea2a44c775123622ac928835713fa1f2c9f74db7ac4e1dc23d2cae90cfe2b92135c26b065a0c9456b45ad8d022ba2135c7a50cfe5bb43d286810cf216b4150853f1b36165426d826b2a1214fc3c08f9d0bfe03b4ba04a8b8b2a14fc7ce837507aa062c2f647a5861a1e94135c5ad054214fc6cd826a8b5b16b4b0594888f4b057454545ad9b6e) (ReplayFast.packedGroup 6 0x220213ec5890f661b1c13e4b358b262062582cdaf1b4523fe47f8b6a9583128c56048ff86f6166c37496652306012411988ff013602ec06e83ff222528e63e190ff16ea2cea48cc36f21d228e408190ad12312bde582858b16692bce579858b0afa2bda579caf30afe31b2133c78904ce15fc2be8b3c96173334585857b160d33362c4857f19994cfe56f857b15b54cd646f88f72826564cad8530d95c215fc608427d84fa4692983c7890a3e46927b5c6c71ed54b66ae18b170afa2c72960d5cd2af112ce3ba84b3234934be58f857f1a5d4ac65b592ff023a04a491c529786ae1c0294ad5392a5126a64d491a496e733bc67a8cf7132e33b257ecafd0b0216245b94969915225a2030c4a50f360182933c5252cc14586373902e83df11ac36883351146207c3969719058207bc8b052218a3626421e2d3af291e041c1ab83c4a3f716447bb47018a6a127438050438d1a410a87fc6cb28193836b27850c923311fc2cb89190bca453c0c585b921fe10c26ecc2a7086117f62fe8dd90af638326ced66525d20e048514b6f9c1a15fc5b74d999b3a147c6cc4b05960a15f458551f9849a515417e836706f242ea4ffc5f30f66237c48b947505c227fa87fd0ff07990b3e12282cea3e71ecc2f986212a5a1f928dfc7b30be6456a539c37b26151bde3d986f682bb46f40ae8245261928e62ca8103266643a41b7847f24e2128493985ed2c4643942184a37946e146c51c4417849a0dd420b4a6f94de14945394a2394460bfa8dacbed25b2305a8becc290d9e30d27dfc36d1f7d44b685d82fca21f05145c7510b864e0d82878c68d21e10db694b836d18c543166aa846b1acd41ee1b690ba9f7f4b0409892b3252d3eee2ca8fa29f671e1c1b04b79adea284a308c61124552d1e5a38b789f4b16646fe4f938de60cd27bac76923460e5485d4f6b8d96343a440c8810c991bde3668434870f17d437b83870c99105ea02841701fe1db403542a58ede0a926fec79b1bf92d4e3bd8b529c971b948964df78ef65ab26f2c79b27e5265e292899689d7147c2754de38a3e443a6e2c6971b8909a634682689bc31a648854dcf8f363daa6e0c0bb23e525c60138970899b1dd48df41db8942392a0c6c18d03b6133409c455d8d9e1572203c579080d20de3db88369b6b1ecc9cc48cd8a4a2332054c1db01511d1e2c296e484fb1d1c13e43618b020d82103c0cb040d33063638fa4900b1e0440242d58f660b522f0c5910bc12a9e55394c898cf1deca4649c38b0e270a208c6d90821318e862812c96af3dd436786c71a89256e4ad96112c112cd62bf8cc0965747ec292851f16992a5e54b830f19f52bee027924495eb2bd41948c6295eb2cac1938af4865f2bec197832716692bee633832915f52a462f984952d56499a547ca8f0a3614a45484a8f951e148c6b14b47824e2d1c4c88b56853f164414f4d8fa8c20fe409f947e9a731dbc79797129a2b013c1c14b678f322d9a1a3c37706ca50143c19615214613241a34c9182ba1cba634cd9323492d9e92e945695fb37942c28b56957f15e42c28b6695172a2c2c4857b16392a2e68a857f1631288e3b78e4b0549279e24c866a93b334642c08d38927f2bbc2c28c58854b0ba49e882a521750c4e840831320e11f8628b85ed04091e96a8085812be517f66ec8de08bf70c3c882429f8f320e742529334841b46943a6878b05fa0bfc11d81072e02216468c41dfaa4a575c2c58db482bb0ddc1b293d114365cda0a6c39d0f3a127437e9308824f05740ef85fb024e24fcb20412782ba19e42fd81df2ed6049c0a68bb3064a2f720a6c67903be17ecbb590f10dd617fc7df814d041a3ee49f7836712e20d5cb6181270f4a17f2106c29f023208323d2c7e1064a2f6c5ea8bcd17a21e945e947e1974e2ec45d58ba317521e961ed93708bfb2e941928bce8bf7049c2fd9442853f3eb414f45fb83be049c0ae85fb0bfa0cbc3d2826b0cc605740ef85fb024e17f419787a504d619fc5e2830f29d517ee0ef84130bf619e47c987e0931f2edc1938b868fc3049c3d0d56715ae0cbc5c445fd973619fc5cb45ad84261664b3b80f503c90bc66c7867d1b11077e0ae81df1792378c0efc15d0f3e5d1c3cf815d03be0bc42d6917d244116b6093815d0b5a111e1948bdc87b304942ce81e285e305743cf922103be049c8be8681058b2b8c1948bd683bf05740ef866283f34ebc6fb41bf82922cdc1938afc82930ca41978c68824f06fc33f8127178a0524162854d03f20f620a4c1bf0cfe049c5e285fd029a07e41628679037e19fc0a48447024e1e7c3ba8fb91a022eec5cf8bc1178e43ec5dc846b0f6646b49ac891b0b4607dc45587a10fc22ef417882030f96041c199941703d21c5406d80be8fc33ee45dc8bc70a7a09a4878940f2e522e1c1a684a5176e0ff45df827707b641ea2fec1f9058a05740df867f0292049c5e2826b151507e616281491196373c0fc814c858b06fc33f81270bfa263c2fe814d024e1f840a48679058a0a7a2fec12728d606fc33f8bc50cf206fc09381490cfe111c3f082c508263ee43ba8bbb177217ec2c3891b0bfa27645de45fd9f2617f2162c2c513cd1f8609387e113cd26ce541831119491f8609381bf0cfe2f14093946b0fc2049c0a48fb91a02104c33c976b1a2e06fc33f84470eea246c49888f51776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ae471052698de649a2a7bd4f709815186ae3891aa4ef589c3698779126223d433a8e051aee11247045211a1522462718c777242138ae298849d2c42135a1a2d277068937ae7008deb040638820a3ce2f1c6238ac9b581469c671534719536bac0e38ba6c8c45d0fad35869b986c0961f363c9e5946095974b0ca3b4abb953236446b08d6f1b162ce46368d968c2312a43084625951a2a641738aba85ef189417b85f11c692aee5468a9f15962aec556878f159f17c424a936a95872b3c54f8acb15762af45618acd093216945874d719192582c6b887651bb5504ea098e00ac6f289c3f043df87ba0f7c2f656278f6e1ecc6ca55219c4238547008ac72a423522533ca670fad588e35e86bf0c1a0fdaae6c6d90da637221f8c3f12aaf1c4c35d507387aa0e642484da18dc2259c36086bd003a555a59fd183008e014c04d842f017641ca51cc775234a1e9c6d08b3f1246249451c54bb8f9e299c35d4e03968657940ef4ded8b8e1f5a0fccfe303f1370eae693d09b5b242c92f40c19b86380c0608dec9b3f367c2bd85871b59529e2f7925aa28f497c8a391ce8c9f17c4327545f80a610ba6bcc5391bc935ce24b90949acb58dc67a4d59a94e146c2928d728e930f0c1de911085e31ed43db87491bea35941788d590ab235e2178d4bb05e1432624f858f0262517a6b8c6db0e0a1cf4140802921912a4e3da87b71526148c6b856118b1e14c47bb43598e0a1e6c7b78358ac1b19f44cb560b8e0a0d661ac87d68a5b16e429650a98dbe42a2829c77727390b0e1ad905305850806100847f0ddd56ee3b4839d23453cdeb0a92e898ef0d949e84489891231da6afc9911abd0586add8c990d9e323a0adc16102b63cdaae7c59b242541ee09995ce87030e0483d56079b1609dc64755d78ece1d941aa460b8ede182a071c0e3092136f6aeb95f31c610e36306838d1b7957de01f819103d157ce36786d51b91259e4b382b4a9a7362c6a48e2f05ce534aaf4c681132d496e140925aa46748cc7b154d39b164e1464750c781561b748639216868b0bfc3b687690ede1e0c26a94d30f960d1490b55db8d8a49c463745fb8bf6526aaebc6d10d9e36faae7ca1b192149fe85d838d1efd31ce3bb927e9593009c2c783f51ec5258e05f8a2712c52aaea7b8858953b2a745554ac5817e52cc1f184308aeb02fcb1d857495731bbc98845758b8615d2555cab915922aac4088ac481a3183401480bf18e61c4c1f880d098e702fc1408c72ab2b56547148e0b0a422b3aae6c3f528c131ce38983f118e5557e3cd8713052d4e669cc8dea8d671e0c2e085b51f2a38441fa86b3217648aa87fc7b50f6e35fa7bfc76d1b7a42ea6fac7b50f6e35ea646d475170243fc70449d193a2557a284c7a7234a248c46f8c8c802f142400b81451b5136f61f5925a991b524414e95e698e718343614afd9efe2b3a4e8c9d12bca2bf2637cc730da61b443678c6e98e731cc64686d91b7931ce36a86d718e52e0e5c18df51c3a365c567907d1c5156ee36986d71c610c4e820831302c6416aad7c491079556565c18e0b159e354c6cb8e291c5a38724e1c4951385564e3b687690e261f5c22d86c2ab23116c3eb558fac1a143aabcc2b305761b84920401f825a0914125801eaaef0bac0a84f6d8dc23db25dfcbbf15aa2f045dd8a4720fa2eda914d0ed0b5f48a42d78b38aacf125c3f2555fa36a4692aa6c78b06c12d265a481bf2349552628a81830a1552063ea8151290154fe3ce925d0ced54e636691a4aa5b4574b498150aa5348e43b84fd9aa7e009c1fe4f8781760b7a0b6d3f3186d05867c3816d02c23f629bbc78324565674ac74fffa39a115ca374ffd8c0e3e7c9bb802a9ff73ffc7fe8ffaaa4b1e2c9c841bd94862e445c68ad1170e1e840de8b889b3b1b243638c2a82d305a46ce550989a61f2c31d5501861e2ee2a1cc6e920894bae09197889e97082c091948682b7056c7a551b5865e5794a48510f94ba50e45e5506d9f92420c83690410532443a0bdcdaf236905ae975817b02d63d2a1a2d457068a5392559cab3259d53fe2188d11002e2a32284c5091696358463a8db1201309dc0d09008a3432b3400b8dc6a31f463c8d04f6d86660f747b682b2a9d74bac18954e5a17656baa69d64d09ad10de2cd8436a9a3033c8e3510f970e443c52154c98ed257fa2bac3ef0ae952fe02690e70ee223643018256a937213c8d2548d86622a82922c027003a04da57ad2450605259649188a9124a130c42acaf5123520e606682bf059a21548cc883912c90c4e820907106120c4aa44c77907c1521e17f80fd032551fe9dd941708be5dca7a7c16306123d3aa2bc04f00a20c0a65dc76b0ece32eaa2ac6e924e1511605d90f527b950c68a6826d05fa50c418149cd99ee313c4e682928c171db41aa46098eda182430595aea87305146075413828a3522a06cdd5028a34829f9cbf107b6306a9d3cbbb028a2fca9cccb7d1b1635249ad8e14a72f1e0c33b9773229a1dbc17e53719ba635b4b5c8ddca6bf039c24850d985fa0bfc02690d8a69b0e743ce91a30a220bf417f84a9272d4d2e8ec911aa2af16cc4054a21a7a616ccbee8a20a1ff47f46f984951b2a16243db832910b136be573832917b5368e362927118e13336a2a824d15f72bec1814c6d821e2dd633d85f121ed22068e791570de6) (ReplayFast.packedGroup 6 0x38cc92283fd14c9046e53988fe81f30bac174876d0ed21dbc3c180ab06f2431a03bc3810155005e3c182ff020e03e417e823b009a463c00b80772a0e4d4c891857726e6051c2668343290a095c257822d21ce376c3c28d7d023616bc871875512ca17cc87584810dca188c17b867906ae55cc27a49659c1235447138df3170238d46ca8e1b092a593a3aad5c71bd50c866128c3317962f7c6078c0115d630dc60d85f5092a4d4208dd6610236049c57c87a7124622a445f96930dae59320a3cea5064101de00b82ff05fa013411d80f9020e01dc5a086b1295e095c1168ddb1b76051c2d78a7b181d051eb30884f1b762d0408dc1271b4501de00b82ff05fa013409093731526521412b822d1bb6363c81080f923fa5a4407c82fd26e6005c17f804d02422a4c12b822d1bb6049c42794851b1e35f46dd823b236a380c8d2401785fe0bf4026823b01f2041c00b875502361334aff94af04ae5d1c11689d10b5e01740b08ac318fa01dcb1389651262568447a814698fb133487f8dff1236599447088ab268237aa561c9d10b5e013412b822d2e8e52bca4283430476041c56180772c4e058402e84cd123623844558c8d1bd52b0e11681070f0612bc5618c7c93a3013412b822d295e52141a1823b020e321403b96611916213cba3906b0f762742835cc8b109e5d1c6d1d14913a1321611681070f0612bc42a8ac3a1ce1f449aa411b8eaa005c17f82fd01f2041cad2937316ca046c42a8ac298fb2d94561c5af11012156427812716ca59849088c8520d631f208dc7830c02046c5b7962e8eab005c17e823b01f21d54b348c6f1682213c284d7470f4259849c5850918551d5600b80f916820bfc17e804d020e1d542d788551b4622024b2ce091c4e14646f94881acc230e45ce9277180121562d092fd0dba40823aac01701f20bfc17e804d020e2b0c2a98da3065f59845a0884f18e2049c3ba87a7124624a449288a911ee23ac3f3914912ca2154a4d8b4927223f8caf3832f0eaa22028a4c1272291484609391a18f4245cea1291a4a2931edc3d989451ad5368e17e82490f06180481e828116dd2b0e00b80f90b424bf436286dd024e0e86b30968e802f0bf407c82ff23fa511425d801728aa0dbca42869d22920e8424183ce802f0bfc17e91fd097603e4a22912b002e521434e83a12859005e6d180f923fa511489582ff05fa12ec9b997110242463c026878304920dd450d94bf16de04fc00b90c92eba5c8c31783ce802f0fec56191a1002e53fa25dd1c909754526a2280be9b4703e48fe82ff05fa01346d182572bb608b48a4849f0b1e50f43e9963b0add14263d0850927161edc5eb5149ae8e3ad26d1c0f923fa0bf49b982ff024201343c182492472286c3b88b6f1b46437409f87d3295943760938eb5ad225a3a5b7c7d12d9d2a4e124930e94f759845ef8c010f6e19d24fad60717361b645f7472186ea02aa356c7210641046e1c68e971fbd03e63c180f905fa0d0c08d85b90b1a1ab4b8193e92bfd046e07c82fd290a0d0c17f87830236122c32095ff21ba08642a688d90fa617aa320d7030b7a27d208dc0f9023657fc0b5c21927a6153475a411b81f25d1c34e82ff05fa0134a579485231e08ec8a6878323fa165429f92112bb65c44320921f1f2e0d5c29f91fd05de1e84a758a932cfa05aca0e90ec81f30bfc17e804d049241ec08d8a7b026e2dbc07c97128237046c10c93d30a9a4c3c75ad14915412dbe17f93fb05fa092483d918f0fd249145b783fd0d6229968108c71109e049c6be87a114723ad45324b6f8c021b745b78d6122e6556aa90d5211c2a362c0d08b7c9c27384c52e569383f22fe2b48d6910a56147c5275691980a148c5294e13aa1a384c6125011a0222b1ab47d62129ef4c342bc858317c936a69d694f706b636a275aceb50a465a3628d8a4cad132f3c9d48bf49d6b300c56e8c0b17c63ad45e8567d94aa148c603533fa67e15fc2c48bf4a42314fc908501196fa38546c5941320213e5e8878bf1173a3e5c5754641a39219048b34e6ba21e30e45f88c25173a2bac607808303fa148473591eea04316bc8105669980230e45f88c25186630b44508c0eaccb381428c8deea98b1e9c8d289230f6e1d4c45484bd179d40868108b9ca3e347c4a628740acc3467c6128c0f0a323002b2cc6cd21954c3e91c930eaca314646d4564f8be24d42810cc1b15d615fc81043218dc61a5cab98320a043306c61b8aeb181e2f2c5ef902117e131963da87b718c959365c98b91171e5ae45c4564196ee2d6c28c8b62a24716449a94cab8ac21f5a358c88d0dc61a5c65546ad8b72526435686ef035256ac5b480be8d5b59042dc86b10d5a0cec0d49122ac8316342dc87de81c70f2c1e8845101c5571e4538d8b117a571a9b8c6791562049a6f3d3711bcd40460d09010ab9b18945634c99ab9a31d43688c9896df4dccb674abf957e2dba709cc1b181e2f2c5758e2d17bd37fe87f8dff1c2612646a08e231b0638843c7963f85ce4f8a05ec0bd114558863d0949b0f6a1edc5e956078da61b445c54ea58c023a92119c24904a20dd4119540d8b0a4c1a752d3731bb502ce3c880b2868f0d1c9854b318f06127c91d8b3127a127ee252922a937326e436489fa955b1de4752940d15594a8671192a11bfd2aae87f80571555571e5be8e151c02)) (q (ReplayFast.packedGroup 6 0xd566a18d251a32351c8c98d08828f1e0c00b90a9049a18046d0827f049a02ac6cd824d05f901de00b86e10f064ce403b880705c20bac8fe87cd2ba25d740a985771eaa03f434e9747028e43fc2838dbd202256545ef8777184a24bc1aa8d2d1a9a2ca424c832927c5051e00b91fd0f0601dc370975d01fa5d1c3e685772ba24ce442781472bda22042b086ae9103213c2b088808d57141c5e586ab1835201e00b8807093e2b24035c06b05fa0914a724807802e01dc3c186e12672201ca8690ff0a0e23fc3bb91fd01fa5744aca95f317be30941aa892f1a5a4754594492f8eee1aac1aa48b9917256221aacb6d157a24bc1aa8db08d571ddc6198c0f15d617c435548ffa6765482403c01700ee1e0c3709339028e47f43e680fd2ba215dcba388072bda2204357c6af177a2f2442a8bb88d5f1edc5578d31163a34d43578d04910333cc67e8cf119da21562358de2900f15dcae8884f0f064ce4af685618eea5a443d38923124222cc18a832f0a1213dc517958915b9142636a8f80865f1edc5f28adf182a1abc60c431597a62f44ac48a48842f1264adf41df8be2279a0a3c01700ee1e0c370933923fa0a8407140fd8e0a03e6a1d92ca81c72afc6098ae317ae301c5e18c1d1c5a295203bc24d00ee0bf200bc0170ede0ba417580f901fa038c0ef8217028e133418a832e8a0f141c696878d1a99141e3c787911c090fbe7108e011c2a16949cc432f98662f2c3c78320828f164451591231d463d8c015869d08425c8c20d8146862b005c07e80e301f2077c10b8b650f42467c19783ef171a2e445c78ad1170e2e4c18a8b8887df049c36b9620865f2fe46098ae317ae301c5e18c1d062b16942ad416b82d6295210bc76923fa541c1528a2b0629077e174876d0f06262c92d92132b9e49fc34e97230832107c0a3c3cb079e01cc2a840e381fa03e400b8769028e077c0718217065e1f6cb34432fac4e36cc10295cd184a2fc45ce8c0f18022bac61681fd100d085e00b82e903be038c14380f9028e1dbc3b482eb23fa20142c7975d2c2a054c97486ef2ede363c2ba82dd173a443c28341df828e40840a380fd01f2005c4c59669002e0ba4140959301f2262c34e814721fe43bc2d780fd05d647f40a9912b042e5dbc0ef414781fa03e400b8769109e051c0718dbb07de2d042b087db065e08ec28447db911251922b0c0fd002e03e4427814701c60fbc5a081271b7608148d043ef85d61da43b791fd100a163cbae961525d23d8c37793311b1e0fbc28b8f2f214252b40fb85a31b761dd43d094252bda5c1cb0993da81c703f407c801705d60ba43b687690ede1e0c4c587db24661a74ba3972307ea00ac1d080e300e644aca2b83ce81c7054c2a8820501c62ad495f939326fe41b21d0c2e90ed220142c78dc31e6d051e07e83a1233e03e407e8147074236ec5b281272c410e8607e91fd2d2247f40a380fd01f2049c6dd95ed2c424b641878a9a862b51142b0414781fa03e400b898b2e8e31bc1d0801701f2262c637974701fa47f475a40fd81f21e0c00b876f0ed20bac1748c9101fa1d6423f83150d3a051c17d8257256652144f7804923c5051e1818af515f6011c02091e281fb051c00b8881028e005c17480f913160a0434e97472b2602fc07e911b091a0ccc10b950f01c221cc2a68f968fd32fc46198c0118da2baa0a3c0170ed231ec0a3474797fa5a245f0416b97f2304c7928ae2828f051c00b82e90ede324469c80f905c21bbc97e857702d61d5442a4147802e0ba43b78c911a7203e44c582810d3a5d1cac980bf2236123419997dd10e6145c99f8146842f0bac3b4876f0f060c0c959948513de49aa07cc01705d60ba43b49649213e03e41288e97042e1fa4ad2927f0ac202ec04d8ac48ac31c5c6f6421791fe1d1c10b80f927c2005c17d80fd05d63a5cb24876f12ca15844e890208ac323fc3a3821701f2005c3b480fd05d63a5c17d82e9213e59243b78551288a1c5c89587d70b8e15843e5862f1ec6182eb9183ca8ac31db497e86350ac2182c1da800b801629724b2d6270b5e31c48fe81de91ff1d1c00b9649042e03e417d82eb05d2427c47f9661002e592417582e9213e03e417d82170e8e23fc4b249d18aea01d410a948692cb31c44278b41242123fe63891fd261643723a3c747042e005c440cd3920411d1e00b876901f2289c3b782eb05d2427c3978d39042e03f417d964905c21d1c3e5862f1c66215428b963722fe0f5242ac127109e35f463883450f8628e23a3d2fd0aee1d1c28b93d50eab1dd45548a8f270a58623a3c577068b049c6389620842f03e49f08251002e0bec9b980fd05d63a5c17496490eda1b746b080d12d9e4bf4a5b83f50faa15dc10b85a123fa0d1428b87470b5e326487f81de8e8f27d4b474217944e086c10b83330bd6481c28b8a19028e29720d7c32713f1051e4fa962081f3005c17582e9213e59243b680f90c761ba40a381af16820cbc2d78303020e22021c0cc2517e22f7c575835588d61d1a197c303020e21542a9832e835f051c00b82eb05d2427c3b686390cf218ec37486c501f259243b791fd02d25424b88976f27a2145c1d8835507ae06bc2d7962703bf39ac52e41af909e4844a128b4903be473caf84147802e0bac07c96491a7206bc3b782e9213e1cbc3b6863b0dd21f2c3b483032ede) (q (ReplayFast.packedGroup 6 0x1de2ca853f22ad005e00b8077017a030493e8577049a051c3f485072c4e1334616832117962f7c73382e703f1070e0938d451a3a34f44cb8d0c828f1fa403b8127109e1dd400b80c124fa09342bb82d90dce02f4a129661100e1aac4088829028e448c240856125961bc4386915f0bf60b9c5df4147909e051c0ef82e70385051e0a38ae290532b6c5fc83290d92526a408d425024e1dd45eb8f7d179e2f545e88ad706c2265c0dc8bcd22462f4a403d425024e213c3ba8bfd18522f6c6178c0b178e17c424a82e728f1093616c86e7049a223434b8941231a18f23f4c01701821abe07c87d118f51aae2f985f5184d17ee3f28915114e4d9c0b5415d97fa30a45f68c2f18160d6c36a8810818302f403b80c117be3004575858906520572060c077284a02f400b87830eea213c09380c12cc21e9c4918921125622fc46b85fb0dda435c75185770d5647e43578d9d09ee2b8c56d8a9115b91abe6148ae720ee30d2355c127284a2f745ea8bdb17a22b5c5e986c711064c1a2fdc84f024e59843d389290fce2d0421991f91be20d54440443397ba2f545ed8bd91f262f32060c077284a02f400b89eb01822edc5e48bbb17722b545de88071789030600b89eb00ee02f419784332dc24ed4093884f284a47e430d88810be603042dc858d0fbe0f5c2fd86ab15ca2fac9a28a568d571aac24a8c0d149e14a48e746ab85ce5b843ba91bf06b6580a2fdcadb149a0ca42fd461b8d5e2f5a2b0c4972bbd10ce9da9425155236bc5f68c2f13f230d2205cbcf15ae29243f4882882bb141cb138c3718662f2c5ef8c0f180230e42fa82e7092a1de497140bd802e105c05e815d24fa1b9c407858f23fa548461286ab17bd057603b80bd002e105c4dc815d23fa57441f7cc25181e30b461c8a5d0eee14841c0415d82ba005a0bdc26f27025db205ec017082e01dc42791fd2ba2057405e86e708660b6407c86f1024e1dd4b4880e30f4e24a4492936717da1b540bd42a1976e0c3c52440bd802e01dc8fe841702ba57444278df1017a0a84b48917706ab049c3d389290fce248c47b87b70eea240427b8daf15ca2ba45bc8ad8854337c4093884f0eea2d0c15087a7124613dc57140bda3fa57440938bd52d222f6c5ec8ad717ba29245e686f303fa02f20aec53f02ba41ec01482e900d501de00b80fd00ed092eb288db883f330cc6078c012cc22b3c5f841df97762f045dc960d1789070e3ba89910f4e2f8c5f58923092a56fa0a3cc1d06521edc1b087a7124624ac45488d717d2301c60e94630816221493340778386005c0a3807723f21e0c37094991cce59a20e1c077002e051c3c186e12932467c00b8077028e1e0c370949923f25d1c26681c303be52a4733884f0f4e248c0fc824b1056158427b8b1684971edc1aa41f99a322c6483b8d1e83bf1e0c00b86e12ef2070c427801700ee051c8fc9747099a1e9c49181f91cce1e9c491888103be142427b41f997f22ffc83b8ada83bf20ac59e8b450be24db20e1c0770f06005c370814729322cbc8fc878317ae0874357414780ee005c0a389af23f2070c1f79661099a00440ef94f516ca2bac87f832904960ca428390ff05ce07e47148e23254217c411d87e5129a0c0a125cd2d1a6e35046a996b90d9e42e20fcc1f91c0a425470541f9a1fe141c19482e703f20684b5c85a5118a4484a71861b126d07e670b90951c39077e28394f51bde37a45ad8d211baa593c6ef4011a1fe13345b28b391afe35dc6c58d831ade365c2d285190d9e06e45558f5f036a00420e1c077028e467c00b8077028e26bc8fc9747038607e43c186e10f9a16844278b6503be27dc45489e713de12fc25e810706ae0bfc181824b1efe42ec73283eb08ea10c24f3c8bf14ca41dc4f34a658eea41dc27b89691831077e427877503be27da4f7c497092a2d724f3cd3f1a6a5ae469541df96ca279c5a78b19169a077c5aa49e7917e41dc6f341f98f061b843e685a1109e2d949028bf90f4e248c0fc89d186522b8a0fcc869115207e408382ff06060b84125828f1efd26be0a38077002e49f44c285a08387051c03b801703861894b218bd712cb35643ba8b65179e2f545e98bd115ae2f743da86cf03724c1a3f4c4972c6518961268fde838701dc0a380170dc21e0c988414780ee005c370878321521f342bb81470386133407e832f2e8e36f44b28c2d0c4a34846a68b291aa634448828c6d1519189628394f521fe0b9c3128aa70be21f948ad88a718020d6c25c8da9153d189687f86250fd230e24b2cd771ade2a6428e8aba91ff0d6c95241c3828e1e0c00b86e10f9a15dc8548077109e03f434e9747038623fc060832f220a24be2b087b7234a24bc1948b16865f1534197492f8f6e26448d28329163103060608517065e0c3cb468a4e865f08649e9912f144e16f42f540c185ce1edc3ba8509065e03045f08beb15b2125c2f88329216d085e5ff8c0d135e30c2060c7a71322248c17387b70eea030483b8b4f169a085c5aa40c191521dd40608ddd03be374a1aacb2106520d5247fc1c30f0642a407e88818f6e2fe46138ae3180e30ac5f488078652464a0e1c0fd109e1e0c37087cd0aee42a40e186af979e2f645e88509135e2f320e1cd691bea35ec6ba8d851ab62ccc6c484971052146c8c99391152a070c10c854d20b5158636a86cf1a1d) (ReplayFast.packedGroup 6 0x3044f580bd08b601dcb138bdf01c630dc5e58c0f1802306c0598bf081c7005c0d680c1017a16cc4f583fb037a01dc7178b7d1c2a36fc19781a107b605545639413201d01de03b83b3233e005c06081bd0cbe038c7338df1076601dc5a0812703864d746c987a7234a248c49086090652111c6c441c3802e03040de865f01c6399c6f88127076601dc0e1823916e60ca45908b1913462c5a11cc1270f161e9c494892b0fce235c16282390652201c2d789a3092a2cf22d7cb3b16a2207c4d383348473049c3d3892b11ae24a43f38b410b5e08e46aa90c51ace228c0fb88248473049c3d3892112461ef43ba89a3152235720e1cb41024e08e411d875503861ecc4044755824e1e2c8b9465f81c6030400b87990f0606e6370870f0372406a223cd5f1ad906e665587cc81c7005c06081bd076601dc3aa919f1afa049c5b280e326ba06e43d389231242111c30441b981c630ac9ae8d7d024e2d945ee91a51382049c3d391a512461b2445f8e251c325ae470340e39afa049c3ba80e3058a20440dc83290cbe2c9458d87890f4e27fc49141b996ca06e467a481181c6049c16287750f161e9c49188110652197c4ff8dae9023049c4b241b98f8233bc6798cf103722c52071cd7d024e2d9407197010d9e08ec404d3f50815038e9d980e28eab0ecc06080170aeb1e6430386e10e1e1af4b948677073637b21d9c017076612ce5138754876701dc99f8017018202f40de89eb00ee0ecc1978d7d1be2049c5549105151e2a9417384b306520c3c51b44b38f1617cc2e684b32bc10ece060832f0765102e3ba891b234a22ac3a687890f1612fc68943b3818227ac00b80bd037a01dc1d9812713d615d420583290cbe201c49787891635201e09387750f161e9c5a389ab1245197e4f78b4d09322d3a205c127081516be6b189a31aad15d609389d11ad233dc5998a95257a043ca9243b39afa37c4190c127054b1a0c8d241bd8d1a5daa05ec9eb0f321e0c30386e10e1e015480d94990aca144cbb940778182005c20b8077028e049cae880bd037a08ec12283210a2e0a94afc878b1c050a960a380bd048a0c8428b823b16e201dc152823b028e0b141d98329024e36bc570865f15b90ece0938bd517b6197c5e84321a66231dc98e42a5824e08e49ae8c6884735c0407141bdaeba127cae887990f060d1c5878d8f1eda0b5c2ba40e3824e361c19040bd828e2dc4ae891fd00ee45dc09380bd05420ca456c8ae115ba2ba442a8ade817b35f4093969101c6469405e87891779051e3cc86070dc21c3c80d86bd1f1a5ca47248677074e0ec41cb933127a2040c28940c1802e030438486912b0103060a380170f3203040de82390b5e325402e82a507660d323f4c90112161fa21a6c4cd2c4e30dc5e58bdf181e300461685f305ce47d2152c1bd028e08e40608c950b5e53d41a684cd054a00423f4c6f127761ca410a94dc854b30946078aeb054a306a1a6c0170f32051c3c185ff0d1a136c3b8834d2c9508e60de80c1028e005c3cc82390766322c7e687e887671e0c2ff84db0ee20ecc17e44db88261a3426d829a847306f4060814716ca08e464587e9acc24844341c7890d051bde5b28bbf0f16484211cc0170f32030414285ff0d1a104c37b977b289e0e5c87090bb049208e237bc01708261a342ff8799028e1e0c44b909904da513c1cb92ac837b005c0608285144e1bdc0aa8755035a06f45ce8c3717be2bac887900918351d56b4185e98436267a0dec0170dee051c2f4933f0f420304645814703791bde2a68a20837b049c0de840b88161e245e841bd837a44141738754837b35f40938775234a06f43a78789270a302a304c1270eea2d645bd8b6115222dfa2f4c017028e182434685ff144e16cc3cc87d5223617a42f592810f96225c31a826d0d730e94a2746a78eea4e7a304c68d0bfe1e643c1866f229a2a1417e40c1828e005c3cc86070e1e01542d18233049a02fc2e383930c1231bc35383ef18de0302353c7990e1e181c03a82152ef62a8472483b10ced1826b6780b10d1a5ca48c2424d8e1e181c12642338e1e015430387830b6616e41198029072e09b482342a58b4a20da119c6070f323d94140973b004a12ba0a3c017028e1c248fe869128761d0c7a894310c120e6c8234147854a051c00b845b23fa08cc1d085fb94ba309460785211c25116e03b8016886b14fc48c42a5802e1e6415287090d2250ec3a18f510c120e6c9cb43e999fa273467d43a18f322014bae834721921bbc09983e921762cc2152c01700ee051c8fe82331916049c3ba87990f425094b488321054a1bc43eb85a305420e845e08ad50d72291a1d0c1270eea1e2c05e82e70f4e248c434831d074209dc568858517250e865cc8c21086a2b9a152c01700ee051c093823319161e84a128321054a2e1c5e38bc917822b542c28292854b005c03b8147024e47f41198c8b0f42509419096910eea1e2c05e87a722ee248c47b83a108b628ac1528b3088b7202498685f30d4e15e413b8b9087432e245ea8bdb0dee2b5a190cc1d15c6503460342338f061a3420983752c5655bc3e582330492048417d8b66828f005c03b87990c0e1c3ca9187d7028e171c126c39b08b61ce48234147874250f2060c7750f425a448bb82a10f6e591405e8bc917824f7c5dc40bd8f160c3c8d2868114b5)))) (q (q (ReplayFast.packedGroup 6 0xb1637887e9121a5242120c01101c6116c00b9243053e145400880e308b6005c921829f177e0044071839d08b6005c921829f1f7216c43c182c52b760ecc1208f6702d657fa162c78b24862d947dc85b10a2e13c40bd8c8b24210a561508bde84830e743cd870f0dbe25fc14a8f8d1ff905ae376912f02d505ee37680bf05ae05ae421809323820a22071c011002e490c22d82c502d614f40bd847501c65d1c34e81ad04822f7461c8ae917fe306461181a10a4a4142120c69d099a2d940d682410f6e0c1460083171a9a2ca46a48d411a6e0ca436781a107c24e7425c9050862f2bac34e8329062e0cbc7118e170342156c2e5904e865f0ca417387b70f1e30b46b98c1a862f41440d08c1a860b1edc34e84cd060a0cbc1a58b21163a2c7c59186cf092e14943c385f11ff20d848288923062e245a1a5c7b706522f145e08bc30f0e1b3c1b0432f8f6e13345b2878b05ce0cbc5718ae515be2b842f884970a4a51e2197c32905ce1e2c3db832f0a4a30746088d73183d0cbe19487b720a246940d086cf18250c162668b652aca19443d38bf90d9e43ec3db8adb17ea0ca44094241899a2d940d68bdf179e0c141208b14860b2f3c1208cf319f233dc6b287b5092e1e1c7fc86cf20a24e447f2892284831e2c5ea85251e3a41c43d3830512422f645e98bd70be2559a071c017002205ac23a853d058a1ba41b8832f01c6514c12890e10c06566c1a583e323a201d41e6416b8022005c162845b248605acba380e3024e14520b5c01108b6005c16292430c2a004422d8017058a490c0b5865f0a2905ae008845b002e490c16280e3199a14546be8b650eea05ac1aa82410b5e298c1948504858b199c162451597be30045758c2514ba149c28a465f8542197c35185252bd91a8e35183ef177d1a8e3db8b6506522efc3c5830f234a1b3c52a465f96ca559432887a7295657b2328c92315b641dc5fc46158cc62e0a28acc2514ba306c0fe881c8a0b1b4c48e88fb2bda112469d416b86aa05ac363838197fa2b9c60b8a5920fa30821aad639152e1b1c0b5d1f90ded038e00b8371002218048fc80ab071a094485d9376802f004400b80e302d6133422d85050a2a0d5430a8b831802309452e85270702297230ac5b1073a1e6c25285c100aa2754a4a46099a2a4e4c18045fb8c0e1c3c39c970c89e30e743cd87830c0e1c3c278805486ab0044071839d06aa19e471e812686ab005c071816b002214141aa45158f061b146f88c6f25fa051c2d0450588b60e7429e94c10b6244ac3c180bf00ea0854bbd83cd06663f74a2b82d72a7e1c3c55c435582d6004407185b1073a1e0c28a8e3d053657741fc850506aa1704a4a4505942232ec28245158022038c1ce879b0f060d5425285c10b6a1454abb865086ab05ac00880e308b6005c2d092fd05420d5428b95bb21b24d322d7ca3b0a56546a1aacbbf0f6e1b145a0878b06aa46921d9cfbd0a1a3e7c0a8416b8022038c8fe8cc681c7004422d8017076605acba380e289670d6c8ad40e3899a36cc6198bdf15d630b45f88c010f6e038a1d9c16b18720044b08816b23fa005c22d97470d3a06b45ef8aeb17e2309460d8a5d03fa11ac0d09049108a413a0b5c011002e5d1c34e83b3008a198c00880170d3a5d1c1d9804508b605ac16284b30a2e01849438151004a006435944b39682030415087b713520d56194823995c62b8456d899715b1011622d879b0a7a08e4aaf85c51b9e52cc3eb889b079601141e942398a7a44ac05f8075042a0f54b0d8d15033905ae00880170d3a5d1c1d9845b0b424bf43cd816b0a2e08e46e791d9234643620b5cbbf0f161b141788b4113521e9c3d089230dc20a84454835502d5116e2dd8537144e17ac879952d26950ece8fe86632c2247f415883b30471111e37983db08d633021d9c79b017652cca3d4239835a03041d98bc517822edc56a8787065208e21d9c0c1035a1e2c1d982a106520fbe1878a2e876745dcaf6823917a629243da852b234908e68bb87b7234a14ac5288a4b145e44ac354401780221e6c0de832f2086070c11c82c50b424bf440c86c5002e06feb138c3317962f7c61b8c01183605b45ce878f0bea1de424b90ca802f00443cd832f2086070c0de8239058a168497e86c51032005c0938d93037e0d366188c231f662ffa197c2e90c29005e00881bd0f36070c11c8017058b1e6c25285c10b6a1c5c6e7845d2ef9005e00881bd0f36070c11c94252ca6049c5a087750b4220643d08901123a1f14485892311f621c421980170f165ccc16281a115ca2b442248ae6858b2fd41b08c1084731e0c36e860125fa1684252922b05d20bac79786b3213e094405541c38f0612748fe85311b9604cc0908f752a5106f629b85bb0f36289c2f58e7521e654b428741b983420c8c35192b681c70ca447f40c18da23e0205ec27501670f5c905407798be1b646874017978a43ec7fc4011802e03048b0807701c601dc05980bd00ba004406080170f0606f47338dbd069a051e3cc81b8817b01dc0608417002e051c4dc80110b1e02cc3c191fd21ae0fba008c0b300ee030400b81c3002202f400b80c100ee02cc0e1950d037a15d44dc834c802306f400841c380ee02cc8fe85fa8167005c25980b281c72f7c05ec32915d502ce059845b018201dc1978c0f1802147452e40b3802e) (q (ReplayFast.packedGroup 6 0x1f5a08fc77517ae2e541938900803f419434780be802f00443c1815b002e057400f87090d2208e4542811e82bb4cf4091820b06060bac199801301a70124155401f8022034c0ad80172c4a1e64af681bd01a2049cb22815d061e007c2928a4c837b57b43cc8205008a049cb22801f02bb2eec4cb950114f9007e3c5830f0f4e007c4cb8a4a81a30e742d887990bf613c425383f6808b015412685c6802f004406980172212034c0ad82c50f06005c022801106920c52022c679024e03f46b84017858a056c069869d002e0114ba181df0f1606f200fc92b11ae24a43f38bff26fa2f8200bc84f02b60b1406982f12e8636ac0088295233e005c3d391a5042e248c193831703be057418a8f4b003e01d4068431583be213c0ded5ed061e2934525855914a9057645f877502ba1aac3358561037a2fec5fa8555239d077e0ef8bc2858b5894008423380924da2108c3432809056e06980110f06587c7d28faf02b6289c2d9821104661bbc38486911b19056e0088faf0f06587c3628fa501a60b140ad947d160a085a0adc0d30f06056c33c97471ae2049a0adc0110426056c24589f1060b16f4850415b8022034c7d782c50f06587c3628fa50d3a056c091866282b72c142cc82132cee078c01f91551e96056c54e42179856085c5f742c58022084c1628977011e258a162c0d300223e947d787832c3e1b1418287b70e325d0c4278317064e0c545dc8bbb058a2f1218bcb9517162e349108b8e862b1edc38c9743061e213428b854d135229342c38a4a860b1c647d2829485ab084c2d681b12ebd0a56b31861a81a700443c180d30f3217fc346826b89b63c9a11cc799282e4b24aba866c81a747e406941bd97e62ff45f08f2117e9034e06981271afa06f4008836d04721ac4638826b17360c9c1a6426b8472049c5db8bd917aa2f3c5ee8525111a5924a0a929b267a24844598314847335f46d5871918e208e4120c1270482307c5cb8bfb178a0c9c4af424184822e1c5c98b8d17222e6417384970a4a4ad2120c787024e1dd4193891d234a23ec224963c8473049c5ed8bd9179a2f545e981af8bea111a069c1bd00220db48fc8dab0eea1e0c12089f504721edc0698c31183e2e5c5f58bfb182a2f142358525064e125c3c59359234a21640b7826b14ad034e11c87b7035e557c3c1824113ea1b743008dab0f0e0a54182867f01a60b541938b8a860b1edc6118b9b0a4a0c9c8d2826b0cc5034e3c387b70dba19fc16a832717262e442928ff9124624a445487e7078a034c19a42d5a34a0d84af68517017e01d497542958f6e27d43ba8b8d17c22ffc5fb8bbb064e19fc23582e712624e8c43386f10d0908e63c1824113ea1b745ec8bcd17aa2f3c5e98bdd08d614947fc867f124624a445487e7078a1c9c069d37301a506be3c1824113ea36ac3ba884f233e08e43db81af1862307c6048b9717d6305423585a5064e46b20d7c7b7233e27d46d581af052a2e2c5f783272d090a563db829518462e6c60c8c0d064e169420342958f6e27e433f832717262e3c42a8b90835f1edc5c68be1035e2ffa120c6971ae108e636e86010542318c7a583f100ea02fa0dec77500221e0cb0f81bd0d8a1b74375884f1f5e08e46cf8d7d2cc651341208be0847300440de8faf0f06587c36e86e30dd61b140938d7d0eea08e416a829517722f845c58bed05ce158419392d285ab30245cb8bfb0a360c9ca4d42959afa213c3ba8241052a2f244c782c5a3262ef214ac56105ce0b141938294858b2e6c5c792cd17310a56093877529364a4428d8c0a84832ff45c68bbb17ea2fcc2fa83db0932432a11ccbdb17b22f345ee8bcf17a62f441ed851b239d070e2f884970f1e0b9c25940e3ac862edc5eb878b179e2f542ac8bcc81834be4b6e408bab9249e200bc509018230aa008c011002e022c551839f2535022e00b801115461e6c3c1808b094a17047b794192536448c4468f8513ae3842045c011002e2a8c045870925363d4434895d28117022c00b80112536116c44682dd091e052407181c31086211c72586790de214543d082a11afa2d945df83810f1608e416a86c904ee298c8d24239a32e54e45ca41c3802e004494d82dd091e0524045888d08b6168493e8dbb037e005c008929b05ba123c0a4888d0116116c0938239002e004494d82dd091e0524093808b08b622342d0927d052a36ec6be84cd16ca0ca40e189a91262465c531852511ea1d1a0e1c01108b657b20a4c6db0e0a1d02071c5f90511022e0089611002e0044551808b0e123d443488ccb2a39022e00b80110f3606b424e87830386490c0718fd92482022c1208bdf15d605b460d8c3702922e72120c49d0f363f6415882a104820fbc56a42418eea36ec6be81ad065209042c284f71262248c47a81272c8a0b14295830f282a2f12162ca4314b2292c9d48a5084832f9c6088c21274a2e4a0a4c1a12099022e94d85310f36070c24e878301f2022c70f8f75048a48ac308802b069e5202071c0fd2c15005e00880e3073a116c00b9243048214f4a608b651f7213342d880bf090601d410a977b2ae20f34199819d1fba19e41ab837306c60b2489781072a7e42ec38782fd1afa322c11d81492452534a0a4c70f191635f43788b65058a05245748c1918460f845ff4149991635f41f4878b1b022cdc6b6814906c1) (ReplayFast.packedGroup 6 0x4c22091ce0d0a1503beb488a5d181e148461240e395d62fc40418b9c814f36fc70a83db1c5d022e33c8e492e85005e38a9408802b4ca4a3a40118022005c0539361002a1704333808b267a038c0e1408b802e029c00a928b0cce17043cd801126c251dc3eb839d0e2d005600880a7002e005404580e382464cf410589752b9242ea045c011014e005c2c9878321ae00543cc8011014e4d8400b878302b6569407189750742154410280ef04760d0c0a9812d0976236404593bb0faa11d488c820f0122529419981a508620b24529835702ba42340938a5c82bb0694378867902ba2b345348ac712aa2a620aec663121a5912096c9750f321e0c17f876f0eda42ecae4820f28fe02fa077c011002e005405389750259022e3eb85c30ace419200ac011014e005c2c9878321ae029c00b8011002a048c10583032b4a022a00ac15b0022029c9b080170f060bbcad281552e8e1a740ae81cf258a4e0400a81310aa2081425d94ea802b4d84ad297470d3a40b4a42859325fa10042a9878324761544102900303be420483890412116417411280ef03f208049319087002a079c0168567244d079e88c81e70852509a100d0910fae1be4794908683f31d9c3e9856c839f1e0c0088017014e4d840ad95a502ba1a74ba381550b264bf417783030262154410281df050a0bf43b7876925563f5c0e7831283bf106c210860a802b0cf400a844483871da43b787d7257258a20aec5b9104e08044f8415b814e005c3c1821c814f00440ae80a6823f1a443a140fd9b0635bc28c8d7681a31c4c05f40a7802e0044053811f02b6029c008801701a21e640fc8715129d03460688011002e029c08f897101fa164c93e97470d3a070c2a8820503be59a20fcc7d70b86253a0efc97102a6410413890710612077a0e1c131262a0ddc1b282cf0055047e00880170b261e0c05c40fda3f2029e00b8011014e03f42e0805502b503f60538017002203f408f87990b264bf4377943b0e121a444448d8c823f03f400880170b26029c3cc8783265e181c387833b023e08140fc820d0cde19e45f88c2d187230040e18c2483f3005c05387990e1e0cec00880fd023e081430387830b264cbc150820d0cde19e463794490d0607e2106c70f0f321f5c3c187390aca50d20fcc7b72cba0c5a0decbdd179e2f5c5ea95e91799047e3cc8131100a0d1a07ec0a700221e642ff80170f06136c209903d0052318a071ca271f3502de17383272f05029e07e80e30022005c2c992fd0d8a03446128bcb17be2fc45ce8c33185a0b9c3c787b70b060c9c053815b186e07e413b813126160d5cac59615033e4b7c191823b10d6238417b40a781c62fc40688c2501fa004400b859325fa107497697470d3a30e40539669221e11ac098849f016e40fa07ec0e30022005c2c992fd01a20db436e907512e2056c0a88551040a2ab45e58bdf18022e746198c0f186e0b9c193849525a5038e00880170b264bf436280d1037a047c20e815b058a5124071942501f9047e0de8011002e164c97e86c501a21bbc97696252e8e213c102869d0aa23c743d38923109e5124071831726c6047a0dec011002e164c97e86dd284a0044068836d002e164c97e86dd02b61ac4362884f024e08143d389290fce512407e843282b71e6cb7385c1159503f609382052936263c19382171725034600b8011013f16e40de40178022005c99e812304160c0c0ae82e92b924d24a1c8256802f005c0088783013e167ca1c8ebd2426034407e82c5099a015c5ef8c37179613e45ce40fd8b66007a068c01700221e0c04f8ebd0b3e484c9b0943921fe1a740ad820d00ae30b45ef8c0101a22e7461c89611865034664a8e351aa2386c64b82e70f1e125c19393e2813f027c07e91610022083404f801701a247e4b1290ff17be30046168c3717e2306c24b951706b60f6c1198afd2a06474c45688fb20f20c64a76423386b6309452e85272ad624420dfc791117103f60088017013e03448fc962501fa19e4ba382d3091e11f440040fd818206fa068c20d01a2004404f86e12efe47e400b80fd1b7a5d1c0df4211aabe253a0e1c82b049906fe26690ff17962f7c5f88c01183630b40e18c32813f06fc008820d013e005c10841bf8022005c04f8233037e1a343c187990bfe09aa0dfd533037d08ce008820d013e1e0c11987cb04821ac4b0583590e0a262c3b285510d761af4140801b005218241fb945b08e5090610680170022027c120424d91a2242c9be42419932545c87f8bdf17e230046128a5d18362e7461c8779092e149c193885902de47ba119c011041a027c00b92fd0dba0842068c0d10089029e9a780a702a50846a8b90ff17be2fc46008c2514ba306c5ce8c2d0a4e125c19394ec813f04c42ce836d04224bec04f81b12881027e04f9387046508361068017179508360088017042616647d28faf037a168c6008a5d183613b460741bd944e27c200bc0110f06005ca1c8ebd037a048c105808b060506f60088783002e3af47df9045037a50e49b0859f2426322c6be8127054257b410b87a51a2e198cb228b87178e263c1208293041a0a943cc86f10ede1db41ce9772842f1e2c1878a4d2216290a0dec96301220b520add0450f063af4a1c859f0262490c0ed810306de084426c92fb0ece10a4212919d15820f3c0f191010df2))) (q (ReplayFast.packedGroup 6 0xd662cc93c1017d0d2e3c0834a852b0a54b404355ace21c0c5d7434b8dc24ce21a1cb950d022e6a04fc6db05ba51647a8923d0ebe027a178cce927950a56023829485d7127429a91b885571edc3d98d6a850f12546fb419d8eae1aea09ec13d033909f6a4180ac83df084c2cc940a838358bc8ca41afabf657d41968af0831f063cafb40ad842625da04fc3f30d7501de0e08077078a07bc04f80ad1a0206bc12b81c100ee0aac04f80ad0686085c3ba8bc12cae27b45e38bb904161ecc2358333176e0b241929326835f095c0e0807703de0aac04f80ad0dd6085c3bf87cd0b260e840d742118dd60a1a0f7c0ad00ee1bac0e08257042e1dfc05584f32c3e0d5c1ac81ef1782595c5dc8bb717761b443db8325119907be375877f2c3e32746528cad04fa1e9c1089554815b01dc37581c10efe49b404f830d04ae57ac12b809f061a330c05681c100ee0aac187878b0366085c3d3892912561f9c46b965717562e8c4c1898703dd0aae70f966d051102b6055837504ae027c27980ab06ae0c343c5821706960aaa04fc0770dd60a1c0e040778382095c10b879f013e01dc17583550b3a37140568fa3119603ba056d57d28d63314178831106c202b4a358cc50eea247449b91a50fce235c3c2874f06da4df46868ced270a31421b6cd4f18be4e1467e40ada52a160c24f80ad14f90d862ce86a115050bc664e8ca5195a160c1784355813e0bac3cf90fb0eea027c0e0807704ae0bacabe946b1a0233141b0893711ae24743f3821706aa0c440d991a50e9e0db4b2b8bb9131226340f7436d9a7a31649c28cf486c3085c12b809f00ee0bacabe946b198a1a2c9128bc106c22eea1aad46b198a2ec46528c9f0a4a0f8a175c1c100ee027c12b8217061a0bac1aa830d136e31243c587750f4e248c18994432d7e2e8a175c07704ae027c18689b718921e2c10b8bab174a510c1b0407781560dd4175809f00ee0d663cf90fa80ef0bac12b809f09e601dc68080ab06ae1b7410b957d14160e02175c0ab06ea027c18682eb0697095caf542eb84ae027c279830d0f1602ac1ab821705570dcc3d3409f83823eb41f0821704ae07041558359109a145c8c582c918e255f417596570696027c960434ba8d6084c2cc87751202246c99391a51262242c45584670f1222f41b696831a46340c1a58d1287c755f43ba8c9d1876327c64d8587270a1d3c8d243599f5a0c345d8878b109a145c8c582c9042631c42cc96570f4e248c49488a9117e1f9c39684672d060d621f0c1c107bf1dfc36e961e878b1bacbbf43b3a52a240219ec583264d02b62ce812522664b74afb80ac80ef0cf403b43a18dd6282a1a1cf6b0686353a1cfc7b50f6e33ca1c0d22529890dce5d98ba304fa2eaa1b6c5990b7647844898ffe86b32e8c5d2834b17510aae15581c086ab16747d188cb2aa10d3661f832719610d2e853882d275d0aae37182878efe587a13ec9290fce248c44882aa83830a1c1a58bbb050e0d2c12b82170f3e0d340e096572b822b545e38b9f065a045413e851b21f643cc5de434d850e0d2ca7d8257042e1a2c27995c115aa2f1c5dc8b9f178a489419681150f661b2c2fa83610626247c5de8bb7092a3f8c6fb88a686970a1c12b82170f160c3c1868a45276a2e941a581c12cae0d54292834c86ab26dcb29834f95a652748d2434d8626146c8798ba686970a1c12b830d174a2b4c5d193b509e65274186825717621b2c3d9830f148a1e2c10b836106260d3428b834a869b095c3458baf176217d43d9878b0eea247c5d38ba1092a0b9c3ad88af039e0d2c1ab853728c62e9a1a5c6e309161a5c446873d017e122c2308463284e0d1e10c94da868b086494043438d8e1b4468641c184ae595c0558357299a0a1c12b82170f3e0704a7d834513da2eec5dc8ad50da20cb408a8343062643ec4a288cc868b085c12b8287015653345cf81c186ae1e2c1868cbf174a57045698ba30da20d0c189852508d61e9c491892b112222a446b841509860704451434384320f041de819d1fba56e219ec6d30da23142197ccb516110c8e58384f719650bde17b8cb686330cb41928b14850f095c10b828706ea3714055826b06260c8c18c91b717722b545e28bc716a611ac6d6431986320c4a191c30d06332e8c5d98bb1175e570423586f30bea53f466083db175106be6528cad193a32a45d881af19450c5e2a391b8862b0c345de4313aac22eaa143c2871b8a260433142d5843648f2143c595050e519c2a1821906ea3e8c9cd83c715410a1e2ca82870a2e0dd439787670bce16f4405428784ae1c642ca82170efe0dd47ce853f1f4602ac39783df27364cc43b3876b0ede128c34680ff026a213c16a801b00821e9c14389290fce0c4c1648f870e5a568cb5943139f862bcc1a242f78a2e16349e78de5043229c2178c775234a24043c2878b193a093465242ebacb62ec2174d2d9061a2bda16ac6d10da62982169c21501a10b3e06880b0858b12a43cd8db68557244419a82a187ae1bc405842958512259a135c68d2add095e3cf8010848354c462e86d31a9d08ce36a86d718a1085e33c94cd024d08362c6856e84031c0c9818a052e52144c33841f9972616045c641e78f1220ea0efcd9d22f9073e34b956c83871b8c34b921882bb01542b293c482b71c3cb674153a33a481c15b412d8a6a) (q (ReplayFast.packedGroup 6 0x57520dcc5650bae068e13183190aca0ab43bb81b90f02166c86b8279053e0e7c1aa81a32dfe469448e874b0f12120c471823d0c424a5c62a41a386320ab43bb8293260e469448e891b0f8a1d2c471884b223a21c431083570e0234a4aaa8b1b18aa068c678429f83720ab485782628527184c69e8ca519ea2c7c9ca82f718b109e63c082ad0b36435c36b8b8683730c642b294a9053e0e7c18885e10bce5bfc8d2874b0e9a1d3c27c839f0eee52a418c8937118a1f144388bb11602272c4e48c9b193e328c6568ca5037210246da829327461a9c2d382792dd5179e2b2829f062252a418c82ad0dca0e7cb7f91a50e9a13e4817913c8bc3159414f8311073e52a418c87772dfe46943a6848309f30bd442c85c689071d345808c9b227a328c27c840886230c6415686c90dae11cc1888d331a7a347467d8bb1164a0684172831f838e0c7a239c6cf2cad0c464c2870518b2313c6298c3b15de315c7258115203e4a6c453937918a90a7e156856504c652a414f831128d60c648d2878908e6120c20595551fd634aa241c2ad0b2214f47bb44738f0a1f6c13143e1a6563152188d4a906321b7c33383ed2036213ca4d87b70ea63e9c9c88cee853f0ab42c886130d8a0a7c5ab87cd0eba1f6a14fc6cf0f721b1415687770cce0fb41ae8d2b203633f468f935d164e32b4ab484951a960b9450b42638aca0ab44d982630a56179c68b4263853e159418c82ad04c61e042cd90d707c20e7c1aa91a524860c421f0c2ad04c626cc18c90b528d62a241f095e5234a161449f823d16010f86b08831084c70c64a548263073e11ca14fc6c915120ab436786d714f226142f04263a9520c6415683e128d62a2436491a50e9a1e1c1888263053e120a1f0d4a902720c64156879f06ba199c53c855106221b3c8d287b71d160f8458a43118f1255541888a80860b0864182880c88e746943a6826308e629acabf8a3284c70c445808263193d123e3ac848e852f0a5c65245e78a3e490c54045e194be0c4461d45658aca0ab22ebc5c70a4a0c4a2e3cbbb061a2e922d7c75914f116b6588858919a915963ac95c08ab72c0c2c48cb28ab33ed43248fc686a311fc2cb836f24ea14fc39791bd0bda0d448a7843086e70dcc6234555960609dc576421d843a230c3ae80930fb9142636785088a43542c26045158b36127c1f685e11ec60d5c01294a70c41014e8a880530ed6006c92d45098dae312a282c1af15da2c0c5808b07161a1b5c3db954c890b121428283310291141640687050b7a13ce72580be89831ddc4809389196e08f46324319863213ca1aacd2f0b0a15e458e42ad8f3e184c00882ac85ef48d4a3a42ad81460ab434082f7000646dc33c8ab304a90bde156867d024e000c3cf8679268e0d5412a42ad8982162c36a800304761e7c156832d061a0954ae080eb236e5c04ad09389178e242c17b831321f6147c19a8bbd0de212747c6886504b10bdeae090f313021332156d49d055a162c36a80030476570418989972dfe2e94506851f174e1e6c24e886520390ab6a4e858b0daa000c11d82552b821abc9e99657055a5c0440782f729de2e92260d1c315a506763b5819c86c314e48ff431586b6130214bc51f1941000e00180770f3e00446534233960e0ca4659400384ae000c7cc808ba93a2b4a001c79f00220d84001808b014645dc11987b7176e0c345d04233acae0c4c340846b0daa1dd49d193270de20b24a0b85a32282175a0decba52a6a2e9a045c0a306c20c4c001807701161e643848997141a1a44385400380060d8403b879f22ee004404595c10626028c36a80eb2cae11ac0de879f002257043ba930727464c9c37882c90666085405f8297025b0c545d340eba59e085486f80f881472e8c1868bb880070d843cf801122ee01dc04595c104660c4c001830d17722e1c11e96ff0a3e04b2001c79f00220d8418982332b8245dc03b808b0eea44f45d18997141a2e94282851f174e1e6c24e8865014603ac34e96572c2211ac65b932705925cec0018b848a0b469443f87b506ae151c9988ba889f3168c02a44f399360ca4580412d8eea08f418684f30f6e0b943e28c7321da218c2f8835705f2346c6938107025913ce6788d6519f22c5424e85f10106219463980a31ce113c647189e089db170c1f987e289874a3c95383cc86c31e7c00884c306c201dc65384db8d02595a261c4bb130201dc3cf84c30022133665384cd061a1a0c5dc8bbd24422eea266cba5174655544c8851b174d130e87984bb8f3e12ce00895c0891f145c6f2848e894f08f40418fb0891f1e7c538830d2209120e5438a7688e7447c53f445b858a05421b0c25706c25702119c6d70daa581411943878f1a0e1a223c7bb128911163c0954287e318341f844338f02573a010c4a1004110a66f087ae884b1b449ef441b8eee456a20ac68d27ed104e3bb861688130ca441b40a9841602a2203c3c129410fbe11e840887d316247b943e3887e532a0e3c115038d0f860d98a34800b189c00243c5878a079214bc79b052d0f16a1081e882bb4c843eb408b8f3e19e409381d92e8e022c3cc870f0c0e5ca40ae86bd0f8e50d20ecc8c903b21c1436d82dd22f21cf21d0c7050db64dba1c0ca31065229b20dec7b50f6e50945e981bd0dc25d721b9c27719710db617182e5176d0d8610c830529b5) (ReplayFast.packedGroup 6 0x2e9a333c455017d04163b5876d0209198e267966e8cbf23c43434651a472339231ac2552e8a3b3a21ec43d1f522c4a098c1311445189e5e596171769188612782470055149e59596408a07140c68b8d210a4e3502125c24b1b4908ae11587308c374dd439f40cb8196471a30bd2d1079d185620686138ffa22943fc887b230e0cdc270847106be18fc38c86130d3918460f481e501ea5c92203c40727dd183628f92228c171b3ca3045cd8d921ddc2e695a1123a0d5c11d88fb12b518263bd832d123917ee08a81a10df63d8495b41038a7e040a2fcc47f1a0d17de657830b179517b61ce879d0df9140e68b8a8c89fb140c27e90e68bbf222c873420d8bbe06a410645e7945e162452645e18eee1de45fc45d79436135a2dbc0e9227d16be5b580768b5b24e419945a788c6200a2b2c77b2c8d156e2ce8fa28a4314844f286348aab04e45f88a411ff514e638b94068a571a5c55945298f5a1bea290d24f0325025e375801b049e0dfc04b80ab2d0114563758605048e18ea284c76b12e6286a282d5d920c513e62c8899a89ef1b1cabf44db8efa3af2266c5892ad11306446929a885f1ed42d2842480bb10bc02e44b58bee518a247c7b50b4a2404ae24483854e4a1223cc19f13b911ce6128581180110f67d49512886f045460044359902045457f442faa1a42bc6d9442d8f6a1edca128bd30e922f32210ca4b06b629321b1c363148509760d089dc83b709740ed43fda7960ff2205c5b707ca1f7a1ecc6d707b108ce4de823287d745ec65e832d16710f861f08c4d064e32f21f0c32b064a31aa1ecc23d18e50e0624a94e70ce908d611a896686e7166ca2f843686c708f4522435d8eee46421a7cda71b31082611e820886330f9c11b42098eee0822188c7631d79098e23083cc81f348f407c420192f602fa0d3d0e9219e040a0cbc3eb005504be3c086df093e0fb4097971525ee069c21e83930f9e485a0bbc79f0022007a04fc3eb06c61834acd40538cee0ec4337401f808a007c33e817700a6570433c812704160ccc9bd809f040105de26d801f808a184c00f8177109a57044c0853904c613320bbd5c1008a082c0cb8125226605dc1ec4197832e007c02282638416167c04c90c30666098c191912e803f570402293c3003d0ab63b393c0803f011400f95cb032d082648d951518e5065e18985c7132e028a0bbd34f032d007eae0801f2b5a011200fc01f008a05dc10595c082ef01141048177008a0ab4ae0833305ba1b941a490df08f21cf41de83c115410ab6ae080450666184c64581770b3e0ab418c87cd25c2430419180bf20ca03a49078313020e046418894372a920e9c4df43238b865a1a18cc0450c26322c0bb842d0842525cb73810706210ab6022833304c6024416f42638b3e525c0f28119036105de022817704131b7c2cf921306664454860826304120ab4012811924b60f9c90742098dbe445488c81a320c905de022859f02ee1b94970833305ba1b9405f84792e1649920bbc0450b3e11d40bb92e1085e44fc05f845d2b2105de3e381770f8e0114199859f0d1105deae08107008a0ccc08c83190a7a08242da8f1902ed08262cf820924910c663098c8b06230c4c2e385d7088e1604a21840a860b4a346c842f78b3e1bb488a90c301324d240f280f5055b06c41c987d525ed0a7e9fe916525a9098e1318091034602fa131c59f04c6525a14bc1ef11b109e6186827885270ef41e1842684fb1b9488a427994de14a42958cce84c7079407a966f118606c200fc045132a16e42de801e83df00a483f41bd8426209c9e792e683731edc192890082f707bc13e81b082d702fc92987651cd1022e1dc922e808b1e7c00880450d02595c022867d055a014e093903726f501163cf801100a6011418682ad011615942cd84b10626147c1b781bc8117014c15685d70b2e123a029c045061a1e2c15680530f02166c04590d7035e14240b587a71246237c47b817b093e14545d889b7142646941ab930b2eee0f5c83c85550b0a0dca0bdc1af0a4105ae02982ad086a011418682ad0a5a32dc04580530f02166c86b8509035e1e2c8d28ba90afe2b4a045c0530f02491c1564053808a0c343c58053176226dc364808b19260d3a045c08b008a0c340298bb10f160ab42cb81b90f4e284c49483570fce05ac3769147175e16cc0bd416b808a0c340298bb1011626dc0b582ac837316bc156416b835e17cc364878b0eee1e9c50991a512462c2c2d6855b11ee16e43358b69133e12d4620844919a5022e02982ad0dca022c16c84790e821c340b590de8117011418682ad0116324c0298bb10d9226dc3c581af2349022e18295c080a70114186878b055a1ddc0dc8c9304c61e9c491805308e60c8c9898357043a32dc045890080a71e9c49588d71246324c1568777035e141428484c110fe13dc1f683571972444402988c284c7011418681b919261e2c156898506ba06bc65b91a50f161ddc36b87a7188230f46228969124506e6022830f061a0ab42968cb7161612140dc8759070106e623995530089068e36f80d12ca901162b282ad04c6068c0dc87810b3609e486b8297008a0a4c28f90af24860d541f08d28808b0ab414b87a30a2e0c643bb829f073e0d5448d911d248658b417290b121d2011408384930df64f8c11e8c5a852f490c14b429f87da))))) (q (q (q (ReplayFast.packedGroup 6 0x24c1fc80b90eba0cec3ee911b0d6e0b5cb4180dd23d10ab62dc89f125ca163415694b28127163404990d687f316342dc815d0ae215b41fc8027035115c625681a882bb16e42c697130ae205743b084ab215a117405c83f8823f50ec08f456b8df633fa2b4d0972b11157e37894168ab34bfc03b45558a8a151c239445f88be4d9229cd12710664c94056452d912618da260c52d09821a5ca6d83008a5b14b437187d52d1514b62de8f5086a70d4c872452996160c3454544c18d2e13042a6830089831b8c3bf90cd0dc6122c06c873c890f180c31d43938db6186cb67418383060e4a1b1c36314a911ee0ac847380220c3a00ac23b0029112e193827705ce49a2222c54500ad110e0bb8a7487cb0f94a34801087cb51a418743798f3e095c2df43018f6200441804339a8d22972180c3010b7d0c8e5209582861f5704313430186021ec418795c10bed0c3e3d8801086031ec4185830f04df00445da42238fae05ec3b3835881931c3c3cc80c8843b3f7c03b421b8f021e6c222962f05d9070e1ba937082b7460c04d921506e503262ff86dd02b625fc9b98f7a816f243c4f040998dc2555a04ac59f012a430419180b70132083c05f40b7a182167c19192e11ea253cc9294099812a3a8c04c80c9066616dc16f40958dda54ac36f80b70f8e070c12a8767050a1dbc3b5821b0ace15ac3eb821d017e4eec22b82710862511c04a903c843b083c04896970861070e3b7801121a651a417f83c30386086e88c95ab017d070ea14856b086102de36f86e50dda54ac2cf83230386083c0489119292e067c08380b70f2a0ccc29c80e9043502de0088263173a30dc5ef9745176a2f2c29480b683c309c43cc9434839f098cba241c38b3e0c8c05f40c98dda58242138a3d22f10266a95825501321bb4b04821d07ca44bc8b282b6801716ec00540739c6e30dc61c8bf127e61bcc97986a48083073c0e1929f019218e431e945100e607843e593dd22ce010400c803f251237f497d976680e7070c06486390eca1dac03980750672053c22140c9839e0ea41bc83bf01921bac111807527ba45ac7b3850c8447088c0f0c0e101f7037c19940c9877e0dd41bc83a907760d5c0e781c3253e01dca6687a909ba18dca39826f0eda48e47de9471186603cc07d971b10a6053c180919d0446078405d8a4108e61c5c064900084df51cc8fb826e839f070c0e7906907520de41df94712472053c4469166838713048d4807503860f567b3921c81930784239844b019215642028dc90de6371a0e1c47b06ea1ea41b383d51d2e283c8d4807506e218849c383a90a7a453413486f1203214340e189072412557ca6090f318e247746be81af090e30cc02b8d7d187231c448e88fb186e13f69f982a8890f015c093965701464c8c189447ba35201d429e847b017e118422b83ca88f71dfc3d48043229a09a48d4807515620f54328923929e214f4008879b08f61f5c12985c509fa56ba1eac77f07aa0ea41df862d058911ce3228aea819341542259089200a03247e5444ba0de423c324908487ab46a403a814f004a12a402183d52e5a1d94221d32d017d0f56013802521c10f0692580c324c10bee17d94bc872703cc33142d5a356022201cc40d234e00e214fc7770d9e24c20fcce8f0f99015ea2481f900ae05dc3cf89d9061a004416a4263803e329a0fcd52b1f99015e2399449053e3f344b781f91f9a56cca17805704ee1e542bb92db0dd21efc3e18263298e1aac17386f308850bde172823d28ea09dc9c188dc853f2f542c08bce83f32ff42c08c2080af51240fc8fcd0aee015c14f829185ee435c107875f01a20e4a02bcfcd289207e40dc829100ae05dc2fe429fa89207e47e6857721ae1d84191912f053d0b56671858119a10a460fc94490aee266a131cbbb0b022f0210dc5690861080656d8ba5021a29320e1c0d10e2d06e62cf877f21ad02ce13a80b30abd04de3bd81b881b3080400585e50b3249cca0885eb01b2070c14882fd05fe01341a3821b026e02fc90182628523002c3b493e5002108062f58201043245fa100c5eb0016472418140d9a96a1ccc1a3942708c23d42066c6592701002e2f582190bd6504493985e50b32080406682910272000c2c687cb07820b541ea921905761a6c1da80d9249a002a1eac5e50b1a50442f592730b32080406683c10a260a440018733296a0f549479167003a24ec2aa42d58bca1634a0885eb24e6166410080cd0782144c14887cb05aa13ec00192190d3615521e0c291039e04e400187cb2a3e0f341e58a4101be4a3c8b387330032007415d93b907ee5d147ed8ffb1fee0f047f84291839e04e400186f10176118422e87072a3e130c1e58c7f148219e43998ffb00025d146df8c751b8e3fb41488014819b08042f2858d0b3249cca0885eb11e6436c06680bb08c231fc47981390006509c34b869b24062904ba293b900023fcc7fb8ff11fb610141e0c5571b610336a0885e50b1a436c2f5859911e649cc09c820100061f2c38c85c905aa070c90c82bb0d360f041d38a412e8a3fbc7f68ff31fea3fdc7988ff10896033426f91df2da10b56a5a80be8403080439994b520b2481cad483d2840317942cc87cb282217ac0e182550a0a08a416a8288812714b42dc86ed0b2e1d842b78201090e024c4e2968301ca0ada337cc0f061a) (q (ReplayFast.packedGroup 6 0x205440b927b11be21a445488db1e7210b42ea807b047607cc209833105fa3cfcb9882e1057e0c741939152805f0ce40df846908da11ac022801128d219e40ba817102ce0bbc0178e99202640947e78179006a0cdc93d87eb0fda11bc803887d10f21384032835f0f1a4eb424a86cf115a2164475913b0c9e1bd48b8402f808a0ce40df8011226200bc46f88a9085a00cc45d81d1048500be19c81bf08d211b4022801128d219e43c188d10baa116c80a8fd1066240c415f927b201601ec0f991c5005e42ac7c8445b91a21754485846d2da611a42358179006a0cdc3f587ed08de21d443c931f0b5601941af93ad0d9e22b439488fb057e15748e28993133a44444d642ef867206fc234846d008a0044a34916f2262409c81a8fd3202e05e401a87eb0fda20c412188d10baa0cc481982bf22e249ec806424385de237c454842d044208fc12193630825110e274814509ce4eb45e28bc3115a17c4a51442180220de419c94690712151402b83c9078644c40aa916f04e219e41ec85170842168ca0386f1037e01141188107088617649ff81631e89110e46888d511521f9c221872704061b3c603442180220de419c94690712151402b83c907860ef4898815522de09c433c83d90a2e06fc02282310ba6041c46888d511521f9c209844304064ebc2108c09180e300c92f93631cce44445cc444397762fec5fc8bf3028a1b3c2218726885b10b49d68bfb053a2fe2221d0290c9240ea216cc09053a301a210c20318122f8c5ba8c0688272f3c1018bd087b3294c00883790a8a2fdc3bc8bd50f6e015c89883d907120ce40df8bc1183e3074602841305ce17c43c7849504761d6c18188af2b69104e24a829d0826239417088af2b6d0f663ca801087135614008437dae5239221bcd0d300210ce69f38010863f0c7c2a48d40863f47f418943118a3e3fe2100c5bb1f7a14348f3845a834b3f0406a80c71e5504be2f883d8822342fc03b410f8402043c0888ad281bb0694022c0dd096604c40228a4b0b0615f45298a510a82449a022c13109664f6409884b301ba15dc3df8045148a0e242c08a5514a616142bc8a2f14a2136c24f8a4914860d8c09782e514b217cc9d8886b2cbd04c606e8a4d00ae15ec2b840dd808a0c3c9f584b30f3e0c442c08a5501ba292c36a8045148a0bd419c813109e22922188c045061e450c2c08a55008a0c3c3ca8a570be2110c06e8a4b149a163487b41318b02295436a8679268210b206ec045148a0374517837914ba04c452186ed09f257448308a4714a2293452982e3008a29141c48a4903420c7a098ca49008a29142c08a55047a1b5c1bc8a5d0f260e241728131037e1b941be8a570be24fe4435965f0bba2962098c7b7008a29142c08a55047a0e243bb860b0b4d037602280dd12de0c3a06ec045148a160452a8a5901ba290c9958679024e0ce206ec58114aa29642f987b30712173409384db14b901162c08a55008a03740df842102620de452e84b112de1e5417e8a5914ae0c442dc44b186f2297409885b70842160452a8045071208ecad0896f14b104c62588045084204c402b45b781ba06fc2c08a550d02297433d85a78f2a295a258d3d7096510862108a4a885b1a4c52b4421896603740df80450b0229549eb91310f2a58945298a4f14ae228452640dd89661e4ca008a53084201143c993611496160c06e4421808a1ed43d98a5114b2164c30e40dd8b02295452586d507121ddc49b88af0f2e4b1c8928a4f149a108406e40458b022954022842d0b4e160434d87ab15665322216c5a70bce29341c4858114aa06fc36784b10f3e16dc52991310f2a293c5238a57092a1e44450833921a62924216963e8b73258452145b7a7ae12c2022c04514b9169e8a184b194ba16040228a548713160452a84b10712450c526458d8cf20ce2258c17714b90e26259838914860c9c52443898962160452a858d145e136c21093d714a61f0c3de91310f2a29245278a4714ae0b9c28c83888b1b0ca4524458189661a642c0458785ae0cca2c0d469096712cc52e4571804a29422a5cbc90ae2296a156c581187106fe0df854b055916060df96568ae306fc1858bb28a9706fc5d990d31792153c1858a5a837f095c61c903904ae30e45e48a5b037e450c5ff43c1805e0f02203c40714150cf63c4860c862b161c18a42fb8afa0cf207bc0f705f5147636d89528a0f213c283448dacae33aa23bc6c923e5105e3d99658882b1ecc50f440f91364872205c76529750fe62bd948887271b44833433d8d96103a161c5870585099e13394f68677059c7a7414d8a620532135c41504d50c8e2f8835b08350ace2a5884c855b595c61c41bfa26230343c8851d092a1e54618877921a651a45ee854b077a19e434c87b705ce308c61585f106d206fc3f28bef1832229c04a93f115d1088e235833c841b0e4ca66415d8bea4e3206ec51728c5030e6748a0881434a3439c85a68127105c1874085818602146e84025804a446cb41848d017e009601285b90b1a02ec049968308a211dc22b82230fbd024e05d80250b72163410c821308161f7c05084512ab20c142f280110ece083493a92af0006038c19140258b72163440c815d055a15c4049856d01ba11441f9955903525a0c0088025003223b4198828929aa0aca06ec58d0b72057415685710ada) (ReplayFast.packedGroup 6 0xab45e5867f17890426ba380d7055a598406e830d29f103766008bb517be2bac24a82e30f6e55fc1f486d104764a7c5f840d78cde2ef2061c2f30701030606084c11c6d02960618133024202942508e972259030e1ba816904a209242aa85d6814b0dd4b7e847280ff084c2cc87670ede0ff403f8ac108b101fe25182130b32042426281b103c501ee23586d1015653341ab867928060a849d14079802201e44c6830d130d01e603c93d7136901e603c80c300f626d203ec011012501ee00890d3207201f403d80930a8a254203dc07b148a434c03f853b139e15a44e5407b80fe01ec95b88c710e2230445588fd038a252a03ed0390126255a03cc07b00f2004406180d713a627a40e2886f104201f44be8585125a0294bae8a0680fb00444e989e9038a21b447d8895109601e403e859301ba28944a39317138e28a4148841d13e6212451640dd80221dfca95945913e6160c05240d781ae00444c340d7a1a6004406b84450149035e869877d28b2035c4b6830b0a9e250a06bc0d70b1e4b6a06bc58501ae434c08681150a9e254206bc32d00f601e40e5881b10ce071481c80110126252a061c011143a2eac86989db0616153c4ac40af9d0e3a0c38f8e90812b164486b409388f6056404993e70a95024e23d9469015e024c185847b21a615145d29131174e12540a28795175e1e3c2e480571f06030c28b8699077a2eb436788a117460a4ca218095091e2ea2061c093061611ec8698517015e056456981fd0b0a1e542a29131175e2e9409c810f174e1e3c0a293f1092a229c45888a91166205c277817d28d209c49f3815500ce19e41de83c30a963f3c7e8845b046102be049830b08f64f5c5d5409382b20c3c049815907ca1a4c5e240938126450c0ac80af173e0cb404983e50d321a6c5e18bb7177606fc89887b70b121b3ca1f8bbc815f024c05782b315a902be049877d173e1dec0ac83e50cf21e4c869851715aa2edc5e087b7064a02bc75e894f177202ec2c180c30a965a5412640c385b21b9c92940af973e1edc049815907ca19e45c380af1772160c34c812f178502be192896f2a562f1c17b8bc281270564187408fa9be088a035c0110185000e898806b00060c3a039d1b3057501ae039824500d60d949e88e2a80e701ac1bb83652146000c057406b9d7601cca6c8003012624d4a9a808f29b2000c75d8073220614c4199806b235216b41ca80e70799024e29890d30006024a057c53102663dd417e407380e6023e9218003029a3aec297853121a60b6416b80930d3a46ec83983d080e754d43e594d924863aec001853105764a3c1ee921b01b9000e2989243093a1e0489980030a5e54d475d94fd2dfa0474039821b0302023c17585150f9602bc3cd8296815f1e6c11a408f8f960e5406b81ef057602bc04784c2830306041ce839900e60b6416b871707a9060611692430a62000c75d852f048606041e8873b26fe115c22a921c8487490c001822d0a6214bc286845505b24dfa116c49d0a62000c75d83cd00ea241c3cd85108437565c289959907f60f34a6b80bb120d01ce001924329fa086c014c02900e5086e0018ebb093a5bf48ac821a80e71b843078072800709648fe800306ca0dd424e8865226614c4921858f09a208b410a81d0845b1b84116896704fe06b4015814f032a59e4121425980061b84937422d8dc20964116807384fe095a001c375093a21943c080110f36407489992430a6222d415894f70f360dd41ab849d0f02000c14a8399073a0e9c86a8c33017e0b5c9208e1f2af2020403986ab186d0a563cd849d0a62142c2e285110022219489992430f0249044b387cb2bc643f4130d12f066508d614a801b0469095e35e8fd50d81090e1d483bf2de107ee7e2848c81af180cb35408f811e035c2d08531079907c602880430799047e384811e83b70b74a1d814883a3557c05f41bd83ba0cca097c32b025d05d630a808882e3089c9a1416f827246748e4861082cf15dc269805682b7082c5504143897604b44c08142825b056c12b812c82b7146cab182571749050e8cf8143097605bc28f81668043166c010811b06f61ba4094933102b505be0a1812c82cf2eac186831e82c7128c25086210221057e1978cb51659050e25d91fd233d04260de853880cb076c59f402f80224f5c187401180224f5c0089039002251a4349801107b20de41c4854500ae1084008833922620554a34916f07925d841e183bd0a8a09c433c8517037e01142f0846b08da11a4017806502c6057c9d3810918122ef4603899917c61e3c184833b060e050c2f88e511eba3d6c91f8331230e3d648c4871f05964aa45c784f90ac104260088203115223442ea85a32b0e110a032c517002209c419c913102aa51a42a283bd078645bc1e49761008a00bc0df846908da11ac33c8f3d1e823d0c7238065020e28640b3833105fe3cfc18182e10e4608ec08482bf02dd042619b864b02122fe45f984e506b9042601d8109096e0d745e189a504c21f620b7cc090b565c7a0b3c16f0a2e175446988b702ce2f146048bfb096e445a0b3c1711e91019619c801128d245bc89881551e8609c479e81bf08d211b4022806503ee07ec2e781f102ea0b1c0b34175ae3e05c632481678faa3d32032c011067244c40aa8f2d04e23cf40df804528d245bcbb0817d1e76))) (q (ReplayFast.packedGroup 6 0x452caad92af003a1dfc25d820b03625dfc0e6914d06660d240698f872fba004c08782690a7a1c5c0cd84ff0fad073600892af039906c6105805b030201dc00892af0f963e240d8954b2ebd07362ef82592c69063e3bf80112efe167450d86330c561364b179634803b0a5c14a8181039a063c260879b0f0a1d943b3805b002206bc120801b003a0a1ca5c955b052207ca120c181039a01dc3b2805b0022090436e914b235e095a120c297002206bc14a8241030207340c784c10f361e143b3805b18e207cc2ca94670a864cdc4288f8e83e735f40f94297848206040e68077031e016c2cc8f89078a4c943e989f0852b06040e680770022452c0c081cd031e13043cd87850eca016c00881af050e556c1488127028635f40498a45061a4694ae18a32850f06040e6937300ed090e31783008483063c0fec219097507ce0938143147107360c795a70301063e0c0818f043a4dcc5b741a38cf24c620c7c785024e1e6c0a187a7124606040c781fd00ae016c3ba801103e60c34a9d81cd2a5633140d141cd80b607cc186953b00221e14093879b02861e9c49188a9030207f43ba81af1202073456a41f38f0a049c3cd81430f4e248c0c081fd0f32016c3ba801119be09040d781f312010906008805b19be1e6c0a18127030254ac62494430549063e3cd8143024e1e643c2818100b61dd40088d7d0f4e248c49487e7031e54ac63881a3061a2ebc5d58cdd1762595c8d286f3066a0d320d1d57d0765063e6be8143024e06bc120949b06aa0c34a85414583a203440d18dec805300a41f8802a822317a4130410980220bc41ff40f7a856469202dc1810d6205140888025052a015c121805b019231c4a12828680b70514088802500b60a5428b877f01ee063ca2c8108831f03dc008814500ee090c8a58111004a016c14a84bb0f961b74319862f025a063c14b87670fa615b4b918616852f063caae961d079d03de0a28077052a19e49b8863301ed090e0a2807700b60a543758297048619e407b42978f324fbc346914d0d71090e40c86eb052a090a0a2c77f02890a5602d80618a7a12ea02dc77f0022016c2da80610b82512c14a8077283e08ac4fd4295aa5647ea02dc77f052a016c33c868d0d2e1f34121c77f0286516401281110b2204220ddc923115207340dd41f3909e1dd45d8937b0d9a17d461d8c3d18864db462041cd8f3e035c0e68bb10d9a2e120e6c4cd2ac506ee8e18bb10d9a2bb2096c011028604b43db87b305563de4223410980ae1e7c3ba80110146035cb2b937b109e042c3688ff9173e2edc09b892280b70094088919f00b60a5407bc12703b21dfca2c8111004a004410d80dd8f3e042202dc77f052a516401281110f3e004414b805b0192073406e405b852e533414a84bb02221dfc145881927da051c9c082a105460a9c300852d1f2a1dfca2c805b20a2158c79786b50161016e8418fc9018e41c415f805b0c0214b47ca94cd0efe516407b903d0d6a1f4c8499091089e07cc12140f79f9205643b480f70fba400c03a81bb0e6d0a8614b877f028e533414a938120e2025425d945902b205f4150429789760a5c29593ed0efe025403b8289052a51640ac8111004a1e7c008826d20e20a84a4680dd0f32101a150c28b21060adc8319301251e02ec7b488390c7e21ca14bc77f052a5164012811100223c74a36812d825a09063cf81fb061a090214ac6dd024e050c37480770c5e3c7437586c5004a044402b8286825b00440d78057025a0a4e3ba80110f121e2caaa8f5319e2591c62a428782860044a21832082230a1c2aa8110850f163c3bf8555266218cc3e642838f1a0a1a04ec2db2f6101ce831828900360274039408f811e4eda04dc3750dc61dfcbad809a821f013414a409b81361c34a19409bad620a5c14986950982073437182832efe00443bf876b0eca0a543eb83532a820dcc04d810e852f0a4c34a81cd0dc60a0cbbf80110efe1e6c94d921d093a392c1a991f1021e0a56008952685271a54008801b003a0a4c175830e8527073400896b10eca1f5c1a9869509821b8c141977f2a82199c7a391130c5247c4087c077021d073634b81cc85231b1412b8c7084b3452c95784ae84a3093c50a807684931a3402042458dd2599a0e0c77f038101e603c82d0848701e48a942358b7a02fa059c57f10ce22f40d080b3147d08c628a80ab051108b681c869c84470f3c0c883ca84370df4bc0420d865a2ca20fec7652d6100be3ac802e8017122c00891cd0a6e002a0e6c70504190716098807d10ee306a098c011175101f68a1807d21a6153c098405d976a1dec9e986cf06662f7c0fb820b0f6e0c9402e8aeb0f8a182c411887104760bd40e6923083030044131417d8dc20b5c05f80d126ae1afc3b2959082db098c5e541698d3a18c41e6415594021a720a6c2ad0de630da0a2c591233504ce2e18f50825f10dc5da412d824e04b48d241218eca2064375863b06ea28042d041138626098c2928fa30b8d043e5758b9d17e205b461b8fb717bd043600880458126011206ec10d0212283c02b850701ae0ab4b30810b18660fac6008bb517be037424a82e30f6e4254616410b80f20c343d3898315a62ebc5d28ba112460ca424a93910f6e22a44fc866b0216044c25a410d8212015c28380d72cc22f2c56a8bbb173e0454b5441098212) (q (ReplayFast.packedGroup 6 0xb5c295803711de05f409382c900220c4cb2b804328aa000c05181430d06018c1c9404380220604009852b2cae016c01082d7006e23bc0be8d7d024e20648a680050aee1e7c0218bb103f657ac5d48ba5173e2e8489784970f160b9c22f91a5256a0124a7440438302004c29580112cae008416b803711de05f48a6800500b61e7c18688772ac60db487d8bc7092e44bc95a845f00924dea01bc021000a060400988190aee14ac02d879f0eea004410b80772a565154897845f296600dc07f8fe90bde0f340e285170086213c18980d72cae4dec188810b093224845cf8df7176d010e0028021002644bca59845f006e01841e6403783020dc403b40218302004c40c86eb004201dc8f582bb085608c2010c021066500a638983f114ce0262010c1810026091c0028819004206f4107894f2a8a0c14167828880430604009881900b600849b8862d0346070c2d04021800a016c0fb80130302093c12386eb103215dc010802905120adc282842b2136075422f90f5006e010c11140498e2a415a021c79f00221a340e2884f06264b5c06b40378b8a010a014c005002257040c0860100261bac10a82d3001e1f5a010c1810026091c002877f0022145c0108601005200dc284803f8ee20bb4b17837509ad00de0c08601000a004c40c805b0f3e16841028215028900a6009879f0022000c0e8821504f2140a010c5170026060412782470dd600140a18289056e426c22f85c5024500160c0801300420b5c3b2879f00525cac19880050976016c0e293710f36004455087d30fa202fc1e383b5007e1192002c02106621e7c3cd80050aaa1542002c181002614ac3cf87990eca00a4b9583c300b607149b8801d00421bac002879b002200dc01f8430806f0604009852b0f3e1e643b280292e56151c1d8805b038a4dc400e80210dd6001412382510f36206400885a1006e44e401595d7007f0f5c189833d01ad00de0c080130eca00a4b9585471032016c2d083c922aa075c0c940298302004c29587650f32007401086eb000a0b5c47782470f362064145805b0f3e0044318836706e20dd484f955b0b42049c0a180a900520efc2a881192a8d00a67e495c120b6056489c811922aa400c820803703da0312010c01303021bac01082b70eca09443cd881900b61e7c00881c5066606f43e987d103aa141484d831301ae068c19e84eb07ae0e1423240218302004c40c805b0042016c0c080130a561d943cc801d22ca1bac12880492a5600fc0149675017d012602d8181002614ac3b28799003a459437587d10d76091c128881900ca00ac0cb83f10b4212ec2a380490f361e640c080130dd614ac3b2801d22ca1f4435d97230f3e44ac19980bf01be05a2032c181002614ac3b28799003a0124318805b22ca1bac3e886bb048e1d9c40c802700ca515418b83f7017616b2032c181002614ac3b28799003a0124318879f0f36016c8b286eb0fa21aecb9182a7103200442d083e70832019420183cd031a15440c3967880cb5f0419940498302004c375852b0eca1e6400e805b22ca1f4435d824710325cac92b841f007e168426580ec807f1e6c0c08013103202a41994021835a074c199401d8f3e01dc0aa97688027007423a8012803b0604009802100b600fca958011003a1dfc024810922260dc421888352b8202fc29e8215011a026a024c18100260084ad3952b003a117c55185c51f0e0ccc87a804386e2535c29e8853079900860c08013004228040c0801100b6004ca95803f0042010c2ff884f0022049c0d78529028635f43d381bb0549010e37485592562166c2d7837b00c9008601f8181002654ac00e877f00224abc021811b009a04d408784c50041010e008914b007e049c0c080130dd254ac00e877f00b6177c129837f0092460c2cb812d039a18a4a36403f830218040098a01030200fc02d877f003a010c2ef81d100261804a9580110dd2070411496cf2b820b4c29e9726808710cc009403f80260604300803f0086166caa7837b143601340248fe707860912021c05b008606043bf801d0c020732021c1810c02004ca958011003a1ba40e0803f071a0744254802b008611d403081f10a02570410a8194807f0604300801d0efe00443b892af05d9004e00e81810efe016c008807700261b743008d610eae0bc487382812ab5004e009818100ee00743bf805b007e165406982131f1201fc873818e81a7004c01f82b1028606042608c7100b635f40938011035e0ba414991a4807f060400984c100b601dc00e877f007e02ec22f817b2966034c0d882190402178c12187cc807f060400984c100ee00743bf805b0022446c089946f01a61664b0f80ad1f1218bc319803f264a0f3c37f955c8227004c88d8113027a004c0d8c01106c2570209ec0130226473400490f8822706042ff8077003a1dfc02d81cc81a731c400881af03e6099c149409b9fba04f2009c1810d62016c009809b0b42060403b93730022452caad8d7d024e06bca7b801d18e204b43ba80110626028cb2b81130361026e02d818100ee4dcc008914b2ab635f40938013035e53dc00e877f0eea026c63880d30626028cb2b81b192020932069c011255e145c0a1849d21ce043c12d84d68027060403b8011255e00743bf80d30ed648e408780490976082c00940d380b6060403b93730022) (ReplayFast.packedGroup 6 0x38416c84dd0eba1d8439d83c9076a1444483805b8efe1e0c12a877d04c601a4ba28e7e80ab24cc23091ec80831df40208783061d01063bf878305b2095413882c90f921df429e93e900821ccc0218c332e8a3afc7d58ed31d96309432485d11d8a3acc1cc909c80871dfc3c18262808314f4b3d8f50807f1dfc3c182d904aa1df439a826318665d1475f8ecf0c863b4a01dc0c705320b32014c6df0e260c62002c013000a00443c98bb4800b004c014803b007e1b740028025008202aca668367077a0ee4205800f0bd501063e88005005200ec3c980112d9e0c3c10c9375066500fe020803b8052001401d8485005200ec36d87650e0a1aec00280250742122c0a4803f077a5cfc19885ea807f00ec014800509161b6c382879b0f321d9435d97230f26004401f83cd0a9a0c3a01fc48b02921e4c00880e1061e1b6c01f83f1017d00fe36d802508160d1a01dc005004a07143da87930f3653d43cc8c33007e1e1423987592e8e36f401d82e3185a0c8c5f840298f26004c02180290f321a740028301000a289c00282190fa64a02014c0550f26004c3cc8c33008600a400280250f3653d40088a0f0f0a00bc060805b00ba38bc6a480a705c64dac20a405d800a1e4c0098025008601543cd94f5007e2f2c02d8799005e1e4c0098c3300520094a9e801118ce2374ba28c37127a2fc202dc48b0fa24b2a02ac7930093004c1374043800a13040df8005004a1e4ca9e80110086012402a805b0722313202dc0050f261e6c01294f50f3230cc008805b0722318202dc5f5141e1e14171891511f60aa41eb88ce80ab1e4c61b40498f2630dc3c98005004a5804021879b29ea1e646198011141e1e145da85f5004a54f402480251a6e31846888211041a0152021c005004a1e4c3cd94f50f3230cc0088a0f0f0a010c6578ce1176217d4ad38cc907b6105c65e4043800a00943c9953d0f3230cc01f8011141e0cac0218bc71a6e15ec02a95a71a210156379815d11ea4342021c32b000a00943c9879b29ea1e646198011141e0b8c020960125a630da020d5a7000900fe3c9802180263002002c005004100de08a95ee805317c42fa8e2e804300443c98bb50f263094020803f0e3200dc3c987991866008402b8011141e1e6c021802900aa303c64c849507c22f7c498938f05060d5c2fa8c3717e2023c33c8ab080ab00a4021803f00821e4c010879b0022015402b83eb17e21b446078aeb025e19d202ac037008600fc3c980210022283c59a879b0f26303c5ef8c1b17e20c94217404985c6241447c84fc8087010c014c7510f7200a2021c041006e1e4c010879b00863f7c11d8c0f17960b8c1f48048808700fc0208719006e1e4c010879b0086303c64a84952afe0126a958aea808700fc020803700421e6c3c9875d0372010c1718095024208ec60783e915d5010e6968d511652125427b40418f26300201fc1bf0d6200de3c98c2d0f261e64619802100ae1e6c3c280110be200dc01d82e3037e0c3c06b8bdf01d630043e887b72e8a2e7424a89e30dae0d6c1ae8bf10cf23bba01dc793179500de3c98799186617c436780298042015c0088793141e1e6c3c280d717be30043db8325070100863cd87932cc100761a7824a801f003c3ca800f003a0854239401d8f32015430380a1017d003e0098011001e007401081d92e8e00a412a8bf1061e2ed45ce8c2d04162bac27d84a68053003c00e802103b20cc40098c33002206fc187805d1859008600e800f0d3a076c36d833102d5007600e80d1042a043200ec331280e412c0a4800f28d208b4086400f801e0854008801c801f034401086010dba00dc014800f280d00de05881d10dba20647c6928d0fae1d9c19880bf07e60fc401b81dd0152188415d4037a1ea16841ba83168053008436e877f0052516427680be80535b3c36e877f0f9a4dcc39085a1041611ca010c01104320076ac2830e8027001400e85bd00260084130401d80420014008801d144e0012010c1fd0009007694095c0800b0604009877f00420014124804107920ed400e8601008601ac1628620800b00a40c0801328aa01dc1238021000a1bac1ba8509006e0a240a98547062e180c01f403786ea180455883c9007d00a601b8181002620642bb852b00b61e7c0088029042e01dc02180492a56025c6be81fb175655540d682a50f4e08cc0af8923092a22a425e939106ae041c07f9239020a04c40a085a503cd00a60028181002614ac375805b0022453401d80490cf24dc40938e490c5a068c06e8029129d012601b8181002620642bb805b00221bac3cf87752b820c4c06b830d2ac621dc341836d0f4e12642d281e7073e4e444918917221a050408385ef03ee148201dd14d006e060400988190aee14ac02d879f0022595c5d5955500921e9c04980d7124624ac5cf8ba9174a2e846f184990b4a079c45488bf11ae523c25f846d0baa24249ad81ed01e200ec08b4049802219e40938e4929f100de00281810026145c01b86010086091c024919f007f1dfc0088163007d012601b80210026074416b80fa808708740c040378a2e0604009814321e200760c08013008601dc04b80050a561dfc00e876b0c0a490401b91ea808700840c080130efe0044123824f00820ed431482c505da5674015403785ae44bc7b3845f024500860c080210026)))) (q (q (ReplayFast.packedGroup 6 0x1df43bf97470d3a3c540048ef7055a1c8c8158ee9003e089401a823b008630cc616829d11ba1dfc3be8c2d0be21e0c5da8781180238fc0048ef71796319c13d849500d21ffa01ac01f00121dfc3be87c70f063b3c15a81eb02ee5d12003c0090efe1df43e38783000e1a74ba38273006a3b3c15a81ce806b00243bf87c70f06089c02d401f8efe1e0c145825500123bdc767828d1dd1001e00f800700ba01940038067006a007c02e803d0efe1e0c01d8659003100ee3be877f0f06095431f875f0eba19b41de803b037e1c7c7698f1f00665d140388f0b0a362572038c7810f0620bc5d2403b9e2e3c0c76482c100664a643f587f310fa215cb9c803b1e1a227473c403d8efe1e0c033803504aa007c31f805d079e196401e80771e0500f601e863f00fe3c2c0468f0080cf007c003805d0cba19a478a807f1e4500d600f800700ba00d4032ce611cb6196403f8e62806b007c003805d006a3c0c784865900fe3c2a01ac01f000e18fc02e80090f8e00d432c8f15079e019c15d8ecf113a00cc94c80651e1d00d600f863f00ba01c403b80871e0200d4046c4e1110e1fd494c4087803e01fe38f81be80ef002481587831e2e3bf42268093252501c600487c700ce01c2032d1e52301007e003805d00121f1c77b8ef11ca619740678eed003e0194038d72905690196004805d000e394c77b865d1dda3bc4067801f1d8201863bf877d0f06073a00fc0090efe1df43c180672e1205c412a8eeb005a39cc1458174800f001c3be82ac800f002400f805d1de21c6c77c866900ba19e4004801f1ca63bc41e98517079e0d5c776843f019e38ec31f877f0efa1e043c1809300c65f5c2a6800706820cfc02b895d268e05b450682e30fdd007e33c863f00ba018400f871d0e4a3c5c3348f03079e0194033c0512e110196004902b0efe1df43e387831d9200cc9518f0d113a39e415d829906865d1200fc0610c7e1dfc3c18093185601c400f865f0fe5018602e8e5b0e4a06fa02ec75d29660024199805581ce02fa01ec0551caa00f4726405ba836095202ac03500663b0a01fc77f0f060066131805480131f1c3af8019007e527cb9486bd04e21a44198806300121f243bf877d0f02077c02e8061078e27f4b30805a80c30024550405d8efe006401f82710d221f1c3af949f2e521af40ef80630012145c2a6805b8f02015c3bf877d0ee61e0c06b816d04c6283461b8791176a30b424a87b30be60b8c06193cc807f1dfc3c1803f0032018c11682d904aa19e4004877d0a0e035c0b68263141a2e745da8c2d092a30ccba286d705c638e41ae403f8662018c00c87c90ebe1d7401f83b5078e0f2433b89fd00121f54029c77f0efa1e043c18263184a59844d0403f80320cc403180090f921dfc3be87c70f0600fc02980bb01b60b5c02e8aa1077a10e4131974520462fc2029c06306621d7c3ae8053249a0e6c9dd867680a71d7c3ae819b2776014a01fc33100321a44031877f0ebe1d743be80e90786277c91b819a80331df42398019008600fc07080e916be0f4c1e7851706ae1e0402b80db01d2038405d81590efe1d7c3ae877d0f060b7416b805d02c25d1402a8e4d1cde38e47628ec918025d1c9a3924b087e18fc33987eb04da21f48e5838b071e100424d958d1f1500fe021803f00aa44bc00c805b04e21c54a70405b8086006478487c90ebe1d743be86731dc630cc32483311c663c8c3ea8c25296626fa01fc0190efe1df401f97472776538201fc04300321dfc3be87c70f060b6412a97451d8a40bc3be8c3304e2544200cc7c900320864030401980321d7402d945d299e00fc28e405b8f8e00643bf877d00b6086cba3405b80861dfc3be8c2d0086016c0df8e3f00860154004877d0f021e0c367966118022ed46078f1b092a0eac1d2957f1e2a2bac235842717e100663bf878304c61f1c685801880b71df4612401980b60062030c54d2791016e3ae845e8033056405f877f0efa1e0c05d80e101ca03a406d82d700ba5d1402a8ec91c9a3acc7379747072e016c9618019080a3b1a02dce6f24961fb43fb87810f8e1e0c20084f50782021c0d981b71cfe3ab407a95b880331df45f8400980121e0c3bf82630efa0184031801909ba1d841d680650b62017489797451c9a383c1e3805a80cb1d8400c80630a7a503c030875f1cc24b2423197dc8013018c00c875f0ec219e429e92c9281e002423197dd2d41018603087610032018c29e940f073a1e0c049863f09ba0cc47ab8eb71d7210fc75794d080c31d8400c80630a7a503c1d6839d0ebe018412f87d523ad018e3be847280c31e0c04980cb0fd621f400c863f09ba1dfc3be806300c20e3c21d843f00ba44bc13197451d91018626e81f700c601a400c839d00ce1e0c04987811db6453476280331e060184742804f0306486c04d8f0503661744103406380320e743b080091eae53841e1905e80c3137403483cd1d0a14f490d405d8efe1e0c897825480831d7c33c8dd680331df43bf80190d3a010202ac77f0efa1e0c31a40418f021f2400c877d0f0611cc6bc8057008630cc164877f0ebe1f1c0df974702da2ed46168bdf0d9e38fc1718325016e0a7c378814d10ce1a1200cc05d00323d446e080552925006602080610312441c00c815080c3017402080e10eba1d84bd083af0a1637047a8405d8082) (q (ReplayFast.packedGroup 6 0x7e018802d003d00c637686df06a100b623f859b13f9007e081859b0bf2011c29f801b0022069a00dd62506de54bc18740198aaa4cca006c59103890026003877121ce42ec176822b2575001e00d85170032001c00487c90efe1df43c087c70f061d8400f800d02de00b43a08031006613749df81732e8e07e2019c7c7000e00343e487830f0205bc016801900121d0400d877f0efa1f842448205015e098c1098a408063006400487c70f92001c3c18781001a05bc0168741233a007c00d85170efe1d7c3ae877d0ec20ed434e85110cee12248a680af1d2a0aec0b983630a465d12016c01f0036006400380090f921dfc3be87c7078e0ebc39f94e12e8e3c24755967f03f1003600f801b0a2e006400380090efe1d743be87c70f061d8400683c7075e1cfca7085112e8e3c2475584e301ad003600d85170032001c00487c90efe1df43e387830e82098c50681bf26360ccc61291c9001a02ba00fc0630012001c0c283328037006400380090f8e3dc400c801b1e3e00247798007003e0f1c03f8f10803f006c00c8f1f00123bcc78d871d037d006e0318009000e0644199401980c6001c004877f0eba1df43c087830ec201d41318a0d176a4f4c19990190322082c0c5818515d64bc408a96611d11001e003801b0032001c00487c70faa1d0200cc019000e006e004833308fa015200cc063001200643ae87610a7a142c3308eb08033006c00c800700121f1c3a087450e3200b4815806302b2007c7508ea91d4e0ec41de8e9d1d365eac3fa88a5107a48042388e931d3e103422e909b1cd9007e0318009003e018c00c87c90efe1df43c185e504c62834029915d02b62ed457581151d1100b600d80191c8a39740318009003f061c199401b8282001c00487450eba1d84ac7877d0f06035c00480070e8a1f1c3a087830efe007c0f7803104aa0a2c06680190cf21c643be878100363c4c72f8ef51e0e3b8415f843f07c65b6c0218647005a0da4600401b80b207d4273801a80631184916401b800e1c640048f031dda3b6c00d8441057e01e200fc019000e007c00487c70e821bc43a286790e321f243be87810f0600c4016804318022ed4619878d0be20da45f88149186e4cd4474864f0c9a0e1c2738f131dea3b3415f823d2db500b63bf877d0f0600b2018c0090d221d12016c2631859007e3be878301ad00663e4875d0efa1e043b085170bca00640a0850f2cc1006e004801e8033002400d8019003f40ac06a8e5280371f2428b85e51d42006ca828e868037007c03140198a2e002400387450f021e0c00d8e5f0032391422085cb005a390c079801f2cde04e4acf8e55036600e4720402d82e612e426f8e55074e395a00fc00902fe0cca00dc01f0036227c8cc916300c5007e754806300121f2428b85e50efe1df43c1833304c628340bf8c25001a3a3200dc5cb0882476c00340199cba396c3c08e5f23ce172c5fb400d8a3205ca003c00700ba002400c863f001a006c7298ee71dae40ac8ba91690fd600243bf87810f06483403691c71d8200b4018815929aa04ec741401b801a006431f800700ba00243bf87c70f06007c12a828b2836087c019902b00363b7c15f916d2f65006e004902b0f061f1c3bf82552836087c00d828b29aa1df4156863f0f921e04392803500da471c018815902763a040fc80af07c6195c74240358fd61fcc8b488572f660b3415e8ed480671e0c00687c700121dfc00f82552836087c15b877d055a006431f800700ba396c72787250e3e5ecc7308e63107e195c443803c801b1e0c00691b100ba08a494e8051009a00b43bf82550516006400380090efa0ab401981a5006a396c7208e550e4a1c7c044840d1cc2398c30986571cad00d63bf877d0f021e0c01a8e791d0e0214131812e806b18fc392871f006a3bfc76c8f0107c6195c77d40358c7e05e43f587ed10fa1fdc27080891cf639f432b8e76806700247788e531ce63bac16a8178801b006431f800700ba00243bf875f0eba1df43c087c7055a007c7788e531d823b5c0198221001a19cc01a8ef705160aec020816503d60e5c3f586810c3e45a46008c0f1dd6099402583a5016a0e0c77984010a3225e2006c009003e3b040038ed70442394c019805d205638ec778877d055a006431f87810cf20034145920d00de07ac3f587ed0d9e21f48b4883104ca08fcbdb830d05c6195c6008eed12ba13844938791092a0d0420d401f8efa001c15680190c7e017400487c7003e00ec72d8e4f0e4a1c7cbda8e611cc620fc0068657110e0aec01ece572e72138472c403b80321df400382ad003e18fc02e80090f8e40ac01d8edf0e4a1c7c7718ee5001a195c15d8edb241a1fac43e918109c23b7444e8ed8807700643be82ad003e00cc31f92f52f69007e31f800700ba393475f8ec907c61c9438f8ec51d9e195c769400d803218fc3bf877d001a001c0048783055a007c31f871f00c2393475f8ed307c6195c762400d800e01740048e5b1dbe00347784035803218fc003805d00121df4156803f006a1c9472d8edf001b3b24815800d2f6900d63be877f0f06002400fc1cf1d810066003805d00121dfc3be87830d3a5d1c7308ef71e2a3b8c81582bf055a1c7c791801f29863c3c01a8ecf241a1fcc42b82cd0516006201ac77f0f0609548d8828b1cf637e48d581c8803f) (ReplayFast.packedGroup 6 0x1dec06580170476542424386051e6611ca00bc01705f1032e3da853300060064056885c819314cc2398531260a02bc3da93090006006424e8dfb0a6600a41ab8dcb015a03248fe80b70196004c062974720a5032e298930906ee12741ce93bf0536053c01c40c98a624c1405787b50a6612746fd802926120d5c6e58013000600640568679002202dc0e790ec8107012c24c857d064a002c027807307be023c0d080830166206c0e540c7801606fa003c40105ca013c025800b0022004c039823d0f3216cc17c885f10b623ec43393a9063a016413a8007278902f6025857d0de247341728011017a0314a0b80c90b4601641ed80d700ce5464894831a817b1bc437980592d9e09d420080ad00960f7c047857d137501ee48e807b112a08ec20880bd029502ae04485a3004a149c2e94035975600d424640a1819a033c069404580e6206402282350bb6161a022c011144e0d1402240738d3a01cc3ac830080e7004cba38073018a17c4027806b00960284010849705850286008806500960d2c1588059018e01a466c806280e70044ba380ab018a004c02781cf2682239c43181cf00ce019419582f905c605b2027c04f00e64f5c00880938196023a039c1070016084c2cc967700a30ccc00f80db055e4f72027c107009e4ef42ca854310a24f52027d3d908e500b6073802d076e56f2016c02d0cf22604180402d80160dd400980e708ce0d5c00c83b706ee0d941d180ab009e006433c849d00061e74b1887f100a202bc98280f324ba00ac0168dd680a31ddc0088e3d0125013e00583b7074619e4027801909225e2c9af83bb00a2014c25184c70992194c0d5808f1f4221440ca80ee80a3002c027837507460d941bb83b701ce19e41ab8051015e1354039953701a603d43cc925d005600b433940738cf238f2028c0130cf2006405584672916014471e805880a3006403585f305f60f6c44788f50abe1a92027c473009e0eec039404f81ce114c33c84570ce21154228800b06ea119c1ab84c9009e133c268812b024a04740289423108200a43da8019014208bc0359347011e1b0c30480e900b101ce33c80e708a6115c338845500e603ac4b5815681d70edc0cc409380b217cc3da80b7005238c448e809301d3225417d40e78016450c1ba974681cb014c05784d481c716cc80d8007800e4bba070c0a5004a035206fc5530b4103762a983fa81b3154c0d640d58ade0712069c573038903461f681c4819f0fd40e240cd8956071205fc4ad038902ee2c981c4815f163c0e240a5894a0712051c42901490276366844a812f002c207403d807a15d2037c7b7113100d62358090805300a42c5808e805301ac239875900ae006404b400ba7ce002a00bc2e505c601ba005c01500161c1400b802909e5002e008806500b2005c00c877b001600be02b806d2c8e019a012c5c10389005e03586b10022005c00a81ce802f00440328013004a016400986d5002e03142f8802f0c46238c005807900da160c4f0402f8cf20762012c6d500920094036836d1b9a019c18d827707dd009600b80c50be2188c46e886700da0db400a831b00cd005e08f869128321c2400582dd026602fc11c94b1002d002e01793d700d600949eb84010c820014b79800b0db61c140ce9623002a00d2005c025038a4f5c02c8641000a002c3eb85a32de61304009809d0ff6008204ec48b0cf23632005d3d7004a071402c8641000a0f6c00580af2de6130400980110de21f54ad888f91156122c04e854d2506028c18a8020813b03643eb4093812208f40494073893a14d482f4015802a016407c82d90176457c23940158a56004c16c86e700e6120442387410cf21bc40668843002a0272066c073090202fc16c86e70e1a1d02039c2d906661b9c16c869f08e6082c10a8072802b09d400a4013802630b2065c013025d031e009814c818b004c61940c38026038a060c01307c102e60098434816f004c21e40b58026583a058c01301f902be00994f4815b004c64c40ab802636f2054c01322f5029e00990a48147004c52040a180265b7a04dc0132bf9025e0098db2812b004c6d24093802631d2048c0131991023e0098aea811b004c5a5408980262dda043c01315fd02160098cd680ff004c69040798026309203bc013190101d60098c8880e3004c6a0406f802633fa036c01317bd01ae0098bf080d3004c607406780262e72032c0131769018e0098bca80c3004c5b1405d80262d6a02dc013140500c62cc802500620f1404886ee80b3004c61b40558dd20dac2434053893e071201dc59f007501462b681c4809b462c16b85990426007c15781e5015a0d64513856713e1012e01281c4800f001c1784047800e01aa021c00703c1010600380b8807f001c162403d800e051a01dc007242500e60039258806b001cb9d4033800e3af2018c0072c3d00b60039144803f001c3e6401b800e1dc200cd14308e6007c00d8019038a0dbc2cd92430a8e42c409584d3020e124c93886c50dd21bb436f81af005a54340d791350f6a24dc49887c5123623144338863006200d4019803905f20b8c2b54039979608f430c8949190500ce104803317961e44641403597562c4c65e96b919b500ce48d88e1126208245e58c9705c611da018ce2f19ce2df46c5865b191d00b60e287b502ee050c0938abf01ed))) (q (ReplayFast.packedGroup 6 0x2854300803f0952009c5009319076a0022005c601142a0034068800b0d82003c01580bf0202001400d401f804a1b14018800d003d00c603686cf00261b1c02c80230c4a0194016803110d600d40d081c7004100d6455911d0d9e004c36380590046189403281b90f82017401c948e80631b3c00986c700b2008c3128065037200c412e805c80631b3c00986c700b218040118a150d8a00b400e803d032e00c401a8c870c4a01940dc87bf092e42f42d18041016600da020c06109520014239814f25e100f636286cf00261b1c02c80230c4a019417286010f820a3c360403580621b1436780130d8e0164011862500ca06e401686010f7e1f041eb86c104ea00d44378861147e06842ab805d226e00e61ab80a70476005a01ac6c50d8e016436780130c020f5c36082750062008c3128065005a1efc46b85d30aae28fc435911d0d9e004c36380590046189403281b90f82005c11d8fde80631b1436780130d8e0164011860108ce0dc4500803107ae376436040318d9e004c36380590046189403281b90c02280411d806d011e17ec01040178126005a016c6cf00260094ad38078804b1b4403540238da6019a00ec6010a2a091c13f802c801f0dac24180548017028406980bf0055001e23c80e0800700cc005952b007600c411a40018092003c00080070b92000c26e9660801f0004007802300ba016c00380c7011601b43db85c900060044054801d08d6283c02b893110ce246c88e891d0fce001421293b70b4616ac2d481ff0fae01fc378872b246201bc0da97310df5008e00380c7011601b43db85c90002000c00780110152007423582e5141e015c48088d1123622ac0028519092a4e3c32a842f049a55fc1ab8013015619e43eb8ab10de201640219385010d007626e8057012a007401c8674801f01ac0118473041601b400385c90002015c04580c70022283c00780c1000600843db893110ce146424a8859085e041c05d847903c5008e239820b011600440008a0f000e172402b806d0f6e031c00780c1000613740058091010a26c4217849510b202ec083805103d1003e00184dd000e1724036800f00b200f4283804905ca022c0038003008202ec2d285c90002015c0088a0f09ba026c036832500460f5c3db90b70bde02644a7400f800e000c26e80010b92002c008800f012200d404289b11e6a028c3758013268e270a007c007018e000c26e80110002283c00285c900ae01b43db808b064a04dc48d88ab2cc201ac0108063049a1254a318655129219e41ab80130bde5caa001c00b037e004400180d7004a003c2c381d0804b01240008025002601ac0108059000e11ac036808b0b92000402b89e1112a0d6c23982fb0089009603586eb1032022c00380110002283c03687b70b92015c02483251262219c02186f1243a009491880df04ea2adc1ea4043800e11ac375806d0f6e17240008057011600445078325123644744f08895026e242c9d1872b0cf20b249f6804300b20a2415b82b5010208ec37d890307b6028c0494043801e0cca001c01100d2019403680110182000450780070b92015c3db808b0006031c4f0893111f6219c0218059008e112413b80c51376009402f40478086001c00181b300da0004045807701720fe42398045814a009429e80968087004406080c70006019c03687b7000e1724000805701160044507891b223a008408a86fb047a004c03d806a8007031c035808f00ce001c235808b00da00440608001141e1edc2e480571262219c09b890b001611cc105833305920b7c4ee85650e56036c0cf80590de25d7c0238c79046d0006000800300d10006000859d08e6049410581e32ce64f1a000c0010932001c2d2806d00921dec0458409011d000623980af0002010402980af0a8e03942698365027e010a000c0c3009201b423980070116002c035802913c2225402980af0cca06fc02980af011a240c00083d7023a06a40694007801606fc0058011000e016403880730dd601e4025804d101e011400285b30bfe03740e0806b00960f6c026804f00da01d40d080d91fc101d6026808e80e701c403c800b00e616cc0884071800e0044038807900ca012c02c806d00160b940358067017a09dc85993a1063501c6003805900da002c04180c500e601c404e80748107001c03c828500b2012c2d980dd002601b4008806b00ca019c05a82552755001e036801100f2020c05680c100ca019c003806a815b01e4370804b00160044056408380f2012c00580110dba020c03380ad8696011400280e2810701e4008806d0dba012c23980ad000a038c032806b21e6020c06b40ad8dba203a051c0bb003d0236083855501c9022e005806b0da206fa021c0d32af6035201cc095022a0232016c2b908461b02001c00b0a6600e47dd807300723eec2ca852f019214c400180190a661274b1885ed2ede49440e782552636030c045802d1f6100e6051879d073a00e41ba826a80730324298849d014617b408e8129073a010c33c829b0071010e24e80a3019214c42f6812b2c62000c29981cf002602dc014839d00864954ad08058814714cc0018019015a031405180130d3a5d1c2f880110a66004c3bb81cf04aa030423986231da244cc47180291239028e29980c9020e14c4001849d01460dd42ad8fa302ce02dc3e580af00ca) (q (ReplayFast.packedGroup 3 0x11cc00487590ef60014192800300521edc4988867000e09740444009800e012c03c400780061edc014877b000a0c944988867000224dc4578021011e045412e8203001a001c03440038ef60004239803b00660164017820b00062652002c0090016001400a81be8017019c36c806a801300140df80150012004c36b80668013002400281be80131c4413e86ac800b1b143e086cf0d8e004c02c8601005a1724011801f004a06e4312801d00ca002c00280b10136149c50080b30476216c00b40058d8a1b3c00986c700b2008c012801d0c022854002809f0055001600f8517000a1b3c00986c700b2008c01284730c02) (ReplayFast.packedGroup 0 0xfa000c00c800080070044032806d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38947 : (runProg 6 (evenMask 217) (s38947,get4 s38947 0) p38947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h64 h69 h84 h94 h95 h96 h100 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38947 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7161,(R u1 Z4 1)⟩,⟨(R Z779 u32 32),Z4579,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1924,(R (R Z5155 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u121 Z2538 121),Z5805,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z247,Z3645,Z7683,Z247⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z4804 u91 91),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u100 Z2068 100),Z5275,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2677,Z6118,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z430 65),Z3818,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u94 94),(R Z4937 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,(R Z5454 u91 91),Z2230,Z2230⟩,⟨(R Z2851 u63 63),Z6626,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z574,(R (R Z4123 u20 20) u84 84),Z574,Z574⟩,⟨Z1758,Z5052,Z1758,Z1758⟩,⟨(R u62 Z2360 62),(R Z5569 u93 93),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6897,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3456,Z7203,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4681,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1956,(R (R Z5174 u20 20) u84 84),Z1956,Z1956⟩,⟨Z2581,Z5841,Z2581,Z2581⟩⟩,⟨⟨(R Z297 u69 69),Z3692,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1102,Z4859,Z1102,Z1102⟩,⟨(R u121 Z2117 121),(R Z5318 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2729,Z6214,Z2729,Z2729⟩⟩,⟨⟨Z476,Z3858,Z476,Z476⟩,⟨(R Z1471 u31 31),(R Z4960 u91 91),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2249,(R Z5471 u91 91),Z2249,Z2249⟩,⟨Z2891,Z6702,Z2891,Z2891⟩⟩,⟨⟨Z609,(R (R Z4163 u20 20) u84 84),Z609,Z609⟩,⟨Z1817,(R (R (R Z5074 u20 20) u84 84) u93 93),Z1817,Z1817⟩,⟨Z2396,Z5713,Z2396,Z2396⟩,⟨(R u28 Z3080 28),Z6928,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7288,(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z4749,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1986 7),Z5198,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2619,Z5954,Z2619,Z2619⟩⟩,⟨⟨Z334,Z3737,Z334,Z334⟩,⟨(R u7 Z1139 7),Z4884,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,Z5365,Z2161,Z2161⟩,⟨(R Z2770 u125 125),Z6358,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z493,(R (R Z3903 u20 20) u84 84),Z493,Z493⟩,⟨(R u1 Z1675 1),Z5005,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2280,(R Z5492 u91 91),Z2280,Z2280⟩,⟨(R Z2928 u128 128),Z6756,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z663,Z4231,Z663,Z663⟩,⟨(R u100 Z1860 100),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2439 127),Z5743,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨(R u62 Z3192 62),Z6987,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,Z7507,(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,Z4773,Z932,Z932⟩,⟨(R u71 Z2022 71),(R Z5220 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2652,Z6022,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z366 71),Z3778,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z4914 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2196,Z5395,Z2196,Z2196⟩,⟨(R u126 Z2807 126),Z6438,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z551,Z4035,Z551,Z551⟩,⟨(R Z1736 u36 36),Z5026,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2323,(R Z5540 u93 93),Z2323,Z2323⟩,⟨(R u121 Z2952 121),Z6823,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4395 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1897,(R (R Z5138 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2491,Z5768,Z2491,Z2491⟩,⟨Z3325,Z7062,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z7176,(R u1 Z12 1)⟩,⟨Z795,Z4594,Z795,Z795⟩,⟨Z1931,(R (R Z5160 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u121 Z2547 121),Z5812,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,Z3661,Z7832,Z270⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z4809 u91 91),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z2072,Z5296,Z2072,Z2072⟩,⟨(R (R Z2692 u20 20) u36 36),Z6154,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z444,Z3825,Z444,Z444⟩,⟨(R u28 Z1349 28),Z4943,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2235,(R Z5458 u91 91),Z2235,Z2235⟩,⟨(R u127 Z2856 127),Z6646,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z581,(R (R (R Z4129 u20 20) u84 84) u91 91),Z581,Z581⟩,⟨(R Z1787 u36 36),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2367 62),(R Z5574 u93 93),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u57 Z3021 57),Z6903,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7222,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1966,(R (R Z5179 u20 20) u84 84),Z1966,Z1966⟩,⟨Z2590,Z5850,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z305 7),Z3708,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1112,Z4864,Z1112,Z1112⟩,⟨(R u121 Z2125 121),(R Z5322 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2743,Z6222,Z2743,Z2743⟩⟩,⟨⟨Z481,Z3862,Z481,Z481⟩,⟨(R u62 Z1510 62),(R Z4964 u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2258,(R Z5477 u91 91),Z2258,Z2258⟩,⟨(R Z2900 u64 64),Z6725,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z4171 u20 20) u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u100 Z1848 100),(R (R Z5080 u20 20) u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2406,Z5723,Z2406,Z2406⟩,⟨(R Z3118 u128 128),Z6942,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,Z7305,(R u65 Z67 65)⟩,⟨Z899,(R (R (R Z4754 u20 20) u84 84) u93 93),Z899,Z899⟩,⟨(R u7 Z1993 7),Z5204,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2632,Z5966,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3750,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z4895,Z1182,Z1182⟩,⟨Z2171,Z5371,Z2171,Z2171⟩,⟨(R u62 Z2777 62),Z6382,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z515,(R Z3990 u91 91),Z515,Z515⟩,⟨(R u65 Z1695 65),Z5009,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2284,(R Z5497 u91 91),Z2284,Z2284⟩,⟨(R u57 Z2938 57),Z6761,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z676,(R Z4253 u91 91),Z676,Z676⟩,⟨(R u100 Z1864 100),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2454,Z5750,Z2454,Z2454⟩,⟨(R u126 Z3205 126),Z7032,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3591,Z7518,(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z4782,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2038,(R Z5232 u93 93),Z2038,Z2038⟩,⟨Z2658,Z6031,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z3786,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R (R Z4918 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2208,Z5410,Z2208,Z2208⟩,⟨(R u126 Z2815 126),Z6486,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z555,(R (R Z4050 u20 20) u84 84),Z555,Z555⟩,⟨Z1743,Z5031,Z1743,Z1743⟩,⟨Z2336,(R Z5545 u93 93),Z2336,Z2336⟩,⟨(R u121 Z2957 121),Z6879,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4415 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1902,(R (R Z5142 u20 20) u84 84),Z1902,Z1902⟩,⟨(R Z2504 u128 128),Z5772,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3337,Z7078,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3428,Z7186,(R u1 Z16 1)⟩,⟨Z799,Z4627,Z799,Z799⟩,⟨Z1948,(R (R Z5165 u20 20) u84 84),Z1948,Z1948⟩,⟨Z2556,Z5819,Z2556,Z2556⟩⟩,⟨⟨Z288,Z3672,Z7849,Z288⟩,⟨Z1079,(R Z4817 u93 93),Z1079,Z1079⟩,⟨Z2080,Z5303,Z2080,Z2080⟩,⟨(R u100 Z2698 100),Z6166,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z456,Z3830,Z456,Z456⟩,⟨(R u28 Z1410 28),Z4949,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2239,(R Z5462 u91 91),Z2239,Z2239⟩,⟨Z2863,Z6674,Z2863,Z2863⟩⟩,⟨⟨Z590,(R (R Z4146 u20 20) u84 84),Z590,Z590⟩,⟨Z1791,(R (R Z5065 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u126 Z2382 126),(R Z5579 u93 93),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u57 Z3034 57),Z6909,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7240,(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4735,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,(R (R Z5184 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2602,Z5860,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z310 7),Z3715,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1121,Z4869,Z1121,Z1121⟩,⟨Z2136,(R Z5329 u93 93),Z2136,Z2136⟩,⟨Z2755,Z6286,Z2755,Z2755⟩⟩,⟨⟨Z485,Z3873,Z485,Z485⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4972 u93 93),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u100 Z2270 100),(R Z5483 u91 91),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z2910,Z6734,Z2910,Z2910⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z4179 u20 20) u84 84),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u100 Z1852 100),(R (R Z5084 u20 20) u84 84),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2426 u63 63),Z5730,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6957,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,Z7393,(R u65 Z71 65)⟩,⟨Z910,(R (R Z4760 u20 20) u84 84),Z910,Z910⟩,⟨(R u71 Z2007 71),(R Z5211 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2640,Z5979,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z342 7),Z3759,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u32 32),(R (R Z4904 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2180,Z5376,Z2180,Z2180⟩,⟨(R u62 Z2786 62),Z6395,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4011,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u65 Z1703 65),Z5014,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2291,(R Z5504 u91 91),Z2291,Z2291⟩,⟨(R u57 Z2942 57),Z6788,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z680,Z4306,Z680,Z680⟩,⟨(R u100 Z1868 100),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2472,Z5757,Z2472,Z2472⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7045,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3596,Z7628,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z4790,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R Z2053 u36 36),Z5264,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2662,Z6047,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z398 1),Z3799,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1291 28),(R Z4923 u93 93),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2216,(R (R Z5422 u91 91) u93 93),Z2216,Z2216⟩,⟨Z2825,Z6514,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z560 28),Z4083,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1750 100),Z5037,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2345 u125 125),(R Z5551 u93 93),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6887,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4543,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1909,(R (R Z5146 u20 20) u84 84),Z1909,Z1909⟩,⟨(R u57 Z2509 57),Z5783,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3355,Z7089,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,Z7197,(R u65 Z21 65)⟩,⟨(R u96 Z803 96),Z4659,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1952,(R (R Z5169 u20 20) u84 84),Z1952,Z1952⟩,⟨Z2564,Z5832,Z2564,Z2564⟩⟩,⟨⟨Z293,Z3679,Z293,Z293⟩,⟨Z1088,(R Z4824 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z5310,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u100 Z2706 100),Z6183,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z467,Z3837,Z467,Z467⟩,⟨Z1455,(R Z4956 u91 91),Z1455,Z1455⟩,⟨Z2243,(R Z5467 u91 91),Z2243,Z2243⟩,⟨Z2878,Z6690,Z2878,Z2878⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4155 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1796 100),(R (R Z5069 u20 20) u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u126 Z2390 126),Z5708,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6919,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7267,(R u1 Z42 1)⟩,⟨Z859,Z4742,Z859,Z859⟩,⟨Z1976,(R (R Z5190 u20 20) u84 84),Z1976,Z1976⟩,⟨Z2610,Z5899,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z319 71),Z3722,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z4873,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z5333 u93 93),Z2151,Z2151⟩,⟨Z2764,Z6330,Z2764,Z2764⟩⟩,⟨⟨Z489,Z3877,Z489,Z489⟩,⟨(R u1 Z1666 1),(R Z4977 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2275,(R Z5488 u91 91),Z2275,Z2275⟩,⟨Z2917,Z6748,Z2917,Z2917⟩⟩,⟨⟨Z655,Z4211,Z655,Z655⟩,⟨(R u100 Z1856 100),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2430 127),Z5736,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨(R u62 Z3181 62),Z6977,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3551,Z7472,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z914 u84 84),(R (R Z4764 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5215 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2646,Z6006,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1223 96),(R (R Z4910 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2187,Z5383,Z2187,Z2187⟩,⟨(R u62 Z2792 62),Z6418,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z546,Z4023,Z546,Z546⟩,⟨Z1720,Z5018,Z1720,Z1720⟩,⟨Z2316,(R Z5534 u93 93),Z2316,Z2316⟩,⟨(R u57 Z2947 57),Z6807,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z689,(R Z4338 u91 91),Z689,Z689⟩,⟨Z1874,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1874,Z1874⟩,⟨(R Z2480 u64 64),Z5762,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3633,Z7673,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,Z4796,Z1038,Z1038⟩,⟨Z2059,Z5270,Z2059,Z2059⟩,⟨Z2666,Z6082,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),Z3805,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,Z4931,Z1313,Z1313⟩,⟨Z2223,(R (R Z5426 u91 91) u93 93),Z2223,Z2223⟩,⟨(R Z2846 u63 63),Z6530,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u28 Z565 28),Z4111,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1754 100),Z5043,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 Z2351 62),(R Z5559 u93 93),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6893,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z762,Z4562,Z762,Z762⟩,⟨(R Z1920 u69 69),(R (R Z5151 u20 20) u84 84),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2522 57),Z5794,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,Z7168,(R u1 Z5 1)⟩,⟨Z780,Z4581,Z780,Z780⟩,⟨Z1925,(R (R Z5157 u20 20) u84 84),Z1925,Z1925⟩,⟨(R u121 Z2541 121),Z5808,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,Z3647,Z7728,Z267⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z4806 u91 91),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u100 Z2069 100),Z5283,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6126,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z431 65),Z3821,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z4938 u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2232,(R Z5455 u91 91),Z2232,Z2232⟩,⟨Z2852,Z6634,Z2852,Z2852⟩⟩,⟨⟨Z576,(R (R Z4125 u20 20) u84 84),Z576,Z576⟩,⟨Z1763,Z5054,Z1763,Z1763⟩,⟨(R u62 Z2362 62),(R Z5570 u93 93),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6898,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z7204,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z4683,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R (R Z5175 u20 20) u84 84),Z1957,Z1957⟩,⟨Z2582,Z5845,Z2582,Z2582⟩⟩,⟨⟨(R Z298 u69 69),Z3694,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1103,Z4861,Z1103,Z1103⟩,⟨(R u121 Z2119 121),(R Z5319 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2735,Z6215,Z2735,Z2735⟩⟩,⟨⟨Z478,Z3859,Z478,Z478⟩,⟨Z1472,(R Z4961 u91 91),Z1472,Z1472⟩,⟨Z2252,(R Z5473 u91 91),Z2252,Z2252⟩,⟨Z2894,Z6710,Z2894,Z2894⟩⟩,⟨⟨Z621,(R (R Z4166 u20 20) u84 84),Z621,Z621⟩,⟨(R u100 Z1845 100),(R (R Z5077 u20 20) u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2401,Z5714,Z2401,Z2401⟩,⟨(R u28 Z3081 28),Z6933,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,Z7294,(R u65 Z64 65)⟩,⟨(R Z888 u20 20),(R (R Z4751 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1987 7),Z5199,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2620,Z5958,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z335 7),Z3738,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z4887,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,Z5366,Z2162,Z2162⟩,⟨(R Z2771 u125 125),Z6370,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z499,Z3975,Z499,Z499⟩,⟨(R u65 Z1689 65),Z5006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2281,(R Z5494 u91 91),Z2281,Z2281⟩,⟨(R Z2929 u128 128),Z6757,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z664,Z4239,Z664,Z664⟩,⟨(R u100 Z1861 100),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u127 Z2441 127),Z5744,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨(R u62 Z3193 62),Z6988,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,Z7508,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),Z4774,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5225 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2655,Z6026,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z367 71),Z3780,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z4915 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z5397,Z2198,Z2198⟩,⟨(R u126 Z2809 126),Z6442,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u28 Z552 28),Z4038,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1739 100),Z5027,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2330,(R Z5542 u93 93),Z2330,Z2330⟩,⟨(R u121 Z2953 121),Z6857,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4399 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1898,(R (R Z5139 u20 20) u84 84),Z1898,Z1898⟩,⟨Z2493,Z5769,Z2493,Z2493⟩,⟨Z3326,Z7064,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3422,Z7180,(R u1 Z13 1)⟩,⟨(R u96 Z796 96),Z4607,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1936,(R (R Z5161 u20 20) u84 84),Z1936,Z1936⟩,⟨(R u121 Z2548 121),Z5814,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z285,Z3663,Z7838,Z285⟩,⟨Z1076,(R Z4810 u91 91),Z1076,Z1076⟩,⟨(R u100 Z2073 100),Z5299,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2693,Z6155,Z2693,Z2693⟩⟩,⟨⟨Z447,Z3827,Z447,Z447⟩,⟨(R u28 Z1397 28),Z4944,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2236,(R Z5459 u91 91),Z2236,Z2236⟩,⟨Z2857,Z6650,Z2857,Z2857⟩⟩,⟨⟨Z583,(R (R (R Z4130 u20 20) u84 84) u91 91),Z583,Z583⟩,⟨(R Z1788 u36 36),(R (R Z5062 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 Z2368 62),(R Z5575 u93 93),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u57 Z3022 57),Z6904,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3472,Z7224,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),Z4722,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,(R (R Z5180 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2593,Z5855,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z306 7),Z3710,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z4865,Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5323 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2744,Z6226,Z2744,Z2744⟩⟩,⟨⟨Z482,Z3863,Z482,Z482⟩,⟨(R u62 Z1518 62),(R Z4969 u93 93),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2261,(R Z5478 u91 91),Z2261,Z2261⟩,⟨(R Z2902 u64 64),Z6726,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4174 u20 20) u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1849 100),(R (R Z5081 u20 20) u84 84),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2408,Z5725,Z2408,Z2408⟩,⟨(R (R Z3119 u92 92) u128 128),Z6947,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7308,(R u65 Z68 65)⟩,⟨Z907,(R (R Z4757 u20 20) u84 84),Z907,Z907⟩,⟨(R u7 Z1995 7),Z5205,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2633,Z5970,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z339 7),Z3754,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1186,Z4896,Z1186,Z1186⟩,⟨Z2173,Z5373,Z2173,Z2173⟩,⟨(R u62 Z2780 62),Z6386,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z517,(R Z3995 u93 93),Z517,Z517⟩,⟨(R u65 Z1698 65),Z5010,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u100 Z2285 100),(R Z5500 u91 91),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u57 Z2939 57),Z6762,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z677,(R Z4255 u91 91),Z677,Z677⟩,⟨(R u100 Z1865 100),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2459,Z5754,Z2459,Z2459⟩,⟨(R u126 Z3207 126),Z7036,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3593,Z7520,(R Z163 u36 36)⟩,⟨Z943,(R Z4784 u91 91),Z943,Z943⟩,⟨Z2044,(R Z5233 u93 93),Z2044,Z2044⟩,⟨Z2659,Z6033,Z2659,Z2659⟩⟩,⟨⟨Z386,Z3789,Z386,Z386⟩,⟨(R u121 Z1271 121),(R (R Z4919 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z5415,Z2210,Z2210⟩,⟨(R u126 Z2816 126),Z6502,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u28 Z556 28),Z4055,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1744,Z5032,Z1744,Z1744⟩,⟨Z2339,(R Z5547 u93 93),Z2339,Z2339⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4522,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1903,(R (R Z5143 u20 20) u84 84),Z1903,Z1903⟩,⟨(R Z2505 u128 128),Z5777,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3430,Z7189,(R u1 Z17 1)⟩,⟨(R u96 Z800 96),Z4635,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1949,(R (R Z5166 u20 20) u84 84),Z1949,Z1949⟩,⟨Z2560,Z5821,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3674,Z7851,Z289⟩,⟨Z1081,(R Z4818 u93 93),Z1081,Z1081⟩,⟨Z2083,Z5304,Z2083,Z2083⟩,⟨(R u100 Z2700 100),Z6174,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z458,Z3831,Z458,Z458⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z4950,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2240,(R Z5464 u91 91),Z2240,Z2240⟩,⟨(R u127 Z2865 127),Z6678,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4147 u20 20) u84 84),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1792 100),(R (R Z5066 u20 20) u84 84),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2384 126),(R Z5581 u93 93),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6911,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7241,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4736 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1973,(R (R Z5185 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2605,Z5863,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z315 7),Z3716,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z4870,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2138,(R Z5330 u93 93),Z2138,Z2138⟩,⟨Z2757,Z6294,Z2757,Z2757⟩⟩,⟨⟨Z486,Z3874,Z486,Z486⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z4973 u93 93),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2271,(R Z5484 u91 91),Z2271,Z2271⟩,⟨Z2911,Z6743,Z2911,Z2911⟩⟩,⟨⟨Z652,(R (R Z4182 u20 20) u84 84),Z652,Z652⟩,⟨(R u100 Z1853 100),(R (R Z5085 u20 20) u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2427 u63 63),Z5732,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6967,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨Z87,Z3546,Z7399,Z87⟩,⟨(R Z911 u84 84),(R (R Z4761 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5212 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2642,Z5986,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z343 7),Z3760,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4905 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2183,Z5377,Z2183,Z2183⟩,⟨(R u62 Z2787 62),Z6398,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z541 u79 79),Z4014,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1704 65),Z5015,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2295,(R Z5506 u91 91),Z2295,Z2295⟩,⟨(R u57 Z2943 57),Z6789,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z682,Z4307,Z682,Z682⟩,⟨(R u100 Z1869 100),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2475 u64 64),Z5758,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7046,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3613,Z7637,(R u100 Z182 100)⟩,⟨(R (R Z969 u87 87) u91 91),Z4792,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2055 u36 36),Z5265,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2663,Z6058,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),Z3800,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1300 28),Z4926,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2217,(R (R Z5423 u91 91) u93 93),Z2217,Z2217⟩,⟨Z2826,Z6518,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z562 28),Z4086,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1751 100),Z5038,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2346 u125 125),(R Z5552 u93 93),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z2965,Z6888,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z720 7),Z4547,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1911,(R (R Z5148 u20 20) u84 84),Z1911,Z1911⟩,⟨(R u57 Z2512 57),Z5784,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3357,Z7090,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7198,(R u65 Z22 65)⟩,⟨(R u96 Z804 96),Z4666,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1953,(R (R Z5170 u20 20) u84 84),Z1953,Z1953⟩,⟨Z2566,Z5833,Z2566,Z2566⟩⟩,⟨⟨(R Z294 u69 69),Z3689,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1098,Z4851,Z1098,Z1098⟩,⟨(R u57 Z2097 57),(R (R Z5313 u91 91) u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u100 Z2709 100),Z6202,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z469,Z3839,Z469,Z469⟩,⟨Z1464,(R Z4957 u91 91),Z1464,Z1464⟩,⟨Z2245,(R Z5468 u91 91),Z2245,Z2245⟩,⟨Z2884,Z6694,Z2884,Z2884⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4158 u20 20) u84 84),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1797 100),(R (R Z5070 u20 20) u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2391 126),Z5709,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6920,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,Z7273,(R u1 Z44 1)⟩,⟨Z864,Z4744,Z864,Z864⟩,⟨Z1977,(R Z5193 u91 91),Z1977,Z1977⟩,⟨Z2611,Z5911,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),Z3729,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),Z4874,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2154,(R Z5336 u93 93),Z2154,Z2154⟩,⟨(R Z2766 u125 125),Z6334,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z490,Z3878,Z490,Z490⟩,⟨(R u1 Z1669 1),Z5002,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u100 Z2276 100),(R Z5489 u91 91),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z2923,Z6749,Z2923,Z2923⟩⟩,⟨⟨Z657,Z4215,Z657,Z657⟩,⟨(R u100 Z1857 100),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2433 127),Z5739,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨(R u62 Z3182 62),Z6978,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3563,Z7484,(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R (R Z4765 u20 20) u84 84),Z915,Z915⟩,⟨(R u71 Z2018 71),(R Z5217 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2647,Z6010,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z363 71),Z3764,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R (R Z4911 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2188,Z5388,Z2188,Z2188⟩,⟨(R u126 Z2800 126),Z6422,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z547,Z4026,Z547,Z547⟩,⟨Z1729,Z5019,Z1729,Z1729⟩,⟨Z2318,(R Z5536 u93 93),Z2318,Z2318⟩,⟨(R u57 Z2948 57),Z6810,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z691,(R Z4343 u91 91),Z691,Z691⟩,⟨Z1879,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1879,Z1879⟩,⟨Z2484,Z5763,Z2484,Z2484⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3635,Z7674,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z4797,Z1044,Z1044⟩,⟨(R u100 Z2061 100),Z5271,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2667,Z6094,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z4933,Z1322,Z1322⟩,⟨Z2224,(R (R Z5427 u91 91) u93 93),Z2224,Z2224⟩,⟨Z2848,Z6602,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z566 28),Z4114,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1755,Z5044,Z1755,Z1755⟩,⟨(R u62 Z2354 62),(R Z5560 u93 93),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6894,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z765,Z4563,Z765,Z765⟩,⟨(R Z1921 u69 69),(R (R Z5152 u20 20) u84 84),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2524 57),Z5796,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,Z7172,(R u1 Z6 1)⟩,⟨(R Z783 u32 32),Z4582,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1928,(R (R Z5158 u20 20) u84 84),Z1928,Z1928⟩,⟨(R u121 Z2542 121),Z5809,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3649,Z7825,Z268⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z4807 u91 91),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2070,Z5288,Z2070,Z2070⟩,⟨(R (R Z2690 u20 20) u36 36),Z6142,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,⟨(R u28 Z1343 28),Z4941,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2233,(R Z5456 u91 91),Z2233,Z2233⟩,⟨(R u127 Z2853 127),Z6638,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z577,(R (R Z4126 u20 20) u84 84),Z577,Z577⟩,⟨Z1765,(R (R Z5057 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u62 Z2364 62),(R Z5572 u93 93),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z7219,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1960,(R (R Z5176 u20 20) u84 84),Z1960,Z1960⟩,⟨Z2585,Z5847,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z302 7),Z3696,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1106,Z4862,Z1106,Z1106⟩,⟨(R u121 Z2121 121),(R Z5320 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2740,Z6217,Z2740,Z2740⟩⟩,⟨⟨Z479,Z3860,Z479,Z479⟩,⟨(R u62 Z1507 62),(R Z4962 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2254,(R Z5475 u91 91),Z2254,Z2254⟩,⟨Z2897,Z6713,Z2897,Z2897⟩⟩,⟨⟨Z625,(R (R Z4167 u20 20) u84 84),Z625,Z625⟩,⟨(R u100 Z1846 100),(R (R Z5078 u20 20) u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2402,Z5715,Z2402,Z2402⟩,⟨(R u28 Z3091 28),Z6934,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,Z7300,(R u65 Z65 65)⟩,⟨Z895,(R (R Z4752 u20 20) u84 84),Z895,Z895⟩,⟨(R u7 Z1990 7),Z5200,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2623,Z5962,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z336 7),Z3739,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z4891,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z5369,Z2166,Z2166⟩,⟨Z2772,Z6374,Z2772,Z2772⟩⟩,⟨⟨Z503,(R (R Z3978 u20 20) u84 84),Z503,Z503⟩,⟨(R u65 Z1692 65),Z5007,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u100 Z2282 100),(R Z5495 u91 91),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z2930 u128 128),Z6759,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z674,Z4243,Z674,Z674⟩,⟨(R u100 Z1862 100),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u127 Z2444 127),Z5747,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6990,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3585,Z7509,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z4775,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2024,(R Z5227 u93 93),Z2024,Z2024⟩,⟨Z2656,Z6029,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),Z3782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z4916 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z5401,Z2200,Z2200⟩,⟨(R u126 Z2812 126),Z6446,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z553,Z4039,Z553,Z553⟩,⟨(R u100 Z1740 100),Z5029,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2332,(R Z5543 u93 93),Z2332,Z2332⟩,⟨(R u121 Z2955 121),Z6858,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4407 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1899,(R (R Z5140 u20 20) u84 84),Z1899,Z1899⟩,⟨(R Z2501 u128 128),Z5770,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3327,Z7069,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,Z7181,(R u1 Z14 1)⟩,⟨Z797,Z4614,Z797,Z797⟩,⟨Z1937,(R (R Z5162 u20 20) u84 84),Z1937,Z1937⟩,⟨(R u121 Z2550 121),Z5817,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z286,Z3670,Z7844,Z286⟩,⟨Z1077,(R Z4811 u91 91),Z1077,Z1077⟩,⟨(R u100 Z2074 100),Z5300,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u100 Z2695 100),Z6158,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z452,Z3828,Z452,Z452⟩,⟨(R u28 Z1398 28),Z4945,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2237,(R Z5460 u91 91),Z2237,Z2237⟩,⟨(R u127 Z2859 127),Z6654,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z585,(R (R (R Z4131 u20 20) u84 84) u91 91),Z585,Z585⟩,⟨(R Z1789 u36 36),(R (R Z5063 u20 20) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2377 126),(R Z5577 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u57 Z3032 57),Z6905,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z35,Z3473,Z7225,Z35⟩,⟨(R u65 Z847 65),Z4723,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1969,(R (R Z5181 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2596,Z5857,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z308 7),Z3712,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1115,Z4866,Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z5324 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2748,Z6238,Z2748,Z2748⟩⟩,⟨⟨Z483,Z3866,Z483,Z483⟩,⟨(R u62 Z1519 62),(R Z4970 u93 93),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2267 u36 36),(R Z5479 u91 91),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R Z2904 u64 64),Z6731,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z4175 u20 20) u84 84),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u100 Z1850 100),(R (R Z5082 u20 20) u84 84),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2422 u63 63),Z5727,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6953,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,Z7337,(R u65 Z69 65)⟩,⟨Z908,(R (R Z4758 u20 20) u84 84),Z908,Z908⟩,⟨(R u7 Z1996 7),Z5206,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2634,Z5974,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z340 7),Z3756,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4899,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2175,Z5374,Z2175,Z2175⟩,⟨(R u62 Z2781 62),Z6390,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z519,Z4006,Z519,Z519⟩,⟨(R u65 Z1700 65),Z5012,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u100 Z2286 100),(R Z5501 u91 91),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u57 Z2940 57),Z6763,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z678,Z4278,Z678,Z678⟩,⟨(R u100 Z1866 100),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2461,Z5755,Z2461,Z2461⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7038,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3594,Z7562,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z4785 u93 93),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2050,Z5260,Z2050,Z2050⟩,⟨Z2660,Z6034,Z2660,Z2660⟩⟩,⟨⟨Z387,Z3793,Z387,Z387⟩,⟨(R (R Z1282 u91 91) u93 93),Z4921,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2212,(R (R Z5420 u91 91) u93 93),Z2212,Z2212⟩,⟨(R u126 Z2818 126),Z6506,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z557,(R Z4063 u91 91),Z557,Z557⟩,⟨Z1746,Z5034,Z1746,Z1746⟩,⟨(R Z2342 u125 125),(R Z5548 u93 93),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4531,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1905,(R (R Z5144 u20 20) u84 84),Z1905,Z1905⟩,⟨(R Z2506 u128 128),Z5780,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7194,(R u1 Z18 1)⟩,⟨(R u96 Z801 96),Z4639,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1950,(R (R Z5167 u20 20) u84 84),Z1950,Z1950⟩,⟨Z2561,Z5826,Z2561,Z2561⟩⟩,⟨⟨Z291,Z3675,Z291,Z291⟩,⟨Z1082,(R Z4820 u93 93),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z5307,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2703,Z6178,Z2703,Z2703⟩⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z4952 u91 91) u93 93),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2241,(R Z5465 u91 91),Z2241,Z2241⟩,⟨(R u127 Z2868 127),Z6682,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z594,(R (R Z4150 u20 20) u84 84),Z594,Z594⟩,⟨(R u100 Z1793 100),(R (R Z5067 u20 20) u84 84),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2386 126),(R Z5582 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u121 Z3046 121),Z6912,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7265,(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4737 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1974,(R (R Z5187 u20 20) u84 84),Z1974,Z1974⟩,⟨Z2607,Z5864,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z316 7),Z3718,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),Z4871,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2141,(R Z5331 u93 93),Z2141,Z2141⟩,⟨Z2758,Z6318,Z2758,Z2758⟩⟩,⟨⟨Z487,Z3875,Z487,Z487⟩,⟨Z1659,(R Z4975 u93 93),Z1659,Z1659⟩,⟨Z2272,(R Z5485 u91 91),Z2272,Z2272⟩,⟨Z2914,Z6744,Z2914,Z2914⟩⟩,⟨⟨Z653,(R (R Z4183 u20 20) u84 84),Z653,Z653⟩,⟨(R u100 Z1854 100),(R (R Z5086 u20 20) u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2428,Z5734,Z2428,Z2428⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6969,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3547,Z7421,Z88⟩,⟨(R Z912 u84 84),(R (R Z4762 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5213 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2644,Z5998,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z344 7),Z3761,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z4906 u20 20) u84 84) u91 91),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2185,Z5379,Z2185,Z2185⟩,⟨(R u62 Z2789 62),Z6402,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4018,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1706,Z5016,Z1706,Z1706⟩,⟨Z2306,(R Z5532 u93 93),Z2306,Z2306⟩,⟨(R u57 Z2945 57),Z6790,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z683,(R Z4326 u91 91),Z683,Z683⟩,⟨(R u100 Z1870 100),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2477 u64 64),Z5759,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7048,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3620,Z7639,(R u100 Z185 100)⟩,⟨Z1023,Z4793,Z1023,Z1023⟩,⟨(R u100 Z2057 100),Z5266,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2664,Z6070,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z418 65),Z3801,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),Z4927,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,(R (R Z5424 u91 91) u93 93),Z2220,Z2220⟩,⟨Z2832,Z6522,Z2832,Z2832⟩⟩,⟨⟨(R u28 Z563 28),Z4099,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1752 100),Z5039,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2347 u125 125),(R Z5553 u93 93),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6889,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4554,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1914,(R (R Z5149 u20 20) u84 84),Z1914,Z1914⟩,⟨(R u57 Z2518 57),Z5786,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3359,Z7091,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,Z7199,(R u65 Z23 65)⟩,⟨(R Z806 u79 79),Z4667,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1954,(R (R Z5172 u20 20) u84 84),Z1954,Z1954⟩,⟨Z2572,Z5835,Z2572,Z2572⟩⟩,⟨⟨(R Z295 u69 69),Z3690,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1100,Z4856,Z1100,Z1100⟩,⟨(R u121 Z2112 121),(R Z5316 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2714 u84 84),Z6206,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z470,Z3840,Z470,Z470⟩,⟨(R Z1469 u31 31),(R Z4958 u91 91),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2246,(R Z5469 u91 91),Z2246,Z2246⟩,⟨Z2885,Z6695,Z2885,Z2885⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4159 u20 20) u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1799 100),(R (R Z5071 u20 20) u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u126 Z2393 126),Z5710,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u121 Z3058 121),Z6925,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,Z7278,(R u1 Z45 1)⟩,⟨Z882,Z4745,Z882,Z882⟩,⟨(R u7 Z1981 7),(R Z5194 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2612,Z5935,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z329 71),Z3733,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z4881,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2157,(R Z5338 u93 93),Z2157,Z2157⟩,⟨(R Z2767 u125 125),Z6342,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z491,Z3879,Z491,Z491⟩,⟨(R u1 Z1672 1),Z5003,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u100 Z2277 100),(R Z5490 u91 91),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z2925 u128 128),Z6751,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z658,Z4223,Z658,Z658⟩,⟨(R u100 Z1858 100),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u127 Z2435 127),Z5740,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨(R u62 Z3183 62),Z6979,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3566,Z7488,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z916 u84 84),(R (R Z4766 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5218 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2649,Z6014,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z364 71),Z3775,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1228 96),(R (R Z4912 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,Z5390,Z2189,Z2189⟩,⟨(R u126 Z2803 126),Z6426,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z548,Z4027,Z548,Z548⟩,⟨(R Z1734 u36 36),Z5021,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2319,(R Z5538 u93 93),Z2319,Z2319⟩,⟨(R u121 Z2949 121),Z6811,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z693,(R Z4358 u91 91),Z693,Z693⟩,⟨Z1893,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1893,Z1893⟩,⟨Z2485,Z5765,Z2485,Z2485⟩,⟨Z3321,Z7055,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,Z7675,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z4802 u91 91),Z1046,Z1046⟩,⟨(R u100 Z2062 100),Z5273,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2668,Z6098,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z3808,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z4934,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2226,(R (R Z5428 u91 91) u93 93),Z2226,Z2226⟩,⟨(R Z2849 u63 63),Z6610,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z568,Z4115,Z568,Z568⟩,⟨Z1756,Z5045,Z1756,Z1756⟩,⟨(R u62 Z2356 62),(R Z5562 u93 93),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6895,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z771,Z4567,Z771,Z771⟩,⟨(R Z1922 u69 69),(R (R Z5153 u20 20) u84 84),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2525 57),Z5799,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3380,Z7147,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,Z7175,(R u1 Z7 1)⟩,⟨(R Z784 u32 32),Z4583,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1930,(R (R Z5159 u20 20) u84 84),Z1930,Z1930⟩,⟨(R u121 Z2544 121),Z5811,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,Z3651,Z7828,Z269⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z4808 u91 91),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2071,Z5289,Z2071,Z2071⟩,⟨(R (R Z2691 u20 20) u36 36),Z6150,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,⟨(R u28 Z1344 28),Z4942,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2234,(R Z5457 u91 91),Z2234,Z2234⟩,⟨Z2854,Z6642,Z2854,Z2854⟩⟩,⟨⟨Z579,(R (R Z4127 u20 20) u84 84),Z579,Z579⟩,⟨Z1782,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1782,Z1782⟩,⟨(R u62 Z2365 62),(R Z5573 u93 93),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z7220,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4711,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1965,(R (R Z5178 u20 20) u84 84),Z1965,Z1965⟩,⟨Z2586,Z5848,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z304 7),Z3707,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z4863,Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z5321 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2741,Z6218,Z2741,Z2741⟩⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,⟨(R u62 Z1509 62),(R Z4963 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2255,(R Z5476 u91 91),Z2255,Z2255⟩,⟨(R Z2899 u64 64),Z6723,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z632,(R (R Z4170 u20 20) u84 84),Z632,Z632⟩,⟨(R u100 Z1847 100),(R (R Z5079 u20 20) u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2405,Z5718,Z2405,Z2405⟩,⟨(R Z3092 u64 64),Z6939,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7303,(R u65 Z66 65)⟩,⟨Z897,(R (R (R Z4753 u20 20) u84 84) u91 91),Z897,Z897⟩,⟨(R u7 Z1992 7),Z5201,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2629,Z5963,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z337 7),Z3741,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z4892,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2167,Z5370,Z2167,Z2167⟩,⟨(R u62 Z2774 62),Z6378,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z514,Z3983,Z514,Z514⟩,⟨(R u65 Z1694 65),Z5008,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u100 Z2283 100),(R Z5496 u91 91),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u57 Z2933 57),Z6760,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z675,Z4247,Z675,Z675⟩,⟨(R u100 Z1863 100),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2449 u79 79),Z5748,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u126 Z3204 126),Z7020,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z7510,Z141⟩,⟨(R Z941 u20 20),Z4777,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2030,(R Z5231 u93 93),Z2030,Z2030⟩,⟨Z2657,Z6030,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),Z3783,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R (R Z4917 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z5406,Z2207,Z2207⟩,⟨(R u126 Z2813 126),Z6450,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u28 Z554 28),Z4042,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1741 100),Z5030,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2334,(R Z5544 u93 93),Z2334,Z2334⟩,⟨(R u121 Z2956 121),Z6869,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4411 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1900,(R (R Z5141 u20 20) u84 84),Z1900,Z1900⟩,⟨(R Z2503 u128 128),Z5771,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3335,Z7075,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,Z7182,(R u1 Z15 1)⟩,⟨(R u96 Z798 96),Z4623,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1945,(R (R Z5163 u20 20) u84 84),Z1945,Z1945⟩,⟨(R u121 Z2551 121),Z5818,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3671,Z7848,Z287⟩,⟨Z1078,(R Z4816 u93 93),Z1078,Z1078⟩,⟨(R u100 Z2075 100),Z5301,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2697,Z6162,Z2697,Z2697⟩⟩,⟨⟨Z453,Z3829,Z453,Z453⟩,⟨(R u28 Z1404 28),Z4946,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2238,(R Z5461 u91 91),Z2238,Z2238⟩,⟨(R u127 Z2862 127),Z6666,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z587,(R (R (R Z4134 u20 20) u84 84) u93 93),Z587,Z587⟩,⟨(R Z1790 u36 36),(R (R Z5064 u20 20) u84 84),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2380 126),(R Z5578 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u57 Z3033 57),Z6906,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3475,Z7227,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R Z4733 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,(R (R Z5183 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2599,Z5858,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z309 7),Z3713,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,Z4868,Z1118,Z1118⟩,⟨Z2131,(R Z5325 u91 91),Z2131,Z2131⟩,⟨Z2749,Z6262,Z2749,Z2749⟩⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,⟨(R u62 Z1520 62),(R Z4971 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2269,(R Z5481 u91 91),Z2269,Z2269⟩,⟨Z2907,Z6733,Z2907,Z2907⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4178 u20 20) u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u100 Z1851 100),(R (R Z5083 u20 20) u84 84),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2423,Z5729,Z2423,Z2423⟩,⟨(R Z3121 u92 92),Z6955,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,Z7390,(R u65 Z70 65)⟩,⟨Z909,(R (R Z4759 u20 20) u84 84),Z909,Z909⟩,⟨(R u7 Z1997 7),(R (R Z5208 u91 91) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2635,Z5978,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z341 7),Z3757,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),Z4901,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2177,Z5375,Z2177,Z2177⟩,⟨(R u62 Z2783 62),Z6394,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z523,Z4010,Z523,Z523⟩,⟨(R u65 Z1701 65),Z5013,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u100 Z2288 100),(R Z5503 u91 91),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u57 Z2941 57),Z6780,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z679,Z4279,Z679,Z679⟩,⟨(R u100 Z1867 100),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2463,Z5756,Z2463,Z2463⟩,⟨(R u127 Z3254 127),Z7040,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3595,Z7625,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z966 u84 84) u87 87),Z4789,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2052 u36 36),Z5262,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2661,Z6046,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),Z3795,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z4922 u91 91),Z1288,Z1288⟩,⟨Z2213,(R (R Z5421 u91 91) u93 93),Z2213,Z2213⟩,⟨Z2821,Z6510,Z2821,Z2821⟩⟩,⟨⟨(R u28 Z558 28),Z4082,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1749 100),Z5036,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2344 u125 125),(R Z5549 u93 93),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4539,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1908,(R (R Z5145 u20 20) u84 84),Z1908,Z1908⟩,⟨Z2507,Z5781,Z2507,Z2507⟩,⟨Z3353,Z7088,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7195,(R u65 Z19 65)⟩,⟨Z802,Z4651,Z802,Z802⟩,⟨Z1951,(R (R Z5168 u20 20) u84 84),Z1951,Z1951⟩,⟨Z2563,Z5830,Z2563,Z2563⟩⟩,⟨⟨Z292,Z3677,Z292,Z292⟩,⟨Z1087,(R Z4822 u93 93),Z1087,Z1087⟩,⟨(R u57 Z2089 57),Z5308,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u100 Z2704 100),Z6181,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z461,Z3835,Z461,Z461⟩,⟨Z1453,(R Z4955 u91 91),Z1453,Z1453⟩,⟨Z2242,(R Z5466 u91 91),Z2242,Z2242⟩,⟨(R Z2874 u87 87),Z6686,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4154 u20 20) u84 84),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u100 Z1794 100),(R (R Z5068 u20 20) u84 84),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2388 126),(R Z5584 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u121 Z3047 121),Z6915,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,Z7266,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4741,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,(R (R Z5188 u20 20) u84 84),Z1975,Z1975⟩,⟨Z2608,Z5869,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z317 7),Z3719,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),Z4872,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,(R Z5332 u93 93),Z2145,Z2145⟩,⟨Z2761,Z6322,Z2761,Z2761⟩⟩,⟨⟨Z488,Z3876,Z488,Z488⟩,⟨(R u1 Z1663 1),(R Z4976 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u100 Z2273 100),(R Z5486 u91 91),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2916,Z6746,Z2916,Z2916⟩⟩,⟨⟨Z654,(R Z4199 u93 93),Z654,Z654⟩,⟨(R u100 Z1855 100),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2429,Z5735,Z2429,Z2429⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6976,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3550,Z7428,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z913 u84 84),(R (R Z4763 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5214 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2645,Z6002,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z361 71),Z3762,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1222 96),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2186,Z5380,Z2186,Z2186⟩,⟨(R u62 Z2790 62),Z6406,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4019,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1712,Z5017,Z1712,Z1712⟩,⟨Z2310,(R Z5533 u93 93),Z2310,Z2310⟩,⟨(R u57 Z2946 57),Z6791,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z685,(R Z4330 u91 91),Z685,Z685⟩,⟨Z1871,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1871,Z1871⟩,⟨(R Z2478 u64 64),Z5761,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7049,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3632,Z7641,(R Z188 u84 84)⟩,⟨Z1032,Z4794,Z1032,Z1032⟩,⟨Z2058,Z5268,Z2058,Z2058⟩,⟨Z2665,Z6074,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3803,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z4929,Z1305,Z1305⟩,⟨Z2222,(R (R Z5425 u91 91) u93 93),Z2222,Z2222⟩,⟨Z2837,Z6526,Z2837,Z2837⟩⟩,⟨⟨Z564,Z4107,Z564,Z564⟩,⟨(R u100 Z1753 100),Z5040,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2348,(R Z5557 u93 93),Z2348,Z2348⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6890,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z758,Z4559,Z758,Z758⟩,⟨(R Z1919 u69 69),(R (R Z5150 u20 20) u84 84),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2521 57),Z5790,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3373,Z7092,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7200,(R u65 Z25 65)⟩,⟨Z811,Z4679,Z811,Z811⟩,⟨Z1955,(R (R Z5173 u20 20) u84 84),Z1955,Z1955⟩,⟨Z2576,Z5839,Z2576,Z2576⟩⟩,⟨⟨(R Z296 u69 69),Z3691,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1101,Z4857,Z1101,Z1101⟩,⟨(R u121 Z2115 121),(R Z5317 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2719,Z6210,Z2719,Z2719⟩⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,⟨(R Z1470 u31 31),(R Z4959 u91 91),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2248,(R Z5470 u91 91),Z2248,Z2248⟩,⟨Z2888,Z6698,Z2888,Z2888⟩⟩,⟨⟨Z599,(R (R Z4162 u20 20) u84 84),Z599,Z599⟩,⟨Z1805,(R (R (R Z5073 u20 20) u84 84) u91 91),Z1805,Z1805⟩,⟨(R u126 Z2394 126),Z5712,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3071,Z6926,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z7285,(R u65 Z62 65)⟩,⟨(R Z885 u20 20),Z4747,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1984 7),Z5197,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2613,Z5947,Z2613,Z2613⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z3735,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R u7 Z1135 7),Z4883,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,Z5363,Z2159,Z2159⟩,⟨(R Z2769 u125 125),Z6350,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z492,Z3881,Z492,Z492⟩,⟨(R u1 Z1674 1),Z5004,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u100 Z2279 100),(R Z5491 u91 91),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z2926 u128 128),Z6753,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z660,Z4227,Z660,Z660⟩,⟨(R u100 Z1859 100),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2438,Z5741,Z2438,Z2438⟩,⟨(R u62 Z3191 62),Z6980,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,Z7506,(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z4769 u91 91),Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z5219 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2651,Z6018,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z365 71),Z3776,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z4913 u20 20) u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2194,Z5393,Z2194,Z2194⟩,⟨(R u126 Z2806 126),Z6430,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u28 Z549 28),Z4030,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1735 u36 36),Z5022,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2320,(R Z5539 u93 93),Z2320,Z2320⟩,⟨(R u121 Z2951 121),Z6815,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z696,(R Z4379 u93 93),Z696,Z696⟩,⟨Z1894,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1894,Z1894⟩,⟨Z2487,Z5766,Z2487,Z2487⟩,⟨Z3322,Z7061,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,Z7676,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z4803 u91 91),Z1056,Z1056⟩,⟨(R u100 Z2067 100),Z5274,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2671,Z6114,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),Z3809,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z4935,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2228,(R (R Z5429 u91 91) u93 93),Z2228,Z2228⟩,⟨(R Z2850 u63 63),Z6622,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z573,(R (R Z4122 u20 20) u84 84),Z573,Z573⟩,⟨Z1757,Z5051,Z1757,Z1757⟩,⟨(R u62 Z2358 62),(R Z5564 u93 93),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6896,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z773,Z4575,Z773,Z773⟩,⟨(R Z1923 u69 69),(R (R Z5154 u20 20) u84 84),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2535 121),Z5800,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3382,Z7158,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38947 ok38947)
