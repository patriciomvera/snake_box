import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s30217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 6778298403) (lf 119854821228598) (lf 6778298403) (lf 6778298403)) (node (lf 954875284410613892) (lf 6789122479731647971354) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857723322538)) (node (node (lf 112710479093893) (lf 1080989262411497483) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 105561170116672) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 7453313359374526644262) (lf 112713566560397) (lf 112713566560397)) (lf 1958079)) (node (node (lf 117110136283283) (lf 1080949680529866780) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 1053958868151615572) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 8560289168072744091736) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309867)) (node (node (lf 88521223397525) (lf 864790090944610356) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058221) (lf 6789095450437302304780) (lf 12685058221) (lf 12685058221)) (lf 6510338129) (lf 3473749))) (node (node (node (lf 1597573) (lf 98960878764043) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 102262635036730) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630402) (lf 8781397864592202580000) (lf 1630402) (lf 1630402)) (lf 62129856929895)) (node (node (lf 1187979) (lf 810733701276532764) (lf 1187979) (lf 1187979)) (node (lf 6936768500368374268044) (lf 116556286296136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465223) (lf 8781587019075087368230) (lf 5436465223) (lf 5436465223)) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 7822257251347178405932) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366442524836) (lf 128650914381910) (lf 103366442524836) (lf 103366442524836)) (lf 12617996333166656897094) (lf 3359031)) (node (node (lf 1302559) (lf 954862083894837300) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8781397853597086302220) (lf 12819325103) (lf 12819325103)) (lf 1603338648727093284) (lf 3473755))) (node (node (node (lf 1613957) (lf 1080966172666970123) (lf 1613957) (lf 1613957)) (node (lf 7046832167) (lf 105558888218688) (lf 7046832167) (lf 7046832167)) (node (lf 58829979623499) (lf 8781397866791225835556) (lf 58829979623499) (lf 58829979623499)) (lf 1080995317913600174)) (node (node (lf 5436088337) (lf 864776897207730204) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 128650914381896) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 7453367412465659838520) (lf 14966972615) (lf 14966972615)) (lf 3277077)) (node (node (lf 1777825) (lf 8043735273822407524396) (lf 1777825) (lf 1777825)) (node (lf 66524279136309) (lf 131948912361568) (lf 66524279136309) (lf 66524279136309)) (lf 1777876) (lf 3195205)) (node (node (lf 12819095707) (lf 1053941275965571124) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 7969903243938975268876) (lf 869299194305118384) (lf 869299194305118384)) (lf 13208364209916567142438) (lf 3408231))) (node (node (node (lf 1155211) (lf 112158239719435) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 8412670166292385923136) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 8781478931584518651940) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1085498367919390896)) (node (node (lf 10134659219) (lf 8634031075386093895708) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 1080976068808933452) (lf 7583703085) (lf 7583703085)) (node (lf 1080978823360118928) (lf 7969903274725300846660) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3473693)) (node (node (lf 120409073901723) (lf 1026915281094344748) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559979) (lf 6124985642184786214924) (lf 105016045559979) (lf 105016045559979)) (lf 14832853149) (lf 3342667)) (node (node (lf 10805813393) (lf 116553870278710) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 8191327227616722354196) (lf 55531042054213) (lf 55531042054213)) (lf 8121032777) (lf 3391859)))) (node (node (node (node (lf 155655) (lf 85771236081692) (lf 155655) (lf 155655)) (node (lf 6778363941) (lf 131948912312374) (lf 6778363941) (lf 6778363941)) (node (lf 1026937276964839556) (lf 8781397861293667696666) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16175177963)) (node (node (lf 7526974222789667537028) (lf 9329115238) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 1053947873035337792) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 8560118003799113007142) (lf 114912724033677) (lf 114912724033677)) (lf 991345)) (node (node (lf 12147925125) (lf 7527082324569524437036) (lf 12147925125) (lf 12147925125)) (node (lf 3959873587) (lf 1080980466855444564) (lf 3959873587) (lf 3959873587)) (lf 121510330671253) (lf 3440941)) (node (node (lf 103914386186389) (lf 864790092555223092) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 6789122472035066576908) (lf 1564735) (lf 1564735)) (lf 6510223393) (lf 3408215))) (node (node (node (lf 1335443) (lf 1080962874132037643) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 102262635151418) (lf 3691372583) (lf 3691372583)) (node (lf 57729259987013) (lf 7969885240535582031904) (lf 57729259987013) (lf 57729259987013)) (lf 61030076833839)) (node (node (lf 1302667) (lf 864776894657511452) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 8053768264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 7010591503803715354666) (lf 6375989323) (lf 6375989323)) (lf 3260685)) (node (node (lf 12416458903) (lf 7527136367765052981292) (lf 12416458903) (lf 12416458903)) (node (lf 846777897163456660) (lf 1053962166686449754) (lf 846777897163456660) (lf 846777897163456660)) (lf 48934106603593) (lf 3359035)) (node (node (lf 6375612447) (lf 98962489655348) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 7674611223571009454092) (lf 35738356162593) (lf 35738356162593)) (lf 129757943210180) (lf 3318163))) (node (node (node (lf 11074183301) (lf 105562445185088) (lf 11074183301) (lf 11074183301)) (node (lf 7046897701) (lf 1080969471201968192) (lf 7046897701) (lf 7046897701)) (node (lf 99740291233317385788735498) (lf 7674611236765148987428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856716849)) (node (node (lf 11879456909) (lf 918820090991411228) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 1080976068271849548) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 8191246182614638837816) (lf 53331750395977) (lf 53331750395977)) (lf 3227927)) (node (node (lf 1269787) (lf 8634031084182186917932) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 131949449314400) (lf 4362543157) (lf 4362543157)) (lf 1558297154224275482) (lf 3162439)) (node (node (lf 14966841503) (lf 954865381221548086) (lf 14966841503) (lf 14966841503)) (node (lf 869298094524989600) (lf 8191291194421656813580) (lf 869298094524989600) (lf 869298094524989600)) (lf 66527500755045) (lf 3359083))) (node (node (node (lf 1155085) (lf 1080980466318344203) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 954868682172563520) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 8560262117887677497380) (lf 44535388921925) (lf 44535388921925)) (lf 811059)) (node (node (lf 1220629) (lf 85769960734748) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 1080980466318360660) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 8560199086184591867974) (lf 5839167571) (lf 5839167571)) (lf 3211553)) (node (node (lf 8043618172539944263818) (lf 837768490630168628) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104466222637226) (lf 7010429357724455305228) (lf 104466222637226) (lf 104466222637226)) (lf 995415378645057692) (lf 3457357)) (node (node (lf 864779649745649808) (lf 112156629106742) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 6272631657866327261206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1966313) (lf 3539315)))) (node (node (node (node (lf 548875) (lf 918828887084204043) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 8053899318) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 7674674281662374150170) (lf 56630687899719) (lf 56630687899719)) (lf 16175177957)) (node (node (lf 139275) (lf 131949449314315) (lf 139275) (lf 139275)) (node (lf 103915460059301) (lf 1080969471739166784) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 8781505954281794551846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 925761)) (node (node (lf 117110136348821) (lf 810742497369554988) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 125351037239382) (lf 31339638464533) (lf 31339638464533)) (lf 120960574849172) (lf 3178801)) (node (node (lf 103914654638221) (lf 1026919677798449204) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576148511) (lf 7453223273088327909388) (lf 34638576148511) (lf 34638576148511)) (lf 7181492323) (lf 3178841))) (node (node (node (lf 1409392645) (lf 131948911968267) (lf 1409392645) (lf 1409392645)) (node (lf 11678310562) (lf 1053944574500405306) (lf 11678310562) (lf 11678310562)) (node (lf 48933703852101) (lf 6494001601647080685604) (lf 48933703852101) (lf 48933703852101)) (lf 13503516619794991923246)) (node (node (lf 1695903) (lf 85769960472604) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 6845890632) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8560262121186212380714) (lf 7449862223) (lf 7449862223)) (lf 3211535)) (node (node (lf 14564139159) (lf 8412580083304722071596) (lf 14564139159) (lf 14564139159)) (node (lf 31339772698647) (lf 119854821326938) (lf 31339772698647) (lf 31339772698647)) (lf 66526426882121) (lf 3506491)) (node (node (lf 4228112407) (lf 981883682867068980) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421873) (lf 7305739392490930634764) (lf 106115691421873) (lf 106115691421873)) (lf 61029942616135) (lf 3514795))) (node (node (node (lf 319495) (lf 116553870278663) (lf 319495) (lf 319495)) (node (lf 1333122668064800806) (lf 8412634137495366893632) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 120410282221763) (lf 8560081973902582349860) (lf 120410282221763) (lf 120410282221763)) (lf 132507192074449)) (node (node (lf 1712273) (lf 85769960620060) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 112157031923788) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 8191327247407931654200) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 981879283209945132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 1080989262948466788) (lf 12953526453) (lf 12953526453)) (lf 121510733373595) (lf 3293511)) (node (node (lf 53330676293661) (lf 954868679756480566) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 7969687075554907602964) (lf 5033746499) (lf 5033746499)) (lf 66527500755017) (lf 3506539))) (node (node (node (lf 81000834017446539126980612) (lf 119856096542810) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 105561170034752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104516) (lf 8560054953404329705510) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121032761)) (node (node (lf 10182836931262867980292) (lf 1053928081825988636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833297) (lf 1026937269984690260) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 8781587036667273412678) (lf 6107586627) (lf 6107586627)) (lf 3211559)) (node (node (lf 18143888236565) (lf 981883680853508148) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 7674512144379207122956) (lf 104466155389082) (lf 104466155389082)) (lf 12913153249393756454942) (lf 3211601)) (node (node (lf 6644129827) (lf 116555078336566) (lf 6644129827) (lf 6644129827)) (node (lf 97926681115943860034904068) (lf 8560027923010472411158) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1630363545429098570) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958476085461003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8855301948771138011194) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 6272631663363885400096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906676909)) (node (node (lf 385055) (lf 8633850931400998748188) (lf 385055) (lf 385055)) (node (lf 130304007577765) (lf 116554004594760) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 8560181054193896308774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195139)) (node (node (lf 10256632915856606773254) (lf 810742498980167724) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387139475112755220) (lf 8053850198) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 52232775720983) (lf 3424565)) (node (node (lf 8117414157133615939732) (lf 8633995059783214399540) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732412989545260630046) (lf 7231871351402665394188) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 57731139018789) (lf 3342681))) (node (node (node (lf 4630683653) (lf 102261024309259) (lf 4630683653) (lf 4630683653)) (node (lf 3288653861) (lf 102262635282490) (lf 3288653861) (lf 3288653861)) (node (lf 99135754527527676485877828) (lf 7305658340891777351716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175194319)) (node (node (lf 2214731789) (lf 7822284264148849655836) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 125351171489864) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 8560262124484747264048) (lf 16040730831) (lf 16040730831)) (lf 3326223)) (node (node (lf 1515669) (lf 94566053642284) (lf 1515669) (lf 1515669)) (node (lf 11437233557518980268054) (lf 1053967664244621408) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 66526963769417) (lf 3309887)) (node (node (lf 10805829783) (lf 1080962874132398132) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 7453340366678639755276) (lf 106115691323553) (lf 106115691323553)) (lf 61029808136231) (lf 3457381))) (node (node (node (lf 106507) (lf 112156629106699) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 918839885153534016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 7453313358275015016484) (lf 129207314800843) (lf 129207314800843)) (lf 132507057856689)) (node (node (lf 1204243) (lf 8043735265026314502172) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 1026932873280389196) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595533) (lf 8560262132181328658494) (lf 132505178595533) (lf 132505178595533)) (lf 3293467)) (node (node (lf 102814874558611) (lf 1053936877919010860) (lf 102814874558611) (lf 102814874558611)) (node (lf 32439015923739) (lf 5534689831825006821388) (lf 32439015923739) (lf 32439015923739)) (lf 120960977551514) (lf 3162443)) (node (node (lf 10625756967207516225552) (lf 105559961894966) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 8781388850795878055956) (lf 1613893) (lf 1613893)) (lf 66527500738633) (lf 3309935))) (node (node (node (lf 95118293082253) (lf 131948912312331) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 1026926274868412480) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 8560081975002093977638) (lf 114912724082885) (lf 114912724082885)) (lf 1941693)) (node (node (lf 12147925139) (lf 1026906485001322524) (lf 12147925139) (lf 12147925139)) (node (lf 1080961229026328720) (lf 116556286394452) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 46734814781461) (lf 8781695125257353756746) (lf 46734814781461) (lf 46734814781461)) (lf 3408169)) (node (node (lf 1279039888305635348) (lf 837768493180338228) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107357) (lf 8781316788803793485836) (lf 12685107357) (lf 12685107357)) (lf 14967070879) (lf 3342673)) (node (node (lf 93469629776035) (lf 131948912230454) (lf 93469629776035) (lf 93469629776035)) (node (lf 125908377247941) (lf 7305739397988488773654) (lf 125908377247941) (lf 125908377247941)) (lf 131407546245323) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 85771235328007) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 125351037239350) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026932878448541828) (lf 7969714100451206758426) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1071986469458493610)) (node (node (lf 112711552835717) (lf 125352379449351) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458380) (lf 1026926275002662976) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793849485) (lf 7674674288259443916838) (lf 121509793849485) (lf 121509793849485)) (lf 1827007)) (node (node (lf 10537312389) (lf 810742494550982700) (lf 10537312389) (lf 10537312389)) (node (lf 3959857203) (lf 1080980466318491732) (lf 3959857203) (lf 3959857203)) (lf 1531272257522401300) (lf 3326251)) (node (node (lf 88521223397517) (lf 8412580087702768582708) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685058205) (lf 7453178237092054122508) (lf 12685058205) (lf 12685058205)) (lf 53332689952801) (lf 3490133))) (node (node (node (lf 1204363) (lf 918833285130780683) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 918836586618650682) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1687751) (lf 7453250305681208459296) (lf 1687751) (lf 1687751)) (lf 62129856929839)) (node (node (lf 1302673) (lf 8633886960198017777692) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 6443155528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 8560262118987189125158) (lf 6376005711) (lf 6376005711)) (lf 3178765)) (node (node (lf 10604437650) (lf 837764095133827116) (lf 10604437650) (lf 10604437650)) (node (lf 103366442524820) (lf 131949449314390) (lf 103366442524820) (lf 103366442524820)) (lf 12617996333166656897046) (lf 3408183)) (node (node (lf 2214846491) (lf 8634031088580233429044) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 7231889365801174908940) (lf 12819325087) (lf 12819325087)) (lf 130307766132901) (lf 3490139))) (node (node (node (lf 10000375941) (lf 102262634921995) (lf 10000375941) (lf 10000375941)) (node (lf 7046897703) (lf 105559559307328) (lf 7046897703) (lf 7046897703)) (node (lf 99739700883462732043010058) (lf 6789167521225479897124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1974385)) (node (node (lf 5436219409) (lf 8633941003393546321948) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 131949449314376) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 7674728341350577111096) (lf 16040714439) (lf 16040714439)) (lf 3326229)) (node (node (lf 14564139169) (lf 954857685445673004) (lf 14564139169) (lf 14564139169)) (node (lf 4362543159) (lf 8053899360) (lf 4362543159) (lf 4362543159)) (lf 1794139) (lf 3227973)) (node (node (lf 14966579355) (lf 98964100399156) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 8560199054298754662412) (lf 869299194305118368) (lf 869299194305118368)) (lf 13208364209366475784230) (lf 3424615))) (node (node (node (lf 1269899) (lf 112159515148364) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 954868680964603968) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 8560181053094384680996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1085498367650955440)) (node (node (lf 10403094675) (lf 954848890963263516) (lf 10403094675) (lf 10403094675)) (node (lf 7583834161) (lf 116554675699796) (lf 7583834161) (lf 7583834161)) (node (lf 1080978823360118928) (lf 7969930296323065118788) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3490077)) (node (node (lf 120409073868947) (lf 94566053888044) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 6272559594774731063308) (lf 105016045559963) (lf 105016045559963)) (lf 14832804045) (lf 3375437)) (node (node (lf 12953329821) (lf 5771952182) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 8560262109091584475156) (lf 55531042086981) (lf 55531042086981)) (lf 16108036324) (lf 3424627)))) (node (node (node (node (lf 548871) (lf 810742494416699403) (lf 548871) (lf 548871)) (node (lf 3557072901) (lf 8053850166) (lf 3557072901) (lf 3557072901)) (node (lf 47833655337027) (lf 7231889373497756303386) (lf 47833655337027) (lf 47833655337027)) (lf 15906726117)) (node (node (lf 7527046280383705464964) (lf 1080992560946429963) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 105561170165824) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301325) (lf 8781478932684030279718) (lf 121510062301325) (lf 121510062301325)) (lf 991329)) (node (node (lf 14295408773) (lf 7822230229749414133804) (lf 14295408773) (lf 14295408773)) (node (lf 3691405347) (lf 119853210615894) (lf 3691405347) (lf 3691405347)) (lf 120960776315076) (lf 3457325)) (node (node (lf 121506572230805) (lf 954862082686779444) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356244535) (lf 7969714092754625363980) (lf 35738356244535) (lf 35738356244535)) (lf 12986944728738332016672) (lf 3424599))) (node (node (node (lf 1597587) (lf 98964099989511) (lf 1597587) (lf 1597587)) (node (lf 6912663591) (lf 981886981401952314) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852103) (lf 8191327234213792120864) (lf 48933703852103) (lf 48933703852103)) (lf 110620845065368920025317422)) (node (node (lf 1433739) (lf 954848888547098652) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 119853210615880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 8560118005998136262698) (lf 7449731147) (lf 7449731147)) (lf 3293453)) (node (node (lf 14563942551) (lf 7822284272944942678060) (lf 14563942551) (lf 14563942551)) (node (lf 31339772796951) (lf 1080983764853325914) (lf 31339772796951) (lf 31339772796951)) (lf 66526426882133) (lf 3391803)) (node (node (lf 2080595991) (lf 98964100268084) (lf 2080595991) (lf 2080595991)) (node (lf 35737953509409) (lf 6789194529629104635916) (lf 35737953509409) (lf 35737953509409)) (lf 129757943210148) (lf 3342687))) (node (node (node (lf 13221666949) (lf 1080969471201902603) (lf 13221666949) (lf 13221666949)) (node (lf 7046897713) (lf 105561169920064) (lf 7046897713) (lf 7046897713)) (node (lf 113813212455107) (lf 8191120070829955956772) (lf 113813212455107) (lf 113813212455107)) (lf 62129454063665)) (node (node (lf 14026940557) (lf 954848888547246108) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 112158239801420) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 8560181064089500958776) (lf 62127843418185) (lf 62127843418185)) (lf 3277079)) (node (node (lf 32437673631771) (lf 954857687056285740) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023605) (lf 1080989262411513956) (lf 66524816023605) (lf 66524816023605)) (lf 1558295504352788506) (lf 3211591)) (node (node (lf 8191210140627843104918) (lf 102261024309302) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 8560262104693537964044) (lf 1597507) (lf 1597507)) (lf 57731273498697) (lf 3391851))) (node (node (node (lf 42334217805837) (lf 116556286296075) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167055019) (lf 105559559422016) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 8560289139485441769508) (lf 44535388921869) (lf 44535388921869)) (lf 679987)) (node (node (lf 29139004465171) (lf 981870488727535644) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 116556286312532) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 8781560015069509140550) (lf 6107603027) (lf 6107603027)) (lf 3244321)) (node (node (lf 8043618171440365453450) (lf 864790088797044788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466222637210) (lf 7231790286609372577804) (lf 104466222637210) (lf 104466222637210)) (lf 1826911) (lf 3490125)) (node (node (lf 1335331) (lf 112158239719478) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 6789140491931134230550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16108036324) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 94564442800139) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 128650914381878) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 8560117997202043240474) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177933)) (node (node (lf 139271) (lf 7084324429206577840156) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 954875276826345544) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 7453376409769309945894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 794689)) (node (node (lf 117110136283269) (lf 810742497772208172) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869924) (lf 6845890646) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 990910679573102740) (lf 3309873)) (node (node (lf 121506840682637) (lf 1053941275965325364) (lf 121506840682637) (lf 121506840682637)) (node (lf 96111964126363120197550110) (lf 6272640659568023879692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1876069) (lf 3211609))) (node (node (node (lf 2483134469) (lf 8053506059) (lf 2483134469) (lf 2483134469)) (node (lf 1368226) (lf 1080966172667281466) (lf 1368226) (lf 1368226)) (node (lf 57729796874309) (lf 6789149506826970382372) (lf 57729796874309) (lf 57729796874309)) (lf 16175194347)) (node (node (lf 1695919) (lf 837755299040804892) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 128649974775880) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 7305739412282139934768) (lf 14027448523) (lf 14027448523)) (lf 3244303)) (node (node (lf 1319061) (lf 8633941012189639344172) (lf 1319061) (lf 1319061)) (node (lf 34638307581975) (lf 1053962167626055770) (lf 34638307581975) (lf 34638307581975)) (lf 53332287332425) (lf 3522875)) (node (node (lf 6375596055) (lf 1026919677798645812) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421857) (lf 7453313345080875483148) (lf 106115691421857) (lf 106115691421857)) (lf 61029942616103) (lf 3375461))) (node (node (node (lf 581639) (lf 6443040779) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 918839883945574464) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 7010591500505180471332) (lf 129206375243971) (lf 129206375243971)) (lf 132507192074417)) (node (node (lf 11879587985) (lf 8633995046589074866204) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 1053954470105055308) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 8560262128882793775160) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195163)) (node (node (lf 85232590957989897410068490) (lf 981879284820557868) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12886417588) (lf 128650914381926) (lf 12886417588) (lf 12886417588)) (lf 122610245001371) (lf 3342663)) (node (node (lf 10625612834976808796176) (lf 105558888153142) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 6125039689778361270292) (lf 13356277955) (lf 13356277955)) (lf 8121032807) (lf 3539307))) (node (node (node (lf 81000834017453136398098442) (lf 125351037239307) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633913991695816810634) (lf 981890278326222912) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920104460) (lf 6789194543922755797030) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8120901689)) (node (node (lf 10182981046450943836164) (lf 1080949679992864796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607889) (lf 116555078434900) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107586579) (lf 8191327255104513048646) (lf 6107586579) (lf 6107586579)) (lf 3227943)) (node (node (lf 18143888236557) (lf 98962489393204) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 7969660049559096819724) (lf 12953559227) (lf 12953559227)) (lf 12913153249393488019486) (lf 3244369)) (node (node (lf 11208532131) (lf 1053958868151468086) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 6789149499130388987926) (lf 117111747289283) (lf 117111747289283)) (lf 1630363545429098538) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 94566053412875) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 864793391090106426) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 8560027928508030550048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906480301)) (node (node (lf 647199) (lf 774704905868115996) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 116554675683400) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 8560199068592405823526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3260675)) (node (node (lf 10256777031044682629126) (lf 94563771793452) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103916265447589) (lf 125352379449430) (lf 103916265447589) (lf 103916265447589)) (lf 48934106488855) (lf 3473717)) (node (node (lf 8117414157133615939724) (lf 918833288083767348) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575611) (lf 7453232280287582666764) (lf 12953575611) (lf 12953575611)) (lf 1603338648727339076) (lf 3359067))) (node (node (node (lf 1155205) (lf 102263910301754) (lf 1155205) (lf 1155205)) (node (lf 3825524773) (lf 1053944575440011322) (lf 3825524773) (lf 3825524773)) (node (lf 1663051) (lf 7969741127546529169444) (lf 1663051) (lf 1663051)) (lf 16175194287)) (node (node (lf 3288473613) (lf 864776896133988380) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 125352379449416) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 7305766438277950718008) (lf 13893198023) (lf 13893198023)) (lf 3178773)) (node (node (lf 1777813) (lf 918828888426643500) (lf 1777813) (lf 1777813)) (node (lf 1515577) (lf 1080989262411497568) (lf 1515577) (lf 1515577)) (lf 12691792317210438565960) (lf 3350935)) (node (node (lf 12819112095) (lf 98964100350004) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 7969876222341210996748) (lf 106115557171377) (lf 106115557171377)) (lf 13208364209916567371846) (lf 3506533))) (node (node (node (lf 221195) (lf 1026932871938015243) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 954868679890862144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 7969822192339821985828) (lf 129207314768067) (lf 129207314768067)) (lf 132506789224625)) (node (node (lf 1543675923) (lf 954848889352650780) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 1080976068271980620) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579089) (lf 7674737355146901635140) (lf 132505178579089) (lf 132505178579089)) (lf 3326235)) (node (node (lf 120407060603027) (lf 1080958476085887020) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 5682263784414951669772) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 122060489179290) (lf 3195211)) (node (node (lf 10805829789) (lf 1053947873035026486) (lf 10805829789) (lf 10805829789)) (node (lf 55531042021443) (lf 6789149498030877360148) (lf 55531042021443) (lf 55531042021443)) (lf 8121032805) (lf 3342703))) (node (node (node (lf 112710479126669) (lf 8053850123) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 105559962157120) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 7010591501604692099110) (lf 121510062301387) (lf 121510062301387)) (lf 1810621)) (node (node (lf 14295408787) (lf 1053928081826037788) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827497320592) (lf 8634103163766457532500) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972254741) (lf 8191327260602071187536) (lf 48933972254741) (lf 48933972254741)) (lf 3457321)) (node (node (lf 1279039888305635340) (lf 837768494790950964) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559221) (lf 7453160222693544607756) (lf 12953559221) (lf 12953559221)) (lf 122610177917086) (lf 3375445)) (node (node (lf 1351717) (lf 8053768246) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 8560117995003019984918) (lf 125907840311429) (lf 125907840311429)) (lf 130307900137643) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 1080949679992307723) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 6845890614) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 6272631660065350516762) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 129758144315562)) (node (node (lf 112711552966797) (lf 125352379449355) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 8634103152771341254720) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871693) (lf 7969822193439333613606) (lf 130305886871693) (lf 130305886871693)) (lf 16040845503)) (node (node (lf 12147990677) (lf 6862999537914772619308) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 116556286443604) (lf 3557187619) (lf 3557187619)) (lf 121510599237829) (lf 3375405)) (node (node (lf 121506840682651) (lf 864790091347263540) (lf 121506840682651) (lf 121506840682651)) (node (lf 12684992669) (lf 7969687071156861091852) (lf 12684992669) (lf 12684992669)) (lf 6510338081) (lf 3539285))) (node (node (node (lf 1335435) (lf 1026919677798285323) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 954865382027067450) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 8560118000500578123808) (lf 44535120453701) (lf 44535120453701)) (lf 62129856897071)) (node (node (lf 1433745) (lf 810733702887145500) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 6845808712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 8560289140584953397286) (lf 7449747535) (lf 7449747535)) (lf 3195149)) (node (node (lf 1237141) (lf 8855274919476792344620) (lf 1237141) (lf 1237141)) (node (lf 101167217803412) (lf 1026940568519573594) (lf 101167217803412) (lf 101167217803412)) (lf 1777753) (lf 3424567)) (node (node (lf 2214846487) (lf 8855392017465150701620) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 7305676342096147333132) (lf 864796144299262110) (lf 864796144299262110)) (lf 128108474179749) (lf 3539291))) (node (node (node (lf 11074117765) (lf 102263910498362) (lf 11074117765) (lf 11074117765)) (node (lf 3825606693) (lf 105559961960512) (lf 3825606693) (lf 3825606693)) (node (lf 99740291179273090748661770) (lf 7010528450110397169700) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584211025)) (node (node (lf 1187981) (lf 8855301932278463594524) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 8634031101774372962380) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 7674737348549831868472) (lf 16040845519) (lf 16040845519)) (lf 3162391)) (node (node (lf 1777849) (lf 8412670155297269645356) (lf 1777849) (lf 1777849)) (node (lf 66524816023607) (lf 1080992560946430048) (lf 66524816023607) (lf 66524816023607)) (lf 52232909840411) (lf 3260741)) (node (node (lf 12819095703) (lf 1053941276905127988) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 8781559983183671934988) (lf 869299194305052832) (lf 869299194305052832)) (lf 1908841) (lf 3457383))) (node (node (node (lf 1400971) (lf 116554675683339) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 8634031095177303195712) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 8560226089090658467876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 981870486714236956) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 1026937269984608340) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 131955422773392) (lf 8560226106682844512324) (lf 131955422773392) (lf 131955422773392)) (lf 3522845)) (node (node (lf 6862900449933387776138) (lf 1053936878858616876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399583387) (lf 6493920523659648335884) (lf 103916399583387) (lf 103916399583387)) (lf 14832803997) (lf 3391821)) (node (node (lf 106113677893777) (lf 6443040822) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412128261) (lf 7969714098252183502870) (lf 46734412128261) (lf 46734412128261)) (lf 16108036324) (lf 3473779)))) (node (node (node (node (lf 155659) (lf 837764092583575563) (lf 155659) (lf 155659)) (node (lf 6778429477) (lf 1080989262411497526) (lf 6778429477) (lf 6778429477)) (node (lf 56629748359235) (lf 7969759136447480545306) (lf 56629748359235) (lf 56629748359235)) (lf 15906726093)) (node (node (lf 7527046286980976582794) (lf 128652189565034) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 8855491103254022799424) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 7305766428382346068006) (lf 121509793800333) (lf 121509793800333)) (lf 991297)) (node (node (lf 14295670933) (lf 810742496698466348) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 1080983764853276758) (lf 1482805) (lf 1482805)) (lf 120960776315028) (lf 3506477)) (node (node (lf 103914386186381) (lf 98961818452020) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356211759) (lf 6125057699778824273932) (lf 35738356211759) (lf 35738356211759)) (lf 6913040483) (lf 3473751))) (node (node (node (lf 1597603) (lf 98964099989515) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1026922976333529146) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 8560262115688654241824) (lf 57729796874311) (lf 57729796874311)) (lf 13503521126143666798638)) (node (node (lf 1695883) (lf 85768349859868) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 119854821228616) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7674755355251759988778) (lf 6375989319) (lf 6375989319)) (lf 3326221)) (node (node (lf 1515671) (lf 864785692227010604) (lf 1515671) (lf 1515671)) (node (lf 34638441930791) (lf 119854821277786) (lf 34638441930791) (lf 34638441930791)) (lf 53332287348809) (lf 3440955)) (node (node (lf 4228112411) (lf 981883681256456244) (lf 4228112411) (lf 4228112411)) (node (lf 4362543137) (lf 7453277316283856453644) (lf 4362543137) (lf 4362543137)) (lf 129757741613220) (lf 3408225))) (node (node (node (lf 13221798021) (lf 105561169854475) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786848202788) (lf 7822338327135587500096) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 120410416455883) (lf 8560054952304818077732) (lf 120410416455883) (lf 120410416455883)) (lf 7583965233)) (node (node (lf 1319057) (lf 85768350007324) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 981896877006602316) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 8781541992974418231352) (lf 62128917192781) (lf 62128917192781)) (lf 3293463)) (node (node (lf 50031738724379) (lf 94564443144236) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 125352379465828) (lf 8120639541) (lf 8120639541)) (lf 122610379350219) (lf 3227975)) (node (node (lf 1318945) (lf 102262634922038) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 6125012668180596998164) (lf 4765294659) (lf 4765294659)) (lf 7047274597) (lf 3441003))) (node (node (node (lf 80999653353768227677749252) (lf 8053768203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 105559962075200) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 6789167522324991524902) (lf 42336231399437) (lf 42336231399437)) (lf 203416228479026)) (node (node (lf 29139004465157) (lf 1026906483659112476) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766673) (lf 981901273442500692) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 7969930297422576746566) (lf 6107619411) (lf 6107619411)) (lf 3277089)) (node (node (lf 8043618172539877081226) (lf 98960878780468) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 7305577262904345001996) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332690034775) (lf 3539277)) (node (node (lf 2885984291) (lf 116554004594742) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 7010501420816051503126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925227) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 1026915279751708683) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 131949449314358) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 8560172040397571784730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177901)) (node (node (lf 253969) (lf 7822194192156302082076) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 112156629106760) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 7674737338654227218470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3162371)) (node (node (lf 7822230220957683957892) (lf 8633886968994110799916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112869908) (lf 128649974775894) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 48934106587159) (lf 3375413)) (node (node (lf 6936696433977169445004) (lf 98964100153396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732417495893935505438) (lf 6494001588452941152268) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 57731139264581) (lf 3227993))) (node (node (node (lf 4630618117) (lf 9329115190) (lf 4630618117) (lf 4630618117)) (node (lf 1425575) (lf 102262635233338) (lf 1425575) (lf 1425575)) (node (lf 57730333745221) (lf 7010510435711887654948) (lf 57730333745221) (lf 57730333745221)) (lf 132507192090831)) (node (node (lf 927837191354318986) (lf 837755300651417628) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449485359) (lf 131948912312392) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 7969822198936891752496) (lf 14027448519) (lf 14027448519)) (lf 3260687)) (node (node (lf 12416458901) (lf 864785694508711980) (lf 12416458901) (lf 12416458901)) (node (lf 11437260579666835947558) (lf 1080983765390327898) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 66526963769429) (lf 3244351)) (node (node (lf 6375858207) (lf 98962892390452) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 7674674273965792755724) (lf 106115691389105) (lf 106115691389105)) (lf 57731273252903) (lf 3391845))) (node (node (node (lf 1187973) (lf 128649974579211) (lf 1187973) (lf 1187973)) (node (lf 58826892337187) (lf 8633995066380284166208) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314784459) (lf 7231952429390097743908) (lf 129207314784459) (lf 129207314784459)) (lf 132507191877809)) (node (node (lf 14027071633) (lf 918820093944234012) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 1080976068271931468) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 8560289150480558047288) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244315)) (node (node (lf 102815008792731) (lf 1026915279752134700) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 131949449314406) (lf 1531963) (lf 1531963)) (lf 122060556427466) (lf 3408201)) (node (node (lf 10625756950164884652048) (lf 105559559241782) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 6789122476433113088020) (lf 13624713411) (lf 13624713411)) (lf 7047274569) (lf 3260783))) (node (node (node (lf 81000834017453136196747268) (lf 6845890571) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633913990596238000266) (lf 8855419045659984740416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495237412451287052) (lf 7305703377987562766374) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1693419987324829752)) (node (node (lf 10182981059645083369476) (lf 85769960816668) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 864788446912544912) (lf 1053958868151566420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 8560262136579375169606) (lf 1744981) (lf 1744981)) (lf 3260711)) (node (node (lf 15944730714125) (lf 1026919677798301748) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 8191020978444014092300) (lf 12685107381) (lf 12685107381)) (lf 12913148743045081579550) (lf 3260753)) (node (node (lf 11476967587) (lf 116556286296118) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 8560036930209727168534) (lf 125907840311491) (lf 125907840311491)) (lf 1630363545428901930) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 94567329103916) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 954865381221662778) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13826056386) (lf 6789149504627947126816) (lf 13826056386) (lf 13826056386)) (lf 8855504637150434525356)) (node (node (lf 647215) (lf 7084360458003596869660) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 1026937269984591944) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 8781559997477323096102) (lf 1695823) (lf 1695823)) (lf 3285391)) (node (node (lf 10256777044238822162438) (lf 94564442882092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973625493) (lf 131948912361558) (lf 101716973625493) (lf 101716973625493)) (lf 47834326425623) (lf 3506485)) (node (node (lf 8117414155484147122316) (lf 954862082821095476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 8191102043237306908684) (lf 12953575599) (lf 12953575599)) (lf 1603338648727339044) (lf 3391835))) (node (node (node (lf 1220741) (lf 1026922976333217803) (lf 1220741) (lf 1220741)) (node (lf 7046750245) (lf 1080966173204283450) (lf 7046750245) (lf 7046750245)) (node (lf 58829174317131) (lf 8191102056431446442020) (lf 58829174317131) (lf 58829174317131)) (lf 16040943823)) (node (node (lf 5435957261) (lf 864776896805077020) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 131948912361544) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 8560145035292481929272) (lf 14966972619) (lf 14966972619)) (lf 3195157)) (node (node (lf 14564139157) (lf 918828890037256236) (lf 14564139157) (lf 14564139157)) (node (lf 35737953558581) (lf 125352379449440) (lf 35737953558581) (lf 35737953558581)) (lf 12691900403601495457864) (lf 3547567)) (node (node (lf 14966595743) (lf 8634103146174271488052) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 8560172032700990390284) (lf 106115557105825) (lf 106115557105825)) (lf 13208364209916567371814) (lf 3539301))) (node (node (node (lf 352267) (lf 1053954470104891403) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 8043735284817523802176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 8191183121224739258404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1085498367919587536)) (node (node (lf 1812111379) (lf 8412670146501176623132) (lf 1812111379) (lf 1812111379)) (node (lf 4362477613) (lf 112158239932492) (lf 4362477613) (lf 4362477613)) (node (lf 131955422773452) (lf 7969885260326791331908) (lf 131955422773452) (lf 131955422773452)) (lf 3375389)) (node (node (lf 120409073885339) (lf 94566053838892) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 5903624713299868942348) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14832853205) (lf 3244363)) (node (node (lf 106113677910173) (lf 1080969471201902646) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412161093) (lf 8560036929110215540756) (lf 46734412161093) (lf 46734412161093)) (lf 7047258185) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 9329115232) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 1053947873035288640) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 7231952430489609371686) (lf 114912724082829) (lf 114912724082829)) (lf 15839494332)) (node (node (lf 99516339626131) (lf 85769960865820) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475564880016) (lf 8855464092651374805076) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1531272257522516036) (lf 8560262142076933308496) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162411)) (node (node (lf 1279038238836817932) (lf 7527136372163099492404) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559213) (lf 6125012663782550487052) (lf 12953559213) (lf 12953559213)) (lf 53332690018385) (lf 3391829)) (node (node (lf 3020202019) (lf 119853210615862) (lf 3020202019) (lf 3020202019)) (node (lf 125908377182341) (lf 8560145016600784257046) (lf 125908377182341) (lf 125908377182341)) (lf 131407411765419) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 85769960259595) (lf 548869) (lf 548869)) (node (lf 3557138469) (lf 128649974775862) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172895966150788) (lf 6789149501329412243482) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130857655943338)) (node (node (lf 6346382602072256233604) (lf 8053899275) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 1026926276210622528) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121510062301381) (lf 8191183122324250886182) (lf 121510062301381) (lf 121510062301381)) (lf 15973728446)) (node (node (lf 14295474325) (lf 7084360466799689891884) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 1053958869091172436) (lf 3557187603) (lf 3557187603)) (lf 119311307415701) (lf 3391789)) (node (node (lf 86322065875085) (lf 8633941016587685855284) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084401006900703232156) (lf 6125039685380314759180) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287299617) (lf 3359063))) (node (node (node (lf 1597579) (lf 1053941275965161483) (lf 1597579) (lf 1597579)) (node (lf 1026919682631049348) (lf 954865383637680186) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 8560172043696106668064) (lf 48933166964805) (lf 48933166964805)) (lf 61030076833871)) (node (node (lf 1695889) (lf 837755296490635292) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 128649974693960) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 8781695105466144456742) (lf 5302214727) (lf 5302214727)) (lf 3244301)) (node (node (lf 1319063) (lf 837764096744439852) (lf 1319063) (lf 1319063)) (node (lf 103366241058964) (lf 119853613318234) (lf 103366241058964) (lf 103366241058964)) (lf 53332287348821) (lf 3522871)) (node (node (lf 4228128799) (lf 954862085102796852) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 7453250294686092181516) (lf 1581121) (lf 1581121)) (lf 130307497435301) (lf 3277151))) (node (node (node (lf 13221601413) (lf 105559559241739) (lf 13221601413) (lf 13221601413)) (node (lf 7046832165) (lf 1053947873035092032) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385855918090) (lf 7453250307880231714852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584210993)) (node (node (lf 10805715085) (lf 864776898415689756) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 954875279242330188) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 7969885253729721565240) (lf 1712209) (lf 1712209)) (lf 3211543)) (node (node (lf 972878685320429716) (lf 954857685848326188) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 8120639543) (lf 128650914381920) (lf 8120639543) (lf 8120639543)) (lf 1558297154224275530) (lf 3342661)) (node (node (lf 14966579351) (lf 1080962874669400116) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 7969930265536739541004) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129454243941) (lf 3539303))) (node (node (node (lf 1663115) (lf 116557561462868) (lf 1663115) (lf 1663115)) (node (lf 129205167038635) (lf 8855392024062220468288) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 8191327236412815376420) (lf 1679437) (lf 1679437)) (lf 811091)) (node (node (lf 84672462880915) (lf 85768350122012) (lf 84672462880915) (lf 84672462880915)) (node (lf 106114751783085) (lf 1053958868151484500) (lf 106114751783085) (lf 106114751783085)) (node (lf 131955422757008) (lf 8560262135479863541828) (lf 131955422757008) (lf 131955422757008)) (lf 3178785)) (node (node (lf 8043492070650799079562) (lf 1080958476622889004) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 6789068428839538032652) (lf 105015911211163) (lf 105015911211163)) (lf 14832738461) (lf 3440973)) (node (node (lf 12953329809) (lf 8053653558) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021381) (lf 6125057705276382412822) (lf 55531042021381) (lf 55531042021381)) (lf 1908964) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 94562832187403) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 125352379449398) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 7010591495007622332442) (lf 47834058006599) (lf 47834058006599)) (lf 15906726061)) (node (node (lf 7527046286980775231620) (lf 131949449314311) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 1053947873974894656) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 8560145025396877279270) (lf 130305886822541) (lf 130305886822541)) (lf 925793)) (node (node (lf 99516339626117) (lf 8043591158634331406380) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 119854821228630) (lf 29140480991253) (lf 29140480991253)) (lf 118761551593620) (lf 3522861)) (node (node (lf 121506572230797) (lf 98962489540660) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576148527) (lf 6272631652368769122316) (lf 34638576148527) (lf 34638576148527)) (lf 7181475939) (lf 3490135))) (node (node (node (lf 873787397950750852) (lf 98965375615028) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11678310562) (lf 102261427273786) (lf 11678310562) (lf 11678310562)) (node (lf 57730333745223) (lf 6272640672762163413028) (lf 57730333745223) (lf 57730333745223)) (lf 13503521126143398363182)) (node (node (lf 1433759) (lf 1053928081825644572) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 125351037239368) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8191264189316566958122) (lf 7449731143) (lf 7449731143)) (lf 3162383)) (node (node (lf 1777815) (lf 864785692898099244) (lf 1777815) (lf 1777815)) (node (lf 34638441930775) (lf 1026940569861783642) (lf 34638441930775) (lf 34638441930775)) (lf 66526963769431) (lf 3473723)) (node (node (lf 6375596059) (lf 8855419039062914973748) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 7231952416195958210572) (lf 106115691421881) (lf 106115691421881)) (lf 1062977070777794724) (lf 3490145))) (node (node (node (lf 188423) (lf 105562445381696) (lf 188423) (lf 188423)) (node (lf 1333122668064718884) (lf 918839883542921280) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 129206509478091) (lf 6789194542823244169252) (lf 129206509478091) (lf 129206509478091)) (lf 132507192107185)) (node (node (lf 1450129) (lf 1026906483658915868) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 1026932871938179148) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 7674755362948341383224) (lf 62128917192777) (lf 62128917192777)) (lf 3326231)) (node (node (lf 85231410240267290920763402) (lf 94566053756972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120705081) (lf 1053967665184194660) (lf 8120705081) (lf 8120705081)) (lf 122610379350171) (lf 3260743)) (node (node (lf 53328528777233) (lf 918839882200645686) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033730115) (lf 6789095454835348815892) (lf 5033730115) (lf 5033730115)) (lf 7584161895) (lf 3457387))) (node (node (node (lf 81000833945388945089052676) (lf 119854821228555) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 1053947873035206720) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 7969759143044550311974) (lf 44535388872717) (lf 44535388872717)) (lf 8121032793)) (node (node (lf 46732801187861) (lf 85768752857116) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 981901275053113428) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151171) (lf 8560226107782356140102) (lf 5839151171) (lf 5839151171)) (lf 3326241)) (node (node (lf 1286173) (lf 98961818304564) (lf 1286173) (lf 1286173)) (node (lf 103366643761306) (lf 7453151215494289850380) (lf 103366643761306) (lf 103366643761306)) (lf 105784551419033653416149022) (lf 3178833)) (node (node (lf 2886000675) (lf 116554675683382) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943859833552900) (lf 7231862349700968775702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 61030076604459) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 1053936877918584843) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 864793389479493690) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 8560262112390119358490) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676941)) (node (node (lf 647185) (lf 774704904257503260) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 112158239719496) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 7969885243834116915238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3187075)) (node (node (lf 47832446984211) (lf 8855247897879028072492) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387137825643986964) (lf 131948912312406) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 52232775721031) (lf 3391797)) (node (node (lf 8117288054694580748428) (lf 918833286473154612) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732417495893667069982) (lf 6789149493632830849036) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 55531981545509) (lf 3277145))) (node (node (node (lf 2483200005) (lf 102261024309255) (lf 2483200005) (lf 2483200005)) (node (lf 11678310562) (lf 1026922977675739194) (lf 11678310562) (lf 11678310562)) (node (lf 57730333810761) (lf 7231871364596804927524) (lf 57730333810761) (lf 57730333810761)) (lf 132507192090799)) (node (node (lf 1187857) (lf 7527136358968959959068) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8053850184) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 8560118009296671146032) (lf 14966989007) (lf 14966989007)) (lf 3293455)) (node (node (lf 14563942549) (lf 94564443029548) (lf 14563942549) (lf 14563942549)) (node (lf 11437260579666835947542) (lf 125351171489888) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 66526426865737) (lf 3277119)) (node (node (lf 10805829787) (lf 1053941275965521972) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 8560117989505461846028) (lf 106115691389089) (lf 106115691389089)) (lf 61029808365639) (lf 3424613))) (node (node (node (lf 1179780) (lf 131948912115723) (lf 1179780) (lf 1179780)) (node (lf 58827831877675) (lf 8855355995265201438784) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509461699) (lf 7305739405685070168100) (lf 129206509461699) (lf 129206509461699)) (lf 132507057856721)) (node (node (lf 14027202705) (lf 954848888681562140) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 112158239883340) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 8781695115361749106744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3277083)) (node (node (lf 120407194837147) (lf 94564845879340) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 1080992561483350122) (lf 34638576050203) (lf 34638576050203)) (lf 122060556427418) (lf 3490121)) (node (node (lf 87046201075363972919820304) (lf 1026926274868150326) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 7969714097152671875092) (lf 13624729795) (lf 13624729795)) (lf 7584161893) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 128649974775819) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 981890279936835648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495239061920055308) (lf 7453277330577507614758) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1941725)) (node (node (lf 10537312403) (lf 8634103132980131954716) (lf 10537312403) (lf 10537312403)) (node (lf 1080969475564880044) (lf 1080980466318442580) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48933972369477) (lf 8191291228506517274698) (lf 48933972369477) (lf 48933972369477)) (lf 3309863)) (node (node (lf 18143888187405) (lf 98964100005940) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 8559955859918876213260) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 3293521)) (node (node (lf 11476983971) (lf 6443155510) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 7010591492808599076886) (lf 125908377182403) (lf 125908377182403)) (lf 1630361895557480490) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 98959670804491) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 102261024423994) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13826056386) (lf 8560036935707285307424) (lf 13826056386) (lf 13826056386)) (lf 1957999)) (node (node (lf 81605370723245044590002182) (lf 7822230220953321111580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 1053958868151468104) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 8560226090190170095654) (lf 5436465227) (lf 5436465227)) (lf 3318163)) (node (node (lf 10256777044239291965446) (lf 94566053494828) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103915996881045) (lf 8053899350) (lf 103915996881045) (lf 103915996881045)) (lf 52232641372183) (lf 3522869)) (node (node (lf 8117414157133615890572) (lf 954862083492184116) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575583) (lf 8560036924712169029644) (lf 12953575583) (lf 12953575583)) (lf 1603336999258325028) (lf 3440987))) (node (node (node (lf 1351813) (lf 1053944576715079738) (lf 1351813) (lf 1351813)) (node (lf 3825606695) (lf 954868679756546112) (lf 3825606695) (lf 3825606695)) (node (lf 58829040083011) (lf 8560036937906308562980) (lf 58829040083011) (lf 58829040083011)) (lf 16040943791)) (node (node (lf 3288604689) (lf 8412580074508629049372) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 8053899336) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 7305793459875714990136) (lf 16040714443) (lf 16040714443)) (lf 3227925)) (node (node (lf 1515681) (lf 954857684774584364) (lf 1515681) (lf 1515681)) (node (lf 3825655861) (lf 128649974825056) (lf 3825655861) (lf 3825655861)) (lf 12691900407449987481672) (lf 3178821)) (node (node (lf 10671579287) (lf 1026919679140855860) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 7453376395475658784780) (lf 106115288670369) (lf 106115288670369)) (lf 13208337187768711561254) (lf 3359079))) (node (node (node (lf 614411) (lf 1080976068271767563) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 954868680561950784) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 8560118002699601379364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1085498367919587504)) (node (node (lf 1812127763) (lf 954848889755303964) (lf 1812127763) (lf 1812127763)) (node (lf 3288702993) (lf 1053954471044661324) (lf 3288702993) (lf 3288702993)) (node (lf 114912791199888) (lf 8560181070686570725444) (lf 114912791199888) (lf 114912791199888)) (lf 3440925)) (node (node (lf 102815008776339) (lf 8855464070661142249516) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414162721943142426) (lf 6051198665889813790732) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14832853197) (lf 3260747)) (node (node (lf 12953329823) (lf 105561169854518) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 8781397857995132813332) (lf 55530505183301) (lf 55530505183301)) (lf 8121098345) (lf 3359091))) (node (node (node (lf 95118293049477) (lf 1053967664244621323) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1080969471202164800) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 7305739406784581795878) (lf 121509793849541) (lf 121509793849541)) (lf 1958111)) (node (node (lf 117108525670547) (lf 1053928082765594652) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564863632) (lf 1026937271326900308) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1531272257522515988) (lf 8781695128555888640080) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195179)) (node (node (lf 1279039888305586188) (lf 7822284277342989189172) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559197) (lf 6272586616372495335436) (lf 12953559197) (lf 12953559197)) (lf 53332690018337) (lf 3424597)) (node (node (lf 3557072931) (lf 1080983764853276726) (lf 3557072931) (lf 3557072931)) (node (lf 1026937276964839618) (lf 6125039693076896153626) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130857723322570) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p30217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7a387c73d0e1d1b9639e86e48f5f1ec43d747a38f621e8a3c7c7b10f1d1e0e3d887828ed71ec43b547578f621d5a371c7b10dc51f3e3ee87ce8f8b1f743e247698fba1da23dcc7dd0f711a6e400869a8f9320043e447bf90021efa39dc73b0fb51eae39d87aa8f331cec3cc47798e761de23a3c73b0e8d1ea63d487d88f4f1f5c3d347978fae1e5a376c7d70dd91a663fe86988e831ff43a0466d8fd219b23f2c7e70cd91f7e3f2866c8d371f7c33640198d36006234cc69900311a5634a80189c5f0d5c0d682b9072538b61668633073609da711c1a31c45360e1ba8d829abb01946ae4d5f80ca357a148c065052134b606a8d2c88bb019c22e408f80c2023a045c0610115117e033845e88c7019c231427780ca09da137c06504dd09c6032827084e70194139427580ca09d2044c0610111021e0308086811b0184046416780c6059a0b2c06302c905ae031816a883b0f5c20e4e2b807e34a2714c0d11b5d389e14e867c9c4b0b546e54e2380b603740b8814e9c43183433e4e1f850a387638d870b8fba1c2a70dc37d0545065e30b867c832b065c33d81949b8300ec06280568e6b1b2439a47618c661a1a39cc7a90e711b4639d87608d5f1fec3684697817e017c6e085870d2e1aba70cc0630386384270bc69103b138560f982208dff1bfc12e4d1180ca344235ac03b00ad027e35a809e9b83127c6e04e13803e015a708c0d71c1f12dc05a4e0d9b6a01c2360c7d70d81382e32484d29c130ea40e94e0780ba370a702c6d30e95380e1e88df09c03035c6ff475b8ffa1d6a6ffc065058602d2230c06708c137f617880b49bf716042b84713813e1c4c08d446580ce11926fcc2c5016937de3b784d29beb36d40364df389b602d235cc6b9013d37c62f784489bc7160c6f14def8d5e027a3f0c7ff0fc219b26f6c65b05f937ae2c184d68e6f1f5c39b4d99813e36640ec4de98d921b526d2c019013e369434c47018f521c026d4c0651b511d0e3f587429a4f194c69347538e761d4a6f3c65305f936366c68dcc9b6b36d404f4de583ea0872358c6b1013d369e1ab809f1b4e053a692c09f1a4a13426f1c09f09ae349669286ae9bc30b2432e425986ae09626efc4ed0ada15226eec05d04b11c5e3ff87168e571ffc3954ddb8d921baa6ecc7790e761ab2355c7010f521aaa6ebc8c30d1a23fa6ddc06101920a5c6dd4dd5858a08ba6e9c71b0df71f7437d479d8ffe1e723f8c7f30fe11ade35b809e8efb1ffc3be4dd186060c526e7c30306b9373618183129b9712e405a4db3818a36ca6e4c14d1b7f0c0c6df46ff813e369437f46fd8ff61bf26e3c1ef0b7208b2379c7eb0de537160b881d29b87013c04f871302413706061809e9b7f0c4c6c2835c8e53200439447178e2e0c4a352c7fd0d4936f62ce8d9b8cda366c3d94dbb808a021a6dcc7fd0dfd36de0d18173013e01bc6dac6af0ff61a8a6d9c0610076021a359c6b3013d1d363f5874c9b630f4428f841a8d3b013c34e4daf807e015a34fc69f013d046602781189b5b019c25980b49b571c4c04f469d8d3a027a364c7eb0d911c4e36487eb0d651a7634e86b48d3f1adc172869f0e251b163fd86c48daf1f5c36b46cb83c60f2234ec69d0d960462369c7fd0da536a60fa82768e931fec3a44da78da636963fe86b08d2f1a5c6d1c6e703a936666cc86e682d3018c0b44da181460bd26cfc6cb0fae1bd26cec6e90d7b1ff435e4d9b90021f7a113c065044d34f60338d3c8def1a7c37b47cb8ffe1f2a113c2cd04e5087e10f801f044d05b603180e502d936663fd86ae9b2f0b44118c1f304613656010802d0439364e0208d1e9b23033c17c472780c605b2350c6a10e4d36166c287289b1f05340bc4d8d8fde362e3ff87169b1303540f44d8788221482390c8010e41361640087149b0704341914d8189d613fa6bfc3011afb08ac19a47e38fc619b26bdc4db0cc135e636f877f8fe61dfa3cdc79b10021b726bbc54906ba35d63d187b10e6135ce3bd8d7190021e6a6b7c0d305e935b60a6835e9ad715246b4c66d0f3e1fcc3f14d678a421dec3c3c8010f0d1c663f987189acb0bcc17580b49ac713b42a44d6186fe19f26afc2cd04dd3576165827089e713ac27983e900321cfc3fd869489cf18342af84550921137626e80a709cd356e2948d5989d213f26abc01d005610026aac36b06de354e03281f5059a09c2148c1f5052209ba6a8c39b06d5348e1eb8d229a9f019c25d83d708c935361bb836e9a97028c053857a9a930df433e4d47800e000c00084a10856146c209811b1a8b1d3c6a1c7d70d9535061ba83209a7f02b4017441d8976107269ec4bd08c934ee4b38377147934e626280b49a6f12dc69ac1bd0af534ce24f84d49a6324d41bb8a1a9a5f0e6c51a4d2d896e1392695c0af03d134a606780569a4f034c1df82fc9a4b1fec3b74d2380ce12ec22e4d1d80ce0f5468e4d2187a6107a68fc0d100ad347623c84b308b9346e25a841c9a33086c109802e9a2f159c68ac3850cf9344e2b3867c9a230b3c1394d0f8fde1ed63ff87b49a1b11042a54ae995d22bdc2958b1695d314bc29a8ae89a170c241c5835a846f07dc16582369a1315b427685469a0714b42648d0294832904297853114852906520853914d5278e68389e30a7227da683c52f0a622792682c4cb099e2b5a681c4110871) (ReplayFast.packedGroup 6 0x1f3c2f84fa78f9e1e827d2c7c90e29165638a871f0d361fe42ca86749ad70c240a68d6a9f4715243cdc79b02f53e861b9867c9f3f0f847cec58f0b353e6e1ef85d90b353e6622a84989f2f172c2c6859b08e23e563b587ba9f2709843004f918b1e1ecc3e485f09f1f18842c885f09f1b011c0474f8b98da32042f78c8a9f130d1c1158c889f0f163c7c2c59d1dcf3b9c3de4f8380c2019430c8217055130d61978c349f031e1c2914c3786123dda190c37b06412fbe62a8bef066230da7bfc2090b4139963048e649efb0f8c7bdc7e51ef31e0c27e4f778f061f927bac6110cf92f562208d08979f2f545e7817316cd3d267a4871c9ee716747b8c7b90e353dbe1be806100ca0bbc7aa4e6786020c52050c0a11ccd3db61048c458b1e1672617c4410be12fa66228be9066630ba7b5c5d70b393da622085469ecf019c0318f658aba15627b1c20704ae311e2208c469ec3163c12b8f5f888217da7aec4ff062a3d6e38f87849eb313b46864f578152008c0914f558c2a0a9a7a9c25706be17cc3e7872e9ea31ee42cd4f4f84123bfa638c22b18e102ae05580a105f1303612b8c0c9ccb019c0328e649e9b1cac3914f4b9c560f227a4c78309fd212634588489e8f0dfc43ec1e30785213e427869310f93d163198660971705d45c54f4383ee08ba7a0c04701153cfe33385209e7b1ca41ad44e381ae138a79dc0d3077e0bd279cc4ab07a216e420d4f3781be1c4a79ac05f09521d62799c0c9051a022a798c0d31e5f06ec05a4f2d81a63cae0de80b49e53130c2114f27858609c417c86090bfd3c9616182891e4707d41374f2183760b1c1dc83a486b30d643f04f1f8b1e167a78ec46b08d22daa78dc77f0f9937762a284428d5709f403686ab1bb93c662f784449e2f0b1c1d24e038072380a78ac065059a02d2789cd4f1a463c4630686009e1f15840ce4f0d81b6037c5ad4713809e1c4a6f4c1ab029e37a408d4f0b80fa0a9a13dc2af03da09ec12d4f098166029c709ce13045d3c1e0df80e5024536ae0d28dab023d3c160e08367059a0e92781c29b05ff032404542f785fe029417b4f018ace02140cf4eff8b1a167277ec4e90a4e13fa77dc7bf0f653be63da859c9b7b16346de4ef7820a0c8a77ac10d1de70d441914ef181c60592777c6090cf93bb610382849dd71ec43e64ecb8c221992204cecb08e90ffe1ff802108113ba6065808a9dcf1c7c1894ee58aba1432771c77d0f6a166c33384fc9dc3085c1934edf86a20ca276ec15d03393b6e3bf85029db31f3c2fb4ed786f619f276ac37b06453b4e3e487049da30fe42d64ecf8efe1cb2766c5611d913b2e3e487629d9305742ab4dfd85d237f2763c3770cf93b1631d80b49d8704441934ec1820e1432443c70b0e5d21d644388749d7f03bc0be4ebd8e1e0a121b1c3630cf93aee17783c49d731ca436e4eb784ce180275ac26706d13ace3b487a09d630bbc3304eaf86060d7a756c2cf1d5707d41384ea980be01647524ea780be017474f48878d16221a752c4cd08e53a8e341836a9d4307440bd4e9f8b1e17da74ec6151a913a6e275854a9d33018406380b49d2f007410e4e958abe1562749c04701110e661ab83989d23013c28f87d71a8a0482747c17700d90e4e15983a9072537b616383b51bd93a3601d80889d170b2432a84b90c813a260df80e502c93a1e30d84989d0b153c2bd4e83865e0462740c0cf1cff010402b4e7d843e0e0c191821e9cf7182c3024e798cf2197273bc5650cf9369e02e82b91b4d1bfe02e82b906ae1bfa73ac48b03260222739c7c30f3e151a738c2c705e939be70e82809bdb035c6f64e6d89461d62735c3bb0cf939a630686049ccf006c02b4e658c66180a731c03d00ad0e5e39c83969cc30d5c1ca4e5f8166137a72ec357035a053a72dc2c70392384272cc1c91a71395e2c384d09cab0f342094e538c6a02d2728c6130cf9038607081229c9f01342004e25838a3892726c1d500de1a943744d3985aa34e2725c4c10845392635f86a69c8f18243024e4587a6390e260841e9c83119c26f4e3f86060d6a71ec46f00dd38ee34981d29c73161c0ea4e378236367c1164e35823638ce6a180189c6312d426f46578cae19f2713c02d0805376e2bf851903aa376c08d4e0d8a3e04826d1c7591b4537de3ac8df69c0713ec0794df18d8200626f7c355074937ae2b1867c9b8f130c6904db78d361c52152c3cd08290a861528679054136c63b784d08f1f1e3c3f248018d4219b23ffc60f054d1ff60c881930cf90a7e14f8e268ff71c8438a47f381aa137a3f5c4eb07ba13f23f4c0591c1913ce05c8db689e313c4279425980ba09623f3c4a31bd51f8e02f8df08fbb017c70147db896215d23ecc0531b8d1f5e2548db0829f016c0a7407180b201c203ac05900e9096e02e825a82a3016c0a8415380b6054a20bc053082d1056029841480db0164036444580be1112209c0530825106e029841a8833014c20c422d80a208b2090c04f0241046e027811a823b013c08e411f809e047a221c05f0885111e02f844680df0164037407380b201ca12ec05d04b9112602f84488f871fcc3f147b78fe61f0a3c5c7f30f151c963f987248f631fcc3db47658ffe1d92383c7ff0e0d1e563f587948d7f1fac35f47598ff637ba34ac7fb0d291cf63fd87588e671cf4399471f8e7a)) (q (ReplayFast.packedGroup 6 0x1442410c80b0bea21740c3881108ce016402e86111042029c413845f005a00844254829905202cc1388273005a3b24231482988c2117c0168ec904e92086410818700b2017440585f510ba184410f882890970894414c815171d208640585f510ba20442338057003e008413880b308bd061e40585f50ed6191c33c81871042217c06380c91052206443c883d0e5e2164349884110960e6c1e2482990be032c06380c90c8e208402f805900ba184443f8caf195a308c2c18813105221ca43fc0a51aba09c40fa8bac90bf191c410885e901b16140ea4187901617d43b586471022119c33b805b00ba222c05380cb08c2117c016802107aa155c4108827011e21940c3851110fe202c4088467011e1844112880c91172044233867700b6017442e8f41011a022c00f8021008a2154231845f016612cc1388865101a21fe40c8841107a0c0c397835e90cb19dc764480d9022016c02e8611101a20546028c4b1892060c60c858310e60f8c4324815841a081c40a480d80b6017c02c805d08ea302c3b1876d02ba1ca4387885910192176323882190422042323c81100be016402e864690b3016c02e8eae90ab010c2884827814a029c138802d08bd1dae2fa880b1022017c02c805d104e191e44586470c2221fc10782850e1a1dac23a83df10a9209e40585f510b2209c02e805f00b22e9c408882108ce031402c805d00be21745d3482790b2202c2fa88271022208402f80591aba2f14052827103ea2eb432c80c91786404411e8b90975b017c02c80c517592f1640588110bea20846ae8859104e184442f8bc5043e3a9a5e2c05900be357480886590c9e2f0c5e285b310e93a9e02c805f175b2e448088239175921de26282cf0169217e408846710bb00ec0454859901617d4408882108ce19e402d805900ba12f422f8461005a00842a9885916fe216e062808a90b309d4429c271059a0daa41ec05900ba1c2c77648279122209634588789043017c02c86190c2a205e4408ea70fa2203e3b5847507be215a323c88b0c2a205a2fac80b0bea1a3c323480d80b2017441e880d0c9b083c14246479022017c02c805d10ee183c305881310e6083c142870d0ed611d41ef88528beb017c413881100be01643e8876b08e6132c2fa86470fa21dac75487cd0f6221cc2c788228c8f186440745f580be016402e86470bea1f4c3e8870f0ed61934141464780b2017441086470505208602f80590e1a1dac32284729023017c410860b0c32184430b885d10be204441288279f1e21d2412c05900ba1f4c38782e105052086410885b0c26220434788729043016402e8821104a209c309860d11162064414cea7041e3af43e94827904a016402e885f10221824107885d050a3b4c75348258c2a186c42f48219042209c307861b104a2172413c8110c1a205c412cea70b1e1f343d88823841a3daa410c05900ba083c14287050f923a9c34788590c1a21da405d041208620a4405882100be016430c860f0c362094413882307be1024753480b85c2202a326c64d08e5410e30488270c22209475387d10ed6017c02c8613104611d430a880b00ba1f4c38790430b320a12821c615101618444128609104e3a9c3e687b11ed9410602c805d208620a430a86090c22202c413882520823a9a821c689105941063e9870f050540fe1ba83689e9f17347a7503d858a08d281dc029003a088a81cc3bf03d140de0f98232a06b182c2d5503386ea0daa20bc3cd082d40c6065808ca05f12fc16785fd0c813eb60f78fac9807012408a4b8b87c63c7a5c2cb851716300a816c5df0b9e2afa815c0cf05f92a761b782891aa9233e4c88a9d01de233a814cb0507c62b7269cc0c51a713a360628e8ca04f07d41105025879e11a42214d5d83ee3572811c60d08a617fa810d02114be14ac54050218a4e14bc534501f84ce0a8a80ec05b01be06ac6d2501b8ace067a036c17700d940660c18088a02f13ac27e4fff80623ffa80ac5430af5404e2a9816685230d84148421d843a16b2808c05900be2e6a282c5050a812e160bb817117093fbe28f8fef2019403e24484dea01b06cc805c51f0235402623c8d1d200f3b94200406d84fe01b2802c177017201ba801c0f320031afc36a4fff82ee3932724c031017239227fec5631ff70fe42884ff98ac614427fbc27f00e13fd62b787ab0d9d3fce12b8d0a9fe30de40b34fef8d9e1eac2b94c978822325a7f6cf710b413fae2b1850a9fd319d434d87ec9fcf1d3c3a68d430d66003408d44f380b613ca7f2c75b0de13f8e30d8d489c9305dc7244fe188aa17fa7efc333057a36aa7eec61b010a126a7edc3d108853cde0d58f369c9301bc72480f29fb3184c304845e9faf16342cd4fd586fa0bbc1e44fd38abe3b5a7e8c6190cf93f3e6db83129f9b3b9c77f4fcb860208346de4f01870a3c027e4c3750cf93f1e1c18d129f8b0a2417a4fc387360dcc1e24fc18ac219f27dfcf5b1ba11e3e3c78d868727069c1c94fbd86ee0daa7ddc561033d3ee61e6842708253ede24f846908860fa43aec7430eb93ed6261841e8d5712040a7c3d508b9001615a80bb0d65000e1ab827d000a053c00180130d55001636c86d70e021aa412c800500d93ece1bc8d129f6315140a946ab855e1aaa7d7c1ab01be04827d6c2b704593eae1fe80490b5906260c48ef09f53) (ReplayFast.packedGroup 6 0x265a4c1c9830d2626ca84dcf951f394266841845ea12f187c3305095808a023a849c20f06020d047738b8aa1230c041a08312a11f0694389476d88ea1db4372908d9d7e05242ab508b8a5614d4588421d805a008410e50838166029c841508980d611d2843c20f00d60a12842c2d7098e1992841c2f51a2908761ea821ca10307d483dc4010b5941a60228088a0c30ddc8309068a0cb131c239506186ee418483283771d9a0da48248389209641ec83fd06320fb1a2c34688bca0f703bc83a907713be2a2c180822b067e41e619a87fb1ccd41de07786931686282c2c88301067a399c38a869b09d22c6283ac0ef0d161a344ea8a7b060238f42c887150d3613a453550738f761ef438f8783062e19ac28050718c3e131c837c5c50cb941b63c18502a0d73e5423a5061a0c20ddc834d04920b5419e4d3868b133d41861bb906120cb412482850619d9a0ddc21d904904a6412c832906301de419c3498b4314161644180833d20c217da833ca8b13be16442fb87cd0e320cfc73350658d161a3453d88bd13aa16440778e3d1f4a17da828d051195b1a2c656506391ea1a4c46350619f4a0c5282fca590d262b5a82ec5b30669416622f8d158966345282bc20d1dfd2e462648b90a09319f42a8870c9bd303bc6f45041967a149c58d4f0b87c635620fbc1f7208a0ddc03383a107463c2c82084d90cfa19842418e2b055141161bb8368a083019c25f82d51e1540e629588e6a03f35341b481c102cd3c2e6fe8f0b01693aee1be8eba9893028c6244d799af23bf27c1c56308f2142a145c28b0cc13cc66848a709893059c053802b08c92f2629c8531162907de5e48d171e6207da5d1cd7506bd07de824901f207207dc21d904118920b3413b83a5003e07d41be8d49208a045424182ab076a2e8c5eccbd91ae71a3c3448af897b32bdc3458b08974717945d1868f0d1223d47c18b3d13762d0c0778621041a2f625d1cd73168228245d18b489ae71a2c4808b23166a35cc4e34f31a0ae4164798905b980a34e282bd05720b33e6453fca7f0d221a343498b4894ff4164345868914fd4166548868f1501415e7989057209535ce0778d72a0af094c21d9055a0aa1a2c34689d514d629f453d830109d216447545055a0a23fdc3498b2d1686282c275859106023aa27fbca7715162a0453889df09d63fda829c3011ad14146547904f8d262d1a825d04b209b1a2c3468980a09726ec3498988930f27143468986a09300a401582770166119280fc0af0162407a823c0290e4d076e0ed80b4a08b3524624847f059a3a9c13b50438f061eea820d0390d0e0b3413b802d08ca02c426c8eb1074940e625f82cf203d40961ea85a8a03f09dc0168464a02314d4802c53715653ffe0df80e502cd3fde68483010b2235a27eec1fb0b593ede3f78d8b0efa0c5433584fe9ae734246b98efc9f6303542724f99873631227cbc1671f793c6e78d84fe953314bc29c8a989f2713ac74d8d7309f93e3e2c68b3e9f13030c6fb4f83967e281c5d18b469db33b643d04f3184c60ddc1778f3108ca00ac7c18d4908f619847168fbc9f070d9c0b38f6b836e0f12798c4d91a2b12fc3304bc99792157c68a4ef785da0aaa77aceaf1b0b36146e64eed8d262bca4bfc97f0d26267a75ecaf50d262992754c7c30f9a17da753c1f50b593a461f08d5a97932f247424e8f8d261a345a34e858abe155a741c3010f8539d619e8e669c7b0d047334de98e3e399a1fdc3fb1bb708642d64dab920203bc5844da78f861f326c4c1b7016934e657c868d14bd349e55b868d148532be2e88b36995b1a3453e4c4b809e36aa611c5330a6a2b02605c1d102f13016349868b14d12b9e2968ae697932f246058c23180907de0fb82cb04ed312681786869847007c00e8277015e0592605c0a5014609dc0148164980b308c2af8bc91d1219f41be8c050a82302a611c0e30229306629985350a4e2aa2605c353028d30160db81e89793157c7634bc58a6614d44ca4bc38b8e3f32001c2b300052ee60d48dda975b06b46d346ff835a1bfa036c0bf00d92ea605c8ffe974b0f3c7db400580b200125d1c5d31f112e461ef8f96971f070c7424b8383663a421ccc2b907312dee06990389117018469c48818c1e407a43fc0331fed21e60d78fb090d3157c7cc485f817a38f242ec2c71e61215e06f8de8908300c474747e783623a0a12cc2b904b11f8e06087e68fbb12ac3f147db894e1f720dac1b50fb51f6615d87d88faf014c3eb483d8aba3b22418c49f204920a60e1901290430e0c77b48198062401240bc5671fb920561648d269023183c7c9480f86f63bd2405c5c71dfd20160de8d888ed7031c73a470d86e63542323c60b0bfd0a4616682908beb0e047c14187830e18242fa860b1102202c408805900be01743078819041e0a14407870c830f17d4405805b00be016402e8647030e1dac5d38b83100a20546ae8819202220f4397885910820d9c5dc88311e0e0ccc5bd481580b2017c4088619102d20160c3876b00b2017c30a86111016201410f8b90900b184430a88148ed7061c40585f50ed62044233867700b2017442e8821103220f4370872f10b2210442f8805105221946a7846108c62e9425983d517522e8c212885690bf016c02c817b02fa03bc0748869109612cc43c85850b122f22425c45f07aa))) (q (q (ReplayFast.packedGroup 6 0x268e3b1839b113e1a1c4e789a293db27b47ce4a4587c23e7c4f6cf790f75276e275894989d22c3a0fbc763129207dc43289cf13b52196308886493b72524308876308c2118c68a83d51c5616b20fbc6110ec60e6c44f868703ee268e25f846093332cf43498a86929327b43b189a3139e227c21d8a4513e2187c4f989db0b1e17c43e887a3148e252447488f51a1223aa4a4c0ef20ee25244cc8a8a948f41d483e4a458c26420a4f9c6131f6527c623283d5005a184c033868707420e8c13880b51f66136c624866106de032433d849a93db268c3b189cf2096227e1b9839b0d0e0da425f863b113e11924e7c61303ed268e3b1843b08c2118c05984bf005a1a1c1cd904b134619e430a827106de05244ed858f139e27b47fb8693165a282c27590531d3527b6345868d0a5629aa4e7c9cf1fee417c34983e31f262cb24e7c68b0d1a29cc4e78a4e93b7276459e86931fed2766345868d14f1273e1f18f9293471d8c23084bf0d0e0e6c8258463005a008421d8d150736029c05982f506ee3b1c2b4822313460aa4129905493470ddc0c7828d06dd24c60f1819e925714cc1f084fc91470f8c771489f805a09c2432c21d210611923b6c0a701660bd23b1c43b0ec619dc30a86110c261db44d08865104e0e6c49588a3113e241c471492b9346241c58348a392fe241c58289f5158e252c57f8a690b22083c03588c30e361ee445185c51dfd241e346892b14c2298c4e888b7841e172418083411f99228e38587690f9e0a1c23985f105ae131c30f86628edb1d8c30986110c2a19dc21d89a1104e0e6c43288b71146375c6568adf169e1db44b248a3920e228a45bc7630c26219433b89a1104e0e6c3088931139e276445b88f911aa22c4463820f171622fe7b888c2916f1a3445b88be93b318544ec88651135276630a89d78d1a1a2c49749cf8cee268441389c18736412a498c7630cee2684413839b0712184c30886150876412c4e08931139e1db482f49cfa0ee2a1a498c0ef0d1a24c42c7876d12512706077907512c224f448f8963126a163c1f183011cea0cf438d87150f721f3c3908f9d20ba17c2413c6130c2a19e4033868706d212fc31d88270169264e1298e9e930f0e6c1b4491589d21a6a46fd06d0f7522ee00f8dd48ec741843b1855f122a0d8c30f88bb130e3af421d899314c628fc46f8a5a932727044c98eed087616442f887cd0e32081c46149c1887627c44f689e111bf164420885f10f9a1edc46f499d9be626724d0c1610aad26762c7820f0be23bac44949938d1a252a4c3c8bb0ec6157c1b1861f0876268c4d085910be21f343db898b133a246e20888df8baa16ea45dc7630abe3b2448a88bb130e375c07788df13b6291c53789c1151d237e077868d14262b045908e750a5223062748f489177157c1b1861f1d92245421d88df1236273c45d88c1132622a24e7c3630c3e03bc4a48999148a29b454589c18a5213a47a48e3c93330c0407785910be21f3438c87c31c7a13a4538494993be27644e9859109d214ac4a4491b8abe0d8c30f8ec90876246c4cc49bd8b221a6a4ccc68d11fa22c447489938b220c042748da70be1252678d85f092670c0434d492d932638f248dc68d20ed0d8e34383630aad23ee115841118e923de1158c3e91c31f343d88f4e91bf245482548dd937e172c4e148b986020c4a457cf71063122ae6f08664913314dc29a88cc912b282c44e895c9127163c78f859d07b2171424d865d0cca01a430f82d70be23b4c14346718ce216723b1d061122a3b343ef87631126225447088df115622e446e889f041e1644461871b0f7216742e488e29127418448a87df0ec610ec449889912922b1458089f315f62994107806b0b1a230c38d87b90e161da42ce828708e617148424899922a10ec44c8a61125629344e8820f00d60c04457871b11a70cfc189489988761a3444c8ac70d26250c107806b115e1c6c4f788c386020cf418948af8b1e1ee43b487cf0b3a2664239489d86020cf4107831291331a4c5784893a0c224543ef876312fd1f7e10e90988ec7418476689150ec622743ef88d3113223ec45788f711860f8c107858d06020cf4773859e8fbf3b3448a8893118e10ec48a8ecd11261a4c48d858f11aa0f8c4de88b111d20c0427487de92373b3447648938d1a22fc44988b7916e424c454489d9d9a245444e869311411d8e48a906108761d8c48d892d14aa24cc5428a8907c6083c035858d12fb11d47ca859e925b10ec077869316722b4c1f1895900d611d43b38a070e3239d23b6c3e300d61db248dd0610ec603bc48a843b20ea25f448d8a5907c626f438d87810a0219ac2748317041e24b24c9cfa90e35246e21d899307c626f438d87810a0219ac2748315062e0cf4107891a937b163c3dc87690f9e3e742388999a0e217c24c9c91520bd260e38c831692fb2454830876301de41d456c896100d605bc841845f005a00ac0108225011e04541038b5e9253294c4e789290b9238f41078f72926303bc4eb893114a238f4035871d0dc642323b1c91508761d8c483491586e64122483c999122a26f44e083e300d6163423a87670f62166c2e589928ec7019c21d89830b1e25f41f1890700d611d43b387630f621f247ce85f10b8a187c343865d0cbe0e841d184b301ae02d2483c9070d2624424bec97d0d26) (ReplayFast.packedGroup 6 0xde480b8f930f021e143c181490ed21c7c3fb8475062a0c4c33a806901d207ec2e2819d0cee16aa78dcab307ba405c59f87830ba21fdc33a4eed9832281c4f289d51dd711041ee8afb1f253b9e5698a9513d214dc180834115a217442c88fe89a1f260c5368d0f0d1630144fa8aef160e2b1c1808b050b223b1c771c4ed15d53b1e3e1879f1d8d343e5368af913de2a6c180834115e6174468787ef153219d2687cd8b1a1e0c4a769c4eb08823b262998eb187ba13247584ec795f6343275ec3dd09921104758c4fd08e21da43c04ea789d6152273acad719ee2cb46868b469be706640ce80c7011537862208f929baf13ac6864da7920e09c44c0c01f005a10024b5c347069e25aa1a2c981068a25ca6beca0b0a66279a698c301066928fe51f8a5e9a1f081c4a14cf7965a13ac57c4cdb931626544dd8533134d262e6248bc50a72262a624c98f0a6e267a51fc539147d30664f7853713c9302e1a68a5b867e296a52ac7871b0d0d2e1a58a549533312460c8a99181531d667e8c2d0b063402134c1f904d202d2624ccdb18ea312266dcae315f214c454d4c758a5614dc5514c49956e14a458c4c0b95d614b4550498d8a5e26325c8cb9117df1a2c34789c6972326ec580c68913712bee0a4870c958b164431085f2934711044d14a8983760662542c369078a29e616180c905f129be031806506d929b61bc85651eea209c1fc810714fe0de41cd81e3033e0f140648f4094cb254c6ef894e94c702cc05382f894c30e6c1e14a5d803e022a52dc34913bd2956505833d1501294e161827093e313b44fb49d1816615ea4e0c0f31b3a07524d1c4c919ed26760f283c49263041c4984987840e0c4a1a5c341069627524c1c6171f65227e1ea8462912b1484449c78b0f3d1f461b98f99130d1b8638387ee83ef1b840fb82250fa2118425f84b30ec641423e8c6e1044a227c82841f7844a07dc39290508dc307dc2ae855702c21b841129050886f185476343638a5e14e4553422586c61f4423084bf0d0e0e6c82583630fa2118c01584610162048c25f8687073610dc1ea81f7104e0892432c89515010896231802d08c202cc11783d5005612fc25980b10876059c11286151a9a197433082530b8a0a242d689990b1e3a7c3e687b1041a1672112c3d5004200b421d821d044a214c4cc867b0a16144409e905f10ca1a4c5458b91149521964ae8a0b156e083c1ef8bee8fa307dc392904b06c610dc0fb87250c26158c33e8ec710ca25fc21d89990b1e0d543e888930d26277c6988301041e22dc3cf8f309127184c540895d1416083c449497f965a1a4c53b47d186c610dc0fb87250c26158c7638865087626642c784b31a3a27c4288861f01d217c43e687d10e321e8c4bf89830d263cc24c1ca811cea282a4bfca011cea29da21bc363086e25fc23084bf13821a1a4bfc43703ee1c94825485390a60dba21bc36303ee10dc3928461096612fc3b1889e8e4b184c2b18fa0886f0d8c0fb84370e4a118c1ea907d104f159408385108e4b184c21b8fb320f910de1b1843b02de10dc4bf846108c602c425f802b02ce209c34383891a9a094c74f868d0d161f3453d89d50e4a24a618083411af9209e1b1897f08c600ac0b784610162059c1ea802d03ee02cc21b858f087609c41b7867b0a2203a4346868b1a4e24bc494806b104d25fe0fb85630c2610dc2c78ec70d1a1a2c53d892f13aa1724107830106823e124bec0b102cd10de0b78363086e118423180b100560f540b3897d0c2a0ddc68a8a9d0b5a276221bc1f70c26158c763897c886b10dc21a842f19b525f643289d8925b14c4588436383ee15742ab816106c61b863708fa0916f1c643d8831713a2167a413c3df20d63e6a3efcd0f0ce91b861cd882686c707dc2ae88b706c6184476383ad8c221f7a1b1c92d116e18440fb855d0aae052441e843b07f214440748363131222944e185911376302c37087cf12f90d8e0fb855d125a22dc3088ec7107a10ec1b183ad0fa71a4c47a43638aba18441fc851101d22a2c2c883630c3e277c2f88ed106021f340fd8982875b15741fc851101d2155c0a4843b0d2618444ae820712fe1f343e987190dca0c641d6817892ff2d0c2c8897d8be2187c1b1492d916e18440fb855d087625f41fc851101d21a34825868b14f60d8c4ea85910c3e24b24bec1f7116e18443ef861112fd22de0fb89a3116e412c529897d0aba155c0b08a55133a24d252ac55d0aae0584349895d133b1134309806708760d8c30f863b133925f60fb883d116e418c529858f134622dc825843b14aa296449a806b041e25f41ef8a4a94ab294c2c789a3116e412c21d869312ba2b5c107806b12fa0f7c55b4a53933222de4d1904b0d1a2764345892f14f622dc4ea49d187b203a428849cf9ee60c624d1c61503ee25fe2ae8ec6866f157402680490a2107de0fb833713463af210ec61104390cde4d18336920f3a9c13848bf89da24fa3b1c6151d610cde0fb876312fe22fc5348a6313a20d042c88301120e184443289cf08c20cdc25984bf20dd241e0fb89d10602298c2c883410ec629842e48337139e241a19bca5d0876118425f86870712296c27687e50cda1a6c3d186a10fda151c19b85190ce922fe0fb8a50912722fc4494a518d1a29363498af892ff07dc4bf4a4786023f3a0fbc1f720a2)) (q (ReplayFast.packedGroup 6 0x2b5a532cc450bba2ada43ec68b10f927b63358548927f14bc29a893e93271ec438c8319062603a433490490a2121f65c58aed0a86045c4f6870d02922a14347887d12ca247c4a78a650b1e13b4829487d82920de4107887d13f60e6c180899306d121f61bc8ddf0f3e1e8438c87cf178a21f45094bc589da163c7418a1507361c941b489eb04a63d7a542c56506f227144d5858f1bbe0e6c3d083690f9e041c0f182530bee067c2208a850e4a266a5c5c9ed15da4144825858f14fe1a4c4f98a7113be417c180907095db2bb44f68117107a254c1bc8b8b041e1c341cd836914020c044c9c1e313252e2e08b883d13612bb608b897f107b05741bc836b0d0620f24f6c1170d160de4088832306a227b2523ceed073607d41b449eda0a20de408883271aaa05740a481fb0b1e1a4c4bf89ed0b3a1ecc6b88ddf14e127b62ee8a4a91a719b438f88d2922b24543d9499384a60d9c1e183c506760b5c73783129057184c24d411783160de408b882b13262ce457889ed1366291c6a8815d164a280c275837906021a2459d8b370b223b1c5678a7d8ace3942523c1170316276441549ed9042062c4ec49938d1620ae08b818b06f22cf457f8b4f132626fc4158d510292057459784eb13da1e7c5a68a0f0b223a0a4f6cddf1635264e410882b831626622ccc9d50696291a1f3c68f16690f6e3498934822f0de44c98d5102ba045c1ed83e714fa166458a894d135227dc585858f041e0c041a084eb1f9d166653e811707ce0f6c29584e9105616645038f8f0b29166608b83db07ce29f441584e90a56163c2ca8a050b9227b41f089e48b2b0c041a0869b1ef616543f683130b3219d2415c4e90a5626dc4da85c913da0f844c743e786f2264c6a8815d022e0e6c5a3895d19ee282c2c7882107ce26ea1edc379132635440ae811715ea2be44a18ae315da27bc2c784ed14fa267c107830b86020d047e7411793260de46a8815d02920e6c0b7868b061629f408b83db161e2c844a789fb09d6163c1f3c20f06023d1c19d8fce87b70de46a8815d02920f6c4b28b331426083c6ef879f0e3221f21edc4e90a4e163c1ed856d1bbe343c3cf83e11d06279a1edc4e912a62804180869b16621ecc7a7430b8d162bac5838aef13ea163c2768ddf0f3e3d1c741835120cd045e4d589b1105a20ac4e28977178a13a42b68ddf0b1e343c7cc879f07b60f9c08b877f0f860c2c77e4a7d9042264e4c98a7d20a234e4825858f06962e2c346892f14d6275410784e9148d2e2e58c84e910cb282c830886494fb264c60290510d161a4c825858f14e224d4274820f13be0c04336871f14b60c4a4c9c3791e92264c8288a7f13e63de469c8a7d0d1a25740828327041235545c581490f6635c473a4a7d94fa29ac810905c93273d241bc8a7f180a1a2c34989f314ee29c45478a592042264a840cf5b0a0141de18087e4a0eb18ec6b2899d016941c62209054a0df13b47cc506d9ee23c7a759c3e31d653e667cc85489d670f8454a44719d6611c282ac4ed20a941ae25b857aa0c30c046db505d94e6264c52740818102406a3abc7570f7541566b48d08a0930f642cf4ff78b1e17ca7d4c20f1f0d3e6e2c886210b7b08ac2de4f999126148a7c9c4bd0af53e167d385f09a4f14048218f9c9a1f343c7534ce18292377a546c44108e129b610788b8932711041f190171f261e040a487cf13260dba4dec5331489260e1f19017033b410c2d0418f87c627b20c5c19d10420de40ce8a8d130629b453f8f750c2226f42b0818b031e0c9c6938541153238ac6d780a701a2118433285a51ef2338469c4f79a0be3d763468a4e99c30f746718ce108d62eea6ebc30109d63d72546ca8d0339369e2748f7a951b3d241bc8da70d261a3c345898314da2a340aa8dd714d22c241cd8eed0c2240fc01690809baf0de453689831e922a340aa81490d1e1a2c7bc839b1dda40fc0fa8253064e062c7ba8b351bae2d5a7bccf490d261a2c4c1905112fe417c7698a4a951b1a4c34789bd1aa22a3452b8a7514ce3b4c5244f4986f205746aa8f31820a0c9a78dc0b109bd3bb61cd903f1dd609c24dec61113793bae05982cf1d7b15ec3434dd795c2110475e8b091f4e375a75ec5f70b222d52410c35110413ac625e84609be31af43a54da7821e086c1934d0f8f3e1dfc80b4afb8602081c469419d86f206740ae8afb1aa229fa57dc56106f23dd2566c4bd08bd26f61b7836b059a369a461c3dd1ab50c2e1858df101e121f6180837911860c4c547833b073621f23fbc1f514a506764c18a6d033a336c833904b137a1a2c4cd87f7132926f64cb898f135a3bac4db47f7936227142758ebc8ba32bec2a5419d9306343c0ce868b0ba22ab45008b33159a14cc1ee8301166216444a48f7a8ba31a2c53684eb0fee26f454c830109d61a4c34585d108823ac45258abf0b223b1a2e8c30120a22b044b2839b07ba13f43c2871f0ba13b9e19d8f46937b13ac50989e71afa3af23fbc68b127a417c56f89eb07360c0456e85910d361c542e8cf470676261a0cecd0f130629b40ce8a0b15ae2adc67b8b2d168e0c041ee85d11532405a2e8c77b137a2d0a0cec19d155627f44a8853706020d0459385d108eb19d43f78d8b130d06763468a6d09d63b9c776830106822a64275868d1e3611040ce83dd14863b1c2c88ab0833b) (ReplayFast.packedGroup 6 0x18c270dc6151c3538ce19c911d009e38ca894c6790cc9449e1698234a24b03bc7335123893e134a890c02f01f20c8a88fc375064d447619a83390362046a88dc4bd08b934561298e3e8c6b345431a85fea23319ec286511788b6155288ac37306da0f140db90c69d430c24750838b0dba1ca41ae4d75809a420a2a4cd750a91444e2dc85b31995382e0618e0aa22306cc28c9052a21f12b47dc510d8942146c7dc510b8d8e1af407a510981a2383e0e48e0ea20f129c1e88412a20b03740d18150a20703944144e0d83663832880c3cd084e13ec1f450ff819612cc23e80890042117287ec6330cbd43ee3198600a1f315742ab50f78456170287ac77d0ea943ce8778dd0a1e3399c877cf5b1df93b361068bc29d47057476683791d453b062b28ec0a1db17f422f50eb829a377a874c5651ac1439e63f851f190d4396181869aa1c73bec2df50e186120e2c19a50df83f6094c15150dd8c66191a86dc61505de197a86cc3771d69435e2a685fe9d6f183c75b406d806201b25c7c4b7171d0e660d683989d0f02147434b0d8ac22c321fdc61b07f53b4630b8ed091170724445488186ee220243fc0bb10fd21a63068868908302e442050a78ac2429a85dc619217543561ba83229fcf15742854fdf80a23f7a24ac04f1fcd124e24a86770925434e0d29052a1a3016c79b50cf85da0b9c05a50cd89da05342a450cb81de3742864c3810cf9431e06a8dca9d8b18e476250c5889a1552861c2c91e5940461cf839d016929861b98a609def404454f853915e932d603c8ef698b732d462d8239190943061fb85a8800702ec00150bf8966137a85ec9e11dc542ee10885aa9a270e143088d12a1733c9413b80a501660b3c26f866282b300bc0ac836aa16f267c80b89aca16b0aa415582e904ed42ce31b90a30cc13e9612b82808be7095c7bc8fa50be53e3e230876d1f1d42c638f87f90ce942be1058dcca15b0fdc28850ab80c601941b750678c22419a823d04704dd41b630885ad009641b2841c067210542a60e4836aa0db1844836907aa14f056c2ab50a5843a117a851c2c305921802850c2c304dd3c6e0518f1aa13f174c5584da1815e368242fc03510bd42760fa8274a127029405984df0cc142360e08726a10b095c77a4e9780523a5a841c3d5005d287650e8a1f0a6e289250ec5351439118e231906d87aa16b2833c01f005a41ea830c22b15e5417608d800d0eb1414e06d811aa0930bbc15549f193e227f2810c4d90cc130661668276938b271448c49e1983214e44f043498692270a7e7c51f1e6d3e9e12b8284929315840ad89491a7f2b342ac49498ac239d42ab845f02b634fa0c5c18b12922bba7ccc1570aad3e3e68a846093c327844f2853513cd31c62ea8c709eff081c1264a1d8a7228727bcc2071b9927164bd825713893d26302863704dd3bb60c6867c9d870e0c7614ee7896e137a1a5c34b0cc92c2e169822e8697137c25c865e868b0d2c1a244fd8fde1df427e901709d22c2a771cd7d13e928fe51f8a4b14d214cc5404a3f947e14dc29a8a429db328ac6858a0083c3183c33e41db83c2076a743c5671d0d3b1e8168abd0ba62b0a73ac5610aa939be181830113950d161a289ba8dff07bc37f4d39899234e252dc96b14b5354630782670c020e1462c4d3987ba14cc6714a5b94b625dc1a1898899ef1bf43734c598d020da24b5c34d12d5310e115824e980b1a245744bc5870a01e417682a696533fb41894993841e264c3848280844b3ac41124b0d82ba1562572c963041e270a532cc4318c217bc62c43d387a61082523c7ef0ce924ee27584e9161916562c78594925f0c047d448bf87c622fa470cdd909a9202e6cd880a917f0f8454b487d87be17747bf486589da36da2ccc4eb117d062e2758ee2822316640c5811116722cf41bc868913b22cec6a8839b13e605240ae8acf166e2c9422083691622164412984ed125d05567d38d0c8223062c2cc81110d162d3a088c68b0221045e2978ae4822316640c58379022226fc4cc868f1aa22d440ae89f3165e2b645a684411636283c2c8830120a9044608b859903160de408883271aaa05540ae8a47133120f683683128cdf1a2c4e245998cde21f42cc8959041e045c41e8b29168e2c542768a07167e1634185459990ca1a242c7887d022e166441e866f11c225344a8891d12b613b418087251d8e24ea497ced91a1923862cc839b1dce19bc10781170b3215941bc839b06d2094c4c9870905020b5c469c1e307892196337887d12ba083c08b883d165a163c58c84ed14160c044694599a0a2045c41e866f10fa163c432868d125e083c3468a7314d613b42cc4865822e20f4337887d165a163c58c84ed10c91f7e3bd84fe8cdf21f41bc81170cde26dc82881110e1a0c9c41e8155148d19be08b856514ca1a2443e83790b1e1f7c292866f11c2412c4dc839b0e1a27cc1b4815d132e094c4d684410bee1f343d8859b07b2142a470c5250aca044428647df8b1e045c532868910fa0de43ef8911209626e41cd870d13e60da40ae899704a626d44d6844111c23a7a3efc37902220c9c0fd83230676176c3ef859c971715ac3434aed87e61442532c87d14ca26ea542c04d080600b41104a6590fa0de408b8111064e35540ae8b2d02aa05240fd8b47148e2c642768a650f6635c46868a7f13e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc2228e5722460ab45b986430c46051417c82fd16f20df434283c28eeb3a0478e80cf0eea2dcc0a28daf00ae2d9c5af801f047637545b0477581820f44029849f00be161c72b87710ede1dd43ad87590dda111415681d90c520e9c6f38b788eef3a0478e80c1093e160c26887730e9a1dda8ead1d523a706940d191d316b147567a1849f0182014c02f87590ede476c5af91d5046305146d78b67014a08c411f8b60a3b73d0c029805f093e03043ac876f23aa47660a2811ea3ab03045b991bf0c8617a245dc05f084a2dac7408b651e8622ec5ae80c10942014c0d4875923a93d0e15682af05622d8c7a18b60a3ab22ec5ae8583035210945b58e8116ca03042158b730dce44228e3cb73221305145b38e13875607623bbd1070a3e145c5ac8751825e2dca39dc73b16c208fc8ec473b823a2de4169823116be04fc08fc24516cd04763bb812716b21cec5b2813f16ce10645b0814116e612bc0668e7f16d6109c7dc874f0e9a350c3b9811d065e2da41688e12823b047408f8f0d034206c40d9806316d22dd41689109016a2dc425e91c71c151cee3bb84af1d022dac0a08b731f721d3c3a88d430dee04fc5b3873b16c20afc2dc8331045a004c08e473b819a1cea3bbd1d50a361dda8ecc13f16cd22ee215877782822dca39dc8bb00ad16061e78e7f16d5106611c8b5f083238a45b84419857e16e425780c30c9208fc5b38145027e2dcc5ae91bf08561dcc3bb874d0f52105420c862b07960f442c085170bda2dbc5ba84bd0e76117a8ebc6130cbd47560938b589a9f154c6a7473b834207340d281a316b22d6c072855322061c9c1bc901a8c5b08e45b0458180220ad432480c30942014c35c8df70ef21cec26b862d08ce0f445b783cb0bda2b342c08b74a3a73c1c5ad51d19c562d7c09691cf84762d9a8e6c12d16cd472e2dc83cd095e106a8e4c361070a357a5e7c38500f2067a4ccc9d913310f6e1ed895c97032e045e74d4d86ee35327ccc5611f31471e237846916dd47162f3865ca38706948e0c51b023d46fe25085870856135a8dec3d71a3501360268406a37705942ab411580960452891c469224546e60308f85055146de6ec84d2a36b058481951b38e2612548d8c015082535366a681c106d146be0e1854f02d146b630490a30c6e197a676c14d1aed10ce2198cec9e1f11fc2a6913c985f16446174bcd80c2018c7874b7f89d214ac27f48498d1a212241fc25700ce0184032806300d62e9c5bf8441029a20fa5c2cb85179946ae03080630aca44fa7c2c01b004a088a2a3c4411f0a151a68bc61b1a2d46a603584769eab01840328f54a34f164427689329c3b3de470e8fa4970f05d45c34dd39ba637328d2c61506ee0a9a8d1c17303a946862838404a33f0194031836d86e60db2702c06500c60dd41b747d78fae381443c519d8c2e16aa145c6790c660a2c87d519b8c2e16a2741c4ed08823a0c3e685f0a33315948cbc37f1ee946560158e95226a15528c9c02b04ce3adc73d8d4d097e058c22e4ddb80ca019c73d48818c320ff46ed430784ce0ddc44082a901920222075c30701d60c528c8c68b14d5463e34586891411463634589d4a3171a4c50551898d1e26ea8c3c68b12e5461625f8554a3070d1c4d55181869a0d1c4b95179a2f22c628bfc5531a6945f64d98209122145ee106820712a945e63498a709f2b11dc7ca85a0a2ef19a418947178e2e1c8a3e3c6a10f8d45d63a48790a2e71d8c08851718b1a366e6cd859aa2df1a9440c516d953603bc46647978f2e14ec345853ca2d71d2439f516989123a4a8b3c1b120a5459607788d0a2c723d40778af8a083410457f51618d1e2ada8afc69316854576505915b8d26277a8acd0a90cb9440601c9100a2af0c0c8aac25706bd454e133826d04414546893903d0cbd453e6448bfb066632f28a6cdd31efd452e0db870ca2931efc38a4e77870a39da8a3c20d067e0c047c3514587360f02713c01f1c4d450e021808ea1c318642d550c38ac60fe428550a9898a430a7b4c1c321513ba611583090669359e33b8679033533e62ae867c9383036c0d289c099d719dc33d82a68ebb0f3c222875d07d5216e01d885a99d301147744c9b9ab213a46b34c0189da3da25c0cc9b170205d46004cb78aca144264ec065059e431a64dc17717012df60bb817116f931e60d380c10d71313e1678276986308ac870424b896a108a121c2430496326c65b82391911092e1258247047a31ca125cc4f048230ca121cc79049609241218c3098f3326c11d824518f1326e6288c3f047e317a649c5630a252f5e1ef859a97a72f4c64d8ce90b7233e25e9cbd3192616c464e4bd38b6a16cc6754b8997122d825e8c02100ad2f365b98bd102e62f5a5c4cbcd02e62f4a5c0cb8902e22e028a0c02b0245177e2ef91409697081c10489be8bbf174c2ed85df169545068a08b510b9e2d328a0c5cd0bae2d5289fc37f033511d629885e1069a11d289ec4bd029d15be2b780d90a86059a89dc5a50bd544e6199811ea26f0594899c01d22652496015801d0c1a182c201435d86120d7248bc9171ba2249289ac1c302c944ce015840297cf2fac1968be6991b323463f833319753236198832f191944c63a386aca25f18642d44e39818238e2896c8ad045623ba72bc42b1cad44ae1ea8acca23b182c30046318962) (ReplayFast.packedGroup 6 0x26426084bb09862dd45b78b79035e151435c86d10b021f72223cb7516de06bc2a2809f0f4e37ea15bc3ab16c207141cb8b7116f212d478e41b581ca2d6c0da81a30e7506d624e83ab16c201440728b5b00b6026404f86b30d721b5c3a686d1036a2de415b84bb09662db45b885b9088e0f345b584191d022d92223c49d082a10ac3a842b781ca2d6c02d8099093a0eac5b08051013e1b5c35c86d1036a02745b480d900522dbc15b827706aa21e43418b74856f2dbc5bc849d00b6026402886b90da21acc3a686b70f5217b432382b70a8a2dd426084b716da2dc42dc83d10c5610542658444856f1274015801d0892111c1e7846708062daa0dac49d01b200a426184c5097e2db45ba8b6f0a8a21e41e88dec813b0eac5b0805101ca2d6c02d809901b200a41c481ad036a0e5c31886d7013a127426184c5097e1ae45b68b7516de1b442a2887907a20d5c2b88448813b06d433f81b5072e03945ad805b013206b41d58b6100a200ac04e86b90da218c436b838901b200a45ba86f316de151443c835716c61bd42f682b68de72d6c37984651d0a117a379c0510bda17f437f8b62813b19fc04e8b748c6306d41cb80e516b606b41d58b6100a2016c04c809f0c6212843794631836a03945ad81ad00b602641d58b6100a20e5c04f8023034212741ccc0b501a22dc204ec4ad01390e5e01181a1016e071405a84b916e106d60728b5b035a0e241d58b6101320364011802903422de41cc80b7038a02d45b884b5096e12cc5b68b7516de16e42a281b50a2e2dcc1cb87d50ebe18c43ed85718bda1bd45b14397838a2dc425b8b7509662dbc2a280970dae1e9c0a88571039e04ac5ae41b59e720e5c0da439996f203945ad805b013206b41d58b6100a2385c35b87a90056390c5ba83990b7210845b64399813218c42f683989c870eac5b0802b1c863c765b68815825a2d9c11d84191029385e25784ab1a4a2db21ccc0e516b60e241d58b6100521bd45b18399065a473237ac2771f7a09c21cccfad0dea1cdc1cc4ded88920d546f6409981320ab41d5c029045d0266156802303422d841588b650132188a15bc44907a202767da8b6c81332d8415f8b79097e2dbc2628b7507562dc415b8b63057a2da404e8099055a0364014863d04ee0d541b38b5b0a8a21e436d87ab0ae2160c39d43ab857e2de40d084b90755378e0d48de28d2f0afc28f85b91e39009e02f84a3038a04745ae81a10a323f7c5b4856f16ca033c013456f8a32014402f81a90946161c0e281a105621a5c35c8f370e2605bc3d5856f16b5372e1648dca9a3710645b24711823a2d741728b6f097a019c0d0871116ca033c6fc865316c216e45bc4711846247645af411f896e034408f8b7309ca1c44714865b16be47645b247119a362d945bb80d10e21346e25b80d103422ddc050862d9bf208f45b0411f81a212dc7258b6d023a2d740d0811f16ca028405a8df91cb60b245b08b6916f2069c8e88b590a36346a08fcd931c522d7c06884b71c962db40d08b6b079a109c70b8b6f00ce02d408f8f43023a2d7405f8b5f025a2d640d2851b1caa12bc5bc82d30c59395624a84129c2f392c5b68b6b084e3d0c08e8b5d017e017c2538e1716ce04b45ac81a50a3646ca70bce29048a2d7a6eac68516d108f611e8241102b2d7c7158b648def1bdc7d646f396da127c5b783d7094a3ed45bc41c581821cea0d0c1a116da02c421141a183422d6409781c485fb109472a41c5902a2dc40d08b5903722d740e38b750b062dcc2158517154506860d08b73014636bc5af8249028a2d9a0d0c6f303420bf45ae41a1902a2dc40d080c10b0e071436786c90ef21bac70b91be902b1bcc5b080a31f122ddc11e8dd4838b1bcc5b091c3038a20527c4c6f316c238a45af82391c6f2d9432d85e89bcf05145b94bd18caa139240ac33316d11dd605f873b823a2d720e2c1a1038a07040e48b591e1a402c5ba4711848e3752379c0af04690e5e3d3874e849308ec5b08245207a2d9208ec13f023a2ddc0668b670492375217ec6f316c10476066871116da04746f38b7916d21cec5b288150592194c5b3814105fa2dcc1d3903d16c20af4196812716b206c48e083970d991c46066877516c22f443884775819a1dd402b4de7823a2de40668de70e762d926f3c2d50772379a379c0cd1b5e2d7c09f91ce845b033473f402785aa3ed426180270169004e0d8804f0666003c3598dc30de6004c116400f801a003c71b4f1d845a367c7d74e158c923e22700c68516e9378e2518de29bdb17b413b4dd59b5e2d7a68dcd9316d6034402b8daf0eea2d7c5b6823b047208f48e58b6716ca2ddc3a78ded1a8644e45b44775807e2d7c11c8b6504762d9c067813f16ba00843ba8d1b16e11dd63ba8d25883a2dba3bbc7730ede1b2482e4775893e017c0608e7f1b5e015c5b58f1d16be00847da8b790e222d8402882bf04762d9c0a2812d16e62d642c38431034a3492388cf09083d188e06780b4899f069c159875887570ac415b8b651c022d8a172c053093e017c0608623084a10ac5b58b7300823a045b28f430eea1d643738711221205142678b6707560b9411f824504f22d845af85a51c291dd60d2812f16b1188e31191d516c9188e8e9877716ea3a0478e8b6b019e03040e683d100a6127c02f8775082a1d2c3a6875b0ee6)) (q (ReplayFast.packedGroup 6 0x8d45b3833116c1004604c8b651e86003c5ac809516e2128408e8b5d034a071424a811f16e602745bc82e516de12fc02e800d00222d8c08d841b059e17f436486410dd61c445ba85832211047e25081a50856146c0a980112365027604c8b651e8602545b881c5023a2d740078b59034a013c2528649023e2db404e8b73237e146c3bb41538856054a08fc1b5023e058c5b08d2501322d9404a8b71001e2d6408e8b5d0ade379a0b1cf090845047e04a8b71094a02645b28f43038a04745ae800f16b206940278b671c962dd42c181630dce1d6402e823f16c608dc5b04099823e38ac04c8b66823f3a045b5800f16b205145b9811f0a3614645b681b59c962dd208fc09516e22dcc218811d16ba161c55140959c6e092c7a187750b8a02545bc800f16b204745ae811f16ea12c40d28b6d1a3e147c00f8041092a2dac8e5823316c1058e3ba8e12801f003c0d0812282a7069428d8e54813b05145b3809d16ca09141188b5e8243128421282a4813b38ac04cc24916bd02560688b770ca212e4272401381ae372a007c44916da003c25784ad16f219fc5ba400f8e76004c04a8b7902c6003c5ba81b502a602745ac809901b2423a04ac00f16ea004c0da8153013a2d6404c80d90046068404a8b65023a2d740d28623097a2dbc02f8712812b11245b682c508322d82009c153058a2d842248b6d013a2d6404c809505962de42dc801316d20b1c68d40958166054c1628b61001e2dd42248b6d013a2d6406c8095038a1dd45b88b65096a0b24161812116f22d8c36685b90ded0b2e0a982c516c202745ac809901b20b541678b6916c606c41998e0682a70b145b0800f16ea11245b681a1059607143ba81b516e22d9405984b505920b0c2bd8b7916c616e47d68fe502a50b2e04e8b590596069439d42cb813a2d641628b6105960cc45b3844916da146c6f342cb813a2d6404c80d905960b4c5bc81630d390b4e04e8b590132036434e844916da0b141698b6085970b145b0844916da0b2c02e8b63059e2de4169c5b910e90b2e04e857116b10b161d5800f16ea0b2c5b182d316f2017404c82c516ca1dd404e8b59009e0b445b481b10d721b440a980b3034215ea0a9c15316b611245b685430aa61f6c5b742b7897a45fa0f7c5530af506d601181a1016e071405a84b716e1003e15b809d16b2003c199839716d1003e0da8b6508922db40f78b790b720e4c04e8b590366147c04c80d90c62003c6e14397836a2d942248b6d02a62d6c04e8b590132036400e833116ce0ed47828b6300ba0e5c05b8056872f06cc28f8712872711245b6809d16b2036416182c716c62da419984471c1907be0da8b65013a2d640d9844916da147c04c80d905920e5c389816382a62d6c015802900ba017c5b1816316dd06d604e8b59036611245b6851f013203643ba811d16ba07bc5bc87130052017402f8b6316de06d412cc5fd189d07be224841916d906d60a98b5b08922db404e8b5901b20d541b38b690666383439a839282c712fc2fe827702c611920a9c1530c562de40da8b61013a2d640d5805b08922db404c80d900460684164839703de02d406b8b7109423f3c34e84cb16e907be3158b79013a2d640d5805b08922db40278099093a12fc26284b90d722dbc5ba8b710ea607ba0a9c62b16f202745ac81ab00b611245b6804f01322d943ba83990d721d4c0a984bf098a12e45b78b7516e207be1e8851f1176104a0a9cb650eea02745ac81ab0132016c02783990d721eac3588db9036a2d8412c833116ce0ccc5b481530c562de43428b750b022d8c0da8b6103de11245b6809d16b2147c3158b790356026401581a10aea15cc2a1854516de119422e85ed0bf209741aa83a5076e0ebc5ae867d0b0611ec5b8458188922db404e8b590c562de45b28259036a2d841998b690d0a2dd428f87750356026402d804f07321ae43d5802b0aea150c2a28b6f0bfa11921ccc09d16b206d45b0825906662da43158b7908922db42568e0084b32d940a987750b0211245b6802303421274250839882a71dd43158b79036a2d8404e8b59035611245b680d9005602cc16a82cf16d22d8c199835704b216040a984a70a862dbc31f84648c5706d45b0844916da346c31580b308922db40da8b61013a2d640d580d903420b0c1638b6316d207bc1ab83330d2e1f645ba86f10da640540a9462b88922db40da8b610b7202745ac80d90046068431580b7038a1dd431880b516e22d941998331096e12cc5b48b6716ea2dbc1da8def0fad18ae2248b6d036a2d8468d809d16b206d45b0862b06622d9c1998b6908922db425781ab0132016c02786b70f5216e41da862f0c8640aa315c4490c562db2318c44916da02745ac80d90046068405b81c5016a2dc425b84b316ea2e0c5b7462b895e160604e8b5900b606ac2b8c0d901321a72265c3331ba912d604e8b590046068472d80d716d237e41998b60889300ac21044479b3e3eb212cc6d90e721c040f7833304b20b7471742b796c206d60148232813b0274052801d00ad02760da802b013a107c5b6409d804606840da83ab16c202745bc84190c462d9204ec09d0d022da20dac09d16d20eac5b0805101ca2d6c02d80990046029c24e82b7036a2db440a8b791c4a131425f844716e106d61d58b61056e06d45b1849d014e01440728b5b00b6) (ReplayFast.packedGroup 6 0x33d42128cfc8d231a44524868914951a463468691158537663098660872f0e5c3934c038d162cea171c2dd05c6259a038c49f08d613446ec8070974f017402c805f174d274e4e98343068e29c24e9c9fb069e274a1f6c4fb00720fb2454ca1515220e2c51e469f8d3e22a41a388c68d3f0d0c1a788b087530ea434f4115980604542d64edf891a3a4a753c0b108b93a165748b491646149c58442658c1e09943004e6d86ee099c3ff4397872e0dc272ac4bf21d921de03288769b1b363433a4e538736390e1b98368986b07dc2b84331866230d271bc04f00a22fd25fec33117f938be2ab86770c01389666b9113191138562528e149c3706540cf85612119385e10786d89ab7099c88e45f189da05342f844398a52356c87a843897af172c2c68bd69c2714b4276856d0f1d38361be838520c5382e2f490349c0f14940a34e0181761c4a6c7c14d1b1e16147534dfb9eb636026fccde71be73d346184def838605a240ac72d0e621dfc37187a31b0220542bf8ea693db1a4c51a49c9a16237424b4c68d142d229e0668dae862b02f418a45bd8b2216f23edcc010fb51b7e0a684eb0a9315241ae46dd92d2229c07789c8800705d4001431588d6127c3f4417982f21b7c36e87191ae227b418a4ded9f7e36026f3c38b06b9377618183ae9bab44cc6cf42bd857a0ae46364dcb9eb60c5a6e1c68b0d122c5a6cfc4ab0ab12d9e3478ae08eab1d943aa42a58ada132415240fb81f6042c0174b5983462d9a08fc0d5023d1dd63ba8b589b3b03048df445188a246524cec37f133930c61a18c30996b129470546358c1218d24a4c02912912dde1bf8cb4835b02bc5bb4003835a000a698c4a71fb51f9e06b87e685fb128417e42418c36090253cc28d14f1027606b809c95db158c5764d2585de386a68dc517221d34560b8910498a7182487d4b738c2a2dca2b8c55d0aa906060c085709897182c2d4416d837e05b2600c0cb22d12fae0fa90b882b30de40ac4bd18c123d225c9c61521692e0e308907a96f3013c80e4949803a25225bbc39d1dd52dd630490b296e70df48244b71868234c24d0c57913412dbe7fa905296db087c11181f519d52dae0638e9296d3031c80c42cf8aa60b3a5b3c0b923452d960ef83c696c70de41c290a096c3011c1ea848108050ec61d8867c96bf154c69e42d185a208d243ac58d0b9214ac43a47578eae340a5aec6151ced2d665ac8110939f17544e74b5b8bba10442c6822b0b7d2d6630d8fb2936f15ac20886b88cdf19bc4db487590ea3562594c1490ab1273e20890f6917721d474840e181c214323f5c5370fd522be2c685bc823f12e408f487987c63c2c43acf510f0121a62ea822b1931208e1ea8fd885970df4165481581de05e23f3c4b917a11f7605a85770c7a155433b85fe8fb70aac1508377189d1f668ac86648faf012c8d047d59d2e300a3e3c5cf1f351eae18183168f53083445788228f4f18442d5477798da0d5c63d46f38d421bca2f8c44102aa17c23bac60d1f651d7e30585ac8ea30dcc8a2473b86121f8201ac03507d244c40374735841e1ed46c591770b391c462938f0a8e03359408e43339866314c1998bea8dff0f8c37846f7834a075237ac64f0cf91bce2c6866c8de30c0c59441638342185c2d6886903ea011414981628db317247e646b99e7e16fa255c16502d6070c2aa409589560252202c02d13024674202432186a20c82013c0cf051200fc7928de5004e0d4486a40978a761e443ca87490dd6104c04d809703a91ade256857f0a2e104c8ba853a8d3b12cc22e46979c72367470144a989523772318c19b00860662317c1bb03d202941d2462d86ee099c8c98d51203d18ae77487c70b7917e61ef85cb213611da2c0c37d0c2a33e22bac217047915ce07181668ae3038c0db81668adf08ac5c94503841a176c4e744e78c0a0aa425f86aa899718347f044b58916195a258c029003a08821ccc60f04ce0ddc154410f821e0e6224ac61505de1992238c6371ca5119677c86f888930dec76f44478d1a29ca20cc38503310ebe1068f8687570e047704399842a447a1cbcff106d10e4e259847d08c10bee03384bd1e550b9633c83c085a719ec1e142cf83863e4a165c2ef07810b161bf837302c90a96220847118010926181820f22ae095c3268175062d091e0778fbf0a0509062af90c8847b18642d642318e5234520f7c52b1e1507160fd8f1e81fb007407e8df2836b183c1338604834311547344163810e029406584e704e1054e0658086823f0b547974011817e004208ec37f07890276164865505f502660608e6c812b0f3c78c402785863f12008c2b50d65003e008800f16ee08f47848b608023003c5bb801116ca09041238b61206e2d7a008c00f16ee02840d080cf0c59003e04a8b71038a04745ae800f16b20694027809916ca3d0c04e8b7900222db47da841d005a392c5b78b0b16ea3cd45b085830dce009c8e34011813a2de404a8b71023a2d741728b6f097e003c5ac81a10022147c5ba811f00b607bc5ad411f81322d947a1800f16b2013c08e8b5d034a02545b881c509421acc36480110a3e2dd408f8b73013a2de41728b6f097e06840a28b670af6154c3428f0d0fce2da2008c11d16ba003c5ac809516e2071404c8b651e86047c5b984a1034a00448d98c4b084a2dac73f8145014a))) (q (q (ReplayFast.packedGroup 6 0x3d8445b87cc9c2f163c396872f0f621c2c3e7859f0c9a11b42fb435d875e2adc5108abb14863bac202858106fa2d745568ff113ce2a5c55f858d06ba287c560844115522abe1849054943f3aec31987611a6e1d8a1aeca21155a23440a6838906ba1cc43d18aad1bbe2aa22e4cabf0b1a0c242768d6b201615ac3b08ac0875f290c1d78eeb080a1c9450f8aaf1e9a34ac87b868b126e2a54558898f00d616342e4820f0b3a1ef43878b29850a094c7294a1f880a3bac52183af101e0e6c1658aaf0d160cec4f28ab1131e0c0410686d8932310ec59443af943e2abc7a683af13221a2c184898f068224dc5588e17131d0ebe7a68a1f155e26441848f05075e0d0478543af8d162ac44c785c9075d3c167758f0514852a8e3458aa2a043179c5f34f4d880a203c521435b9e9a0d6a754c2571d5105560a684ed02a9407e18086d89573174c55c4ba3888213b40a68ba30a9534ae5ae85651a553f7e319865c8f371e6c2a5415582aa3d82695c3791fbd333e3d987c91fed330e0528d2a9983313c1534bb399862ebe5d9846b08d22eba5d9ccc108de2eca661cbb5199e11b46614f77855e31b2793c0a120213c663208686875f0ebc55947e78fce2652552c5df0bc6334a544cab10a5e2a923f3c20f12711d460e08a888b2b13a440544058b2a290c775875107360dcc0c085e71e32077c75d83c5043e3da405180af07360dcc3b086870e1a0da40fb87e70dea05841388569003e101404384929e330dcc1cd919f1e320bcc1778d651d8a1a1c2bb84bd1c861c340b380291e4d3c661e281e71d8a1a1c78c8662933b15dc34347dd82ce15cc258911e8ea30e6c19082ef022241ec3b082cf0e190c86751839b233e04744ce81dd1d8a3af434384b70c6a45ca0c0c39b233e394c819835106421d4453090d5051200fc0fa82c303be079c07c8181005e09c422d87dc9e171a2c4c74ed78192023261bc6331d6d2a6e2a88e468e230f8c8248f0a831f17340c74595953616547758711186e2eec2af861314863b5c80f902b20422aa455b8ac111a22654274858f060603bc7bb8efca0431a2c5518ab3131e13a42c7830322da1f94759c78316fd30de5218eeb0e22184c2ca855f1ac12eee31984ca8e232a6c3888c3714860ffc77586330c122a642a0902b1e0a3f2c759868b152e22fc49c8bbb11a13ace54a8eb3119a24dc5ddc06b17753f2e818808d01921982782c6331bdb179c86d4c378b2a3bac5218aab0e23407c54c902b1bda2aa4560871113ce13a42c78c369bdb1a2c7598aa315662794274858f06123dea555c37f0ac23bba388ca9715521c4455b4a478ec2155c7828c52919f0e0c777480b8b1a202a3c0c8a3148d19c60a68df88b2b2a6c54c85948cd3179c3324595955619c482e8eeb1486165480f8ded119e41747758a430b2a407c3388ded0f0243dc34589370cd2263a6f6c4eb1bda2aec49c88d113ce05341848fcb1582402e2c7825706be1f0c3964fcb86a202841bd863320460c841918109224207d46294ded955e43dc0a684eb13220c2434589371bda2acc2c78257211e1cb41af4ded829a3f2c6c0877b0e520d7c1298c5293231a2c4f248cf957624e44ca900b041e43223c0c991119e0d346f64671a0ba3bac52186130ace3582334c20f01de36043c087850f721c7c18b83190cd219c22caca9b20ba3bac5218a991a2e407c555859511a20534810899501de36046f6877b06761ca416583891b9d165681584eb21f640843458ab3131e16544f250fb85de184c31986611a9211ec2ff502186a2408287bc68b119940867b782ef0c260b2c7ea839f03ce40447629020a1eb16447bb50ed8c66184c83d847b0cb943266fd87aaa1731a3c4f250b584a6180277ccef9188942ce8b08ac2a1373d3c10482dd1df33be43de505da0ba2a5c3458a94a0bb407c555905d2055423e18487c2a0bb417454dcaa10d162a6a82ec3e309d6417455f89e70b1a0c2479f8d9aa0bb176c275905d0d162ac282ec3e30b1a366c345830913c9290e82e8a4b0d16290a83dc6090c6617fa82ec6930d1a2ada3efc0e90fbd3bae7758f499e922b0a824c7810f723efa555caab0d162ab2815cabb155f1a2c557501f9442287e3458a1e9f570ff47d5851090ab023c7c68854a03b023c7c680450ebd40661bc8fc09787083c5e148bf954222fc55d5015a22e00ba76ec3791db9402e8b28aa09feb157c7104bed859e17fa5f3c60921f90cce1b3816886630ccc1988be717d93fc63098dea9fcb13a439d4fe181de43c27efceef02213f6e307860084530c24114838f066922ee1f0858d11753f662c68da69f9f01ac1434fcd9c5a3aea7e5c0e906f63bca7e2c5cd1f953efe2e68fd69f67182c33e4faf8aba14427d6c6191ced3e6e310866e9f270f647f34f89870a021430d82aa98c3318462b4f5ba2a64112630c5b918c13d4630a90c8865b0cbc1968bf497fb2ff464742498f661ef4394870f0e3e09227a4c68b156933b62768cec9e8715dc87c4f3f9e7e2d342ee8abe9e7f17542e68aba9e731a3c4804f378876342279ac68f14793cbe184830312e53cae30b83f90b51144e2b285129e3b03340a08e7f0a251fee3fd8338927f24fc4a6852b12853c668eb8ee69e1b2ce412b8a2c9e1345ec8be4d8980c6362277cc70f1f493bae3449160886710a42194cf599ce) (ReplayFast.packedGroup 6 0x338c2168cdca3e310c42138cee9d4305347504d0589d6366a563cac715fe0f741f08ad8958f0f7c1f08ac6899b34142664bd18c122f442ff51ef8c7a1a1a405c68f163228d45058b3d165a2d0c18484ed10151b7e36f8afe9cd3114c73451ed87c62c2266cc68f165932e66518cd3047e32e2658c03d1a51305e2d285e697c71a2c4f44bcb8d162562001ccb9182e32c466c8be300062f2a885c0db2216414a8f5c5e90b5517e603585f8a3d3386c1e244cd95862a5c2668ab6a3cf15942b383fea3cb09dc15351e3a24e19828f0c6110b5936665058cfd8d1e285208fc11f1fa9333611b9127223931d62b18498985b30b42d985b5199930b663f85b119150ac63af90831cf501466808c75179632e467e8ca3185a06a42518059056201446cc51dfa04e18028eec22b16f943d62c883091c253d2e17586551c221a1a08fcf6f023d366605c8d9886f70d441bd8f4a968b1a243458b449e9743d41a88f4a8fef0a243fb4f4b86f63d2a87ac329007a04cc02b80cf07913e7e4b3868f12b93d2e4538f4a9f233e446224c238c2e37aa58ac7bf0ef5237e1f088df1f3d1b7e47c8a37141e1b7c5974ae789922b82559cefd09d20c2487a4aa78592190254fcae7154e2a7c2938ab295cf2b9c611852916292b9e5738af4833b0f840ce8e90a3a72d5c8dcc68f168d10e61ee8411087132b669f83d50ab1293e52783e314bd299e2c890e48aeb15d48be4667821a3ff2280c6670a0115d62ba8cac94af019403082a89493185403291b88fd7299c5248a570fd629d2845c4eb21152e2630c8fc08beb0d1c3c045758d1a474a1fac10d0755098e10b85f507022e2488f80f90aea0fd4017824104c53ab67568686a3b714e42988b12a38f16448e351d99b823a0415551d78f8a16fa8eac76d0c45474e1a391d29a3342b468c51d38bc2290433a87f50f8a1a2c5218a6b14f616448e551d19b1622e28e7c1fb1f0d098e131836f1a9a15ca7cecf7514fd34fe69f90f889ef13dc7ce51cd841a22e22d7c5e90b5d34f669e81f6a39708ac8e3c4110b7d445681e8235224e424a860c5651ee9365e6cb8237207d41d62c8873a93bb1a3434489dc9e7f01e405a49c1818227020afc68b136504062fa8619218242ec08040238046057a6bdc6131af52ae655c8f3e9caf030472b433383820cca76ec5611db911462af8450929300ac4a444e789ce1802824d19f222940e61bf90748a070d342814e15856a3852134c02504d1133e05f84ce813306a404c40fd870603f2183c60f060d395e2508e569f8f40e429a852f11ad101e7e3845f01623bc4824404b8096101a805c0b12015470e276873aa38337fc1b451bf820e159420c4631814618c28aac30922a90bfe14b82fea3671a248cd48f38d1223ca5bfc0ef16fd468e057857aa343032c882519b8d1626e27a9c5d31ce52ffe6fe82891a99057e1bb836906d6097c0af80b497130854084911e970f16447a94b7d97122df45c38bfea11711047544117a116045a8cacaf31d662c4a541c5db150537860a68de0a2ff1a2c456517d8d1a4632754c3091d513e9e3858fa6a2f71a2c477517785de0c82882d1050545427e3458a048bc31784345909ea2eb031c1535165a2ca0d2a8b9cfc71dc945b630d8deaa2d315941bf810703c6216c0cf516581960a9a8b0c0cb20d13f4e30b8fd2a2b30c0c6e54eb3a19603bc759871ca28b0f041e181df1ac944e609b813d0785274605789d0a26f0e147e84a198d1a2862898c3f52335448688e8e7b0c7a117288bc1db033d444e31c865ca21f2e0483e502d815e028c17c4abd8bc240b42e98abc820304041d547dba17616bc81a87da961708dc5858600a07340e446d5109959a07da882d069054d43f64538146823f436c24a811f059543de33290c989b6136405a5065814e02c40f4505d892a0df42438f74995f176465750558142171430a8dfd0cc92a0e2e98a82844300b4010822092630dfc4985049a1f212f47e3463183ba0dfc2b081570c62022c89f4ab98bb6178455c502b9cfe14421b1c3631565402e7d7913721f13f1e2ae8fbb9b3e038c2ac4f6586fe3eea7b0c68b1e113d36023819e822f045c57841138cf2197a080c11302013d0e33b865e9ce71a2c5a048f38d1623ca080c101005d300e3448c029b9713a40778dcb09fd385e3908b709b0b361471f4bed84a634925d1c45b0bfd2aee3098fc690470c243f3c25717451f262b68d6a8b9313b473943afa26614421aeceeb14860ebc55d835d06e60e6c2028ac11e9a26544f38f3f228d101631986090ec22fb41b5435d875e2aec5218eeb080a288455b835d1272208c4688e170cf219ec1bd89950fce1f242e48ac10b1e092479f859c8b9323445108bbb13ce2ab40a68aa90ada13b42e483890a9135ee1798d7a8f93288418188d112722a5c03587c9158218cc55f858d116e1c243b3864d050e094c16b8e470cc210ec8324e17875e208c468835d12722adc5108abb1dd610147f88a971e9a26543f387c915823d0c4f347c9860601ac2c78257050a385c382835f0f9205240a685f7155a10ec7b24f439442182467c8aad157e2aa4782c58d0ada13b46b54823875e0d7449c8a211576290c77584050aca0dfc8748ff11dde2a5c560880f132a1f9c4f382571c2e1594184835f02923c145568f430ab2208c4134f058b1e)) (q (ReplayFast.packedGroup 6 0x2a2a0dcc1fd1daa0c9419186790452044c1528575206e07ec33d843d20c642542a08a9921fa3a241418b850372426221ec5751f1e208c3829204854b18cc26c84cb1a15044e11481fd064a084c191867b0cf23b5433390ad087a42641528faf0ae2169433f8e790226035c81542a5854a144221ecc530a2209bc2d291ac845307f476a8a7e83fb0d445259207045207f45dd86130aea10f4387d05b07b6266424b855193be2a2c5388a1b0612163448a8f4e887b0d442ba91f106ba179c8a88c7710d20f96349831b887a25720fec229240e292c1a8833b07ca0c6c2ba83db20c615d40fe84978d2628d421eccdd168d0c6e1a88a4b240e08a41f2907b087a0c6c193867b148e0b3c54c86090c663f2c83f814517090c6e31986090636477c777801f0aa215343b08d5f1c5d10fe11b8c52887b18cc304862f19863cec3b088050cc10f962ae884b148e179c30486330aee2f9c32e80d709bd08a69038a4b06a218441148667177615d409f83e5087610f4534893513be2a2c5388a1b151e16442748ea8887b2a642a08451084215d43e98db3025a2e140a485531f4a07446158c2917ca147c58f89fb1bf228a21f2c55f1b6612646c9849685073a242ac42299496481c1a88e7120c6292c9038e711db2342c1a8833b1be607f6534893513be2a2c5388a1b14b22a045478257061208ac2c884e90a4e01ac754866d1ef610fc21e870f0d421ccc1f28285050608a419c835f03fa0b7c5bc4df394963b6454c8df29fe71a4c82147d9900a1f626f9ca4b240e39c476c85411d1a04fc5c281491fe5342e319911d0c8e342c22c8df29fe71a4c7d2ca0b168637e451a4e7186a215d4319911d0c8e11647388ed9828a3b92738cd0b1be7029426f8b749a173c8c833826e9597149c5654b9592ba282c5a18b9515ad292e1a89207149605543098bd514411f262c687c899bf15d45df4a218aea0d742f3915119be2884434c9df151621a45384a21a40a1f4c5108c770d2633765a1909b167931de51c89cd145221a6208886897ab184c5e8c5e7103b18cc5f3865d0eda368406b8e7117a1055653a857510462074349815494eb18243198c530bfe29d43b084bd223615ec01680af04dd292e90383511be615d45df8a7713be2a2c5388a1b1502292c87a8a8e977f1f4c4f68693165a282c3388b4294433fcc51d47058fa615d441182dd18ee3fcc7d282570e0a35c43948cdd1a163b645058bd513f50a962ba8823240a0f641e98f8d14422efc47588f511aa23a446882a511fd2efe2ba8ff312fe417c3498a43088201ac5a18b1908222efa510ca2b144628a451d8a35054a28827f9d209142537ce308863309b21d7c3238d1d1bc33a0433047e78c22419c2318233240a0b748fd8c771bc20c249048ff31be61f9a6f0c9e713d627ec5008a1307ba14a46f05209966619c45a94c77947227345158a23147608ac220806b18ee3b5c5cd520786a229fa902c91f12c6249c44d867112a5480e47a88e32403149c4744b95845601ac5ca51fb95de27d45828671144d05960588164a3db240434788f496cf2d9c56b4c278ef628dc6b88c26a36b2d4c50991dd11fd45e62c88ea882ab257458c8a35165a2d1c47a815515ad410e5058b4323ba23d258ec1ad1e4513663198213223a136422b91fa89b32c7426c8c5316ea3c8a7ddc3a323693c668218efc9de30dd4819857301623da478c4801861220022cacb430b2a2c62526ca4d14d120fe41f8a868dbf2cbc58d86df0ada2cf2750c8fd163e2cc48758b42984f23e45978b1b21d62cf236fca87107e1b7a60ac01f010d2ef67778a7e958f3eec22f8acd01623bc42ab45bb882216ea550caeb160a104455048bf958e22fa3f3c7e7147122ee58d8aff1dfa2cf22f1c35d158e178a44fd1ed15c120fe51b838b141d178e2ef85e3177a20fc60a81730266309a446c99923fa3c7c3dd905b0f0635648bc4871913e2d3a425c55d10963eba3f3c8fd163e2cc456e87e712c5218e58f8845960a149c5a1483f91fa23a447188bb11f1207656c8a3711f2283c59e8b2f12c201ac75046058c0a17fc31f8f22901322344048845103a218c41f8870a3ff44841ea8e7aa3fb417c1f1905a9e3f167c78f858d16a53df62c684e91ef947e683d91f918a5208e49a88c713be29645388a1b14ee208c547515fa2be2a2a767c69316793a9e010801f0c7e18f4137845d0c0929d66af82cd074a00b47534a198aee15524eec5791f31115e22b88c58c7a17fa021c30700860e623f5c689118a3b3c34687ea918b1a2434689dd143229d44628d6d861235b28f7c67f223617fa850c45d227a47ba43ac68b0d1a416c4cc8a6b149e21d453d4ba38c0201945d1802e963b18243198b1d0cc2428462944d989b2314c8fdcf231abe02bc5e8c57b0ec12c7634e8bd09607446c22e868701620e9256dcadb163a07bc581415382a6124250cc689143147e6304863317ce1974850802d0d3947de3458a16a3eb163439d51f38c1a37aa8f8c41d1c9615c28a0c8531baa15ca805c36f19ca15ca6eac0af04e2339267ac67b0a2133961b481c106dd212e4258dd499bf3ca4125865c837306e48a0489f946e095c4b0484b913e44ac805884a99bb288c52c89eb127a3fcc56f45bb8b1a16ec77d859c886b13a48b84433886610d48f88ce50856337a219ccf50866) (ReplayFast.packedGroup 6 0xc6e01f8821063512c657c868f16110bfe02282fe892f25144a089470b3247d2193c68b12b50c6e53f831b007e2d7424b8abb020a0e0c19381fb0962149c5388a8b14ee29645438a8109b229a2293c18b0a4e26642ca8add13d616344008c308b2b062c82d83e30d26282c5a183090b9a45c2293ca23147228d45138a2b146e28a426cc5cd0a4e260a258c03f063629fc55d849716ba1a3454191f713321a2c82d8a7b13aa29cc527858d0612341218dc03f14fe2aec2588575092e0c6c5458a771436277c52c8a8715022a3c538858d08822aba18dc693063628d2258c03f14fe2aec53a4497807e04141d5803f14fe0e0c7ba8565157629d42ba8497151629dc50d89df14b229a449a8a8f0b22422a24bc03f14fe2aec1c18a750aea3dd42b2905b20a2417c4bf869309d611045058a35168645e44ae43e587ca125a228c6091e89013611585cd21c63d3a025c04b009a0c9a21ec68f141510d6170893487eb0d7c74d8253064b10ec73d43238d16463c5ec8b3b0bea2b52152c6f311ae13b446c403f86f60c9401f818f8aea457201fc03f064a0fd453f85750702063c120843d06460a94228830909610c8e01f832507ea29fc2ba818f048210f41c08ee101d21a4c191418f8aea10d424b870f071620fc5348a5915022a2c538818f151d125e51c8a29147628dc51a8a271446063e2748527031d10d61c0821720ce3a345c943f5901e00fc2ca8f510aba10d41fa84d9092e28da2cac80f14fd15465a1868f16a910d6192880f0ae90ca63448b40864b00fc3078325065210d47a88bbb0aa216541c4837b0dbe11448ae870f8612266452687c90fbe0f8c431858d1f7e1ecc3908ee90b9a1c3c6cd47df95962b5a3e4c7c90fa717348af47c9949a417c8fe88a30e46457c184858d1dd23dec387c4e913a51b7e01f843506520dec1928bbb0aa221d234fc68b13dd165e3458ad08b2b18cc86b87608aa318cc10b864720da0eaa21ac03f06520c942a885df0b2a165c34f90411dc609041848e8517b21a3c5b38b4316320f8c21a469f8b2e165401f8329064a15446cc824106122f64338869f16aa2c8c44f8fd88d3f1a3c5b38b431efa2c62338cb3d0ccf1a3c5a845978e0a16561928c05231e0d1c333803f064a0ca42a885df17b2090433a87ef0efa1a2460188a315b62b242c68fe486530c9401f83810ce215442ef869f0e0a0a9436f83290b2a480447a45958dbe35f4742818b0e1e1f043e4868f16862c642c6822b1ad6145c2df43298e0a1b7c0c587d3067647b46cc83090b2e2d245a185950b1a07ec34d87df06511f4e8f6870f0e461f046cc85df0f921f4c2cbc5970fb31a3c59145978f9205342b68d6b1a1e16342cb880b16a91f4e1848b43163208ac2c685bf0672147c6b547c987ce2cb2387c79d1d42163439d89fb140243ac50546df83162c1457c88e313ea2bac3e48aee854b0a9436f80e91de51c1679a8a348d3f19c41928c05007e0c9433885510bbe199c60181130cea1fbc5ec869f22f61634379873b22fd1bce27584e911c91a7e33a87ef0f3a1a2449d869f0e7628244ff90eb13f11a7e2c68e728ce30c9401f8f510c6615a487685e7042e191c23f875e8ccf1a243458a328aa3085c70544b192fe12c42a84497965e23e45a68a0f0ce22a1a21ec49714690c9601f860f070233e401f83f5064a10f440784d988a2125c8ad830912fe13642a8c8c711d223f427686f31861136624b897f09631a4c5458f0514e1125e5408b2d11ea05347d2445193da286a21ecb2f146e23e45a68a0f029a203c6fc8a86864b0c94407843d22f9111e34689d4887b1a2c1a3843d12d20c24223868d14f622f4535858d045613b43368d6b0d42146419c443d868e176c33a87ef0fda1cac3908969087a114453d8a6b0b1a470a228cde718620534477443d94e630c45934325807e0fd41bd8998863f048c2bc855a807f0dec01f42a5984e22ea114d00515e905565908b470a4e2c1a089c347231d00fe0aa82a5045229fc18f8283007e2eec24b403f854a08a401f811302aa29fc18f8283064a125a141ca87050629a2192c43d20f6116c02586090c6604248ef83db133247f41048c54863f15d45dd887484530a940aa8113007e03a453f82290aea0c8c18f8451084210f42a08a99064615d4663869314862d0c2088b18864715d454089df151629c450d8a6915662a3a18fc575087a15d48a187d3063e0b7482f869300d6282c5a18bab045640f45cb431f8aea0f6a114cbbb1a15055653f82a5063e08a40aa431f854a29fc01f80e9063e0c8c2ba8a9912fe416c6c0877b0f0a35c43728cdf1502231c6c78a1a86471844319907b09b21d7c23c8de0863f0a9453f803f14ea15a42ba88231eea0c7c3f387d2854b043401f422997aa0a920fec68f1685044e09c803f83fa0c8c76a83250cf2044c1148a7f007e15d438744978aea125c1ed42a58aea416c4cc8cdf0507154449a403f8c6600fc8ef4229896219ec33c8a7f0452179c1418faf1b3e11e471591288507179c40e8a20845305540dcca851f5d044e0fe83230cf619e41928ed50452044c15285750372150454c90fd1eae3a2414185571b82199c5c290628ccf1f6440285a510550a0e54c8541213a40dc141869f0aea10f453b893514362a3c0a68c0c887b0d0c8c542838aea2efc64289df0456))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c2ba80e70ebe47fc158857504a609843f5814f8c66053c1ea864686371a3452042ff935214c44c742b181ce15d43af9035056215742f48eef1b260a2a171c1c301690ac62ba875f07ee039c440830722420984705814f8c662c0c32340e78aea0b8c0738bbb0aea1d7c81a82e301ce098c013860b18a618cc323866116ea11fc17a8eef070e0d846a58760825718cc0a740e78aea0b8c3af80e720ce355c31986470082420a073c5750ebe0ff41fb8f8d0c1640d4171802714b60d4c6ed8c530c66053c67c838706ca09b407d8ee501ce04ac88742158c161d7c4c08d57042a18fc753826f05610b8e705857481cf09b41b280e7005d0a0e3b6866084c711e43288646829f191c30582410cc21db40a742418ca23474323422194a60ed41b4421b83662dba10ad11d0c8e09bc059814e8427212442741db8abe39420dccdfd204106061ff85e708660d720aacddb09b104368b08cea821310747da8602807f12e425b8686804f00fc0c0802681f30b3c3e8404b9aca1bd44ce40438d122b52013c03f004e3a8c013804b048203e455c81091c56010c01f80f9021206e46cb810c808703e4021857513321f4c01f804b14fe1854084837502aa3a3471582a682ab03e402185750372076c4cc804b14fe18547a88109063a00fc6cb81fb004e3eec129829305120d9c0aa91b50706187c2f38f4282ab07a406a909702a9076e0258a7f1ea206e401f810903f6010c07c8027207e076c129861f157205562ba8155111906e601f8d83004e042418e8ed8809700fc1ba804b004e157c7288a7e809700fc07c810903720dd4110804b0bce0eaa0dcc03f004e03e408481b91b05076e819854f0d0d010e07c8027007e0dd4109860f1fea010c10a81da8087010c88f4213804e00fc1ba8ff50426086a0dcc31d0371086e01f802701f2042484a8d9706ea086c0ed804914fe3bbc20283a1204235bc43a826315360dba131c3670506410a0edc03f06ea454c0ed421b86ea33e2109c60914fd076e1b486810c0104a62af819681f300fc013810906ea085c07c8d551f7629fc7ba854f021e0da401f83a1042e38148ea8e290b29043e6a98eac81f300fc01383751fea00fc1ba80270212043c10d82130c1633e410b808f14fe18cc20281050c8e0d9c07c843b21aa039c098812915322e1483e88d111aa23d447488e309d23b22087c3690d024472084c03f1a8204e488f41058c662e8a07ec2e315220b8c21a4027804e041453f8b5d1ea200fc4f983751e6203f408485751572479c54c85410bce22fc6734109807e043c75b86811eb5041607e803f004e29fc088860917a103f601f8375004e3cc410b8a7f13e618440888633080a44741d08367020a04441ba8f311c0a03f417f8d6f032903f631a866103b633a40ca4027804e00fc07e8a7f06ea098c8058109046e0d4418e828915720dd47f8810d8bce2a642a08cb8821303f401f837514fe009c8058263021217d40864109807e3814319826d204603e4084802e84c703f401f8263007e0dd4013900b063645042fac1f506a10c6e01f8a7f06ea03f4309867d0c66191c23d847f0cc238ac3af4027807e03f41ba8e0514fe184c013831b0bea0da46a683a121921a048e245f5804e2ae401f911f06360a2412f825301fa0dd453f8ff1186e15d40c5802703f617d45478a6915022a1c4de835c8beb0dd461b86130cfa381436f83a32192198430f85f48dbf30dc7de85f50c3e1a1c5c786608beb413c1c18ece82ab05541c19040863703f401f8a7f004e184c88f831b03ea2f4408642838d260a0a013c03f06ea03f453f86130cfa447c70282630426009c6ea85f506d20e848648e2b0b2917d66a98eab0166178e31d8ebc804f184c3198f110c8e11ec01343ab86ba10842a08e2908650e0e6678c44821b0dd4370885281fb03f41c1810d075615a47a843ab870603f401f83752016099c2ba825f07563a34086837520163bc41b385e3021a0ffa1d5c619042e47aa1c1c03f01fa435453f8f510ad20e0c1d581450a1d0eae88f83ab186e0dd470291330bea2ffc4be8a9c8beb185432f86650d023c6c7cb43838756179a07ec03f14fe03f408685690de60d4207eca7f007e447c81b90950bea1bcc33b83831f1e1b7c4638a591516277c49a80fd00d608ac5cd4383807e29fc88f85f5212a40dc1ba86330706101436f8367118e296454589df126a29c453b8a8100d608ac2b68b7d173a419469a46f386ea3dd4777831b1aaa07d4370cdd50fb91b7e01f83751c0a1b7c6d0876d0dc20da41d086228dc300fc53f86df1b4243545bd85f5223e425481b837503ea294c20283671fe51b7e01f85f5223e40dc84a869312ba23d416e8693172917d601f857514fe18cc1c18609223e38a4013c0270cc1166634588968b2b1844293c6810cc1112637086748707447418d43518272350218dc37506de33943ee4283918e2a2c8ee89de81fb2964547844114ed00fe07e831b048203f418d803f020a0a0c1a884491fa639f2141c03f01fa2aec53f40fd807e208418d856101fa3d4453f40fd8b2a03f41c1857505050e0e18d803f070615847ce40fd863600fc1c1810501fa2f342b085990372149a2cccd191d85165618d803f070615845de452787063cc207ec56102b603f226cc63f0c7a02d21f2cb430b9e2d22141c3e50505) (ReplayFast.packedGroup 6 0x227e1ae888d8a6e1ae2440c68b1091180e301811690eb0e6c12f8ebb22963a6431c8869807e1d8a432cfa90db22cfa0f7c25712f1045e08b81ef10020834344868b109f463c180884b8db22d02400c027236507be08b81ef100208343458e6f1f0e1b64189871b0e16255c4248ad111de314c03582530c992006013811703de10161cc868b12f225cc79789b50b1a3d3c115804d0f661c8434d83390a3a26a20f7c1ef07360dcc202870d0292083434587bb0e6a1fbc33a883f1002212462291470f6627c44fe8d711a1a27a2424ca07203e2cfa41fc229228e27823ddc91d228e25620f7c39b06e61014013866f0e1a05240f7880107323db43d9868b1ae2265c4d48f59135907be1cc8f6d0f761a2c3c18997135207bc4cf482392062414489890d12162076184858d0a551fae107901e8fbf039c601411781ce045c60180e7004e207434589551e122b3c47687df1e1a1faa40ec0e7004e18cc3048fcb0d1625547848acf11da01ac501843f0dbe2cda08bcc0307360dcc01384050e1a202c40081169017057c3458b3914062cdc5928b110fbe2016180859110c920061cd919f06e605842ae8cf900960b941e2813502863b9208bc1170cea1fbc6c5868b0fbd1fae0358e1e8a5714ac2748fe88fcf1c5c77447df9e1226cc45c8a0287c71a2c1f18f090b411f761ef835c8fa3078c3e8824310b604e47b247d386fe234a3e8c2d102391f26068834a8f0f11640fb4513820e144a038c0bd00e11df60818f4c8b9311042e4470f869a2612379c68b1eb90d8e5e483628dc313a487244e78d121a2c4798bd90d7226e2203d1731dca3f9c1ea840688c71594498421586fe041c0f191e8829f0dfc7e040e781ce009c0a78185869a461a0a7c34701cd04ae53081850e19039e073814f042a15d41bf90c10256463a10ac12b231e039c0958027042a45f20a7c12b231e039c0a7857506fe18448338fc108c60bbc3878d2488c7053c09580e70aea0dfc3088fc108c6419c013811104ea1a2c4b98a0713d227f448e8f631395053e09580e7004e182c3af86f30dc20e146a884e704c2053c8c746f381ce158489b86e181ce04ac01386e1231d053e3af8215029d0c9e0d68272848324448aa8978825704ac145832701ce04ac12085e11f5a17d41fe43278d1204ac5748689064e1bcc2f086750fde1df409587870d162f6480b8b2a8f0f0f6411e4765870a065414683c48de70c9c0738435870a2e22193c689025609042f0832715d217d21fec689064d04ae0738611086a15948cc8b5d0aea40d43af86330b8241ec1fe812b148e0b3c37990a31ade3ccc08381948de7364c330443581ce419c21a83850de615d41778d2517121c3e0d6832104ed1bce1c2861123b21d7a29ac5350be910d607380270dc215d4308837f1f82044412085e10de62a6433a85f50fde1a2c4a1895712a210d449146f381ce009c37082410bc22f2c77b85f48dc3184481a875f042a04ac80c8d0a886b13ac83a4241804e46cc07382410aea0dfc860802719b61784013824101ce15d41bf86111f8219d43f7877d0d16267c4cb898f07ba42da120c0272096182c07380270482085487486891349085630590e904290906073802709ea085412085351601090601380e709ea0854305837f0ebe0f642f086750fde1df480b8fc1135e1a3c4d6421586fe1d7c81a860b1f8218cc12085ff0ec6087421a82148dbf08ac5c646b981de3edc33a46039d1a2dca224c68b12f110d61cd90a081db03bc840912481cf03b407384351b822dca21ac0e701da18642d7837d23b103b601380ed07571a2c8c040ed81da0b5c01385e107561a2c17f89e3086a081c57d871b0df61c2c7bf8287045644b40358ad0875711241d585958d1624721d5c4490b2a178418086750fde1fd43f68d8b0f8a1c843c3868b1172225c4098937041607fc075895704560eac4a68b710c3e10441c48b8b0d7111262ca80ed05ae178410385f50d1627a4456806b08920a1a2fad0b115f51706319911c8b2b009c1cc80ed0d16009c76b80e70bc225cc450898f132e01ac33a87f50fda1f143c3903d136a26a411589cf08222e5c30f86b9076a2e2a076c0ed06c30d340138347230d03b6076868b06c210d649b853112990d862f083610d16081c21a8ab113ca08ac57d871b0df6093a21ac0ed0a620d842f0868b13c6081c57d871b0df6093c1158b1286c3009c17f80ed804e17841b083990d16225c48e8813126e255c180822b0cea1fbc3fa87ed1b161f14390878701d638f445c8b7101da07fc1c483ab0c3e1a1c4db894c87331a2c488436181ce17841b082070d16363433a87ef0e0e362c57d89e9115a272c0358b2886c3009c78580270732178434589731142265c4da822b0cea1fbc3fa87650f8a0d8433785910b7e10444d443618ebe11441ec8360881b0dcc1cd8404875708ac3f687210fea1f142e089cf081a38ca1ccc0270d161a248c78ab51372256c1808475162d0dd62c88db686cb0df47e84361898e46a217fc2ff0a722632145c68b0d12370c2988ab484c7077c0f38154820b1a2c344918f068226e2073c575206a1d7c08280e70bd218cc1318647051611fc7ba435186ee099c273431d8c1633e2183c67b05550ac61838047073104162ba82b10ebe26043058d57063a29fc0208104863b039c2ba875f23fe)) (q (ReplayFast.packedGroup 6 0x45fa2cac2290d1631242c986750fde1ed47848c4487c708a41f191470b2913de180858f224a1ae438d87150f7213dc34d459587c608a48bf869f0b1e140e07785028a5714ac8a385948a573ea43458e6e87fb45fc1808fa90b310f8e114858f0d16267c4bc8f2f0a5626a2114c46507c6186c11485631a9108a61f183fd0b421a2c57a88f104521ae22d0c46521f61a244798bd915d21ae22cbc1fb17d90ff61f183fd0cdd125e1cd8eb488930df47fa43fda36643ec23243e3892e165c2d08b4508ca158c3068fa107fa083c345844907c516868d98597892e16842cb84650e4a184c2b185930c6617fc78882530b92471423c8feb1ff21494074868b1392248a2e4c59313260b5c81045a188ca125c392866f177618cc788825305fe19d43f7872b0d16138e450897312f235b44d64497892e138c34588f317b2112435c44e3a366125e24b84e3081a165e5e5820f1101138e206866e892f138c2cb84970b261a2c44f8af4892f164c2d085c90ba224fc35c86751242125c3f745d186021cd4107868b0fde1b6433a9195143917265dd84648b43278435c869e8b2f461c345899f12f226a440e89b489c7138c34588db112e22cc10788991b19144e39e8db088cb164c013846480871a2c02144658a2611941b081fb0b420c041a086d90b2d16862328be284930924622451388ca1a2c4cb44658d1a1784232896b08ca0d840fd85130d1614d64ea83010db229ea289d04d08cb0eac2d0836103f611943458689109e087c0fd868b0a2616042e48a050a6a22e22e4c6d91dfe19ac1808e6f0f6627f461b8d710ba2110442445138d16144c4f790bd0d7111961b081fb0d1625cc4da858d0456119412745a189c616841b081fb09c645fc18086d922f516861a0917e8a2722e438d87b907321682271c68b11410d86271836101ce2762271c4e306c21bca271c68d09c6176c0738513041a04cc29ac71b0f721f742d0451386c2009c82544e386c2463222cc5e7023d0d861b0804a889319cc344918f12b61fac5a043e38d1228cc0828d8c876f0d341a389748733164c3ee404d8b1a0132191c5cd115d0afe5a291d28413157465641818aba34fa099c33f2399045e30c87da81b303046f140ab82663c7203fc0ef102901de0f383c68097036434080e70bc2045c1bf807701b20e6c0c0807f1e42012c2b28e7705360afc0cd407f81ce178408b807701b20e6c0c0837f01561b2c1db8463020e46fc03f908d0056100c65b404b8bc2012c10442bf833e038c846418181b20e6c1cf80770096039c2f081170302252409183231e420ed413c816f0bca0b440508e37184a317c6448cd717f6433c0a782bf034a1274147829b19562edc02e8033017237d2191c0e70bc2045c02580d90bca0b440558243028a3b02055c04b01ce02aa0c0c56102bf183c6a441098c8212fc2628e7481b3039c2f0811700ee1f4c02580ab1cee0a6c23140ab8bc2082203bc04b01ce178408b80770c3a43a42f0802702220c8a03bc0ab00ee039c02585e1022e18f431f815f1e4e03640f2839b073e0dfc42d8139028a0344231819f032a386c0c08677208e00ac084415f80ee449c025863f0bc2045c3e982f90192118c07385e5004e46cc0af820d0d121a2c8c78c3f04562d020afc689167628344af853515f902ae02580e70bc2045c0af80e70bc2045c03b804b0c7e02ac2f287d1076a0e62055c63f0c7a18c43e980ab0c450c8e8d983e318050366073839880ef178408b804b00ee0c8c34185e1022e012c03b80d906450e6616885e51b22090a06cc04b01ce179407385e1022e0dfc025839b1806078c0b78399041a31ac62f8c1b076a314442d812d0272051405f8bf11c3631a406c8bb88733012c40043238fa61a1c8168a630af501de02580e70bc2045c03b815f8c3a053a03bc5e1022e057c341807684131a24574832280ef02841ce856106fe429c1688555029e17ec22c81f91e4e405403b8103222d057e07385e1022e012c3e98a6309c61a1c0f18f4702be041c09e8e4b0301057e2b0837f1eca066453c82cf0c0d012e07385e1022e012c30a82ef1ede2ddc3e9839f1d8a37b2025c0e70bc2045c025863302be04442f080270a2608220afc04b0c66039c2f08117022218ec1398639004e112405086390c621a0481c404b81ce178408b802710960444025838902be0e64289c111041a0f8c3458e6f0f763e1c5038a310bea1bc429283d90a250f8e106868b1cde1eec4c38f870e362b4c57a87b907c5057e42580e702be009c405444988c21a2c7848955159e2c9459c8f0d188d1016106868b1cde1eec7c38a07146217d437885251f2620fa1ccc66f004e0e643458f6d12f21ecc79782571e79057e2f08117109604440af844902220826013840482bf039c2f081170ac2212c0258389022202841bf802702be08240a485570aee40440f2885b033508263458f091b7e28b2025c1110142178401387d30d0e0b5c2b5804b10160824224c20d0d1639bc43287ba841319bc2c78209120a240c484890d121e0c242e4420984123be4224404b86fe18c42b0804a9097039c3efc5e70c0741ec5f386330c120bbc17582f30cba36b41cf87611c3215e438691f8822f180c3ef811711460834344868b1cde212a451c6031001045e08b86030fbe0df4013839b1d6a463c8d991471689) (ReplayFast.packedGroup 6 0xd4c0f38eba8c3b279c19f89948c373f1c90145d19e4a197a21ec43d092f18cc248c61108a616b46c98de088a738a47158660887b019c308843d07aa16b422984bd1d62009c85285791bfa19fc714866088a718442d685a9004e114c108843d00561a1c0fb84bf189e194c23084351d1a36bc67580a32375115675d837d0cd510f621e845e88a73654852843d959a12fc3434291818e41a2137c05300be129c359426d822209ca0aec2410ae90126598822b140101160fa84530c1209b40228d5f239211547ba80270c660e6c2ff85611b2a1a7422e876d08a10116229863304da114c21e81f5052215840228f750d0e2d8c228815d1dcd0116148826d08a618240fa90270092011476e826f1e4a424a148c45304da0a4422ac5e708790a4632380270c3a1a1a136c4530ace11542b38453087a07d42d28f7513e618cc1368b63052218d413791a30d0d10f621e84538222427221ec43d0ace07d42298455919e087a229cf7516c62f9a21ec1f5087a044469584531896009c10f44539aae35d483d443d83ea09bc792909d0c6e182432f415d814a3c8c75584db087a05741b387570ec110f60528f2306f23aac06580d509b619440cd81950ac201248138647004e365434e438186ee125a14ec43d17762852136c26d08aa3a1c2e842938422185c2b1829301f63fea125c02712ed08e61bb89cd06fa0e041a98a5b1c1a0e1433d867904721074125842307a618342108491014e02c4500802113d605a40a68089175e304211cc9fb1422279c20885d506fa0e041a98a5b070a19e466584530bd2179c4f5829d0c36315c11c8c7f054230043da423984723a04659461b93f62844208837d0702296c1a985d519960a7433c85ac853b0a742d28bb1197e11bc7148cc488a728444f385d513f610441be838106a6296c66585e70bd20e1433d86790c361694229461b93ce27ec1be838106a6296c33d861b1422175420887dd083a092c1e984908fbb186c62b8ccb0fba31fc11982a10f6a300433947dd847232cc7408dc10cb620aa3edc3771ab6099c62c47d18f8e452473347bb8b9a16342df44ad8d8a1d2428f84ad236240323dad03d23c51d5e6a58ee6896b185425a865b05550a8611b903d05411cd66ea816710a51c3e0528e5e8dff31fc2568c868de310ec7c842838496108c794828288730e140cb434f899210e21a4c34f06922a2a365ce9905550ee61be83b90cd51a7e85d802f04324672339c619042216b2335d175220918c67c480e68a8f15b42a3461d843a446a306ce4b083a1552303c99b14462b7449e8adf06062e1a2fdcabf163e2c144618adc8bb7081c6e545d18c2e1d7c22a86048b93252c4a7889b22b2249a2ddced101cd07ce0f98b0a832f159c0cb45a18cb21792190c6090641166667089b08b2b23fc0778b068a6b2c1407788fc8a5746244e34529829a26c2271c60f09c61eac0fd82ab054601a4129817f1d7238fa271c7150e3a1ca43718e3f02fe094c03487fe899b083c2e585ba89870f7c3ab8bd68493083c124449989d214a452243ff89ba0ffc2a088bf1532338c247c4cd16922b9c56141538ac6054c63a4471843e0d82229cdc11b5e034424d4405a3b62a221a7c34f0e1d0fce031806500c2359c15442938ac639a41f984530526126214fc29f1a2e06e214fc29f048215d42c9860d17762f42190c4710cb90a7e53f82418372208403dc24100f508562bb90c481ef159c1bf901b227e03dc846407b875606e403d821521d2041c231848f1ff101ee0dc82150ace3f8c03d41038ace186c6b0407b8372078c03d40818982130c343407b837208542b3837f0cfa06e41bf810307360e7c10a85670c1a184c03d901b227e03dc3938c05064101ee10a81b900f60dfc0408056820706e410a856706fe0f14081807b053e044433e8613205a298c17c82c91d7a0c84202898a864319d43f783210e6a46ca190c1b902221014411429f8ace0dfc710410383720dfc10a8567203603a4710867d0c26301433a87ef0d12362c0dc811123361cd448b408182060202136c455161908560dc8593009607bc81d826d06421594874829f05320852190c1b90096164c0f7826d03f60c848d986890d16010c5ec86ff146509b61cd87d30512394a0acc26d02b10c860dc8593009607bc17783212042185417785e707c62fac5e244658c6a40421f1c5e7069507be10f804a8373009c1d58027037207bc53f41b988ca07bc2ba859307c63994271837704ce3ad472383a3089e06e2271c46503de15d45dd863309c61a2c23281ef0aea1834737868d142e22f45398a7b14d605342c684ed0fca1e8c2a5843b0bfd138e0f7904c87c707bc4eb81ef20961a34345820f0a6909b6136836883df07bc120c5d90453164c1ae41ef804e11941f185631fc60f8c114846503de090439286890d16463c497895a848308a429581ef87c611940f78725236507be11483e30b1e11948c381ef0d1625e412089ad09c61cb484784ed135109060f7868b0ac60904281c7ef05ff0bfc33a42418e561f2c12083fd93223a7a0f7c68b03de24421f1c22907c60ff42ca85030d162f644f784f70602473a281d1470a0516561fe83e3045246cc27b81fb188a1ee43fa8cdb0ce913de692887516e50ff6114859507fa1a7c180868b1f52250a1fec50309ee0ff2281c58f0a06))) (q (q (ReplayFast.packedGroup 6 0x112620e8c8087170e2c63e442d97b6038c640406d81a2320c0368c85086231f4215840398fe0e2e0538d2080db01b4794806d014e322c1c58d2118f90e2e1c58c8701a2320c25280b7019e03140668c73172e3074324846f03b2160c470438b81a2320c252806d016e391420e8c7d1902017c2348141019e03140978c1d18e62e5c5f981d9056a013c0d28db480db034464180b718fe033c06280cd00a61284212842d18e62e5c60e8c7d1912016403686a50066322c15a83fc8067033c639805301a2320c25080cd183a03145cb805900da1a8c2678c7b00660e2a1fec6b1076f0694192c12f17e500ce0678c73018a2e5c02080d11906033460e806d0d461bf419286ad0ef2128405b8583035213543218032864b034464180a708ce11ac640823187aa395422f840318da17b42d2827b186501b602081d908ce11ac64083d500da10042838bda83b3206409d8bda806701040628b9700b2033460e80cf18e6034464184a100a600cc64083d5027604bc5ed8bf301b601b435386a30d92133c806832480db08c403685a5186500ce0688c830942014c0628b9701a2320c2358059019a30740678c73016e44ec619803310fe09fc35186a90d5a1fa426786ed0ef231ec3428c870b0634cc16d81d881c705bc0b98c0701c6404a1c5c685190d0c9664382878d0a31ea123c36718d908c620187d708ce20645ed41fd9ee2373203dc07b076d05fe0bf8621115105fe2ba8a8f14260e2c51d410b89d626f203fd15f00fe28e41cd810b0aa205ee75d813f059504de01180b502ce097c1b6407f83fa2d5409b810b00fe23f430c837d004e270c0bd8b0522da33e45a18b31029a05fc39887a321d62c7a0bfc2ef1d5e05fc6e7417b942204dc01389c3067e23f40778b4321e62c7a09bc5db0216078c09b83891d76154209bc10b00fe18648748b05168610d4598819715ba07f45aa8abf07ba3b4c2998b53202e1704118877a80ff15442ed8b43048e2cc4085807f16ba2c142758b4d142204cc38e878312562afa03fc8fd026e2c141238b31029a05ec0858b43004e270c03f8dcf0712287c2a84247821605ec307837d048e33e458242478bb62d34085817b0aa2112456e84f514220c24555820d0a0105ee2a885db169a2d4c09b8b0502f61f345088309169a042c55f83e10bce047c86d833b0c3e20f42cb8ff682f7176c38c8133142104de2a88b4d026e176c0858581166218541778a11061243a447e814d02f6373c1af817f8712094c22a417b94221cb438c8132826f042c1be916c8217258c1fe88fd0b3e15440858add0e4a28e401389c3026e2d340bd8b53157209220bdc59f0aa2042c56e872514720ff447e8a11004e04dc5a68b43138605ec598814d15ca2afc18486130c662c7c300852d0ada13b4129906f1aee0cbc77a413782162b742a8817f00d2184c2cf856307f2126c26d8c75096622247fe8f8320223cac09e81370cb60f1a0bfc0271386167c2a8810b15ba1c9451c83fd12c628440bf8b4d1da22c7c0fd833f15f6091c38d8fa716a505fe01389c30b3e15440858add0e4a28e43098b4312c60ff447e8a1102f62cc40a6817f16a618cc58f86011bbe094c3d0870b0c9905fe12b9155110e19320bdc563064a2eec5a9410b8bb6258c5088afb07fa23f44b18b4300d605ec5a68abf050e167c38d87150e3a1da46b886e30f5e11cc8d4843b07b205fc2c285350a96258c1fe88fd050e1c6c3b491a907b21c2c035855102f62d34308830d0b3e042c2d681fb050a37942e08e530bf62d4a2a5c96311fa01ac2338b43001e3ebc80e808d20622cc45a98d4b134514d607481711f5e2cc46ef8b1e82ff05fc0748faf16622c7c2b6852d0b150a1e5a184c9157d05ee186896307fa23f4035855116862b9429a84c70a961c6c38e870b0dc6421c143858905ae05ec228814916a61c342fdc257147114d61868ae50a6a17ea2a5c54b12c517ee4b183fd11fa01ac233855108ee3e543b385c50f62180c78f459f8b3e176e01389c28b3f2c141fe88fd12c628441808b1f10c6176a29ac3df157d14062338b050a6a40a418b90730e3a167c3c185008a972bec50843fd8a96258c01389c307fa284457d871d0f0617ea2a5c37f0aca152c77785508a970ff456e8027138615945a98111147228445a183010aa2465c5a6858f064a2c7c8388b3087fb159c1bf8e510aa10c964b1825713860c042c78ae5116e1cb43e683fd22a9091e47e832507b20fe45828845048d0c9647e875f02c607ec5988dcd029a13b438a8ef51ae2094c192854a907f22c407789f490570d344b74823867e460a410c553223520760ba803101ba016c02984af056a027c35886d70d4a0544037854308ce1172406c0b91019151e2768546865b453c1968bfc902b2a642a08aa4901705cc5db47018e02079405a480186e63eca3ffc7eb1696083448c47fba05a3daa3f5cb4b12c11a46015802d02221cd20cbc37f032d0d461a6861c85631a441bd82b1131e1a3c7a442b19e920cfc85c41a18c323544133875f06a20684158433d860208ac3fd8afa85bb0cf457d82dd229912d6177837d06020e241cf8ee91d8a1c5c33090db03f612d4025462b86020c343ee83890c563ba430f87171af607ec02547dd8c6a0b2a170c5cf05c208ac8a68afa8eaf2a8c55446b385c218de1038e1c8c6b) (ReplayFast.packedGroup 6 0x2f6c87f86ab1a4611740c18c7d18fe0f2c60e84fb084e1ada045c47d00ce154c0e18821072600ac0108727011605d626c8eb68137026c60e82d5190e05d41678c0682eb026c60e82d5190e01cc5ed8177001632140eb81c700221afc11840118dd6004204dc41d00e6026c63e804102e9026e63f8c85024e2fcc28d807317b6109c15b82db02ea321c04d8fb91a5a322425786511915026e63f83cd00e62f6c27d80530062016400080db0a360adc64381bd05b63ee420b809b185a414c8858e3510ee1b1c367830518da1d043cc81ed07da1b6429e42db89f61e5c3a742b7a222351468d417598fe32140398bdb1906002c0ba8c07024e2fcc15b8c870afa12840d9812485ab01cc5ed8031190a000405c81a902ee15fc726800b03aa119c02086eb18fa1d3468d8c7f0976137a166c0b904ff37045cb4205990212fc3228c8a824330cc13f80f39d0231ca005c27d001502f61ea90071a4500d60938c1c806710ac00ac41d18fd002e64180bd18fa217c35486ed001610c46428141025e30745f985890ded002e6418c7d10be1a8c39e86a70d7e11bc0398bdb006201a41668c85002a13e401980f1006a31fc20e87571902124c0a08831152a23242b681950016321a01ac85f0d4e1d0c3a686a308de01640298035079a04841f58695040a171c1828dbc806701cc5ed80db0649005642f86a70d7e02f40188033002a03ca166c85f0d4e1afc05e84fb1c06005401942c7824e2fca01ac4a100690abe0a08c1c806b11bc212803484fb000473f425988f201b20d2c07317b605dc05c8bf3034a0964233881917521aa43768e3a84b32fcc12c80011c623b9c8734259834a01cc5ed81770002434c36386c90d4a1bac40c84671dce2034643422988fa08a45cb86a70d521a9402c80b90d921bb413e8c07237a096213ec0b900e62f6c0bb81a31c762d6212cc2590386154c835425998fe014c0398bdb0002321c37f81a901c61ac482982ad17e606fc6d6423180e62f6c0b880dd190a380c0208c7c845301cc5ed846708fa20645cb4011800236b4259807317b61b54711801118e637fc1638776802301cc5ed80dd03461b540a88543000236b40ec8c8b02e631ec16680111e2631fa008c1a300b6014c257801083b30b2416a8c7302e631ea020c3d5008240220ebc1cd00e6381a0b9c0bf1c11049606d8fee8237346c6f88e0281c7145c28f83251909037e7658e2b0f4d001e2338481000e134206ccc8b056a31ca066c2ad016903163a486c50826005408d400b89820b3c0e18c81001615ea05bcee708ce0322039c0011cc501c62c3857d183a321c2608d3480db000485f4035817a46dc037403388de00d2005c5431061001e24f8c808003002c642800100da034464180b7014603140668b97183a161c0038c7d08de00cc0b7817702e62f6c60380e30ae632042a1849f0a2620c2019c0c5172e0344641800718fa11bc0058c85019a30742c3806d016e217c35486ad0dda1de4268809b1c71001e20180c5172e01640668c1d019e31cc0058c850002034464180b7006631f4003846708d632041ea913d1042150c6038173034601c468a815117b6037c03940718942014c2c386db0dae1abc3bc809f0dce367416d81d6800f034464184a1019a30740628b9700163214000806d1cae1dcc3b8874d0eb61a9440c8bdb00e2001c209851b00e704945f94071818a2e5c0668c1d10322f6c05b80a300de01c40b781730a8615cc6034033819a30740628b9701a2320c2378e570ee61d343a1910d22022fcc0928bda801700040058c7f018a2e5c0198c7d01a2320c23780cd183a033c639806d01b2322c0398cb481b3014c0688c83094211bc14380cd183a033c6398059099e1a8c0ec40c984520faa019c0cd183a033c63980c5172e01640688c83001631fc2508053000202dc05380410066119c2358c8107aa44f441084010a86301c28381a317b6345440e86d71916027c1998f768067033c63980c5172e0344641800b18fe128403680b7019230cc43f86ad0ef232d42698c8b0c9600cc64440c9819e31cc03680d119060d742d285a71912192c3328f4880e71dc435281d880e302dc051881900de34c4216400b9c96000600080d11906321c2c180708003321c0008c7f018a2e5c038800b00b2014c0688c83094601b405b80a7035201cc06c80990d621dbc6dc84d108ce11ac23780cf190231f463980410c9608c464440738016034464184a300da033c63982b3055e31ec636827d0ee61dc43a6875b0d4a01cc64083d108d6441c25484430a3e301c2a18bf306ce05b2039c0d1190602dc05285fd066621fc61981f51d56096413c8367019201ca199c46708de39541ea8c7c84fb01b40688c83016e134426b846b0c8640bc640400b991609f402c805301a2320c03682b50c9203640384001990e00040058448819305cc603400b81a2320c251800b0ee21d6c35280c904fb033c63940c981a2320c15982af18f631b40628b97071620c442f85430a8a05bc1998c06801701b40688c83016e13442358469172e31f40648c73056a002a000c001018a2e5a000c00100e3033460e400b9b8e322a000c05901a2320c64384a300da029422a873d0132000400580cf18e61074640846b00e2111413c827f04fa17b46198eab18d9115603680d1190602dc3b784d108d6)) (q (ReplayFast.packedGroup 6 0xd66428431085631f47228c7e8023004400ac00b04fd00460088c87001a32047258c7f094e014c02f807317b6000425b84df09ca119c00a8c7d08520edc644865b0ca231cc64580bf056a1ac4352881904fd005664384b70002137c24480328023321c13e8010801701cc5ed8177001500461668015096e00346408e4b18fe129c1e88c7d00221ba4363807317b6014c02f8001076e1ac4156812f17e6036c08c803500c202d470781c318f6301c1c68dc4806b0054019c12f034a2e5a00ac00d1902392c63f84a707a231f40088771002a1054029805f19060304234912307fa190c0398bdb0072003464082ad0c4a322c26286410bda0d742c9875c802b00346408e4b18fe0f443a580118e8201cc5ed8039001a32040008011016e320a008c74108d20322006c011172e003460e807317b605dc005822900d9004600a800d183a010423e8c8308ce01cc5ed801118fa020c603805b034605c40428087006600d40338001055a02d40e48c7b05820af41598c8b18e617f41468c1504e1021e0398bdb001a30740418c0702e2068c02d8033006a010423e8c830906119c0088c7d00ce000440b819906f2021415680b5039231ec16082bd191617f46884085884a128402980c11bee1a3c6d14083808212142418eed006a00040338033038602d42a988291bde007404383a1004500ce020847d1906004463e84250942003460e80c108ce321c2c184d10ee61d340194035808211f4641801118fa1094250800d183a0304233807317b612f42268c87006a06a42c181d509a205bc0b8876f180e12b47ff8bf28083003460e806d1906030404184bd0081020e00a885b04f23a340b7803b00da320c25080530106003460e80c100e62f6c1678c070832016c06e81a30ac215ec23081c918f62eb463685fd1e66322c63982c10c920ea2041c00d183a01b464180c10083321c0d48583006a08c40ea4035802a004463e86eb0e9a321c019c0e305f900360a0800c802300340398bdb00222e5c12c800b02ee0aba008c047000212040448f4107aa10047d68b60801b01cc04d8b97007600cc0068c7d090202f2006c04102de00cc1eb84bb001a301c0088c87035e01cc5ed80dd01362e5c6428e030d761b14357911102a22fcc2a1845d08fa320c34b80348083026c5cb803b0022321c0068c07190a01cc5ed8001011211f42408c93190631f4218857d09f6010429d851917e6186c0938171183901060398bdb01ba1e4c3c886bd0d8a380c8888171010500ce04d8b97007600446438c8500e62f6c0008c7f0a2e00cc044846708fa12046418c7d05fa45ac88040338022321c6428c7f0a2e01cc5ed800d180e03740b7811b18fa010464180330ead0046045809b172e120463e847d1906119c642807317b6004463f91010e7e1d0c3a48773221a395c041c03517e50046045809b172e0044041808500e62f6c642848118fa13ec23e8c830862324c0068c0707ae232c63e8c85190610c4233805b00e62f6c0b88c1d024e2fcc02781ab1a523ed46398e151915004604d8b970116120463e8485000200ec043816f00221ff460e408b81362e5c42d809b172e00ec0488c7d097a01cc5ed800d180e037404d8b97190a0004044816f1c061aec3578011183a064c04584610a8605440d582c6802301cc5ed8c85001a301c06e8e030d7e068c34b8c830022071c0eb409181362e5c0008f411e1e44ac749808b870a078200bc0dd02e2400c711400d81362e5c0338001001a321c25e8553038602d400b816f105205a400e802b010e2d7c86c8e591021005e0458c83190a026c5cb800d190e12f42a986ab18fa10c40398bdb09f600e40e1800100ce02d40488bf301b6380c35d86c30dfa1d243a3910d18fe348c6a7846707d2005c0498def030630742c389c0812717b4156835504d60974636409181362e5c0068c872206060c60e818d0aa605b425e86ab18fa070c0008067016a022c6418c8500760244233848501262d7c13581591cb21802049c43100e62f6c27d803907960f5c1f48c7f0e861dcc72b409181362e5c0068c870aa605b425e81c300ce000442d817508c100360458c8301362e5c642843b00e62f6c2be80910126060c60e81a9012e03040ea86eb0dde1b243bc911117e606fc072800d18fa120401987e3040a019c00081d901690036060857d0352075437787790dd61afc3738067087601cc5ed80010862380c3f18009001a081406680988127024404d8b970116320c642857d00e62f6c746848118fa324c27d88da8123026c5cb808b190632142be84a300e62f6c0b78e8d08ce120463e803909f610c404884d10ee61d0c3ca83f1037214fa048c08b1906321404d8b9702de10ec746848118fa10c40398bdb0072119c6d9857d0946052404980910182030c60e8c73024e0a346dd8bf318da30cc28c81ed043613c43cd408b81362e5c23e808b046305bc746408b8462000404d8b97011611f412d8f991d19096e11880731dca000404d8b9708fa32145ed8dad04b630048348c7d06c213ec471425b8462000404d8b970116321c23e84b3190a019c0c190a7183a06a404b81d988be17b4156803b10b600bc13c826103d60994636825b19ee076204bc57f00e62f6c1e583d507ae31f463f84fb084e145c04b42318002026c5cb808b190e11f42598c8500e6) (ReplayFast.packedGroup 6 0x30fa008c60f11890036006894300220054133801915e217045ec401995f2090482d4015a0b628940088af9001a250c433824115e22f6400a83890025005657c824115e227bc013899f06820c04006894321f6039c57981fb0fcd004657c89ef004e267c1a0800d1286219c57a85e10aea05745788619002228945ec8af30b22004c31584b480270bbc1be8fd11d761f4c0f381df1d8a1a1c3b191af096e1fcc23d8e951a6d004657c85750bc227bc013899f068200344a1868915ee13dc0fd88b9153242c2006cbd914a2297c006840d144a27bc5798af9004e174c1a3899f040e2a646c6400d95f2178457a8af30b2227bc57c8af3004e267c1a6820715f6418419e830b0e362b8c3e2851d0b7d002e7b087fe801326ec19f8a0a800f327c67f85b919dd001665085b519e1000613e807317b631f40068c810002320c2348007190a13ec218800515263704249400598fa003464080011906001c642843100e62f6c01c84fb174a150c2348005192601c454a4007800e0aba000c007183a05046c98007183a0b1c6428c7d000236bc619827f00e62f6c06d804f09f6003464083cf0072017c236800907de002c00c86c1041a03d2005c00d19020f3c236807317b613ec01c800904020fba004c07317b6036c02784fb001a32041e7803900be1cfc3a286950d8207fc07a4005800e30740938c7f000e30745f98009000a01cc5ed8bf301b600346408c7f07a2129c0298007183a017c009910700221b1c3ad86a51a6211142a185ed002a321c2a28c07001605bc0c18b97006201bc05d80750d3231cc13c81eb04aa294c636400b800e30740db81b300e62f6c06d800d1902129c02f81690282321415b842b18fa320c7408c01001631cc7008b96802b31fc0068c8117e6001400886c70eb634c42a186cd0e721a943698007183a00040de801510ee31b401980350d0a31ec01b8c071c8637ba01bc2b9074e06ac730403382de00dc0198c06806f05bc0038c1d00e62f6c031818321522e5c6398031017601ba019c007183a06f4000887718da01cc5ed80db1cba0a1a00acc7f001a32041e884a717e60014009841b00221b1c3ad84450bda1b3439c86bd0d4a01cc5ed80db00a6001c60e805f0002322c7c586291b5e30cc01b869903d600cc60381ab007600d40b780f110ae080c1aa807504ea00545cb403b80760e6c60c403b874e31ec1ca835504ea09dc1be82c3078100d60038c1d037a00040f4403380a60034640805f00e62f6c06d83d1006e1a640f58007183a06f4253875b088a17b46988543000200cc63d81b1006a07a40398bdb006e1af43528007183a05bc0c180f1172e080c03a4035874e0e541aa81e302d100ce1b38c18802331fc5f9807317b6036c0084015852a1ff2009c07317b6036c3a78d43002340348b38c870d0631ea002cbf3001a320463f8467000a31f42368b9700e62f6c06d800d1902129c0038c1d00763a345b4814102de301c64281ab084e146c70180c50d7500165f980131906119c63f8001002a2e5c7738c870366001405d80f2800b001c60e8141190a146c0398bdb01b6003464084a700a6017c00090530e261b3c3648753220e10bc6448e81002231cc27080050972322a00acbf30026320c2338007183a30040c9819109ba195c6448f751571004e233807317b6036c0068c8118fe0f440298007183a017c000846b08d22e5c63e804716d63d045b4816f180e06ac00980c318e605041468297190a31b4619851b1a8e07b471a4013835601cc5ed80db18fe001c60e800d1902004c36386c90da609bc0a882ad0a8a321c0de8e99098a322c15a82bb18e60a346364013835601cc5ed8c7f000e307482980098a3605046424007802a001c6e08032800f32140398bdb001a32040038d9318fa004c6038f070011004e06e81710a8a380c8008d148023196c32880d88017018c00082ad016a12e464582c10576091c63d4007990e00346408007094e392c63f400980e607340a340078022321c0048007006a320a003c0071b2631f2003c007191600446428009084e3ca463f4009800e322c0208c7b0022321c0e680730002004c0338009057a002c43b40678022321c0298c7f190a01cc5ed8e4518fa143c27d88508027321c00881cd00e6030405c80bf19062e5c63980610026002e0e381468013001c645804118f6069c0068c8100be000435887590d4a1b9c00486b5172d00260d3807317b605dc005884102e6074c13c8c73074e0272003c007172e002c0398bdb0172002463e804118f60b040d38c87001a320402f8e4518fe014c35886a51c5204844204007801231f40088c870002001c01a8066800f002463e804118f60b040088c85190e00047228c7f00a6001c033cc83096e403a003c1a7001a320402f80010182161c63c8da30ef205bc0038e9280130044642800d190201cc5ed84fb00ce002413f846d1c91019e0068c8100be010463d81a7058201cc5ed8dc1172e02e4236916f0d6101060398bdb002232140208c7d09f6321c0068c810002019c645888b1cb22e5c031846d1c920374603406780e62f6c0208c7d0072321c0e48001002a12dc78a8c6d039a003464082bb00ce396c0318061180e06545c08b97100611b42794067801a320463685ef18fa00046398e29186609ec38186d11c820252020cd930029)))) (q (q (q (ReplayFast.packedGroup 6 0x38a0dac1dd023906be11b903d054506ae11b82d11c8506a622f8d9e82f70b4481e83c082bb2a640ae81a502f606a429780270aea008c145417b835214bc2988937035214bc4f1852502f607ec01380e306820d8c20285910616145419e41a982ba009c29285e10d1627dc0718b11068205ec0fd90910e361bec6218404834b06941ae41a796ba29fa0d2c539125a0d720d1cdd1013d03fe01480ff2281068603f82410691064e5058241088d064634780e2831f20ac4fd418d860241e20c1c58d026608342e68f7282f7430c073417586fa308a0b9c40d022105c61808bc2806f376c01b4089811244220b7c33f05c105b681b82a082d3172c2614151897a1e1a021c04316cd0506379905e80f701ec4b5412b8c123f7a090c55f042904661c283f2822f46cc4e341098776088207ac30d06a101b6036903481e3282c072c22b00fd008e07180f10046282c03f8009060208ac0728389066a1c8c39580f50b4a34941298e3f1a5d03d6078800901ca038c03f8a0b04560c041c483350e46362c45c81fb047903960788009141601fc115811901c903ce2d28edf16e5008e7b7837d0c32436c24a90bb01e6136c898869f20ba3f4407a8c4b003a12e4177837d1d76008c3b58cc081e7436c24a84b90fe63f3405d40f185de03c4084811701e6047c0958141001a03d475d87d3028644b42e98899194503d686d849509723dbc80840f3822e460430c80e302d21f741c480f503f605440908bc513ca094c0794169822e04248c08f6f0c32038c0bd838901ea07ec0a8812122ee279425a809e82a322b489683010e2e2dc207ac117021246041778d250c62094c45684f701e903ce1c488b90e2a1ca471f80f2822f045c2e280e3021246040a887dd071205a40b6800d224a1c541158e1682db0c042dd81fb0e2e24a20b4c38913ca046c1cd85810b76027c4fe81fb1b9105462e2815102b336bc025415186fa308c0068a990d71045e071816f0212460417790db092a187c08b81fb0256003407783190e361c7c3e287f90282054482e85e1189619d477b85bd2179054617786190695050685d8495023e436c30c863509b638b405d412ba176436c17786191e560d2c05d8e2d0fb904268c082ef0c32038c0848495025605040068f2b0f91050624a90db05de045c0fd8a05060223bc189871d0f062dfc589412b8212436c24a84b923020bbc7b7861901c618c43e981fb07120e6c04f8dcd0e2a1ca471f8253178a4042084cab1021223bc090c5c523020bbc1be80e31eea159431887d3001a07ec1cd85371b1a027a084cab10b8a038c5029181023616ec0fd810882372234006410986020c4c38f87f9080a19d2071c9bb136a460482580dd01c626e44b9822b01ca042408cc13f1d75042682589bb230203744da80e313720bbc30a837d021237041534109871225cc8258253073603d604f8f2f06b63ba2079c39b013d03c681b82371a49039616582d10001038e34489ba802b173400a40dd9376011602280dd037226ca06ec0dd092e46ca06ed04b136a19bc2c885e123021a244dc80e3131e037433a87f50f8a25cc8e589a881c7038c2f0866f2302011445089b5122203c4072850281e3263c4da872512e6365481b8cdb13521504210822b192d03963e5872b0b22027c797825706be17dc0a4814d08763a544d640e3922226d402288a1230217844cb80e703f619bc34489b92096038c84a806b0c2225cc81b8e971b2a08ac82c8b9f17361694220898f173226b41ee800d19f215740c083730955038e16b8fcf0e121fc417f40458d1226e407280e30b8201140738197209503964d982412095038e4888111013e05744d989730aea19bc4da86890b2226e430881972332053c4cb800d211626b206ec52501ce430c66d40db84820d1206cc6150b8a444c82a40cd9f3e1a3c505808b067e0b842a840c982662bec5a8836512cd031638c8afa81870cfc31b40c1867e285201bc037034102fe30c82a8813f28bc04f802712f102f61ef85dd041a3fb4099409f817e027c05e8a32813f28d42e989cb04560cfc737883710720e9c1208a2d018a2dc419c81b10182248c57d871b0df61f147bf82df05b20e5439b80c3013e28c431385bc818328d44e5822b1cde0cfc2e98241145a03145b883890181031635087170ff207ec33a80e70a4a430c50e40c3946a174c4e5822b067e39bc1868ccd00020d4c0618389066a1c5c0fd820701ce43ec49140c3861a272c19f8ccd00020d4c51a80c112462bec38f87f90cea149431986471532430c21e40c19076004a05fca170d1a28d205ec689146902ee1be82ef22ca125205cc33f016f08ac000409d8b92246204dc9650c42259a04cc02706a5025e3d589cc812b3e6c4e3409382121a1a048c3031399022e013852a8113007c69e408786463bec7eb408595821044590407380e619ba041c6dd063101d6609880b184901ce19f8a1280e320fc4bb406f8b2217ca015c01d00563a5c5c1406d8c12174488e4067985a389200fcbbb0abe184c7d08fc90aea01fc1a98a5b0c26063c115800104661ed400f8d1e80a7229447f88f9228e22c2027c11102562002023c68b19f901060fd8dca80771e7c39683f48073065c0734037836a084410c919308b600ba01ac61f070500ce2e68dbc80631db46d08dfe8033009c52d4015a2a2) (ReplayFast.packedGroup 6 0xf041e18027043601fc0788a0f12ee27ec2e6820d048e33e42d08c5f0532087a10dc2410d1608c2033c01d02f60004013806700ee086c165822901c6463c05c832884632cdc1158a02845305ec0338027003a000434580768437019c1e0856b0d0e0b241e180d301420be431c914480ef01fc02480f10ada0812033c01d02f6000411480f10786019c0138077043608ac4bb891f040e091c118821f18ba34d433f808118c1091e4bb89f50476078c038423ba1de0c62118c229004e0f0c1e0817b00ce247c00e81cd00ee000402484ed184627ac11888b100d63e8c0a4814d0e1a2732118d0e9233207743058a63154e3af2114c68b003a0f0c1e0817b00ce009c03b821b0ba60004115824101a6038c48e8a03040e08a46d785ba84530904501802701c600344f086b91b1a44b4027809e8437009c03f909f0436037634580dc843701fc180868b12ae11d4558407782f6086c03b807e84370004102822b0d1627da102c9fb017226aa03bc68b1625019e102824105961a2c0338077166d019e00e82050d160b2c30c821b00ce0ca210dc2cb0bd10816165801d00fe01dc30c85e900cf00042d4821b0102019c33f8204843734d4690820599aa16d46644077803a177c2f2807719aa020469a41c78bd2438203bc5df0bca335433f8066803b009c00e821b0067044c00ec027075600740138a5b0676028403b80330cf6451431c86770d0e12f42ff856b001201fc05582cb1e8e088c27682051bd6071c00480ab0ffe08ea102c073040a11040c3861c80ef01dc1728b651d8a3af401f8660806701fc19d802714b6028403b801d207a00cc0ef83bd1d8a3af433e8eef1ca21a1c040865900e6081425e8bd30882088a019c02714b60cec5308211003a08c47a3800900fe02ac165822309da15b401981c7804e08a4070c52d0c3900ce00480ab0ffe087c11d80e112ee283c181803281c30cec1158331187a071c070423b84760cfc66d823e8463009c19d8a5b001201fc05582cb003a08c411187ff09da1494013856d047e283c48f8f4f0f6629541ae423f867e24644df8f4f0b9a36f43d9832b1f0108ee50789f5123e01c478c8f4e846314940138a5b067602ac165801d0453009c1d5802700fe002430e85d50822088c276856d030e361c21d87890f1a437438387c500e6164448d85bf0bde08fc115823b0502247a111ca01067e26c203bc2f300ed08864e2825710e2451c48f421d86060cfc6e589f48437002410ac68f040508464e6833f12f508164cd833f13d5080e060811684031a3c00440ab9046063a00ec01d0156028400c81e703be17a42f38ec5092102ae05080ab004e296c2a0801d03be079c1008205007e02042bb86871d8a080a102c4231aca3ec4101c2b11d0210ca100c0270156007419d8a5b03ce15041e0837d1b5e0b9454c85ab157201ec3ff8c68815700742ae80aa803b009c00e8a5a83eb15040fa401d8402150419d83c7019e015c01e801d01420b4c0a38123015e07d2100c33b004e157452d83c704023a04285420182763a047d741ff8aba3d9c34382c903ea033c09d902a83eb07d42ab8f071962051a0fac5770af2188a0f6c4b705c502fe1be80be826f29bc09b40a5822209b413a80a514b905f62e69056821f226c08787150e520c0c1af915704a623fc47a868f18a62402087cafb116101764cd88a500d6246202dca97155a2b042a38ab680b3136434081ca804705f43468022806f00dc3164023804605f40ff88248047009c011817d068e043a011c02703ea07b40be805b00ba1a2c01180dd102601641038ef5013d07d60be81ed048205f43458872821f05f41a6881e80bf0874044405982fa05cc3088fa106e60e6c206870d02ba043c7f8854106d20dcc3088fa102e60e6c206870d021e007c02f8059035a1a4448380890401043e0be80e7212a10f474b8ba703ea043c2a78734840312345e041ff8d1205f20f6c8470d1605f20dcc51d1f89061e2b68d0909da1044296889482fb05f4426869310f50316062879e82fb016c02f805902fa21ec437818710d63a6c3cf87a50e321dfc37281b91086009c1cd882d10663afc4038afb103607b40748efd10d907b60be887b03c6017c02d886f030e21ac74d87a10ed201647808ebb10c23a9444841b980be016c0be886f030e21ac74d87a50e662164013882c830f05f4437805b00be0164407818721d2201c0dc879b09da21b20dcc87b02fa21bc02f81cd0372342443641b990f6203c0c3882d00be01643cf87a10f4a1c643b4873310b2210c1b9839b1bd620cc4308ea515f6224475d881a82fb016c02c802710f620b40f6884310b21cbc398870b0ed21b8c0dc88071d7e05f40c3886b01d23ebc0ff855d1a92206a0ffc3d900be016402e864d110a42241fc886083730dfc01381b883db009c1b9886d03da3a8c40341ed905a016c02c818719f221ac0778d791d7d06e60c38fc0834f064c12081b9034e036e06d829f0482164c346905b02820d7451f85d90f01069e0d389d681b7009c34580da83271a2c120802701c6036c2c9829f032629b40a0871b0f7221f41ae41eb804e038a0dac1b50e0107662af8fe28347068c07141bf803606fa0ebc3a104be0da20eac52912f5074e1208c028393296c1a9807f1766266c05c89ea837f00946ed81bd8cee088c52b41b78626)) (q (ReplayFast.packedGroup 6 0x25ec0918108824b07542a441239f5a45a2087c97b06fe04262a481d5114903e606080ab0ada037606e80eda302282a06ec33f01c503060608347004e088a060ca01069a009c4b840bf8c2643da05ad14b1f8502c631d82e90cbd020e34587ef1b16020a04dc68b010501b6319806c812b40ec0b3408d9cd60bda042c37d1b9e38fc0a6825304460764335408185a20232026c167058a017200bc689002301fc2e7864304560df4046805d01ca009c7de90d91c86013433f8f690022005c2b983bf051a229404a8c21174205dc5ef404d9c86097c7de8f0721b20df4072808d00ba1a1c32080b1093a00fc040857301360efc2f48ca517ea307c64c8bdd193e06cc2c18124802f021c1be808d01ca0174050807f045600a42e782790d0e274400883bf05da021405a828d002e3ef47b48f0701f207b486781c7010217946478bf5187e2f4c6538e37193e2e7c0d8820b0c4a0c5200bc08706fa00a403f822b00220174072808d077e0bb42e78085016a0a3c16b86870ad60cfc1808def1d9a013400b86f904a101361be867d0d0e01342ff8f0f0b5a2cf205ac6870ad60cfc180807f1c863f6c6f78ecd002e1f043e38b4f06ca08f476f80be802f08ac19f83011b161e743e588b91cce082c05a85910c422b143f08c91184230244ed8357002d02d659988ff14764334590408585ae0cfc0fd824d23a21be2008c37d00ba1a1c4e8808d00fe173c1e281e703be3af417d8081002217a46538c990c420212046c05d207a08d489383c5016634d43434087805201fc2e7833f004e0d4c05c82d1046e449c8228fdb0bd232f40bf8cd6805301fc01380c1142a2c8c1158301010e0d4c05c82d1046e08d48938233208a3f6c05780b30d0e00a401688a9147a2d5c89a8123083e0cd46078ca90b222fdc65d87230a3a0d62043c901142a0c0403f822b018202341c4839b066a063451e87231b56362c5a480c90aba021a046c37d00fe285459180c100ba2cd42768fc516a22d240e3808d03f62d5c40288b8809b01fc02e808d009a22c444d816f1201013603f805d011a02d4049801d004e0134875879f0e3237340fd8e0b0ffd02d64fd894f02de2c8a026c05d00fe0234049801d009a47cc3478a151d0a2c246d58dd681272cd4500816f12a5013602e808d004e01fc00e856d0d1e28544b38ae1147a0134115806b06d606ac305901d173a03e433f85fe811b007486c8f390e0a021e04381fb038e083433340879b9a1c546b883e721d61f6202ec01500ba010404680870126057c86c855d004e2e4400e84b123da009c07780b5163223040d140b58fb2027607790f31dfa27346f487848127024c2ae8677002a017402080e503b204fc1e28e8107fe38ac2d7409b827e0f12049c04100ba076400a80e501420d94049809b078a04d40a18ee507fd026e17382ed0c8202d42bc8686812715dc8c28686811b02843e9856113ba0b9c0f090cf0aee024a043c01500ba0104043807f013614940ec80e50142007404e8e850c362f6434780ef14162c643e8830109d20afc76680ed02be183c82083d91fba023204ec55d19f23b940f08135080e0f141478e42810f01fc04d8525004e25dc66d855d1fce0d940f083d9137e0254043409b8bbe0d942ae85cf1d09023600e86770aba3a1411588b90e361bec3e2824d0f8e0b5c54f83c50cd6079c0ef826109b2267405a404180ba005400e80408107038c73781b6808309040138689231e300c8d98dc306020d94094808d086a157402588f300822f6202ec015003a01741208083180604a402581fb011a3d4c04bc027022e19d43f78d8b2122463a046cae9063a0572041c68900bb0054013801d00fe0174041861f0d0e0234066804d822e2854591896716a20cf40dc804c811b182c323854d0cf9020e03f8027019a045c50a8b2312ce2bec38d87c5139e3d2202ec07f002a009c00e805d019a045c50a8b2312ce2d5c1158afb067a164438d87150f8a24cc28e85c280bb01fc04a809b00ba28545918b5704562bec19e85910e361c543e289330a3a16fc2ea8ec680bb1884509866f02de259200ac02701ca028400e817b1d760f1416b903d05e60bac0ed81c30d0e1d8430f86f50c9e3b143298561011a00542ae85250262072c0a4816104e601740fd804b0b561ffa02ec02700ba178433a87ef1b1603748488d8d0105017603f809d0c0e025c4bb805d138a15ba04bc0970e361c2c7e7810f116900560bd8ebb03b60f1417980a103861a1c3298ec50c9e0bac072903d004e05640848015043e365472785a8812f22e40388096802b16ac3b08015025a072a00ac0270ffe01fc00e8f0702c209cc0be8be90456005443841c38aee15e46b2410983b60bcc81e80270aba3f9c7608f750dea3bbc104821f0d0e101c0e1857704d204220acc1db02f60f14179801d02b107f6783831e82f704fc072c0a107860f04069806701ca05ec17582290abe10f40fe86870ab618e46c4417b803a05ec10d80008353365474b81a88437086c8c78cfd01e1086e115807f024f1a2473940e580ce00740bd8001004e086c093867d19f2157c07282cb0461039610f804b01c908c600e8814824f086c033817b07820f0c05086770b4208a42ef8127065908a617586f50d0e07f62bb8f2c82fb01fc5078977139a08340fe817c8437019c00e817b0002) (ReplayFast.packedGroup 6 0x10f4144826108a23c6c1d2403d802602ac10b8a5b206e0d4c000803d0aea050c03f403d802602ac03e803d042e296c0fd85c501060c6c33a403d887202ac2d281630026085c03e903714b60d4c00081fb00fe01240448129007a0c0404841298156376c149403d817222c485e803d13e90226115897680fb0ddc0558013042e296c1a985a50fb615d4094808906ee42ac00f9037000201f47b4854100ee2a64668407d86ee075c8648493052e01f47628dd88113007c04481f708963da42bd41298ac63dd2055cdc1015605848618a99002602640138a5b02da04a41788c5a82c302ac76885408157004c04c80aa821b01fc078822b13be074445840ab8c3244548f080e700fe476411c8019016d004e1be8013002a004c1cd817680273dbc30c816121d2004c1cd861902c243a47b782ef0026149c7b781611d3a1864874801302ea043471480aa82ff23ac0c388e881572dcc60080aa82c305840918e9d05de0df47b786190ad243ec0bf84872192122c33980b523c905fe1778f6f0c321984340801282c3048c7b782ef0c32344c8bb817f0cc2114431c87d3202205845e2417f82460bbc7b7817f007e06d20bfc12322ee344c0bf8e291a4905de1ce81d902ee3a742c08435021a05fe24b8160821b0bbc0868d2482ef0bbc30c852682c330646d4906682bf2d7402d40ef81de375a0acc0191ba6093a0a9c001028703c4115915a826f00646bf40f386a603ca09ac3411b1904c630885a91b263a0476541299b5e39fc8f0412593ae0f6a07dc5750391016e06f84970c22009c02d856307f23fc47d5882702a6017c1c3405b8c22037c14184970aea009c1d6805b0aba15642b88f070d0644541a98a5b00fe081400080f101f6104411589e681f72fe4646915a80b7009c24b80df0c220a0c1a98a5b0aea124403f80270c3e19fc893805b040a000420880771991016e3ab8ac10b22016a06fc12507f203ec30885ab1c561f2406f40fb81f60494248822d1d021a041e383c5028a446207dc4970c2243a409283f9182e16ec2848fa107ee2b1c4048509158e0c9c0918c1701f608d40fc41258c22049434091e10b52194c45383c7078a04e467a41258c22114c8f04123815e02cc1ce85e2823f08641fd80e68233125486390da8047008c6d2410f80461ac2084c0e31b0a027a07cc09f0d161c12079c20500fd03b681b81ae80270df4177802700261f7405a8ec510d204da070c207210900f60778dfb062d006601e802701c600f4013801917dd03067c28118815719cc3af8c188033009c00c408596b62c547484019810a179c00c82d10039006600c803d010a0d1c1a1833b1312047c10f861d0ffe01fc46e88f6810b00641a38343007a02140138988810b0064042834700fe08ac01e837b105e187430880c10676007416880ed01c215741d880ab0c1a104447d824518721a0422940ed873618440a78fd505de07641b281e7077203cc23286731831038600e82d100320d1c03f822b092e0dec01e8019068e336c00e839b138a089c2a08c6e810b0cec08f837b00320d1c01e861d003a0e741cd823500da01fc4e2822718e1006600c803d04960dec0c2403d869a0c34004833f18160c3401e80ed13ea187407c891f06fa0cec299807f0baa00741cd8389139a03841e481cd03c622c441f84e31426237c5078619025202144f5872d07ba3b6a07ccc0b061a0304605833f01da0c3400e839b139a081c41a90bd01f222c410e80aa81f300741ce833b06fe078c2b081f5079103b619f80f901da22c207cc80f0c3a0cfc19d800901f2283c2ee868f142a00741cd8459139a247c1248a13053a1f7a07cc80f0012187419f855d01f214440c783d907f227ac2648365123e01fc8d485d50eaa340a07cc80f067e00242ae868f142a00741cf839b1eea062434190f881eb0e6c00e40e185de0852060c0c1007a0cfc05584ed01c2038c2b680c1068e0cfc452801d07360e24092821081c300f41a3833f03c603844d380ed9b82118a070c1230156038c29680c1067603844cd8197021e1a3c09a811681c3038c296856d07ba326c208807e807b02ac076868b018203e4076856d01c2187412580f50212034402b8daf007a319c1888be0821315b467d84c913d637042b6807f0822061c679843b07a6124a07ac0f9106a03b408480e1018227446a5801d2022383c25e824b0c3a370473f849301ea27ac69c89f481c3341c0708008821301ec30e81090a5a0022084c07b0496283c106861d0bba03e403d80c1001215b42f38d0118d2352c6d740f98a4a0304084833f069a03b407c80ab0a8203d607a801d0736273410a856d09da466403f88b11b0e224c87540f98bce03e2087c5c50bd626fc7ea87ff0339042607c85e70182038c05585410d1615b427681090c2e092c060801d073637ac1c4810e8213092c060856d09da0422091c96d068e187207cc52501f2048c098813580f600244df824b0676047c3ff80c1015613b42b6823f034104c607c807b02460cfc30e8a0f0bba01ec00488350676047c3ff821f018202ac2b68c6b13a2352c00e839f0736383c19089cd064e284c1108c4c824703e403d820300f6080207cc3ab026203e405580c1049600741cd8389139a0c0c2a08f2b024633b4458413181f2030405584ed0a823cac084c01d01820d1c19f83890736))) (q (q (ReplayFast.packedGroup 6 0x27ac00e877502f900764fa80710475006e1cd837302f5001e4fd8b23129e05c458d40058032001409f80070c06177c00d839b05a2000c03f8027016e05f200dc01b00aa0f0200dc003004e0df41d9821f0ffe007462f40078bce001624b84dd0c16000c03f848f0bd240d42d481f307a6098c00280068007006c0018013038e38ac001837d004e00cc07283ab004100ce001837d0036186401982a70026071c1b28027067600843e983c5052205d455e84831cf6057427340218036000c00980330d023f6c01040338036000c00985e90036000c30c80330026071c02081ad1b520df402285ff023e0d94897902508fe117405380568067006c001837d002601041cd80671ca6071c144813f1f8500962f48f2a800700fc00d8025092e376c3058041004e382c6ca8605163a448488e844f0c7e012c00186230089000e013801b004a125c7058e970096010401f8b1d223a05546ca9121157a1a04305803902d619ec01990c30faa36cc06780d10936169454c80028067006c01284971c1607ec01f8041163a44743408033004e2af429280828097006c01284970082382c01f8b1d223a098c012801b008200fc24b8e0b163a447481680a3004e19fc34080391d2e05ac6ed83c7025a0162022c681012e006a01fc0390036009424b802706e60e6c3868e0b1d2e1fec0264039803600fc027833b007100fe00d819701ce00940208027163a365489040398d16006c0cb80e703f6009430590e9092e009c0718689231e3a14848871f0ff2178433a40258036010401385e102ba009402d868b01c600fc04f804b1b1a01140fd80388097009c8c04045801a05742f086750d721fb415288ef14ce23c201fc01b004a016c345800d0082048c308815d0bc20144729833b120e19d41ec84fc804b009c0828021804e01040ae85e10cea1fb4345868923660afc8c781271b86469c595401b808a0dfc00d85671a2e00fa00dc045003607741cf8241004a3aec601401b804e006c010801b008a0dfc2b3803f9ca201f2012c027004301ec0f7401b808a0dfc0208027004a00fc307801b073a19f43408d170bfe06fc34e8dad0966433c010807916da2dda01fc08f0bc200941208045004e037c02581fb007e0e6c046403f83c6009c01f80ab0239023e68b8044804b01140f1802480ab0efc072402580aa006c022837f0082009c06f811d0786345c047804b004a1fdc1cb81390329006e0228041004e183c04d801b023a040c867863d08ae47bc343409b83c6011202ac055008a0794793804500aa079412080ad013501561208045004e006c02a80a70137300c7628762811f0a5c0254025a076012a00dc37f00c6009400d8061037a066a02ac0df008a433c8088079008a0dfc1e4839b0082009c07b813900aa012c5b6819e811b057404d407d8d161a24601819312b501461cd837300cd01160e9804506fa179c0138615092a292417790db01622f9c028808d1d760e7c05f836117d601f2046c0450bce1854058802706fa29240ef811880a30e6c8248fc3016a3272022c02704820d740d2868b0482038c657895514060d042fa404180a209040d2808d008a178402882410b020104013868b1e12023a04dc68b011f026c0714045808a0104028802704821a2c0718a03013e00344768b1106823aca022c04500a2090404780a10386300a055c0c1219d023e022808f02ba17840808051048219d43f78d8b03c615842bb8041004e047434280a1202204245e780e9015504260f78d7b1805040602880de811f2aac0464045848201440228041011d037e013807a811f009c3458c0301c6280c5dd86090c661d841a08361071207ec85a8108808b09040208051004e01143458c0301c6280c04f85810682003404788ed1d662c42047c61506fa3f02022c041011e037c0a485e104820144013868b008a280c4aa8b39013e0d048ab872d0fe2057433a40df8ac2155a047c02700a2023c238409b940604d404f408f811a026c047861f0d0e35ec0908f268137009c12080510bc243e40ae868b008a23b4501800d06821ae2047c0410482014401381490d162cdc4aa8b39013e3cbc5c3408d8482300c028c0510a82026c047808d029e037c020c3730081037e0ae85c500a2009c06f80130d1601140069181013e3cbc35c8897119a11d447340df80a217140ae80270226139a04dc4970bd2023e2f0808e812f098c1e2408f811a053c02880270262463c3458689236623cc1a0811b1e91023601386170c16039c2f0815d03f6023419d86750fde362c04d867900830e6c020408d8c1617840ae861701ce168c308811319a501462dd808d00a215741b280df0bd102362ae837307363e842d38faf22723f9a028c55d06ca3cac2dd8101004e01442ae8d951d2e06a40b2818080a316ec0808f2b0aba0d940138337011e037c26e81fb0c1637940f98abd223a04a433f82630676023402885250d12025a028c3a705160142094c101066e15741b280271d2e379488e867f0d02098c87c81ff16ca0132041c0830ce904060a785a7104d02ae34581a281230404024407d8cca46841534005800a16cc2d88c94809300f430c80b1217608bc009857514b60d4c03f800101e2022405c915a807b004c024803d0ae9012600980ab042e01fc52d903706a6054a01ecc37007a02ac00985c121ba) (ReplayFast.packedGroup 6 0x7a405dcb5d0011004e00482ef0026185433480d301b60df417780130c2a0e6c8b685e701760d2c5f580cb16e5036e1be801323e61f7a069c37d22da3aec0f382ef002618541f140d1838a0aaa066c15b000500ce0199162808b00cc02240078066001a00ac03300290326019810c811300cc04440c5806603ca061c03323d900a6019802880ef00cc03b40c18066080a05fc033019902f601980f0811700cc04540538066014a03fc03300fd02de0198f9e816300cc24740ad80663c7a055c03301f9029e019888e813f00cc591409d806627ea04dc0331631025e01989aa812700cc4f5408f80662b5a046c03311e9021e0198900810b00cc4bd4083806625da040c03313e901f6019896680f700cc4ae407980662d22039c033141501c601989cc80af00cc50a402b806601ec7478a8f005601e402b8b56805700cc013866f00e22d1c5838073005501ee01980450066009c337807f0306284a038d051001200cc0388adf004e19bc03c8b5702be011450980bd007101e601991b880e30dfc2b38e51057d01be7d7800280db053c00140678aaa000a02fc1bb10ba1b2a02ac0391f6a1954219404593322cf43338045141e017c4b08027137e1fac10f8b1b060200644c387150c1218cc03f843f04560cf462085ff083a30e428e85b71265011602f8027169e2c6c0228a3710e2015447c801900ce01fa02ac05f074e0dfc53e805480cf16444df830312c2220c3f589870c6e01bc070871b0e2a0b6416f86270296053438587cf21ca043c14285f709de1d6c0358442808b017c4b083a7004e011456c801b00aa283c03f8fc311f23b5c81e806b0fd6087c36f405f85de00841779021169e3a7401389bf146e0c0c58d80390012157403f8003167a1644709405d87360db202cc4ed1ad2358a02aca8722d20022022c6710e4a002201fc677060d00de8c88a70800f001c4d54033807e0024019805b0066009c01b4033834e0112001c003006629cc3458a7680671a4c3468b2c8007000c66c86890007000c02c8055165e00cc500405980062cd4009804e80af004c02d4055804e000c4d84051865e148a026c0d303d100e6026803906ba125c775404da1660144026893880a309e41ae804f80b60022026c04d004e01241ae404d892e0d72025c20d2095011600189d88083038c71f809e807f000c53f4039800615d2004c00901b6000c4cc8009000615d424b8a7e8043006c7e1401d8036298200ac58d0b222d3a004ca99004e00244d3801d022e005401089bf006f00f4024804b00d90086013807f135625dc0428994802b009c4d584e901c601fc00a899b00421c444df4021804e04c42e2834f13290056013891900fe02244d580150f621edc7a789bf092e04c433785c5238e265200ac027123225dc071807f0e5a1e7c00a866f0b22412c010897b06123aa48aa869b087605243d98e951e9e07544df81971149008601389ab003e166438640158c26009c4d586330029007601380090321005626585ff1e6e26c2008d0d90d023ada004c07f1532008400a8643003a00fc58c8a0b02de25740048ad7008a027c01b8011168e3a8c31085911d062cb2004c0270012282c21c80390081011658c8027001201fc505816f12ba0c0432183e501e201146ac87850e3e0c4c0fd81c6808b25741ec823d03f6056201fc68f002900ee01380f514b500ae5098b210b2a43c200ecd73002b008400a8b09092e01fc4fa822b004e0124583894b0262164457d85c50e362a848eb4015804201fc54c801516922854591830109d200741aa802b16ae16443e187e10fca19b43e687230f061c7c09b84ff15f60e246d589671a760da4751843904a62cd47af8ae080572c8c50a807f199a02e404c839b0e1a0dcc1c0805d0292024c4b380c51bbd007650a830100fe009c1018b23169228f404e90f3120203a400e860b199a02e404c81e3029e2cd470581fb1b9a1c5438c8d710e4200ec6848137029210ec1c48e7b0eca181200ec30116ae16443708da714fe1c541ec80c91b9a19dc7ee4015804201fc54c8027002a125c02481310b8a007400c802b1452253c590833d0186038403782d905be189c868402b860213a4015892714760dd457d402b89d208ac015893912ca10442c8873b0f8216fa015c4e90456006418082071ef20b746e5871b0e2a1bec39090e5049a04dc2c882d7071223fc3e98a8e803b27ec4e68019142601242c8891f0dc21c547bc40158042009c02584970222005448f8a0b13f6081c00c801c802b0084025849702220064010804b1532009c022802b002a00fc02040158042184401381150096150424b805f03fa01341cd83730029013603f802706a602e40a38cc30469012e0138c37009100fe03f8a99031600fa022c07f1532007c0c58041007f00fc47480ef161d010647a80ef165900fe1808fe111d623442b6878f02fe164421d90dd11fd004632180870736004201cc1d9010d008654c802115fe2cf4333803f00322c6c2748a0f060201fc0208c37169e1644336871f224a00e2020ca0f06022c6c01387ff1b9623e40b98998807f01fc507822b00322c6c59e8027013a23e43478b5100721ffc10f899906fe020405c8145187500e647c899903c63aec3408dec80430084019c18300fd008603f858d1532009c4fa8a0b13f6006410685cd10f2)) (q (ReplayFast.packedGroup 6 0x3c231800d020e01bc2b2837f03c6066400190e90efa3c0c3e9839d0026000402f40138aca44dc02e8b61007e014a006c00f0aca041c008837f03c6066423190e9000a005c1aa8001001a44dc14d87d30ea20ebc024400d8aca041c1bf81e3033205246ef87a10ed2006c02480b1104e24941ec800d0085003e009800f09da00142b6801706060004058804b0d1e018c05390eb029a33b43cf87a50f461e7402b87190f161ccc3d6907707220e3c0288eaf0b1614840f880eb039e007c01c804f0045003e0098011000a000401e800f06fa3f4402280430d1e0e64008837d1fa201140f0802b002e0c0c0138001002a030441e4015841a0112007c001001e010c031806b00c1003e01e8855002a003c002868f0002009c26e80b100962f1c09e80c100a9005603080010086004c00b80e900de0f6405884770ece1c6400e400d951a00aa002c00100f2004400a8021002e0014015808f00fe026c1b286210b2200a40068619004e038c18184e90dc21f0c38a87cd185e037403690cb011900a67d6803d013617c40464021802e009c0718005005601142eb8034802b00140158017004e038c019807a800b009c06e8011004e00840718015000a005c03f85cf00fe009c071837d0c1e00040398ccd017a02e401483c505ae00ec38d86fb006200b201dc0011b9a00c60fd8e0a80530df41aa8389076a00c43918d8b0e56373486f8040802b005c0228303002a01fa010c1eb00fe01ec0b78072802f005c0338065004e000401d811700fa081c010805715f61c6c3858fcf008e021a010c00105ae0084055401780ce004c02d80290d1e01cc008805b0736000400b807880cf000407c4047808e016c08840658002010a031c0010185018600080b680ab02c426e8bb4808f011c3058054808f004c02280610002011c0c1807e80c3000402d803b00f1017e0588ab906f617ac26e800b043e319202ac0550011016e02d839b002101760308f3e80b70de4008802106d2002414790e880b31a3c04f4055a1d20042029c03d00cd00e62058038809f103c01c404b8a5a00e2024c5430e4d000e0ab8002807f15dc001403d8aba000a014c001005100ee32180be806f00643d4403580323772019c0190d6500c600c8ee8805b0064126401f803242ba00ec0191ef1006e0e087fa802b006476640138002022a008ca7f0003000405d804a8003000402785e70035000600080110095000600d803d0c2a17140138009009600d403f802b0026011400a83771f7a411467c8149046e000c01d80c50132014c00080bd011201dc0648ddf00b205e43cf830f0f62311200dc04b003a10dc00d855d0011006e004801d00361854332837701da0bc424a812b004e34ac7f8802b044a3a3473f80fa803b006c095800900b601fc0158045003a007c01680390b960514097813b0a2219dc02f865d0cca1a0481e832c803f002400d812b004e157461a801f13421a0c33f86631cf2033c8e0402d803a14141ec800900b600e400d812b00560444016865d1f42187c01b402d8cf2184c71391330e69007e013815114310076050801f003604ac015800900b619dc286802d0cc6033c09c801d007e0bd2016c6790012006c0958111004e19fc340864f186a0da41b580ff1aba01240b3401f803622ac32e86650c72188c00f83731b41007e340861f003604ac004805b008a00ac0138dd506d200b41298ff70f9a1ec402a83d9001602b200dc01f06ee185400d80091bd63c6a00fc01b0746028c05780a9003e195434381ed06e21c34018401f97ce04446d9801b016a009c03f802b00ba184c00f865f0072000c30f8131008a172c01b83d9024a412c019820f0de231d201bc07f008a172c2c880270b36412c09287bd099a1c7c01b889d0139017678d801a809302d40578eab0132090a00dc01b016618ec1d086870af6007c387403f8c760e84343802705860dc410f803b001602641678a648037009c02e90c90072006c03280630c2a012421b80690696197c065861f234a00fc12981fb00fe00ac02285cb070501a67088e8b006a1a1a032cbe720f6035c6d6401b8736006c7a58fc280c7044402e80392192131c03f802b02620114092907f0bf2050202ec06500c60174109405f8b9601cc04e81690932024c2b180808097009c02584970092013a025c027008a017c00580130095017e022807f00be1c6c3dc8ab91dfd017e022807f0b1a009c02f80890106021400c85cd061216746de87b30e421efc04b83390a3a1eea02fc045003204cc6e68070809b104401c4033804e00ca01ac61506ee00d40048c3700be0e8c5ae916d009a3a34154404d86ee185467c802716ba0ddc026405f807a0242026c09506dd00ce82d84eb07c2042c6938033209500d6013805f006a0ddc026828d06ce066c2b2800880bf00e400982670092013452d828d06ce00d402f809900a6179c03a405f8bba0112026c04d06ee45b4004404d809a0ddc30a8cf900110136133802b004e0124022858f0072094c1bb80130c2a000c0a08f5f07be01343e680690f620342026c58f08823d7c1ef8408806b06ec01a805f0026013405dcd2b0011017e00981bb1e2e00d605d80130c5e034c0dd80130c2a0ddc7aa80bb198607a483280c700be0a9c73681fb04a6009c01586150092011406c80350cc1034e0dd801301aa) (q (ReplayFast.packedGroup 2 0x2400085df0bca000c2b18fe30016087c045807f008a060c02b807f008a163400180090ac63f8c1bd8019006e03a4576842118c6013400340038012001400080590022003c1bf856521d2078c083846323560664006806f000603343be8f030fa60e7411a8013002a169c856860b005e02940fc40158022) (ReplayFast.packedGroup 0 0x44002800900020094001400586f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30217 : (runProg 6 (evenMask 217) (s30217,get4 s30217 0) p30217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h68 h76 h84 h100 h112 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s30217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z868 20),(R (R Z5486 u91 91) u124 124),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1760 u100 100),Z7297,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2767 u113 113) u125 125)⟩,⟨⟨Z291,Z4683,Z291,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5636 u112 112) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,Z7591,Z1957,Z1957⟩,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨Z476,(R Z5054 u124 124),Z476,Z476⟩,⟨(R u57 Z1239 57),(R Z5779 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7849,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3524⟩,⟨⟨Z679,(R Z5345 u112 112),Z679,Z679⟩,⟨(R u126 Z1544 126),Z6922,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u64 Z2462 64),Z3712⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4267 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z5530 u100 100) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115),Z7422,(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115),(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115)⟩,Z2826⟩,⟨⟨(R u71 Z318 71),(R Z4945 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1123,(R (R Z5670 u100 100) u124 124),Z1123,Z1123⟩,⟨(R u7 Z1984 7),Z7626,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339⟩,⟨⟨Z519,Z5225,Z519,Z519⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z5812 u107 107) u124 124),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R Z2210 u59 59),Z3572⟩,⟨⟨Z705,(R Z5377 u115 115),Z705,Z705⟩,⟨(R u127 Z1594 127),Z6970,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R (R Z2586 u54 54) u58 58),Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4411,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u20 Z977 20),(R (R Z5589 u100 100) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1879,Z7500,Z1879,Z1879⟩,(R Z2874 u115 115)⟩,⟨⟨(R u7 Z343 7),(R Z4986 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R (R Z5703 u100 100) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z7742,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3417⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z5269,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1398,(R (R Z5844 u112 112) u115 115),Z1398,Z1398⟩,(R (R (R (R Z2289 u100 100) u107 107) u112 112) u124 124),Z3633⟩,⟨⟨(R u71 Z745 71),(R Z5408 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u128 128),Z7023,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2638 u59 59),Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4547 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,Z5611,Z1053,Z1053⟩,⟨Z1921,Z7530,Z1921,Z1921⟩,(R Z2928 u128 128)⟩,⟨⟨(R u65 Z415 65),Z5017,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1195 20),(R Z5750 u124 124),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2079 u100 100),Z7804,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3455⟩,⟨⟨Z641,(R Z5301 u124 124),Z641,Z641⟩,⟨Z1475,Z6888,Z1475,Z1475⟩,(R u126 Z2384 126),Z3670⟩,⟨⟨(R u76 Z795 76),(R (R Z5444 u91 91) u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1726,Z7167,Z1726,Z1726⟩,(R u20 Z2686 20),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4116 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z877 20),(R (R Z5491 u91 91) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1764 u100 100),Z7331,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z2800 126)⟩,⟨⟨Z295,(R (R Z4704 u115 115) u124 124),Z295,Z295⟩,⟨Z1103,(R Z5643 u115 115),Z1103,Z1103⟩,⟨Z1963,Z7595,Z1963,Z1963⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z480 76),Z5197,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1248 57),(R Z5786 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2180,Z3530⟩,⟨⟨Z684,(R Z5350 u124 124),Z684,Z684⟩,⟨Z1553,Z6936,Z1553,Z1553⟩,(R u64 Z2474 64),Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4303,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z922 20),(R (R Z5557 u107 107) u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1821,Z7470,Z1821,Z1821⟩,Z2838⟩,⟨⟨(R u71 Z324 71),(R Z4953 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z7643,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3376⟩,⟨⟨(R u76 Z578 76),Z5236,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1340 u122 122),(R Z5819 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2244,Z3589⟩,⟨⟨(R u7 Z714 7),(R (R Z5383 u107 107) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z6977,Z1614,Z1614⟩,(R (R Z2607 u113 113) u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4444 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z985 20),(R Z5595 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1897,Z7507,Z1897,Z1897⟩,Z2888⟩,⟨⟨(R u71 Z363 71),(R Z4991 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5722 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z7751,Z2041,Z2041⟩,Z3425⟩,⟨⟨Z599,Z5273,Z599,Z599⟩,⟨(R u20 Z1405 20),(R (R Z5850 u112 112) u124 124),(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R (R Z2318 u46 46) u61 61),Z3642⟩,⟨⟨(R u71 Z751 71),(R Z5421 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u128 128),Z7028,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2668,Z3801⟩⟩,⟨⟨⟨Z247,Z4579,Z247,Z247⟩,⟨Z1060,(R Z5615 u124 124),Z1060,Z1060⟩,⟨Z1925,Z7562,Z1925,Z1925⟩,(R u57 Z2946 57)⟩,⟨⟨Z440,(R (R Z5027 u107 107) u124 124),Z440,Z440⟩,⟨Z1212,(R Z5758 u107 107),Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z7821,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3470⟩,⟨⟨Z649,(R Z5313 u91 91),Z649,Z649⟩,⟨(R (R Z1495 u89 89) u125 125),Z6892,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R Z2396 u112 112),Z3675⟩,⟨⟨(R Z808 u112 112),(R (R Z5457 u91 91) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1734,Z7203,Z1734,Z1734⟩,(R (R (R (R Z2717 u84 84) u100 100) u115 115) u124 124),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4211,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5501 u91 91) u115 115) u124 124),Z897,Z897⟩,⟨Z1773,Z7357,Z1773,Z1773⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z302 7),(R Z4723 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1107,(R Z5650 u124 124),Z1107,Z1107⟩,⟨Z1971,Z7604,Z1971,Z1971⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z485,(R Z5201 u112 112),Z485,Z485⟩,⟨Z1302,(R (R Z5796 u107 107) u112 112),Z1302,Z1302⟩,(R (R Z2187 u105 105) u122 122),Z3545⟩,⟨⟨Z692,(R Z5357 u100 100),Z692,Z692⟩,⟨Z1565,Z6953,Z1565,Z1565⟩,(R u57 Z2518 57),Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4359 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R Z5568 u112 112),(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨Z1829,Z7490,Z1829,Z1829⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z331 71),(R (R Z4964 u91 91) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5688 u100 100) u112 112) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z7683,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3384⟩,⟨⟨(R u76 Z582 76),Z5241,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1349,(R (R Z5830 u115 115) u124 124),Z1349,Z1349⟩,Z2250,Z3595⟩,⟨⟨(R u7 Z722 7),(R Z5395 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1634,Z6994,Z1634,Z1634⟩,Z2619,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4473 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 (R Z995 u4 4) 20),Z5602,(R u20 (R Z995 u4 4) 20),(R u20 (R Z995 u4 4) 20)⟩,⟨Z1902,Z7520,Z1902,Z1902⟩,Z2910⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5000 u100 100) u124 124),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5733 u112 112) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z7763,Z2052,Z2052⟩,Z3441⟩,⟨⟨Z621,(R Z5285 u112 112),Z621,Z621⟩,⟨(R u76 Z1432 76),(R Z5860 u124 124),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2330,Z3649⟩,⟨⟨Z774,(R Z5433 u91 91),Z774,Z774⟩,⟨(R u1 Z1672 1),Z7064,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2674,Z3808⟩⟩,⟨⟨⟨Z270,(R Z4644 u124 124),Z270,Z270⟩,⟨Z1072,(R (R Z5623 u107 107) u124 124),Z1072,Z1072⟩,⟨(R (R Z1945 u46 46) u54 54),Z7576,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u64 Z3089 64)⟩,⟨⟨(R Z461 u12 12),(R Z5038 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1224,(R Z5768 u112 112),Z1224,Z1224⟩,⟨(R u57 Z2100 57),Z7826,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3500⟩,⟨⟨Z653,(R Z5319 u91 91),Z653,Z653⟩,⟨(R (R Z1499 u89 89) u125 125),Z6896,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R Z2425 u63 63),Z3690⟩,⟨⟨(R u1 Z830 1),(R (R Z5468 u91 91) u115 115),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1738,Z7213,Z1738,Z1738⟩,(R (R Z2740 u54 54) u61 61),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4243,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z5518,Z909,Z909⟩,⟨Z1790,Z7399,Z1790,Z1790⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z314 7),Z4933,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1115,(R (R Z5663 u100 100) u107 107),Z1115,Z1115⟩,⟨Z1975,Z7616,Z1975,Z1975⟩,Z3319⟩,⟨⟨(R Z514 u12 12),(R Z5206 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5800 u107 107) u112 112) u124 124),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2196,Z3566⟩,⟨⟨Z701,Z5369,Z701,Z701⟩,⟨(R Z1579 u63 63),Z6963,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2576,Z3732⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4395 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z971 20),(R (R Z5579 u115 115) u124 124),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1839,Z7494,Z1839,Z1839⟩,(R u127 Z2859 127)⟩,⟨⟨(R u7 Z336 7),Z4981,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R (R Z5693 u100 100) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z7728,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3390⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z5256 u100 100) u124 124),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1365 u59 59),(R Z5839 u112 112),(R Z1365 u59 59),(R Z1365 u59 59)⟩,Z2259,Z3611⟩,⟨⟨(R u71 Z736 71),(R Z5400 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z7003,Z1640,Z1640⟩,Z2632,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4527 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5606 u124 124),Z1044,Z1044⟩,⟨Z1911,Z7525,Z1911,Z1911⟩,Z2917⟩,⟨⟨Z387,Z5013,Z387,Z387⟩,⟨(R u20 Z1183 20),(R Z5741 u124 124),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2059,Z7792,Z2059,Z2059⟩,Z3447⟩,⟨⟨Z631,(R Z5294 u112 112),Z631,Z631⟩,⟨Z1464,Z6884,Z1464,Z1464⟩,(R (R Z2346 u105 105) u125 125),Z3661⟩,⟨⟨(R Z783 u12 12),(R (R Z5438 u91 91) u115 115),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,Z7094,Z1712,Z1712⟩,Z2680,Z3824⟩⟩,⟨⟨⟨Z287,(R Z4663 u112 112),Z287,Z287⟩,⟨Z1076,(R Z5632 u112 112),Z1076,Z1076⟩,⟨Z1951,Z7586,Z1951,Z1951⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z469 76),(R Z5045 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1231 u84 84),(R (R Z5772 u112 112) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2145,Z7842,Z2145,Z2145⟩,Z3509⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5333 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z6900,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u127 Z2443 127),Z3696⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5478 u91 91) u107 107),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1755,Z7250,Z1755,Z1755⟩,Z2748,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3898,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z869,(R (R Z5488 u91 91) u112 112),Z869,Z869⟩,⟨(R Z1761 u100 100),Z7303,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2769 u125 125)⟩,⟨⟨Z292,(R Z4685 u124 124),Z292,Z292⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5638 u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1959,Z7592,Z1959,Z1959⟩,(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨(R u76 Z477 76),(R Z5193 u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),(R Z5780 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2162 u46 46) u58 58),Z3525⟩,⟨⟨Z680,Z5346,Z680,Z680⟩,⟨(R u126 Z1545 126),Z6926,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2463,Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4271,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z914 u84 84),(R Z5540 u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u107 107) u115 115),Z7428,(R (R (R (R Z1816 u67 67) u100 100) u107 107) u115 115),(R (R (R (R Z1816 u67 67) u100 100) u107 107) u115 115)⟩,Z2829⟩,⟨⟨(R u71 Z320 71),Z4948,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1124,Z1124⟩,⟨(R u7 Z1986 7),Z7628,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3372⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z5228 u112 112),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z5814 u107 107) u124 124),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R Z2212 u59 59),Z3574⟩,⟨⟨(R u7 Z707 7),Z5378,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1595 127),Z6974,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2599,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4415 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z979 20),(R (R Z5591 u100 100) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1893,Z7502,Z1893,Z1893⟩,Z2878⟩,⟨⟨(R u7 Z344 7),Z4987,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R Z5705 u100 100) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z7743,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3420⟩,⟨⟨(R u76 Z591 76),(R Z5270 u112 112),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u20 Z1399 20),(R (R (R Z5845 u112 112) u115 115) u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,Z2295,Z3635⟩,⟨⟨(R u71 Z746 71),(R (R Z5410 u115 115) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u128 128),Z7025,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2639 u59 59),Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4548 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5612 u115 115),Z1054,Z1054⟩,⟨Z1922,Z7550,Z1922,Z1922⟩,(R Z2929 u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z5019 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1200 20),(R (R Z5754 u107 107) u112 112),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2080 u112 112),Z7808,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3456⟩,⟨⟨Z644,(R (R Z5305 u115 115) u124 124),Z644,Z644⟩,⟨Z1476,Z6889,Z1476,Z1476⟩,(R u126 Z2391 126),Z3671⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1729,Z7168,Z1729,Z1729⟩,(R (R (R Z2713 u100 100) u115 115) u124 124),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4191,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z878 20),(R (R (R Z5492 u91 91) u112 112) u124 124),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1767,Z7335,Z1767,Z1767⟩,(R u126 Z2803 126)⟩,⟨⟨Z296,Z4711,Z296,Z296⟩,⟨Z1104,(R (R Z5645 u115 115) u124 124),Z1104,Z1104⟩,⟨Z1965,Z7596,Z1965,Z1965⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u76 Z481 76),Z5198,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1250 57),(R (R Z5789 u107 107) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2183 u105 105) u122 122),Z3531⟩,⟨⟨Z685,(R Z5353 u100 100),Z685,Z685⟩,⟨Z1554,Z6942,Z1554,Z1554⟩,(R Z2476 u46 46),Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4305 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z926 20),(R Z5564 u124 124),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1823,Z7483,Z1823,Z1823⟩,Z2848⟩,⟨⟨(R u71 Z325 71),(R Z4956 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,(R (R Z5680 u100 100) u112 112),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z7650,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3378⟩,⟨⟨(R u76 Z579 76),Z5237,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1344,(R Z5820 u112 112),Z1344,Z1344⟩,Z2245,Z3591⟩,⟨⟨(R u7 Z716 7),(R (R Z5388 u107 107) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1623,Z6982,Z1623,Z1623⟩,(R (R Z2608 u113 113) u122 122),Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4459,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z988 20),(R (R Z5596 u100 100) u124 124),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1898,Z7509,Z1898,Z1898⟩,Z2897⟩,⟨⟨(R u71 Z364 71),(R Z4992 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R (R Z5723 u107 107) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z7752,Z2042,Z2042⟩,Z3427⟩,⟨⟨Z602,(R Z5275 u124 124),Z602,Z602⟩,⟨Z1407,(R Z5854 u115 115),Z1407,Z1407⟩,(R (R Z2320 u46 46) u61 61),Z3644⟩,⟨⟨Z754,(R (R Z5424 u91 91) u112 112),Z754,Z754⟩,⟨Z1659,Z7032,Z1659,Z1659⟩,Z2669,Z3803⟩⟩,⟨⟨⟨Z267,(R Z4583 u124 124),Z267,Z267⟩,⟨Z1064,(R (R Z5618 u107 107) u112 112),Z1064,Z1064⟩,⟨Z1928,Z7564,Z1928,Z1928⟩,(R u57 Z2947 57)⟩,⟨⟨Z446,(R Z5034 u124 124),Z446,Z446⟩,⟨Z1217,(R (R Z5759 u107 107) u124 124),Z1217,Z1217⟩,⟨(R u57 Z2089 57),Z7822,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471⟩,⟨⟨Z650,(R Z5314 u91 91),Z650,Z650⟩,⟨(R (R Z1496 u89 89) u125 125),Z6893,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2401,Z3677⟩,⟨⟨Z811,(R (R Z5462 u91 91) u124 124),Z811,Z811⟩,⟨Z1735,Z7205,Z1735,Z1735⟩,(R (R (R Z2718 u84 84) u100 100) u124 124),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4227 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R Z5504 u91 91) u124 124),Z899,Z899⟩,⟨Z1787,Z7360,Z1787,Z1787⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z303 7),Z4924,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1108,(R Z5653 u100 100),Z1108,Z1108⟩,⟨Z1972,Z7612,Z1972,Z1972⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z486,(R Z5203 u115 115),Z486,Z486⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5797 u107 107) u112 112) u115 115),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2188 u122 122),Z3550⟩,⟨⟨Z693,(R Z5359 u100 100),Z693,Z693⟩,⟨Z1574,Z6959,Z1574,Z1574⟩,Z2560,Z3726⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4363 u91 91) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z967 u67 67) u84 84) u91 91) u115 115),(R Z5569 u112 112),(R (R (R (R Z967 u67 67) u84 84) u91 91) u115 115),(R (R (R (R Z967 u67 67) u84 84) u91 91) u115 115)⟩,⟨Z1830,Z7491,Z1830,Z1830⟩,(R u127 Z2853 127)⟩,⟨⟨(R u71 Z332 71),(R Z4972 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5689 u100 100) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z7690,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3385⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z5243,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1358,(R Z5833 u124 124),Z1358,Z1358⟩,Z2253,Z3596⟩,⟨⟨(R u7 Z723 7),(R Z5397 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1635,Z6995,Z1635,Z1635⟩,Z2620,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4487 u100 100) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5603 u115 115),Z1023,Z1023⟩,⟨Z1903,Z7522,Z1903,Z1903⟩,Z2911⟩,⟨⟨(R u71 Z368 71),Z5008,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z5734 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,Z7764,Z2053,Z2053⟩,Z3443⟩,⟨⟨Z625,(R Z5290 u124 124),Z625,Z625⟩,⟨(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R Z5864 u115 115) u124 124),(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R (R Z1442 u84 84) u91 91) u124 124)⟩,Z2336,Z3651⟩,⟨⟨(R Z779 u12 12),(R (R Z5434 u91 91) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),Z7069,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u20 Z2675 20),Z3809⟩⟩,⟨⟨⟨Z271,(R Z4651 u112 112),Z271,Z271⟩,⟨Z1073,(R Z5625 u112 112),Z1073,Z1073⟩,⟨(R (R Z1948 u46 46) u54 54),Z7578,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u64 Z3090 64)⟩,⟨⟨(R Z462 u12 12),(R Z5039 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1228,(R (R Z5769 u112 112) u115 115),Z1228,Z1228⟩,⟨(R u57 Z2102 57),Z7827,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3501⟩,⟨⟨Z654,(R (R Z5320 u91 91) u112 112),Z654,Z654⟩,⟨(R u126 Z1530 126),Z6897,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2426 u63 63),Z3691⟩,⟨⟨(R u65 Z840 65),(R Z5469 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z7217,Z1743,Z1743⟩,(R (R Z2741 u54 54) u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4247 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R Z5519 u124 124),Z910,Z910⟩,⟨Z1791,Z7409,Z1791,Z1791⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z315 7),(R Z4935 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,(R (R Z5665 u100 100) u112 112),Z1118,Z1118⟩,⟨Z1976,Z7621,Z1976,Z1976⟩,Z3323⟩,⟨⟨(R Z515 u12 12),(R (R Z5213 u91 91) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1325,(R (R Z5805 u107 107) u124 124),Z1325,Z1325⟩,Z2198,Z3568⟩,⟨⟨Z702,(R Z5371 u124 124),Z702,Z702⟩,⟨(R u127 Z1583 127),Z6965,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2581 u54 54) u58 58),Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4396 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u20 Z972 20),(R Z5582 u124 124),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1871,Z7497,Z1871,Z1871⟩,(R u127 Z2860 127)⟩,⟨⟨(R u7 Z337 7),(R Z4982 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R (R Z5696 u100 100) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z7734,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3412⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z5261 u112 112),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1394,(R Z5840 u112 112),Z1394,Z1394⟩,(R Z2264 u12 12),Z3613⟩,⟨⟨(R u71 Z739 71),(R (R Z5401 u112 112) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,Z7012,Z1643,Z1643⟩,(R Z2634 u59 59),Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4531,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5608 u107 107),Z1046,Z1046⟩,⟨Z1914,Z7527,Z1914,Z1914⟩,Z2923⟩,⟨⟨(R u1 Z389 1),(R Z5014 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R Z5744 u115 115),Z1191,Z1191⟩,⟨Z2072,Z7798,Z2072,Z2072⟩,Z3449⟩,⟨⟨Z632,(R Z5295 u112 112),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),Z6885,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2347 u105 105) u125 125),Z3663⟩,⟨⟨(R u76 Z785 76),(R Z5439 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1720,Z7097,Z1720,Z1720⟩,(R u20 Z2681 20),Z3825⟩⟩,⟨⟨⟨Z288,(R (R Z4667 u112 112) u124 124),Z288,Z288⟩,⟨Z1077,(R (R Z5633 u112 112) u115 115),Z1077,Z1077⟩,⟨Z1952,Z7588,Z1952,Z1952⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z470 76),(R Z5047 u115 115),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1232,Z5775,Z1232,Z1232⟩,⟨Z2151,Z7843,Z2151,Z2151⟩,Z3512⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5338 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),Z6911,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2449 u107 107) u112 112),Z3707⟩,⟨⟨Z864,(R (R (R Z5479 u91 91) u107 107) u124 124),Z864,Z864⟩,⟨Z1757,Z7255,Z1757,Z1757⟩,Z2755,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4111,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R (R (R Z5489 u91 91) u112 112) u115 115),Z873,Z873⟩,⟨(R Z1762 u100 100),Z7308,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2770 u113 113) u125 125)⟩,⟨⟨Z293,(R Z4687 u124 124),Z293,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),Z5639,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1960,Z7593,Z1960,Z1960⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z478 76),Z5194,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1244 57),(R (R Z5781 u115 115) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2173,Z3527⟩,⟨⟨Z682,(R Z5347 u115 115),Z682,Z682⟩,⟨(R u126 Z1546 126),Z6928,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u64 Z2464 64),Z3715⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4291,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R Z5544 u112 112),Z915,Z915⟩,⟨Z1819,Z7451,Z1819,Z1819⟩,Z2832⟩,⟨⟨(R u71 Z321 71),(R Z4950 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,(R (R (R Z5675 u100 100) u107 107) u115 115),Z1125,Z1125⟩,⟨(R u7 Z1987 7),Z7630,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3373⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z5232,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5817 u112 112),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2242,Z3575⟩,⟨⟨(R u7 Z710 7),Z5379,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1600 u91 91),Z6975,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2602,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4416 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z981 20),(R (R Z5593 u100 100) u115 115),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1894,Z7503,Z1894,Z1894⟩,(R u64 Z2886 64)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4988,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1161 71),Z5713,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z7749,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3422⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z5271,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1401,(R Z5847 u112 112),Z1401,Z1401⟩,Z2310,Z3637⟩,⟨⟨(R u71 Z748 71),(R Z5413 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u128 128),Z7026,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2666,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4563 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,Z5613,Z1056,Z1056⟩,⟨Z1923,Z7559,Z1923,Z1923⟩,(R Z2930 u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z5021 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,(R Z5755 u107 107),Z1206,Z1206⟩,⟨(R (R Z2081 u100 100) u112 112),Z7810,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3458⟩,⟨⟨Z646,(R Z5308 u124 124),Z646,Z646⟩,⟨Z1481,Z6890,Z1481,Z1481⟩,(R u126 Z2393 126),Z3672⟩,⟨⟨Z798,(R (R (R Z5447 u91 91) u100 100) u112 112),Z798,Z798⟩,⟨Z1730,Z7198,Z1730,Z1730⟩,(R (R (R Z2714 u84 84) u115 115) u124 124),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4199,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z879 20),(R Z5496 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1768,Z7339,Z1768,Z1768⟩,(R u126 Z2806 126)⟩,⟨⟨Z297,(R Z4716 u124 124),Z297,Z297⟩,⟨Z1105,Z5647,Z1105,Z1105⟩,⟨Z1968,Z7598,Z1968,Z1968⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u76 Z482 76),(R Z5199 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1288,(R Z5793 u107 107),Z1288,Z1288⟩,(R (R Z2185 u105 105) u122 122),Z3533⟩,⟨⟨Z686,(R (R Z5354 u100 100) u107 107),Z686,Z686⟩,⟨Z1558,Z6946,Z1558,Z1558⟩,(R u57 Z2509 57),Z3721⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4307 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5566 u112 112),Z943,Z943⟩,⟨Z1824,Z7484,Z1824,Z1824⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z326 71),(R (R Z4959 u91 91) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z5685 u100 100) u124 124),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z7673,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3380⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z5238 u107 107),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1346,(R (R Z5821 u112 112) u124 124),Z1346,Z1346⟩,Z2247,Z3593⟩,⟨⟨(R u7 Z719 7),(R Z5390 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1625 64),Z6986,(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R (R Z2611 u113 113) u122 122),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4463 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z992 20),Z5598,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1899,Z7510,Z1899,Z1899⟩,(R u64 Z2898 64)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4995 u100 100) u112 112),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1169 71),(R Z5730 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z7753,Z2044,Z2044⟩,Z3428⟩,⟨⟨Z609,(R (R Z5278 u107 107) u112 112),Z609,Z609⟩,⟨(R u20 Z1409 20),(R (R Z5855 u115 115) u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,Z2323,Z3645⟩,⟨⟨Z758,(R (R Z5429 u91 91) u124 124),Z758,Z758⟩,⟨(R u1 Z1663 1),Z7055,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u20 Z2670 20),Z3805⟩⟩,⟨⟨⟨Z268,(R (R Z4615 u107 107) u124 124),Z268,Z268⟩,⟨Z1067,(R (R Z5620 u107 107) u115 115),Z1067,Z1067⟩,⟨Z1931,Z7568,Z1931,Z1931⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z457,(R Z5036 u112 112),Z457,Z457⟩,⟨Z1222,(R Z5761 u112 112),Z1222,Z1222⟩,⟨(R u57 Z2095 57),Z7823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472⟩,⟨⟨Z651,(R (R Z5315 u91 91) u100 100),Z651,Z651⟩,⟨(R Z1497 u125 125),Z6894,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2402,Z3679⟩,⟨⟨(R u1 Z817 1),(R (R Z5464 u91 91) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z7206,Z1736,Z1736⟩,Z2719,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R (R Z5506 u91 91) u124 124),Z907,Z907⟩,⟨Z1788,Z7375,Z1788,Z1788⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z304 7),Z4927,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,(R (R Z5656 u100 100) u112 112),Z1112,Z1112⟩,⟨Z1973,Z7613,Z1973,Z1973⟩,Z3317⟩,⟨⟨Z491,Z5204,Z491,Z491⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5798 u107 107) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2193,Z3563⟩,⟨⟨Z699,(R (R Z5361 u100 100) u124 124),Z699,Z699⟩,⟨(R Z1577 u63 63),Z6960,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2563,Z3727⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4364 u91 91) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115),(R (R Z5570 u112 112) u124 124),(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115),(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115)⟩,⟨Z1832,Z7492,Z1832,Z1832⟩,Z2854⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4977 u124 124),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5690 u100 100) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z7693,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3386⟩,⟨⟨(R u76 Z584 76),(R Z5245 u124 124),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1363 u59 59),(R Z5835 u124 124),(R Z1363 u59 59),(R Z1363 u59 59)⟩,Z2254,Z3609⟩,⟨⟨(R u7 Z725 7),(R (R Z5398 u112 112) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z6996,Z1637,Z1637⟩,Z2623,Z3776⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z4499 u100 100),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1030,Z5604,Z1030,Z1030⟩,⟨Z1905,Z7523,Z1905,Z1905⟩,Z2914⟩,⟨⟨(R u71 Z369 71),(R Z5010 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z5735 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,Z7766,Z2054,Z2054⟩,Z3445⟩,⟨⟨Z628,(R Z5292 u112 112),Z628,Z628⟩,⟨Z1447,(R (R Z5866 u115 115) u124 124),Z1447,Z1447⟩,(R (R Z2342 u105 105) u125 125),Z3653⟩,⟨⟨(R Z780 u12 12),(R (R Z5436 u91 91) u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),Z7072,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u20 Z2676 20),Z3822⟩⟩,⟨⟨⟨Z272,(R (R Z4655 u112 112) u115 115),Z272,Z272⟩,⟨Z1074,Z5629,Z1074,Z1074⟩,⟨(R (R Z1949 u46 46) u54 54),Z7581,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3095 u58 58) u59 59)⟩,⟨⟨(R Z464 u12 12),(R (R Z5040 u112 112) u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1229 u84 84),(R Z5770 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z7828,Z2136,Z2136⟩,Z3503⟩,⟨⟨Z657,(R Z5321 u91 91),Z657,Z657⟩,⟨(R u126 Z1533 126),Z6898,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2427 u63 63),Z3692⟩,⟨⟨(R u65 Z843 65),(R (R Z5471 u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,Z7225,Z1744,Z1744⟩,(R (R Z2743 u54 54) u61 61),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4248 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R Z5522 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z7413,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,Z2821⟩,⟨⟨(R u7 Z316 7),Z4939,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,(R Z5666 u100 100),Z1119,Z1119⟩,⟨Z1977,Z7622,Z1977,Z1977⟩,Z3324⟩,⟨⟨(R Z517 u12 12),(R (R Z5215 u91 91) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1328,(R (R Z5808 u107 107) u115 115),Z1328,Z1328⟩,Z2204,Z3569⟩,⟨⟨Z703,(R Z5373 u107 107),Z703,Z703⟩,⟨(R u127 Z1588 127),Z6968,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2582 u54 54) u58 58),Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4399,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u20 Z974 20),(R Z5584 u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1874,Z7498,Z1874,Z1874⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z338 7),(R Z4984 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R Z5699 u100 100) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z7739,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3413⟩,⟨⟨(R u76 Z588 76),(R Z5266 u124 124),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1395,(R (R Z5841 u112 112) u124 124),Z1395,Z1395⟩,(R Z2266 u12 12),Z3620⟩,⟨⟨(R u71 Z740 71),Z5404,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1646,Z7014,Z1646,Z1646⟩,(R Z2635 u59 59),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4539,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z5609,Z1049,Z1049⟩,⟨Z1919,Z7528,Z1919,Z1919⟩,(R Z2925 u128 128)⟩,⟨⟨(R u1 Z392 1),Z5015,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1193 20),(R (R Z5745 u115 115) u124 124),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2077 u100 100) u112 112),Z7799,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3451⟩,⟨⟨Z635,(R (R Z5296 u112 112) u124 124),Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),Z6886,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2380 126),Z3665⟩,⟨⟨Z787,(R Z5440 u91 91),Z787,Z787⟩,⟨Z1723,Z7105,Z1723,Z1723⟩,(R u20 Z2682 20),Z3830⟩⟩,⟨⟨⟨Z289,(R (R Z4668 u112 112) u124 124),Z289,Z289⟩,⟨Z1079,(R Z5634 u112 112),Z1079,Z1079⟩,⟨Z1954,Z7589,Z1954,Z1954⟩,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z472,(R (R Z5049 u115 115) u124 124),Z472,Z472⟩,⟨(R Z1233 u84 84),Z5776,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7844,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3517⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5341,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z6919,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2459,Z3708⟩,⟨⟨(R u20 Z865 20),(R (R Z5481 u91 91) u112 112),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1758,Z7263,Z1758,Z1758⟩,Z2761,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4115 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z875 20),(R (R Z5490 u91 91) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1763,Z7322,Z1763,Z1763⟩,(R (R Z2771 u113 113) u125 125)⟩,⟨⟨Z294,(R (R Z4703 u115 115) u124 124),Z294,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5641 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1961,Z7594,Z1961,Z1961⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z479 76),Z5195,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1245 57),(R Z5784 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2177,Z3528⟩,⟨⟨Z683,Z5348,Z683,Z683⟩,⟨Z1547,Z6933,Z1547,Z1547⟩,Z2472,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4299,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z916 u84 84),(R Z5549 u124 124),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1820,Z7466,Z1820,Z1820⟩,Z2837⟩,⟨⟨(R u71 Z322 71),(R Z4952 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,(R (R Z5676 u100 100) u107 107),Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z7632,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3375⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z5233 u124 124),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5818 u112 112) u115 115),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,Z2243,Z3579⟩,⟨⟨(R u7 Z713 7),(R Z5380 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z6976,Z1606,Z1606⟩,Z2605,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4443 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z983 20),(R Z5594 u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1895,Z7506,Z1895,Z1895⟩,(R u64 Z2887 64)⟩,⟨⟨(R u71 Z362 71),(R Z4989 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5715 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z7750,Z2030,Z2030⟩,Z3424⟩,⟨⟨(R u76 Z595 76),(R Z5272 u115 115),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u20 Z1403 20),(R (R Z5848 u112 112) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R (R Z2316 u46 46) u61 61),Z3641⟩,⟨⟨(R u71 Z749 71),(R Z5415 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u128 128),Z7027,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2667,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4564 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,Z5614,Z1058,Z1058⟩,⟨Z1924,Z7561,Z1924,Z1924⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z5022 u107 107) u112 112),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1210,(R Z5757 u107 107),Z1210,Z1210⟩,⟨(R (R Z2082 u100 100) u112 112),Z7813,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3469⟩,⟨⟨Z647,(R Z5310 u124 124),Z647,Z647⟩,⟨Z1487,Z6891,Z1487,Z1487⟩,(R u126 Z2394 126),Z3674⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1732,Z7202,Z1732,Z1732⟩,(R (R (R (R Z2716 u84 84) u100 100) u115 115) u124 124),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4207 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R (R Z5497 u91 91) u124 124),Z882,Z882⟩,⟨Z1770,Z7353,Z1770,Z1770⟩,(R u126 Z2807 126)⟩,⟨⟨Z298,(R Z4721 u124 124),Z298,Z298⟩,⟨Z1106,(R Z5648 u124 124),Z1106,Z1106⟩,⟨Z1969,Z7603,Z1969,Z1969⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z483,Z5200,Z483,Z483⟩,⟨Z1296,(R (R Z5794 u107 107) u124 124),Z1296,Z1296⟩,(R (R Z2186 u105 105) u122 122),Z3534⟩,⟨⟨Z687,(R (R Z5356 u100 100) u112 112),Z687,Z687⟩,⟨Z1564,Z6947,Z1564,Z1564⟩,(R u57 Z2512 57),Z3722⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4308 u124 124),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5567 u112 112) u115 115),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1826,Z7489,Z1826,Z1826⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z330 71),(R Z4962 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5687 u100 100) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z7675,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5240 u112 112),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1347,(R Z5826 u124 124),Z1347,Z1347⟩,Z2248,Z3594⟩,⟨⟨(R u7 Z720 7),Z5394,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z6993,Z1633,Z1633⟩,(R Z2612 u122 122),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4464 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 (R Z994 u4 4) 20),(R Z5601 u112 112),(R u20 (R Z994 u4 4) 20),(R u20 (R Z994 u4 4) 20)⟩,⟨Z1900,Z7512,Z1900,Z1900⟩,Z2908⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4996 u100 100),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1171 71),(R Z5732 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z7754,Z2047,Z2047⟩,Z3430⟩,⟨⟨Z620,(R (R Z5283 u107 107) u124 124),Z620,Z620⟩,⟨(R u20 Z1412 20),(R Z5858 u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2325,Z3647⟩,⟨⟨Z773,(R Z5432 u91 91),Z773,Z773⟩,⟨(R u1 Z1666 1),Z7058,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u20 Z2673 20),Z3806⟩⟩,⟨⟨⟨Z269,(R Z4643 u124 124),Z269,Z269⟩,⟨Z1070,(R Z5621 u107 107),Z1070,Z1070⟩,⟨Z1937,Z7574,Z1937,Z1937⟩,(R u64 Z3088 64)⟩,⟨⟨Z459,(R (R Z5037 u112 112) u115 115),Z459,Z459⟩,⟨Z1223,(R Z5766 u124 124),Z1223,Z1223⟩,⟨(R u57 Z2097 57),Z7825,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3475⟩,⟨⟨Z652,(R (R Z5318 u91 91) u107 107),Z652,Z652⟩,⟨(R (R Z1498 u89 89) u125 125),Z6895,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2423,Z3689⟩,⟨⟨(R u1 Z823 1),(R (R Z5466 u91 91) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1737,Z7207,Z1737,Z1737⟩,Z2735,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4239,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z5514 u112 112),Z908,Z908⟩,⟨Z1789,Z7393,Z1789,Z1789⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z306 7),(R Z4930 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5661 u100 100) u124 124),Z1114,Z1114⟩,⟨Z1974,Z7614,Z1974,Z1974⟩,Z3318⟩,⟨⟨Z509,Z5205,Z509,Z509⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5799 u107 107) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2194,Z3564⟩,⟨⟨Z700,(R Z5366 u112 112),Z700,Z700⟩,⟨(R Z1578 u63 63),Z6961,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2570,Z3729⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4393 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R Z5575 u124 124),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨Z1835,Z7493,Z1835,Z1835⟩,Z2855⟩,⟨⟨Z334,Z4980,Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z7695,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3388⟩,⟨⟨(R u76 Z585 76),(R (R Z5251 u100 100) u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1364 u59 59),(R (R Z5838 u112 112) u115 115),(R Z1364 u59 59),(R Z1364 u59 59)⟩,Z2256,Z3610⟩,⟨⟨(R u71 Z733 71),(R Z5399 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,Z6999,Z1638,Z1638⟩,Z2625,Z3778⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R Z4503 u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1032,Z5605,Z1032,Z1032⟩,⟨Z1909,Z7524,Z1909,Z1909⟩,Z2916⟩,⟨⟨(R u71 Z370 71),(R Z5012 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R (R Z5736 u112 112) u124 124),Z1182,Z1182⟩,⟨Z2055,Z7768,Z2055,Z2055⟩,Z3446⟩,⟨⟨Z629,(R (R Z5293 u112 112) u115 115),Z629,Z629⟩,⟨Z1461,(R Z5869 u124 124),Z1461,Z1461⟩,(R (R Z2344 u105 105) u125 125),Z3658⟩,⟨⟨Z782,(R Z5437 u91 91),Z782,Z782⟩,⟨(R u65 Z1698 65),Z7078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u20 Z2679 20),Z3823⟩⟩,⟨⟨⟨Z284,(R Z4659 u112 112),Z284,Z284⟩,⟨Z1075,(R Z5630 u124 124),Z1075,Z1075⟩,⟨(R (R Z1950 u46 46) u54 54),Z7582,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z467 76),Z5043,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1230 u84 84),(R Z5771 u112 112),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2138,Z7834,Z2138,Z2138⟩,Z3505⟩,⟨⟨Z663,(R (R Z5325 u91 91) u124 124),Z663,Z663⟩,⟨(R u126 Z1535 126),Z6899,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u127 Z2441 127),Z3694⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5474 u91 91) u107 107) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z7248,Z1746,Z1746⟩,(R (R Z2744 u54 54) u61 61),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4255 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),(R (R Z5525 u100 100) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z7421,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,Z2825⟩,⟨⟨(R u7 Z317 7),Z4942,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R Z5668 u100 100),Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z7625,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3326⟩,⟨⟨(R Z518 u12 12),(R (R Z5220 u91 91) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1331,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1331,Z1331⟩,Z2207,Z3570⟩,⟨⟨Z704,(R Z5375 u112 112),Z704,Z704⟩,⟨(R u127 Z1589 127),Z6969,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R Z2585 u54 54) u58 58),Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4408,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z975 20),(R Z5588 u100 100),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1877,Z7499,Z1877,Z1877⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z342 7),Z4985,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z7741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3415⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5268 u107 107),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u20 Z1396 20),(R (R Z5843 u112 112) u115 115),(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R Z2268 u12 12),Z3632⟩,⟨⟨(R u71 Z742 71),(R Z5406 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,Z7016,Z1649,Z1649⟩,(R Z2637 u59 59),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4543,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z5610 u112 112),Z1051,Z1051⟩,⟨Z1920,Z7529,Z1920,Z1920⟩,(R Z2926 u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z5016 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1194 20),(R Z5748 u124 124),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2078 u100 100) u112 112),Z7801,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3454⟩,⟨⟨Z637,Z5300,Z637,Z637⟩,⟨(R (R Z1472 u30 30) u61 61),Z6887,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2382 126),Z3666⟩,⟨⟨(R u76 Z790 76),(R (R Z5441 u91 91) u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1724,Z7106,Z1724,Z1724⟩,(R u20 Z2684 20),Z3833⟩⟩,⟨⟨⟨Z290,Z4679,Z290,Z290⟩,⟨Z1088,(R Z5635 u112 112),Z1088,Z1088⟩,⟨Z1955,Z7590,Z1955,Z1955⟩,(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨Z473,(R Z5052 u124 124),Z473,Z473⟩,⟨(R Z1234 u84 84),(R Z5777 u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7848,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3519⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5342,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z6920,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2461,Z3710⟩,⟨⟨(R u20 Z866 20),(R Z5485 u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1759 u100 100),Z7294,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2766 u113 113) u125 125),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30217 ok30217)
