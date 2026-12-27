import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s36737 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244383) (lf 90117) (lf 90117)) (node (lf 18143888187405) (lf 109961632350236) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 119860189937736) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616103) (lf 8559982887014198624278) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 84122371432581) (lf 1053928081825431563) (lf 84122371432581) (lf 84122371432581)) (node (lf 15235113123) (lf 112157702848552) (lf 15235113123) (lf 15235113123)) (node (lf 7047028805) (lf 126459138850916) (lf 7047028805) (lf 7047028805)) (node (lf 13355938164155175485482) (lf 855771894694527008) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214731789) (lf 102263037575179) (lf 2214731789) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 8412697176895033917484) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714439) (lf 7305703361494888349704) (lf 16040714439) (lf 16040714439)) (node (lf 206716307046488) (lf 1044931877553078320) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12282175639) (lf 83570937200664) (lf 12282175639) (lf 12282175639)) (node (lf 3557072917) (lf 125352379449396) (lf 3557072917) (lf 3557072917)) (node (lf 14564368585) (lf 792710504794947596) (lf 14564368585) (lf 14564368585)) (lf 3309863))) (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 6375612447) (lf 119857237147676) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1053952271484534856) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 7010555464011580047382) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1400971) (lf 9329049640) (lf 1400971) (lf 1400971)) (node (lf 1368103) (lf 1035953265466703912) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258696) (lf 1035953266674679908) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826438324327) (lf 8560036937906308562980) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1204243) (lf 15301640203) (lf 1204243) (lf 1204243)) (node (lf 96768634470564) (lf 94566456688684) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916691) (lf 1071931485487398920) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929301) (lf 10201530392) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 918834387595395126) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 8560289126291302236172) (lf 122060489244826) (lf 122060489244826)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 1026915279751708712) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 1035940072937799756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 8781541974282720559126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 109955995041803) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 11543150636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 6051198663690790535176) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211049) (lf 7305703377987562766374) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801122323) (lf 1035953267949748324) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 954873077803057204) (lf 11879702695) (lf 11879702695)) (node (lf 14497259668) (lf 7453151215494289850380) (lf 14497259668) (lf 14497259668)) (node (lf 3260687) (lf 1071967769371164740) (lf 3260687) (lf 3260687))) (node (node (lf 119307817394313) (lf 8043555121041219354652) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576115755) (lf 1035927978309894198) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 8560009907512451268628) (lf 6913040483) (lf 6913040483)) (lf 3342661))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 10805780625) (lf 12482723880) (lf 10805780625) (lf 10805780625)) (node (lf 13893165251) (lf 1035944470984310868) (lf 13893165251) (lf 13893165251)) (node (lf 62129453998121) (lf 8191210137324945391642) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187975) (lf 981884780365135879) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 8486340038001930223660) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679500) (lf 828752500516749320) (lf 1679500) (lf 1679500)) (node (lf 1859763) (lf 7010555475006696325162) (lf 1859763) (lf 1859763))) (node (node (lf 7822122132367603810436) (lf 702645112806801432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914795126800) (lf 116556286296116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577519767) (lf 7010483400919983849484) (lf 16577519767) (lf 16577519767)) (lf 3162395)) (node (node (lf 120407194837147) (lf 1053928081825628188) (lf 120407194837147) (lf 120407194837147)) (node (lf 434205) (lf 12483166266) (lf 434205) (lf 434205)) (node (lf 15772442787) (lf 101165002424340) (lf 15772442787) (lf 15772442787)) (lf 3342673)))) (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (node (lf 88521223397517) (lf 900805695837372444) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819308705) (lf 128656283091016) (lf 12819308705) (lf 12819308705)) (node (lf 65427854647335) (lf 7305631311597431685142) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 684626317392527492) (lf 100059182333963) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 29140078370853) (lf 1026937269984591912) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 15301853284) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 999887084515262496) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 13422362635) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 128654404042796) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583932489) (lf 855785093397463048) (lf 7583932489) (lf 7583932489)) (node (lf 1720444884563509310) (lf 8560262124484747264048) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 126452293746740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311240331416) (lf 8781442889593360089100) (lf 119311240331416) (lf 119311240331416)) (lf 3195179))) (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (node (lf 4228112407) (lf 10469900316) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 109959619477576) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 891813891356016662) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 94567328546860) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540153895) (lf 126451891093544) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 126452293894246) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 7305703376888051138596) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 15435874315) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 1026920777309929524) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 8781695088973470040072) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 1044957171689521246) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 85765396955164) (lf 88520954929289) (lf 88520954929289)) (node (lf 7010591510958326464662) (lf 954863184077553718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 8559964871516177481748) (lf 1826911) (lf 1826911)) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 10625473221738958618640) (lf 94566456066088) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56630151028807) (lf 8486484175180238897236) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 8781623039076013375510) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046286980976582794) (lf 425995) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786663433) (lf 94565516607532) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478226456714) (lf 7305577260705321746440) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1657386792662138928) (lf 101166210383910) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46732801187861) (lf 1053968765970890854) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 109958679560244) (lf 12819226795) (lf 12819226795)) (node (lf 14967054535) (lf 8781316788803793485836) (lf 14967054535) (lf 14967054535)) (node (lf 3195157) (lf 8781623065464292442182) (lf 3195157) (lf 3195157))) (node (node (lf 7969714099905612644488) (lf 8633850931400998748188) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 7822320309438543102010) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 8560027921910960783380) (lf 7181492323) (lf 7181492323)) (lf 3260743))) (node (node (node (lf 1237127) (lf 9060024331) (lf 1237127) (lf 1237127)) (node (lf 2885984291) (lf 954873077803057192) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 116556689178708) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 6494019613846566944800) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302667) (lf 1053942377691824182) (lf 1302667) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 109962706092076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778319) (lf 8781388844198808289288) (lf 778319) (lf 778319)) (node (lf 8523817079) (lf 1044936280029069354) (lf 8523817079) (lf 8523817079))) (node (node (lf 954848893111279748) (lf 900803493189976088) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11879686289) (lf 1035947767908483124) (lf 11879686289) (lf 11879686289)) (node (lf 1108004269683425430) (lf 8781370831999322030092) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293467)) (node (node (lf 120409073901723) (lf 100066027552796) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705583) (lf 8043699260418551283784) (lf 69823216705583) (lf 69823216705583)) (node (lf 1603338648727339076) (lf 1071957876316946452) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 87971467575444) (lf 918820093407363100) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564833) (lf 8486529204579442917448) (lf 1564833) (lf 1564833)) (node (lf 131407277777123) (lf 828752501456273430) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 900803498022609030) (lf 112155286634507) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 125905692565667) (lf 14630469672) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 15436071014) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207784521898) (lf 8560262115688654241824) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 401425) (lf 14227767303) (lf 401425) (lf 401425)) (node (lf 3288702989) (lf 8486529189186280128556) (lf 3288702989) (lf 3288702989)) (node (lf 1513271052682756112) (lf 1044936277747367944) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 3227907) (lf 1071961177267748926) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 954846691403137048) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957927) (lf 8053981236) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 972878683977744396) (lf 50033349713947) (lf 50033349713947)) (lf 3391789))) (node (node (node (lf 1335443) (lf 3260783) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 1026906485403975708) (lf 10805829783) (lf 10805829783)) (node (lf 1017928978064261315) (lf 954875279242330188) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 9076870068535266394310) (lf 7305766419586253045782) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 86321394720901) (lf 11543830572) (lf 86321394720901) (lf 86321394720901)) (node (lf 88859811120685952419553286) (lf 8456634408) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 5460866824533992112136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 855785095276511268) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 15704342539) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 954865381221548084) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 6051198665889813790732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 7969885257028256448574) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507017) (lf 1035913683047612444) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 981884781841825846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1576312102422429726) (lf 693635711039127572) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3277119))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 1297054836638023696) (lf 125351036878888) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12027736546106405347334) (lf 128657088397396) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642341) (lf 720660607338283034) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647185) (lf 9329049652) (lf 647185) (lf 647185)) (node (lf 57727649128485) (lf 7822239236948668891180) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167996997) (lf 5903651732698609958920) (lf 5167996997) (lf 5167996997)) (node (lf 811091) (lf 999900283486847014) (lf 811091) (lf 811091))) (node (node (lf 86321931657363) (lf 128652189565034) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 1035940071326974004) (lf 16040583343) (lf 16040583343)) (node (lf 14564253847) (lf 7453160222693544607756) (lf 14564253847) (lf 14564253847)) (node (lf 3162391) (lf 8560289168072744091736) (lf 3162391) (lf 3162391))) (node (node (lf 7969822190145161560200) (lf 819740897712701468) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104466155454618) (lf 112162668904506) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 828755799856988180) (lf 15504023779) (lf 15504023779)) (lf 3195211))) (node (node (node (lf 22541129293829) (lf 10201653272) (lf 22541129293829) (lf 22541129293829)) (node (lf 11208532131) (lf 1053952271081603112) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 14630649946) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249672) (lf 7305703374689027883040) (lf 15638249672) (lf 15638249672))) (node (node (lf 1433735) (lf 12482723847) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 918828890037256236) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 7305658325498614562824) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 101166881472560) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256524826167014998022) (lf 83570937102360) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959873587) (lf 15301640244) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 7453232280287582666764) (lf 66526426865737) (lf 66526426865737)) (lf 3244321)) (node (node (lf 8043618172539944263818) (lf 7822257242551085383708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 8633995070778330677320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474425509) (lf 1071938082557165588) (lf 128108474425509) (lf 128108474425509)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 8634031075386093895708) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 8634112164368642523208) (lf 1450145) (lf 1450145)) (node (lf 131407277777095) (lf 8560036930209727168534) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 352267) (lf 126453166161960) (lf 352267) (lf 352267)) (node (lf 1026915284114751620) (lf 15704342568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 983152) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574827) (lf 6494001601647080685604) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715081) (lf 116556688949259) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 1035922480349102124) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 7969849198544423469064) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 127555697705028) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233365) (lf 981868290106933272) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107859607) (lf 8486403093894271664182) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1071933684510654476) (lf 122610245066907) (lf 122610245066907)) (lf 3260721))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 12819095707) (lf 94561490010152) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 128656551526476) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 909809593067536406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 100059182432267) (lf 112711552868493) (lf 112711552868493)) (node (lf 819750800901554310) (lf 900814488306352172) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 630578719186059272) (lf 129206375243971) (lf 129206375243971)) (node (lf 1076488969238724782) (lf 8560262117887677497380) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013756563) (lf 983051) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 102262098051124) (lf 4228243495) (lf 4228243495)) (node (lf 14497259730) (lf 828743704692031500) (lf 14497259730) (lf 14497259730)) (node (lf 3326221) (lf 999907975236206660) (lf 3326221) (lf 3326221))) (node (node (lf 101715094446217) (lf 6862963500321660567580) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 128655075131446) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 7010483405318030360596) (lf 14967070927) (lf 14967070927)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 10805829785) (lf 8456142888) (lf 10805829785) (lf 10805829785)) (node (lf 127007083520195) (lf 1026937271326900308) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738601) (lf 828753601236353050) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647199) (lf 8456142859) (lf 647199) (lf 647199)) (node (lf 10920940888539839889416) (lf 7379535393577343860780) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1679562) (lf 7305631303900850290696) (lf 1679562) (lf 1679562)) (node (lf 2023651) (lf 1071947978161815590) (lf 2023651) (lf 2023651))) (node (node (lf 117108525703317) (lf 85772107743256) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 1026937269984591924) (lf 62125695672361) (lf 62125695672361)) (node (lf 14161600663) (lf 693631312992616460) (lf 14161600663) (lf 14161600663)) (lf 3293463)) (node (node (lf 85232590831888008332066826) (lf 981870486713958428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483381) (lf 981886980865081402) (lf 483381) (lf 483381)) (node (lf 15772475619) (lf 792714902841458708) (lf 15772475619) (lf 15772475619)) (lf 3211601))) (node (node (node (lf 79791760533807327459983364) (lf 918820090991050763) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11476983971) (lf 954875276826345512) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 1035947769116541018) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545429098570) (lf 891813892027105312) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 1026922976333217803) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 954857686519414828) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 828755799051681800) (lf 13893198023) (lf 13893198023)) (node (lf 2023607) (lf 7305766433879904206896) (lf 2023607) (lf 2023607))) (node (node (lf 100615582834835) (lf 10200973336) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 983092) (lf 12550824099) (lf 12550824099)) (node (lf 1549287205720621080) (lf 8560054939110678544396) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3162407)) (node (node (lf 18143888236565) (lf 837755300114546716) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325111) (lf 8486457146985404858440) (lf 12819325111) (lf 12819325111)) (node (lf 15369781412) (lf 8560289130689348747284) (lf 15369781412) (lf 15369781412)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 2214830101) (lf 8486403079600620503068) (lf 2214830101) (lf 2214830101)) (node (lf 105015911309471) (lf 8634058121173113978952) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273252903) (lf 6493974572352735019030) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 110510650499205) (lf 85770362912779) (lf 110510650499205) (lf 110510650499205)) (node (lf 8338730055520019054755) (lf 112158239719464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 128658162139236) (lf 4899512329) (lf 4899512329)) (node (lf 131407411962059) (lf 7305766425083811184672) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 918844280247222279) (lf 3288473613) (lf 3288473613)) (node (lf 8633913991695749628042) (lf 981879284820557868) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040845519) (lf 7969786148149640167432) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 1071953475719954480) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282159251) (lf 83571339853848) (lf 12282159251) (lf 12282159251)) (node (lf 1387137825643986964) (lf 125352782102580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564368537) (lf 7305703363693911605260) (lf 14564368537) (lf 14564368537)) (lf 3326247))) (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 2080595991) (lf 125354795368476) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1053952272424058952) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7305703369191469744150) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1663115) (lf 9329115176) (lf 1663115) (lf 1663115)) (node (lf 30239321546787) (lf 125351842578472) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874296258696) (lf 125352379547748) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 61030076833839) (lf 7969759141945038684196) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1543675923) (lf 15301959780) (lf 1543675923) (lf 1543675923)) (node (lf 96768634470540) (lf 837769590141796404) (lf 96768634470540) (lf 96768634470540)) (node (lf 1794259) (lf 7969885227341442498568) (lf 1794259) (lf 1794259)) (node (lf 3178761) (lf 1044946176573243466) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 10201579544) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 116560447045686) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 8781695091172493295628) (lf 122060489179290) (lf 122060489179290)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 1035922479140667432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 1053954470507790412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498697) (lf 8560199059796312801302) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 112155286732811) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26940786663461) (lf 1026915279751774252) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 6124985639985762959368) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856913457) (lf 7969786164642314584102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 1053967664244621323) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 13422362676) (lf 12819243183) (lf 12819243183)) (node (lf 14967054547) (lf 7969660049559096819724) (lf 14967054547) (lf 14967054547)) (node (lf 3293455) (lf 1044953867785797700) (lf 3293455) (lf 3293455))) (node (node (lf 119309428072601) (lf 94568469331996) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576050203) (lf 1053942376819408950) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 8781370836397368541204) (lf 7181475939) (lf 7181475939)) (lf 3162439))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 725166411895472272) (lf 1035930175722176552) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15503777987) (lf 1053958868554301524) (lf 15503777987) (lf 15503777987)) (node (lf 66527500509225) (lf 891797393312874522) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (node (lf 90067113590792198824411146) (lf 8633913990591875072044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7305703380186586021930) (lf 1728691) (lf 1728691))) (node (node (lf 954848893111279762) (lf 702645113209454616) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11216124826914795094032) (lf 116556688949300) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108007568621060294) (lf 720652910756888588) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3195163)) (node (node (lf 102814874558611) (lf 85769423585308) (lf 102814874558611) (lf 102814874558611)) (node (lf 368669) (lf 12483231802) (lf 368669) (lf 368669)) (node (lf 8634112179769926238370) (lf 891813891221798932) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 86322065875085) (lf 112160655638556) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564857) (lf 13422690376) (lf 1564857) (lf 1564857)) (node (lf 108203214782563847118798918) (lf 7969714098252183502870) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7379382255801213173892) (lf 109955994943499) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357437477) (lf 1053958868151468072) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159881) (lf 128658296356966) (lf 7047159881) (lf 7047159881)) (node (lf 130857656139978) (lf 1044923081460056096) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 139273) (lf 109960491827272) (lf 139273) (lf 139273)) (node (lf 24741897609229) (lf 11543642156) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052682756168) (lf 101164197117960) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 3162371) (lf 8781623053369664536624) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 128650377510964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 101164465553420) (lf 1794139) (lf 1794139)) (lf 3244331))) (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (node (lf 6375596055) (lf 10469965852) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 116561923440716) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 972878684648833046) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000833945388945089052676) (lf 837764098019508268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56628540203047) (lf 126452293746728) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 128650914431082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567638062) (lf 7969786163542802956324) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10134659219) (lf 15436177510) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 100063074762804) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 5534689831825006821388) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 1071984267011932264) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349911) (lf 837755296490520604) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925158) (lf 954863185017077814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 8781325800401094754324) (lf 69825364451407) (lf 69825364451407)) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 102258474123304) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027628456416746422278) (lf 981901274516242516) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454243881) (lf 8560289131788860375062) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7527046286980775231620) (lf 1138740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57727649128487) (lf 94566053478444) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058123378647646346) (lf 828744803935240200) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974947) (lf 891813892429758502) (lf 974947) (lf 974947))) (node (node (lf 46732801122309) (lf 126453166243942) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452267) (lf 109959216431156) (lf 16040452267) (lf 16040452267)) (node (lf 16577716441) (lf 5903633720499123699724) (lf 16577716441) (lf 16577716441)) (node (lf 3227925) (lf 8781695123058330501190) (lf 3227925) (lf 3227925))) (node (node (lf 7969822190145161576596) (lf 774704905331245084) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024067) (lf 6494001592850987663380) (lf 6913024067) (lf 6913024067)) (lf 3293511))) (node (node (node (lf 1368199) (lf 100064618266635) (lf 1368199) (lf 1368199)) (node (lf 3422855203) (lf 13422362664) (lf 3422855203) (lf 3422855203)) (node (lf 4899528773) (lf 125358956118106) (lf 4899528773) (lf 4899528773)) (node (lf 15638249700) (lf 8781415878990712094752) (lf 15638249700) (lf 15638249700))) (node (node (lf 1433739) (lf 100064887177270) (lf 1433739) (lf 1433739)) (node (lf 102816082665643) (lf 8633977040986658373676) (lf 102816082665643) (lf 102816082665643)) (node (lf 909391) (lf 6494001586253917896712) (lf 909391) (lf 909391)) (node (lf 8121147495) (lf 1071957877793341482) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 954846689523728408) (lf 1237015) (lf 1237015)) (node (lf 97318457409680) (lf 119854284357684) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568620961942) (lf 7969732107153134878732) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3326235)) (node (node (lf 120409073868947) (lf 819740901605031964) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705567) (lf 112163608428616) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603338648727339044) (lf 8560145015501272629268) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178841)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 87971467575436) (lf 116558702215196) (lf 87971467575436) (lf 87971467575436)) (node (lf 12416589985) (lf 1026930673720262728) (lf 12416589985) (lf 12416589985)) (node (lf 128108608643271) (lf 8560027923010472411158) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1138699) (lf 327687) (lf 1138699) (lf 1138699)) (node (lf 125905692565637) (lf 1053962166686400552) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906183) (lf 15704391786) (lf 128107668906183) (lf 128107668906183)) (node (lf 1071985919098699946) (lf 8781623044573571514400) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731940489) (lf 14228185172) (lf 9731940489) (lf 9731940489)) (node (lf 3020201997) (lf 1026915280557473836) (lf 3020201997) (lf 3020201997)) (node (lf 1513271052682723344) (lf 1071957875511640072) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 3252619) (lf 108863999754308) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233367) (lf 954846691940007960) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 8456634420) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 1044936278015803404) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 12819112095) (lf 1035913683719208988) (lf 12819112095) (lf 12819112095)) (node (lf 55530236715075) (lf 119860458373196) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266394278) (lf 8191210135125922136086) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112709673787525) (lf 11543085067) (lf 112709673787525) (lf 112709673787525)) (node (lf 88859811120685952352403462) (lf 8456699944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 5682227753418909384712) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994799) (lf 1044936279626416164) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403111059) (lf 1106032) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 12482723892) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 6124985642184786214924) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244301) (lf 8560262132181328658494) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007063) (lf 85769423487004) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 981884782781349942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357382577569822) (lf 7305604288900155785236) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309887))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 1297054836503805968) (lf 126450682724392) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12027736546106338197510) (lf 14227996756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227529) (lf 7305631313796454940698) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 385035) (lf 9060679732) (lf 385035) (lf 385035)) (node (lf 57727112224777) (lf 100067101294636) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996941) (lf 7305604282303086018568) (lf 5167996941) (lf 5167996941)) (node (lf 811059) (lf 1044936279760633894) (lf 811059) (lf 811059))) (node (node (lf 117108257235091) (lf 128651317035019) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 112157702848564) (lf 1450033) (lf 1450033)) (node (lf 16577667223) (lf 8559964867118130970636) (lf 16577667223) (lf 16577667223)) (node (lf 3211543) (lf 8781695132953935151192) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 837755296490618908) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 116560715481146) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772459235) (lf 8781415872393642328084) (lf 15772459235) (lf 15772459235)) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 83571339624459) (lf 40134926016521) (lf 40134926016521)) (node (lf 11476967587) (lf 109958679560232) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 14630715482) (lf 5973286983) (lf 5973286983)) (node (lf 15638233288) (lf 7969786161343779700768) (lf 15638233288) (lf 15638233288))) (node (node (lf 1695879) (lf 12483354682) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 116559775957036) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 7969741112153366380552) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 972878686393663536) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632912558071889926) (lf 774702702281457688) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12550856883) (lf 15435874356) (lf 12550856883) (lf 12550856883)) (node (lf 48933972287513) (lf 6494019602851450667020) (lf 48933972287513) (lf 48933972287513)) (lf 3277089)) (node (node (lf 8043618171440365453450) (lf 102265050841116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732696719070832476190) (lf 918844282663174216) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15571132642) (lf 8781541973183208931348) (lf 15571132642) (lf 15571132642)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 2214846491) (lf 954848890426392604) (lf 2214846491) (lf 2214846491)) (node (lf 104465954111648) (lf 1035937872975020104) (lf 104465954111648) (lf 104465954111648)) (node (lf 131407277777063) (lf 6494019608349008805910) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 614411) (lf 128652189450280) (lf 614411) (lf 614411)) (node (lf 125355399856260) (lf 917544) (lf 125355399856260) (lf 125355399856260)) (node (lf 127557845983430) (lf 1032304) (lf 127557845983430) (lf 127557845983430)) (node (lf 69826572574823) (lf 828753601907441700) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 119855223881739) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 1035922480751755308) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 891787497708224520) (lf 1745107) (lf 1745107)) (node (lf 3482023) (lf 130854232637508) (lf 3482023) (lf 3482023))) (node (node (lf 48929945329673) (lf 125354526933016) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841255) (lf 8633977046484216512566) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 7969885229540465754124) (lf 122610245001371) (lf 122610245001371)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 837764092583575592) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 13691125836) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 1044917583901917206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 100064886702132) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035923583015338118) (lf 918828887084269612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 7305541231908302716936) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344681134) (lf 8781695104366632828964) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14161240211) (lf 1138808) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 102262634922036) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708308) (lf 7010429357724455305228) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162383) (lf 1044943972181000260) (lf 3162383) (lf 3162383))) (node (node (lf 119307280490633) (lf 7379472334386467536924) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341803) (lf 12214730806) (lf 4228341803) (lf 4228341803)) (node (lf 14967070879) (lf 720657308803399700) (lf 14967070879) (lf 14967070879)) (lf 3195205))) (node (node (node (lf 738671712145571973) (lf 3359103) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88521223381137) (lf 12214255656) (lf 88521223381137) (lf 88521223381137)) (node (lf 13893181639) (lf 1026937271729553492) (lf 13893181639) (lf 13893181639)) (node (lf 57731139051561) (lf 7305703371390492999706) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647215) (lf 900819985864507399) (lf 647215) (lf 647215)) (node (lf 10920940892388331913224) (lf 7527109346167288709164) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13758972044) (lf 7969714090555602108424) (lf 13758972044) (lf 13758972044)) (node (lf 2023635) (lf 8560262118987189125158) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 8486204919017992585240) (lf 117108257235077) (lf 117108257235077)) (node (lf 62125695639569) (lf 1035944469373550644) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577716423) (lf 7305604284502109274124) (lf 16577716423) (lf 16577716423)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 10469408796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483373) (lf 125356808634426) (lf 483373) (lf 483373)) (node (lf 15504007363) (lf 7305703368091958116372) (lf 15504007363) (lf 15504007363)) (lf 3244369))) (node (node (node (lf 79791760605864921497911300) (lf 10469212167) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12013854883) (lf 13690830888) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 1053962167089184858) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 972878685319921696) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7600842271574581133446) (lf 102263642062906) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 954857687056285740) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 7305676339897124077576) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264484952) (lf 7969849220534656024624) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10268893331) (lf 1035911484024455192) (lf 10268893331) (lf 10268893331)) (node (lf 12550824083) (lf 1032244) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601361141784) (lf 8781415867995595816972) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3211559)) (node (node (lf 18143888236557) (lf 837755300651417628) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 8634031099575349706824) (lf 12819325103) (lf 12819325103)) (node (lf 15571132580) (lf 8781695095570539806740) (lf 15571132580) (lf 15571132580)) (lf 3473755))))) (node (node (node (node (node (lf 286725) (lf 3293535) (lf 286725) (lf 286725)) (node (lf 1946329101) (lf 8633977032190565351452) (lf 1946329101) (lf 1946329101)) (node (lf 860289795624386718) (lf 125357748158536) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 65428391780423) (lf 828750302432985110) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 110511187370117) (lf 3489988619) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351717) (lf 112158642372648) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 15301738596) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 891800691847757856) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 139277) (lf 13422362631) (lf 139277) (lf 139277)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 7583948877) (lf 8560081958509419560968) (lf 7583948877) (lf 7583948877)) (node (lf 1720444884563640414) (lf 7453376415266868084784) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12282224791) (lf 102264782405656) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 1053968763756265524) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 7969786150348663422988) (lf 14564270233) (lf 14564270233)) (lf 3457321))) (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (node (lf 4228112411) (lf 126454307012636) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 109959216758856) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 8781442895090918227990) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 8456044555) (lf 1155085) (lf 1155085)) (node (lf 30239724216359) (lf 125352379449384) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557845983368) (lf 1053968764695822438) (lf 127557845983368) (lf 127557845983368)) (node (lf 69826438324303) (lf 8560054952304818077732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 15435874311) (lf 1812111379) (lf 1812111379)) (node (lf 95119165653132) (lf 954863182198259764) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728707) (lf 8560181037701221892104) (lf 1728707) (lf 1728707)) (node (lf 3211529) (lf 1044953873154637912) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 83570937692184) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322647) (lf 8486457137089800208438) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 5903633724897170210836) (lf 120410617757850) (lf 120410617757850)) (lf 3408183))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 1318945) (lf 94565516541992) (lf 1318945) (lf 1318945)) (node (lf 97926681115943860034904068) (lf 112158240014412) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498665) (lf 8781559988681230073878) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7526974222789667537028) (lf 425991) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 22542605918217) (lf 1035922479140732972) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 6493920521460625080328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210993) (lf 8560081975002093977638) (lf 7584210993) (lf 7584210993))) (node (node (lf 46731190542357) (lf 125353654616164) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 1026930672914726964) (lf 16040468655) (lf 16040468655)) (node (lf 14564352199) (lf 8191020978444014092300) (lf 14564352199) (lf 14564352199)) (node (lf 3326223) (lf 1071984262045827140) (lf 3326223) (lf 3326223))) (node (node (lf 119309428007049) (lf 8412490002516081475612) (lf 119309428007049) (lf 119309428007049)) (node (lf 11584834533905444192282) (lf 100064014762038) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6778806339) (lf 6125057704176870785044) (lf 6778806339) (lf 6778806339)) (lf 3211591))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 1335331) (lf 102262098051112) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 1053958869493825620) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 8560027928508030550048) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1433745) (lf 1026920779927552054) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 837764096207568940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647243) (lf 7969732104954111623176) (lf 647243) (lf 647243)) (node (lf 135255098540210) (lf 7969786166841337839658) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 954846693886673028) (lf 774702701744554008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11216124826914660876304) (lf 14630469684) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 999917878626533526) (lf 7305631306099873546252) (lf 999917878626533526) (lf 999917878626533526)) (lf 3244315)) (node (node (lf 120407060603027) (lf 85769960456220) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 12483280954) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 972878684514615316) (lf 1876069) (lf 1876069)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 88521223348365) (lf 8486421093999130017820) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819243169) (lf 13422755912) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563847118798886) (lf 8560009908611962896406) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900799099506311300) (lf 109960491499560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 55528894308389) (lf 116556286296104) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286921) (lf 15435956326) (lf 5973286921) (lf 5973286921)) (node (lf 130857656139946) (lf 1071944679626932256) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288604689) (lf 109960223506504) (lf 3288604689) (lf 3288604689)) (node (lf 3288703013) (lf 11543707692) (lf 3288703013) (lf 3288703013)) (node (lf 1513252360850833424) (lf 891813890416492552) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 3187075) (lf 8781695110963702595632) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 8486457120597125791768) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 128650914381876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 891813890684928012) (lf 52232909905995) (lf 52232909905995)) (lf 3260715))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 6375858207) (lf 10470015004) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 8486457149184428113996) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1044936278686892054) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 918828891312324652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88858040197222780681601030) (lf 128650377510952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 128651317149802) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 8560081973902582349860) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403094675) (lf 15704342535) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 100064014286900) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 891817184522174526) (lf 3326217) (lf 3326217))) (node (node (lf 119307817394327) (lf 10469310492) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651925142) (lf 119858981978166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451359) (lf 828747003763834900) (lf 69825364451359) (lf 69825364451359)) (lf 3162431))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 1297054836638056472) (lf 112155286732840) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 98531217785703672605851654) (lf 125358553464916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 8781695096670051434518) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253969) (lf 125351036878859) (lf 253969) (lf 253969)) (node (lf 57727112241161) (lf 94566456131628) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 675614715459846152) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974931) (lf 909828290939273254) (lf 974931) (lf 974931))) (node (node (lf 83417800140907063963435012) (lf 126453166309478) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 109959619084340) (lf 12819226791) (lf 12819226791)) (node (lf 14967054487) (lf 675616914483101708) (lf 14967054487) (lf 14967054487)) (node (lf 3277077) (lf 8560262138778398425162) (lf 3277077) (lf 3277077))) (node (node (lf 7969822186296669536392) (lf 774704905868115996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 102816351084699) (lf 8633977048683239768122) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024035) (lf 828753600833699860) (lf 6913024035) (lf 6913024035)) (lf 3342663))) (node (node (node (lf 1630343) (lf 1105931) (lf 1630343) (lf 1630343)) (node (lf 2886000675) (lf 1026930672914726952) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 126458467762266) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108541542600) (lf 7010555469509138186272) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695883) (lf 100064887242806) (lf 1695883) (lf 1695883)) (node (lf 129204361732267) (lf 900814491930394668) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 7453376411968333201450) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238650343447) (lf 1026904284635398168) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 119854821228596) (lf 1466419) (lf 1466419)) (node (lf 1108007568218308758) (lf 8560027917512914272268) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178785)) (node (node (lf 6862900449933387776138) (lf 819740902544556060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216672815) (lf 8412634141893413404744) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603336999258325028) (lf 891794094777991188) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211609)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 86321998758028) (lf 8412670146501176623132) (lf 86321998758028) (lf 86321998758028)) (node (lf 1515697) (lf 1026930674257133640) (lf 1515697) (lf 1515697)) (node (lf 128108608643239) (lf 828753600967917590) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 106507) (lf 1105960) (lf 106507) (lf 106507)) (node (lf 94569074278532) (lf 15301640232) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 15704457322) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 8560289137286418513952) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 14227767307) (lf 10805715085) (lf 10805715085)) (node (lf 11068262641749675245580) (lf 1026915281094344748) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513271052548505616) (lf 855758700554993672) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 3260675) (lf 111063023042628) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346057) (lf 954846692342661144) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091751) (lf 102266795671606) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 972854491232108556) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211569))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 1053928082228723740) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 125358016593996) (lf 46734412128323) (lf 46734412128323)) (node (lf 8781695141208057757862) (lf 8781505945485701529622) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293082253) (lf 1053936877918584843) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 819749693805723692) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 5903588682303826657288) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877774) (lf 8560145024297365651492) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013723795) (lf 917515) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 1035930175722176564) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 6272559594774731063308) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260685) (lf 8781623061066245931070) (lf 3260685) (lf 3260685))) (node (node (lf 88520954912905) (lf 774704901304713244) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639129) (lf 125356540198966) (lf 12416639129) (lf 12416639129)) (node (lf 1576329145188204574) (lf 7969687075554907602964) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 7516618792) (lf 88521357631641) (lf 88521357631641)) (node (lf 113812943986883) (lf 14228062292) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454227497) (lf 7969714100451206758426) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647179) (lf 9329115188) (lf 647179) (lf 647179)) (node (lf 57727649128457) (lf 8412535047308448284716) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 828750301493461000) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 1071957877524906022) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 6346382606463792283672) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189365801) (lf 112158239719476) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967005383) (lf 8781325796003048243212) (lf 14967005383) (lf 14967005383)) (lf 3227927)) (node (node (lf 50031738740763) (lf 900805692213329948) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816283967642) (lf 954865384040333370) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 828759098391920660) (lf 15369789635) (lf 15369789635)) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 837755296490422283) (lf 40134926082057) (lf 40134926082057)) (node (lf 12013838499) (lf 109959216431144) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 14630764634) (lf 7047028807) (lf 7047028807)) (node (lf 1925227) (lf 8781442900588476366880) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 12482723851) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 8412670155297269645356) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731143) (lf 8560036922513145774088) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 1044936280431722544) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856673923078) (lf 7822194189957278826520) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282388643) (lf 15704342580) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 828755799320117260) (lf 66526426865689) (lf 66526426865689)) (lf 3293473)) (node (node (lf 8043618172539877081226) (lf 8486340029205837201436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732696719070564040734) (lf 918844283602698312) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 127558718603428) (lf 8781559987581718446100) (lf 127558718603428) (lf 127558718603428)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 2214846487) (lf 954848890963263516) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1035937873511891016) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 8781415873493153955862) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155211) (lf 7516520455) (lf 1155211) (lf 1155211)) (node (lf 1026915284114751620) (lf 983080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118760746303624) (lf 1032312) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856897071) (lf 7305658340891777351716) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879587985) (lf 15301640199) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1053936878321745964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 972852292208853000) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 972886383511928902) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233353) (lf 126454038577176) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 900819988549009462) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 8781541968785162420236) (lf 120410684874907) (lf 120410684874907)) (lf 3326257))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 954857684640038952) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 13691191372) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 1071939182068793366) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 102258474123275) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981061849222) (lf 954857684640104492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439491) (lf 5682263782215928414216) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407076245678) (lf 828755801064947750) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7748434236364146507923) (lf 1106046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 102263037575220) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 666609715228344332) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211535) (lf 1071965570347876420) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007061) (lf 7527046286976412385308) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228341787) (lf 12214796342) (lf 4228341787) (lf 4228341787)) (node (lf 122610177917086) (lf 7305631310497920057364) (lf 122610177917086) (lf 122610177917086)) (lf 3227973))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 10805813401) (lf 900822184887795752) (lf 10805813401) (lf 10805813401)) (node (lf 127007486189767) (lf 8634112170965712289876) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 891813891624452122) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723245044590002182) (lf 900819985864507403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 7822257251347178405932) (lf 1400875) (lf 1400875)) (node (lf 13758972044) (lf 6125057697579801018376) (lf 13758972044) (lf 13758972044)) (node (lf 2023603) (lf 8781623047872106397734) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 8633778871607937433624) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215841098488869093392) (lf 1053958868151468084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966907031) (lf 7969687071156861091852) (lf 14966907031) (lf 14966907031)) (lf 3408153)) (node (node (lf 87421711769747) (lf 1026906483658752028) (lf 87421711769747) (lf 87421711769747)) (node (lf 483357) (lf 126456320278586) (lf 483357) (lf 483357)) (node (lf 15504007331) (lf 8560081965106489327636) (lf 15504007331) (lf 15504007331)) (lf 3260753))) (node (node (node (lf 79791760605869319544422404) (lf 10470088732) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15235080355) (lf 1026932871938015272) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 119855224062042) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545428901930) (lf 1044936279357980704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187857) (lf 102263910498362) (lf 1187857) (lf 1187857)) (node (lf 8633859947400709554314) (lf 954857687458938924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 828759097586614280) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161192) (lf 891809487940780080) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615985504407) (lf 1053925882802372632) (lf 100615985504407) (lf 100615985504407)) (node (lf 837769598262853778) (lf 1035953265466703924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486395928) (lf 828759097855049740) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3227943)) (node (node (lf 2214830107) (lf 837755301054070812) (lf 2214830107) (lf 2214830107)) (node (lf 12819325087) (lf 954873079682203720) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 7010456384819777716246) (lf 1892455) (lf 1892455)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 88521223397525) (lf 900805694897848348) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819308721) (lf 126457259802696) (lf 12819308721) (lf 12819308721)) (node (lf 61029808136231) (lf 720658408315027478) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 110511187435657) (lf 9328558120) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528088969251) (lf 14227767336) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933166948361) (lf 15301804132) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 972865486348386336) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 13422878792) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 126455380754476) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583948873) (lf 8781442887394336833544) (lf 7583948873) (lf 7583948873)) (node (lf 1720444884563640382) (lf 7969885249331675054128) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 126451354222644) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307448473) (lf 8560081960708442816524) (lf 119311307448473) (lf 119311307448473)) (lf 3162411))) (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 6375596059) (lf 128653330300956) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 109959619412040) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 101165136642070) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217805837) (lf 94561490010119) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628003282983) (lf 126451354222632) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 126451891175526) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 828759099465662500) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 96768634421388) (lf 12214255668) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728659) (lf 8560262102494514708488) (lf 1728659) (lf 1728659)) (node (lf 3227913) (lf 1071975470918910040) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507029) (lf 774704900767809564) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 8634031089679745056822) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 828744804740546580) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 18143888220177) (lf 94566053412904) (lf 18143888220177) (lf 18143888220177)) (node (lf 1630279) (lf 112158642733132) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 8560262110191096102934) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 1105972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57727112241189) (lf 1053936877918650412) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634004080183119200394) (lf 666607516205088776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161841) (lf 855785095410728998) (lf 7584161841) (lf 7584161841))) (node (node (lf 46732801155093) (lf 125352782102539) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 1035937872303685684) (lf 11745452199) (lf 11745452199)) (node (lf 14564352151) (lf 8559955859918876213260) (lf 14564352151) (lf 14564352151)) (node (lf 3178773) (lf 8560262136579375169606) (lf 3178773) (lf 3178773))) (node (node (lf 6789122479188201341064) (lf 8486276978811053899804) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276715) (lf 100064014827574) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806307) (lf 6493992585651732906004) (lf 6778806307) (lf 6778806307)) (lf 3227975))) (node (node (node (lf 1122439) (lf 83571943604235) (lf 1122439) (lf 1122439)) (node (lf 2617548835) (lf 918844280247222312) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 116556286525524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 828753601639006240) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 1035927979182309430) (lf 1695889) (lf 1695889)) (node (lf 90068884532267570048622602) (lf 837764097147093036) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 647239) (lf 8560027915313891016712) (lf 647239) (lf 647239)) (node (lf 2023543) (lf 8560081977201117233194) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 837753097467265048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879702701) (lf 1026940568519524404) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621060246) (lf 7969714092754625363980) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3277083)) (node (node (lf 120409073885339) (lf 85770363109404) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 7822338331533634011208) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 1044936278552674324) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 720662262378037388) (lf 8633995046589074866204) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564849) (lf 13422805064) (lf 1564849) (lf 1564849)) (node (lf 108203214782563847118569510) (lf 8781370837496880168982) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 900803497552822404) (lf 112155286634503) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 55528894341157) (lf 116556688949288) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028745) (lf 15436021862) (lf 7047028745) (lf 7047028745)) (node (lf 130857655943338) (lf 8781541979780278698016) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 270353) (lf 13691314252) (lf 270353) (lf 270353)) (node (lf 26941055082509) (lf 11543756844) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716463577138528272) (lf 972878683709308936) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3195139) (lf 1044939579503476798) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 8634031073187070640152) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091763) (lf 128651317035060) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 909828289194442764) (lf 52232909840411) (lf 52232909840411)) (lf 3309867))) (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 10805829787) (lf 1026906484464451612) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 954875278705459276) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 1071957876451164182) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017453136196747268) (lf 11543085063) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 88859811084653856798556166) (lf 8053981224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 8456700016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361574202983892762670) (lf 8781442902787499622436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013707411) (lf 15704580202) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 900822184887795764) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 5903624713299868942348) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 7453376422963449479230) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 1026906483658653724) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 8486484158687564480566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576329145188302926) (lf 7010456383720266088468) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3244351))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 1297054836638056464) (lf 426024) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12027736542807803314182) (lf 126458065109076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500754985) (lf 7010483408616565243930) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385041) (lf 126453166161972) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 6863008545114027376684) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 7305586267904576503816) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 972878685722574886) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 128652189499498) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 13690830900) (lf 16040452263) (lf 16040452263)) (node (lf 16577667271) (lf 7305586270103599759372) (lf 16577667271) (lf 16577667271)) (node (lf 3326229) (lf 8781695125257353756746) (lf 3326229) (lf 3326229))) (node (node (lf 7969822190145161576584) (lf 774704906270769180) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454634) (lf 900822188511789114) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181459491) (lf 6494019607249497178132) (lf 7181459491) (lf 7181459491)) (lf 3162443))) (node (node (node (lf 1122313) (lf 10200743943) (lf 1122313) (lf 1122313)) (node (lf 3422904355) (lf 1035937872303685672) (lf 3422904355) (lf 3422904355)) (node (lf 57729259987013) (lf 128657491050586) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 792721499911225376) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302663) (lf 100064014286859) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 112161729380396) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 747672309497905160) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 8781623050071129653290) (lf 8523800679) (lf 8523800679))) (node (node (lf 84022336846697872777953286) (lf 83570400231448) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 119855223881780) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 828753600296828940) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 8043492070650799079562) (lf 7379535384781250838556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672799) (lf 8486421118188385828936) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603338648727093284) (lf 972858889278619668) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87971467526284) (lf 8486457122796149047324) (lf 87971467526284) (lf 87971467526284)) (node (lf 1515681) (lf 1026930674659786824) (lf 1515681) (lf 1515681)) (node (lf 135805726957799) (lf 7305658333195195957270) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 221195) (lf 125353654517800) (lf 221195) (lf 221195)) (node (lf 125355869642914) (lf 15435874344) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147913) (lf 15704506474) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856929895) (lf 8781695102167609573408) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 14228217940) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 1026915281496997932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 7305766411889671651336) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 118759604551748) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 981868289167409176) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091735) (lf 109963377180726) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 1044912086343778316) (lf 122610245066955) (lf 122610245066955)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10671579287) (lf 85770363600924) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 126457528238156) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076843046387410583718) (lf 891795194289618966) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479126669) (lf 94566456066059) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875364007) (lf 837764092583641132) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 828739306377019400) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407344877742) (lf 8560199067492894195748) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 1106040) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 1053944574500094004) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 6493920523659648335884) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293453) (lf 972886377069330500) (lf 3293453) (lf 3293453))) (node (node (lf 119307817394325) (lf 6715389547731715719196) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416630936) (lf 126456051843126) (lf 12416630936) (lf 12416630936)) (node (lf 12913288357382577569822) (lf 8781343814799604269076) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 10805829789) (lf 8053489704) (lf 10805829789) (lf 10805829789)) (node (lf 13490512067) (lf 14228111444) (lf 13490512067) (lf 13490512067)) (node (lf 66527500738633) (lf 8560009910810986151962) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385055) (lf 9060728884) (lf 385055) (lf 385055)) (node (lf 10920940892388331929636) (lf 819749698637578284) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5167947789) (lf 720650711733633032) (lf 5167947789) (lf 5167947789)) (node (lf 1666396739890462770) (lf 891803990382641190) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 86321931657349) (lf 702645108243398680) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695688745) (lf 14227767348) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967005335) (lf 7010456379322219577356) (lf 14967005335) (lf 14967005335)) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 954848888547082268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 119859250413626) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789603) (lf 7010555462912068419604) (lf 15369789603) (lf 15369789603)) (lf 3178833))) (node (node (node (lf 79790579942186610048679940) (lf 900805692213133323) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15235063971) (lf 109959619084328) (lf 15235063971) (lf 15235063971)) (node (lf 4899528713) (lf 1035947768579670106) (lf 4899528713) (lf 4899528713)) (node (lf 61030076604459) (lf 101165807730720) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 12483387450) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 8486457131592242069548) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449862223) (lf 8781397851398063046664) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1071957878195994672) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 94568200896536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 917556) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 7969759128750899150860) (lf 66526426767385) (lf 66526426767385)) (lf 3326241)) (node (node (lf 1286173) (lf 8633913981795782049820) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 116561655005256) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 127558718603428) (lf 8560262109091584475156) (lf 127558718603428) (lf 127558718603428)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 4228128799) (lf 954848891365916700) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1035937873914544200) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 828759098526138390) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1269899) (lf 7516520459) (lf 1269899) (lf 1269899)) (node (lf 125355869642884) (lf 1032232) (lf 125355869642884) (lf 125355869642884)) (node (lf 127556839325832) (lf 1035953266137808996) (lf 127556839325832) (lf 127556839325832)) (node (lf 69826572574767) (lf 7969741127546529169444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 792721505079361672) (lf 15301927012) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 792728653582860428) (lf 94566053969964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1044909887320522760) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 1044943977549987910) (lf 3547567) (lf 3547567))) (node (node (lf 10330573015638421454868) (lf 10201464856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 100617327796375) (lf 900819989488533558) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 8560262104693537964044) (lf 122060489244874) (lf 122060489244874)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 11543085096) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 13691240524) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 7453376400973216923670) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835717) (lf 102263909990452) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981531652230) (lf 981879282806980652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509461699) (lf 5903624711100845686792) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 828759099599880230) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 1032203) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 918844280247222324) (lf 11879702699) (lf 11879702699)) (node (lf 14295908500) (lf 7305577262904345001996) (lf 14295908500) (lf 14295908500)) (node (lf 3244303) (lf 972888576092618820) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349897) (lf 7822194192156302082076) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959775259) (lf 12214845494) (lf 3959775259) (lf 3959775259)) (node (lf 1859683) (lf 7969714097152671875092) (lf 1859683) (lf 1859683)) (lf 3260741))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (node (lf 10805813393) (lf 918836583665713192) (lf 10805813393) (lf 10805813393)) (node (lf 15503794375) (lf 1035944470044786772) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 1044936278955327514) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187979) (lf 918834384642424839) (lf 1187979) (lf 1187979)) (node (lf 58826892337187) (lf 102266124582956) (lf 58826892337187) (lf 58826892337187)) (node (lf 13758972044) (lf 6493992579054663139336) (lf 13758972044) (lf 13758972044)) (node (lf 1859795) (lf 8781695105466144456742) (lf 1859795) (lf 1859795))) (node (node (lf 702645114753925252) (lf 702645112269930520) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 91882494582086001678942224) (lf 116555749425204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577716375) (lf 6493974566855176880140) (lf 16577716375) (lf 16577716375)) (lf 3522841)) (node (node (lf 102815008792731) (lf 1035913683047710748) (lf 102815008792731) (lf 102815008792731)) (node (lf 434221) (lf 128655343566906) (lf 434221) (lf 434221)) (node (lf 15772442819) (lf 8781442893991406600212) (lf 15772442819) (lf 15772442819)) (lf 3293521))) (node (node (node (lf 79791760605869320014209030) (lf 10470121500) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12013887651) (lf 1053954470104891432) (lf 12013887651) (lf 12013887651)) (node (lf 5973286981) (lf 119855224127578) (lf 5973286981) (lf 5973286981)) (node (lf 1630361895557480490) (lf 1071957877122252832) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 102263642112058) (lf 1140957193) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 119858310889516) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 792708305771692040) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161176) (lf 972874282441408560) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671562903) (lf 83570400329752) (lf 10671562903) (lf 10671562903)) (node (lf 3557187605) (lf 125351842578484) (lf 3557187605) (lf 3557187605)) (node (lf 12691900403601361141784) (lf 7010555458514021908492) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3260711)) (node (node (lf 15944730714125) (lf 7822320292945868685340) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 954873080621727816) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616135) (lf 8191048005539336503318) (lf 61029942616135) (lf 61029942616135)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p36737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x430604c9056a17f1f0c39150bd80be026c38c90a2a1774134128502fa05e037285cc3331fed42de3e287d190ae1f4285ac0a1067e03ea264c0a3099142ce02f80dd0e762154391807b000a0a7a2dbc7030b6d40c606e903102e11f1e06e873b0e7e215442287230f8e01e4003844a95630e8420244cd81461332556caa7155a1a8455850b180d60d0407d50af89061432856c07f2157416c12850a9844a025c8544781870e1e02854c127070e415a84fd09f0999429e01d80aca147139402f84232145429602f90a388ee113284ed09d01b942863eb850ea13f00a407d509d8e7e1c9c03d47458e8a037284dc70307ed426602f819102e1425e33b84b0a12b0e1415c50938e4e1f6a389c05f0e25424638c8450a11f1cec06e429f853e0aba420c85910821b5a846c3c307e1422e0c8810705920cb43c0508980be01042448078a00f0864844478180be40e44038781055a00440029006a073017c3958759207140be81782b0a1131c0c1fa47b190661ec2804c0dd201209423c7c8070f1d1ef642287bc8f9b1ed43e649ef87b227ba814d02901b9421e02b831b210b09cc14a473d8e7a0372806c3c301ba40340eb4f7f81ba144c7bf873aa10709c480f508180be03fc054807920ff1c9c39942e387860b8a5e7cb4d07b22f3a7f3c06b1fcd41f628c8530a0f702641715079a0de41de16b90758f0a213a839c3d915c51eae42c87aaa09b40cc3b84b5d8fc21ed439c49f78f1e201c39b498f87b227da4bec09d022e0c7482647178e2e1f824aec95d12fa2d740a289e092bb25740a18147143125764c7814912b941c61a082b88f0b20f43c2503781c603bc81b4fdd8a3215d47ee4fe786823f9a837c6e90df91fde42c87f69f4b1a54319484b909a212a3a1c74301b91f9642c87e48f0f1e1c7d2835ca0db08e420250278c823dc242dc115204d1c2642e885b0e111d263a488570e4941ae08c81a9011141a628185bc8ef3044c3bc506784e20a524dcc3d913713fbe07180e91fdd4196034823d072e061a831c8550f0d41861ec8acc9f5f014c7d7505f84da181c159505d908a1df282dc7710e4f2114393505180c60b2482850598322092282bc06101ba40c40bb505582220372829c7890f2a0d7a7cfc0511f3d414601e80768e63215c398504f9fe60d7a826c0570185412e42b8788a05f40bc3be503d80c640f2824c21b03f6037405590298e7621543974779813a013c06147198f9a1c5e06e87190e891c363bc87810e1a1c5c39187cb2051411e39f80dc8e27037439d873f0e1a1c4c39187c7205340a403d5045883e410e06e844d0e7e410642287c6a07f1e0440387caa07b09b4157503b8846114a81cc077000605ba3cac8570f2940de0288088a06b40c406e502da05a0372819c8450ea940c63aa902f908a1cfa816c7411f3605ba815c3610f371c5c3cd5029800e1132813c09d041a3fba3a8c8550ea140960c48088a047018401f81070322408603b8ff181ba3fc4391501f869a01ac1ca82b88ecf20cc3b3501d8f861db2801d0030ef1406e111816ea033199c14d501790aa1de280ac06701111d8e42b87628f8721543e1501381ba1cec38690118fae1432807c0dd201b1d8c42b873ca0171c343b6824aa0133fc43b641f1813e07c23abc75710661dfa803c16f00ee40163a8900390aa1c8a800c76f1fff215c3a44f9381463e4a7fec7170f013fee42f882590b220927fcc10f04910a7e3c080dd0e2e1d0a14bc297003e0a7a0fac09f03e93fde13682ac83eb04cc0fa4ff586ba3fce06e87931fe3215439d4fef80aa030a7f6c0e31fd703942024fe980d60d347f3c2710571023e033808e907701ac1a6827105751c6e38d883a9fcb1ba43838f639ec61bea7f1c021006a0a527f0c09f03e93d9e3748f668f5315bc37f471f8e3e1ea27efc27b04fa1b927eec5330e3b1fa437f871d10a11c86390885a9fb706041d74fd9816e1382384c6e90e113f5e424879f90b21e7a390c721108e1bfa7eacf95006d3f4e02b82989fa31bc438447a390ba1e8a7e7c51b0b06056429d4fcd8a3214ca421c8430dad1f9e42687e69f9704e437247e38fc61fd642e87f49f931fd442e88469f8f0f441e9837905f93f1601880330bc53f0e140834b05f93f0612f80b704253efe1a482fa9f7b0d1c17e4fbb897613627dcc27504e60f527dbc3d107aa3ed6050827306920bf27d9c55d0aaa04f27d8c067023602227d7c0670932023a7d6c12f02bd3dee2138f7a9f57028c27c842709993ea61af8fa78ef23e9642a87928f5b21543d64fa381ce03dc1314fa180da1bd42334f9f80ce04640da808a9f3b1f247cdc8330ead3e6623386130c3a1b927cbc0ed01e600da7cac27504ee1b922b2c6f50aca01b427c84669f2713ec2664f91838616227c7c50301f53e3636c86df0acd3e2e08c82310352098a7c4c11900ce06fc0444f87836e16223ffc8550ffd3e16033811b01193e0e2868f818f863dfe42a87d69efb0d1435e4f7b814613e4262456b8ad61b6c2b24f79846a098a7bbc5570a86072a7bac27905f53dce254867c9ee31bf42f58f6f9092203e42c880e9edb12a42ca4f6b8c5a3d627b4c6e90c6e18ec31e86951ecf1bf47b2c7071ec7211c7b0c85d10b53d7e09d81ee9ebb1bb437f4f5b8a3e148401b4f5984f20d1c1604f5785520b5a7aac5091879) (ReplayFast.packedGroup 6 0x1ea6bfc331067a35fa42ac06110aa3e740bb5185808601840809181108a460e3a8872ea3030804054517f865e0fc2244c04102120b54244807aa2fb1764345517b8e861ecc1f851798206135402380aca2ef0104238844d22eb42fc03c5173809e03128b8c13321c145be2dc916d8a46167a8b5c237026607b28b4c5991ebd459e07380e5221a176435d51658d8217fc35450f3a1e602a28b1c229070e05ba0e8c1870a9a07428b0c12d045e081c0f650d3866609b4869515f820a011c26b80aca2bb07b40f8813b0b3d456e029849901194396183826920a518a62f090e48c47188c31486e4a2b31f34225500d81320cd48065003a0060aba8abc495011545560fd8248a2a713a4405515180d208f407d514f8076120c26b807920fe02aa8a6c7e10a25452e02c812b034a057a8a4c23f030d442608d9108a28f06bc832801d202945162e985f2a21301448845143835e3ec28a0c34506d544fe24c81caa1a301a4868513d8b16076a89dc3c3066a1d84831913b00220ba289dc3c3044a075a89cc37307a944de1fe80faa26b09047c751338d7a1aec898c5d90d2144be2c0912d8a3614e2895c41f089544a612580ab0e621dba893c2af002a1132892c5032219448e1d2839d0dc93e3e1a88f8ea243174c348511f8e961cca88ec5d90c6d446e849850ca2331d840ec51178be21b9288ac4d70155005e0b88f9b002d444e40587450e461f3403d800708954446125904da09a05c27d4c32d0c021b0c7d482aea21f0abc3c187cd089d428640590a0a21b0d4435e510b8a5e053a7dccfb9052944260dc9014a20f0ee40eb5105a00642e2881c72700f542be084848d215d44060299014a1ff180c87ec41f089943ee11e90f98256061a87bc5c11ee1414e195905305c943d685c8757203543ce39a90d98ee60922869c0a913ee0b923c3c099060e09a43c350c5844e202a85ec077200a406a857c6c509d6143a856c119036a42a60289014a14f125c3a050a58a32426621b8530a12f064480d43b18df20eaa1d4c3a90dba0ec281fd03f08991e363c687b107e11cfe035873ea12b017c856478786561e1a847c09521290a7e031829ea05f018c8175049820241227ccc06d1f31422e27690bc8e1b01943865023843a408a2b2c5650acd4156031905485c702641715081821642ba82fc4e90a2540ee197836290bb026c84b45b789ee16da42cc3392151215e032905e90ab13bc81d484d812a4202422c21d21b1210e03690c4907f087484c483d843a422a41bc4e7214920d604a90a69067016414a407b80be01ea03bc05f00ed01f602f807c80f3017c03c407f80be01fa0ebc09703ad0ab603182ac815b025405640af812a02ba172c09905c9076604b81d883b7025c0ed444f80ca113a226c065089902a604a80a8895b026c256444b80ca112a229c06508a5114603284508567018c15942af80c60aba158c063056105de030817682e301840b8417380c205ca0bac06102e905be030816e8957026c25544af813612ba055c09501550ba604c82e88963026c25842e781320b9a044c069011120b60d590d290532134421481b909a206a3d3c84d0f4d204642688108f2321643c84711908a1c423f7c8450fdd1d2e422874a90172154847470b90aa1c2a3e7c85510591ede42a87ce8ebf1edc3af47fd90161ff23f4c80b0fd1208e41e8828903b20f440e4813907a204a36bc85d0dad208642e8822902f217440b47b58f6a20da40fc7b5104120263da88088fe71ed43f947e18f6a1f823e0c7b50f81201e40388349007201c40f47f19066200a3ddc8330fe11dce41987728e1f215c387471590ae1eea36bc83f0dad005e38a80168e231c4400b470f8e1e005a385c70b002d43c61e18225066a0fc285cc0632171406e09380612035439e10d90e6a1df044c0279014a0e301ac838506b80ce41aa7e1c0a11f853ef60508fbc9f7f02847df4fad80b23eb2262c0a30989032e04e80ca818f02740634f6b80d63daa15cc06b0571131e05184c68997028c26542c180d60b0215ec06b05790aee03582ba857f01ac15f430381420c0a17dc0a105f50bf605082fc85ff028417f4f7581423dd2180c0a10601119e0368466830f01a40c3408b80ce022a048c0670121031604e80c48187027406140c9813a0322046c06701193d7e04f8f5e83df027c0f741ed813e07b20f9c09f03e53e160298f849eb301ac7ac47878f0e0b92876c069009e41aa875c19d049543a603482310356061a873c097024a07e40eb50ad891a42b2872c5df006d438e2a88538a0a3042482850e180d208c40d481868f2b0cbc086835c8eab01a411881a90ea91e263ca8788a04b013c08980672049437e3b682508f5f40cc3d750dd8b7a436e29185a4a11b40e43d9c8070f653fde19c8063044a42343be8ff6a0ab0ce411283c31fee0fdc3bec77d108a1eba3eac7b50fa93ec60298fb081130144044500b8e5e1d8642a87608e77043404d905520161cea86cc123031605ba86bc203049543561468f70a1a701ac1188399030d434611880faa19f09c414c50cd82fe15a2865c45f0ad143261a586be8e83019c029808c81bb1d0406e505589ca4152863c0531f11431624b808ca12b40a40564755830e00748354089834602223a6c8330e991cfe02f80dd00be1cfc4228755212a05ba861c6c50a1d)) (q (ReplayFast.packedGroup 6 0x4940ff81d88b3316647f052939fbe0ae24fbc3c306124a4c0eb8003002227da949c7690ece1e3c39a82e3000a02a2948c58f03b5426e116833d213527de19589f6a51f088c0938176a51b01841158742a51710bc3725289803e057a943c59b1ef54a161058168a50708a40bb44b3896645ba940c113011949fe02c85f8a4fb084c10b812d1fc149ee27e8683085e131a93cc8230ff544c603582bb005a03ea801c849101e17a27ebc6eb0df53d5e28d89518df21b924a7c051011d253636983828f43170c2f446cf8ca21b3c40985eb0d961b4c37e8fd707051b3e3d0884f07061b3c37e4941846647ea476c6e90df523ae21d91c091d312ec26f48e78ba249d2472c5d305da1a32468c6970b9219e2467c0c1064522ee05180a1226122a61a986c8913733b476484711d95221e46880eb005a0ae447b88a924c603b4051809d0142226c33591210d720c8c1928353050a221c47588a11296253c15488a39d7a3b3433b8ed4910f03ac01682b9110e253447688a312a20aa434b8ed4910f239c37e884f0f0a0f6445d88cf1eae221a44dc8d101d600b415c9263113623ac45090031295226e46888a924c6028c04e80a124f2239444d91210d22225c19183250d1e16fc1a982850d2a1b2441c85ea9137226407680eb11361ae434b8f2a91cb239c46888a924c603b407580a3014223947748f230dfa212440788e90d72252433b8f2a91d3028c04e80a122421a444a083250b7e0a142f548e591a203ac01682b91152498c076900311d2239435c48e981d600b415c900311d23caa472c8e901460274050912111ca0c8c1928353050a1b248e78839902220e2474c0a301421a5434b868f11d149e646880eb005a0ae4931894d11da228c801c2a91da5235632f86471131234647b88d111ee235432f83d9110d22fe2df8f709157400c03d48a9915222fc45552779dd2364c1848ef4a4eb199c2f95273851617ba938c0a3013e168a6a6c4d309a23532454c3db115149be04e802b0036027c0b28214a4db1a543835263a4c623dc93488a987b222a2935c09d00360284016829b064949a620a926691a30f644685267813a02841915265813a027c10a526387b622fe1ef88bea4c31bd4865525f87ce3d9a473c6ed0dd6239a92ec5c30bd5496e32f86fca4b312a433c52578caa17aa47ec0a3013e495a46ac8d511f9495e28e85a4a4ab02740508324a4a7006c924c02d0529184630886e4a31713b48c54e4f803600b414d4d618cb219444504d579ac2355a6dcc6ed24a535869248db903fe35826abcd571c9d494e1c586ff0e3f1c7c42950db8146027c86d5251807601e483f883491ab0f6446a524f813a493604f8212a497027404f825d041d36be07580df06d5355e6d782011aad49260fc81fb1a75359e0ff8d66a48f0d1c13c82baa48b4224921d00502dd2a261a0923e94f32a2453c843914d10a0613f82810dc9490604c832b0e8548fe13882baa47b181c228523b824e40c291cd1cd099948de04d84ef101548d616a8ed2a467045c18c80c6a46308e41e581eca45f1bbc383522d823a08cc07d522b823a48a611a80faa44f120c78b5225867e0c5c911c27305f5440608c9100a443364c0218de6a43f014c045521d8cae194460d521b8c8e19343208c128e131c2442352198b863dc290bc6510bde48567b786fca41301a490445ed8b8617b2909c4d309a234f2908d1990cf5483e364871b109d48368ba844aa417350c0ca8d2aa41301b42b5518789ce11dc8c38450a1cb19dc872520788ee11424fbc30913ed481602c816493ef02a44fb907aa40718b416052018ece1cd405551ff89ca40c2885c04b221547f633b86aaa3f702841a480faa3f31a347d551f7869a0ae23a4c4870a5e1d2403c51f58246049c69647498e92053a8f9c1391fc12be6362852f15f140c60309030a3e304640e0808aa3df176c8f6c6f70dc91df619a826d070e0acc3be83f4a3d7039c07286baa3d30da405c83228f130cac1ae878920f5479e27a85ff0899479607c80e70576007c04651e38d8a0d8a8e2c4f9238940d610e903502e947861e58fbea3bf0d041b551dd8cf60f9416e83cea3b71ff443287fb10461a6433c86cb0e09476608b80c68d4b0fe41b983ce8b5716ac3528704a3af030410b51d5a3aa475c52b86551701475e32f865114a147565c88a550cb22dfa8e9cf610e092b9e59e83df15cd474659983df15bd473e2e085eaa39b148c2d04169825a07b20b1c169003a058a8e5c6990e0d4726411867ca38f147429c51c5884e119a8e1c811104d47063f2880f0bd21b4429851bf8a3a14fa8dec1e7042946ee37c856ca3731be41d6453b8a3614ea8dbc6f903020eb28dac2f307a919f634c867ca367174c34551b18976167a8d7c1e70b4146b638a87d8a357057429f51a98bae175401b51a78136026433e51a585e61a328d1c1bd042146862e985f4a33f0bcc1e7519d84e60bf28cdc09b0132465a8ccc84b104d465e2e1867e878b0dc41f383c4a32b14642ca506d86920f2c836519380c61f2c8208ffd208e00341575191813613c4405518f813a045407d4e61803a0a52719cfc101f6027410943f787860fda6ffc059053537f66fe82231c6537f66ff8dfd045639826ffc229044a08b46ff4e33844e0894719518d8e621f128c5c42308fa46262269187a17e) (q (ReplayFast.packedGroup 6 0x3aa608d92b890fb1bac2e090030df9182697386fc8393181c95340e1839218240704871840221f2304c4772605072643881c90c1211a42c48e9d827e4b6a390c7210e09398e02191289ae3099c94a4d5d8f2e0d7266cc59b03dd334e14a85f890e30384669806710e24c140e48cd903864c1c086821d03121824091904d04a1346683d878f2481340e09182012221336e1008913820243ca438c41519b121ae04a809b1ae1219e10081f91ab907266698609027e072429d89130ae224da0e4ccdb10ce019c304813f00d20724438486799b20384304812319b6139c035806719e6017420984091a0634641968111070e08a48168867076a21aa66dc0670c12062c66d841719b1385e36d86e3076533660338cd3121e0382669c47701c3334c070806d1e25038620b80e090fb0c3c054486d8906123c79d40e199a6038403682a3890621f2070c60919a601b40358069020e065c070886d0546087470b8e2320a21ca43b982528547334c3048197020e01b4035848304961dc439382a320a23b5a151c06d1df90386304820103ee334c0cb810700da038403580690032120c73182a31c52385c6a780c3060a10547118cd920a20b24671c72b0f360d72151ccd3090601b40358ed70c12048c0fb8cd30906398c100819700da0a8c6c684151b0641443918751107d0a8e6698609054621b620a8ce285473a7466c80ef004a07bc0f683b9090601b42cd8f3909d221b41514e9d99b203bc012821d03da0ee40cb810700da3a74151850712653a7604c809b1dda3c141e582c90f023cba66cc06d004a0cb419c83331df248c477142a381c200640618305043a048c0cb8107007a01b402e880b0e7a40b4391904b00ee414466c82a3261e41ec7714e6383f201b47314ce399a618240cb813f00d2019c0e3887099b34abc0368e9d058a3aa2669c06700da01a466786091a1a105c66c821d0246062c0b890330ee2043c12581f7040232ec087806700da01a4667821d0246062c0b887590f363e6c0358cf101c2017400c80c3060a334c67d8ce30632141c680886d065a0372669c10f00ce01b40348ccf043a048c0c5817120661dc43a9904b00d633c40778025066609b483d83b9049607b40fc8cd299c7038400c80c3060a01ac036806719e24c3c18c8ce31a020b0c196810d06bd4c2e100930aa61f038400c831b01854c3604c826d0e1d4c2e08080aaa5df1be41d952e9808607fc0a75209829e1d2c3b2500b8096402a894c2012251359602181011ac9348636f853e99934b6c2c44609a5d201b40338609121e3432304d2e91992482497792e9199248240de84690c1216a403680690b1214dc2b686f5261201ac033846b19de34843038926a61303cc07886bca60f01b40338cd799ae11ac66c530588d633fa981c06900ce11ac66653018dea15b297fc30f01594bf62e885f2a5f7213c38052f98b6220243ad47178e2e144297bc77304a14bd634d860aa5e701b403486df0db215b2978c6e30dba15b2976c473091a3432904c6090b524822975c26d053d40f6199903ca55f0d4c1648e9ca52b0b0c95751d3832608741284e8583ce4a5247dc3d911f521f623b8e848c1321f423b80670c12243e2358d0a8c13332443e860923a611a40de890ea3a711dc49b806725da18e62358d1e8c1321f423b92f1126e019c3048639124e19349758d268c134bc443e806b00ce18f49758cf30c1218e44934609926e182430386fb108e474c49e52f190fa24dc03389130ae24ba42358d1ca5d311dc43ec937199201b4033887d122615c49748d239a46120c79b52e988d201b40338589037a4b5a43ed2f1199221f497452f1999244b4977c06d00ce24dc2348d0d037a4bb4692890f9266142448780250032009c9708295197e057a976c65d12654bae49b8cc90aee21c443ec15910fa0f8446352e990e201d444a52e78dae211a972c7c920823e6c823800b02e14b8e2e885f49a0b1b7c36c856899eb341467a52e18ce619c496fc5d10bf14b2e2cd85bca093025c824511f86721e02729d017055d18e637a92ca8c6b18e436c86349acb080488f4d5b9ab6394c0ff8d649ab708040fc8d5aa5bb1d440b752db8a3614fa96cc6e90e0948ee25d868a99a30e1c19c9034997f03042704cbd884612aa65ac223247532ce6598cbf196207ec65e4cb3996632d40ff8cd0996708040fc8cb2a23f02ac88f814ea5af3c4c6865189802a00148c452d5808201e4969c4410e2a1c92968c5c10bd133260368cc9259f11dc2418dec999301b40338cc7999211ac6634f1388ee120c78951778e461f0c2254ec1883e45da74ec06d00d6019c6788e9d059e3b02966c2c3058a340a963c0f301de01b403492c70b794b2e03680690a3615a2964c715087d4b1e29185689997343c0c98ccaa58b0acc3ab81769a0b0b0c68252c383ce0842960c3d9118d4afe16482c51d4d4af6036806b2577174431b52b98932024295bd015256b007c15c52b38e521f2423b844b000e01e2958c6870d1218c28bfc21f22fd4abe196829e8e1b1c3415752ad86064a561b983d0a017041411381ff0b1e44548059294a557107c236844aa553099c953c33b055d4a9629c8164a5471434881d1030fb54a86027811301154a7e3de87d2a53b3e5c233529b8a02119a94cc621247d4a5e35885d90c612ac61a68ab0a52b) (ReplayFast.packedGroup 6 0x206c306540b8a3a502602c853ea80f0f7c57b4ffb8d424f7c7fd922ea7034e0417e4ad187be2b42a02d2150f4146669ef8641233127161f089c493930f7c1f089c896230f7c58853fb84ba085a5f8c43d08762fc29c0c5d7270120a61ef8b088d0314642e486a10dde4f7c340882710be20a49fd8706a7e720849f953f58b860a342f549c187be2702340c5c90a321fdc4128841232a4fd4340540387be2bfaa00c43d23812c061ef8b00a7ff0a2c7b853fd87be2c3a9fdc3e506da0f3a9fcc2dd06494fde07c803505f94fd616e93f4930705144c153f583a60db41ea53f3a7be2dca4ebcabd07c6275a95bc11b256d4fc640187caa7df0b7435253ed851a29224dec3e113794fae00f907093a30f8c4e853e987c6277a4eec3e313b9205e40b8846a04f170437590269f6f079c2d086df0dc63edc2fc53e786e61bdc1d753e58b3a1b929f1cfbd267d4f8637c81810acd4a2e1ef89cc964310b49454b1996422c649efc5c90d4219e29eec3df137d27161ef89c4a7b70dcc1fc83d0958f0f8c56353d980ae03129ebc35306414f561a983229b6f36dc6e181fb1a914f4e1b991eea7a3109c27c84c6a79f1b8c1e846098a3218229e6c3cf047207ba9dcc0bf064521d61f083d910e94e5607280e727714d5e37a863a93df4d5c1f089ee971f028c7ad8538971b055401b4b8ba72a3f925c2cb8b171a2e3c9d88b84a797194432b8a06a79330142bb899a9f933f242ca490d81c22432970d2e10bf54f1e07b81869faf3f5c5c453c580623f829e1c36f07054f0629280369fbb051c7ee53bf83024cf29dec25501f518262e486eb0c114dde2e486ef26ed20563f48814a77713f41a593b9860600d426653b78c8e4e8c9bcd37910c14ed62b88c08a76715c460553b18d36191c7f253af875a4eb611b813303dd1b5636a8532a757194436453a989fa1aea9d3c8490e014e960e983e510520db41e853a38dde1a6c38253a18b86495a9ced39d18c54e7e20183aca73b1a6c62e539b8d321a8460d53998d321a8464653978d321a8462f49638292051c4b153958d321a845c35393806e0dec9c8c5270dc91f8e28c91950fc614c29c7c11121414e362e190d58cb243529c5d2271a1d4e26010829aa70f2f849a98bdca70b0da41935377a6ee1a029c1c69718c11a062e486a10d014e0613985f8966f263c59b537fa62630829bec6991fc94dee14985f8a6f3212c83753779052209a9bac69b245d4dce11780faa6e30f84509503580c240d29b7c147029225628ccd1991fad4db63748f70a6d7212437d5369a33219f29b3c279068e0c0a9b2cb3907ba278a9b1c12d02cd4d7e9af936187c20f644f9535f96664d761ee89da93e30f641f089f0931f0f844c7535b86961aea9acc6e90dda2cb259bcb3707ba27829abc9d507ba2cba951c10b254527de19789f683a308fc0e8511184424442806c225201942560859094a5cf13f4973471989e61c6243ec64110f921c608688709cc7040473152f58dde4bd2959c10b2565478e08891e2a1d7041c875477d84521df297fc4e90b69461e085918690ab08ac42a43f7866a0fda8b2c4f522c93ea61658fa8a117042c8454f8f813a3e3a974c12525d1011602292fea61b018c98652b786824ada948c227252148f627a923ca43b190490e5115820a4452916c343245946060219180a29f04148a742e3866a0b8a82fc10f20bd40ee086903a90bb13c442e45b7845a16da42bc33710ad213601d884ca66f09ec99b530589ca4c1295cc1c125714a9e11d92a6a6ab08ec66c530b80864c2a558c23d1561477e08d91dea6a718fc8e75203869e480a8a3c11b228d21160308844a6a3046c421483581fe20d22ccc23b0b313cbe30a8f2ea503013c9405169847645a27e1c6851f853dd61a38f74a69f181c386534d83ce168a9a5c1e7269316849a3c6e307a94d16281834b01f522061f08880a687191c37e530f83ce4c3a9a0c27105714cfe1b983aaa4af0a3492b533d8b0a15aa99dc6450516473a99cc341057d1f1e3e38001001e483299bc39105794cd613882bca667202c998c00f08954cbe2629120a65b1b8431b532b82121c32994c6e3075d4c9e8028078a0cf014c8335325883e113a991c3070f294c8627e834b23131a1c35c470da3121c3298fc503263b09042de531b80b2059a98ccf231e5619dc7744e55887a17b26b3c3e107c62b2a433c8671ace3952330c6530cc1192632986490cba328298bc47710d94c569898c1f0d2e308a989c69b0d32306260ec6f70ba218c2537cc1d0c8e197c5374c1d94ea192c60e4c158cc2305432f8a6c8cc3198432e8aa4a62310f421d8a66a43718fc32986511839304660a921b182120e62f788390d91166609d85989f1f019c0898f8e8eaf1d5c0ba5173822645ca987c51d0b4105a611d8168a60f177401b4f638dd23d8c382530588421344255530387aa101294dc61925354b9e34392389f7b09e47de52cb872e41b295cc11925714abe02684810bce1102953c4fb25954a560999064a253177c25c868aa1e7028c03483a7073e3f7c372842f006d414637a86308d6f09c416046b58d6a03e435b500385e60c8279cc69b0e0e21843d3881b07121b4c3064f2f8db21b7c7ef8f0586820aea77cc32f02223bb63638f7e9dc711fc26b810509ce3e0c9554719812e019411387192555)))) (q (q (ReplayFast.packedGroup 6 0x427a1c5d3990716326a580cb0116cd49e658b83df1705484690883df282548469f68acc9073194c41c51ed8b8619ea8edc5c90de61a5c8e4c2a90c19468e0d281ab04213f5e8ca92790cf13f1e3fa880c902b10f483e88150bdd3ede2b3856909fe16f279fc4371e7e134c6ca4f658422084c63fc05502c921961a7929290c33d9437f484b89f613223fec5250dc91fee34c942a8ff3129c8ca47059f7a1a061ca83ce871b070c8d1438b8d2e3242011c70516f20e340f3802307161c145ab86810ade50c42ba897904ba148c10882130b4a055c9e880c702261272340c38d03ce1a04430884b0e0a4f6c7ae8b268d030e343828b7716ea3edc3408b7a8e0b1fe42e746f18d321bc438247f9871a3edc2d483df161e2c2458586e9253a218442587f88f53199c2fb47a789f6131a340c5a925390e361c68b65071a1a045bc471d8ba21e9a340c38b0e3a0e340118b570a322dd45a784a916f62ddc34c8fd70ff651043fe868107ca3fec3d48b73263e1e9a340cb7511960f4c7e383d11f7a0d2c1b686dd0c661a045b947a98dd22dd47fd870716e621843d48c7e8ffb1ba431e866727e6211c37e47fb96ea074c0ef81e3287e1fec3fe91db104621942d493df27c619f45b983e505ba1bd422f83cf0dc6158c2b68585030d3f5e5ba93db0d4a074c16e943f24f219f23f1c6f50fc50e361c685ce9e7341446dcc34f05710e361c69402960f09cc9fd438d87161c741c68db8958f0ed48db47f9a4b628fa3d3c45f20a10e3628c882907be2bbc58784a90dd23f744bb8ac715a60dbc3408b070ba2199c79c87f90ffa1e9c432845f0dea18dc82882a10d2a0e3496c816b0b524cf279cc4a91eda164c0e985a90b0a31fa340c5190d020b749bb4c7fa882199c22f86f50c6e158c7de9346958f4f6c35281d305ba46543fd91c916151f8e22f86368e3b0e2c56380230fc650c45a78b43164e2de45ab871d16c92b1e1c58ac68e3b10dc376871c958f008ca0e83df161a2bbc5878ae915fe1ba42b884370e3b1c7483e47e3804631fca18838b1e722d3c5a18b6516ea12a421b8ac70fc53ce60118b5698ff173c1c58c7f1b71334e28c8f6c98ff1a947de93db03a60fe41b98c7f07be2bbc5748aff19a62c2263fcc7f25dd36e6011941c99a712a421b87e298ff15c42ba8181130d31e62e891ec934330fc21b8c0e8ae715cc4d04bb38ae22ec62ba8986975f484437e438b871651042fc8fb9017a016410a45ab8de21c1a1c5d41f071616ac2f94b8b952e191c54d438b871616ac5c545738ae630325d6c35928552e2e2fc9085052a2e161bc83ce96df1bc479c4b1986de1bb41c4438b871616ae0f181df03ce027c2eb85d51f2e4bcca1b438b87f20fec0ef809f0bf20a1414a8fe9004e138405b80fb27520e2c2329356871718f4338845b09b24a9c25383cb03ce008c2d5856f0ad605ac1c58b5716e62d945bd868116e90e2e95384a707f20f940f381d310524e041c58c7f19390e2e4cb86fd1092211c3fb88250f464654669838b175916ae25383e503ce074c01185ab170a2d5c5bc8fd7171621245b787f7232916ae95384a707f20f940f381d310524e042d58c790a3216543fd83df10462c622d5c9970e0221243cf87f7232a2ebc1b78db9070605ac0a3933d0b552ebe5d88baf27622eca9d4d3a909b1510637085d7283550c65bc8b430ae22d5a5e0cba30ae22e5a4ccd435079d265e37486ed0dd62f022d5c6fb10921fdc8ca899926fa265a2a5c5c90d2e19ea011c54b0b56146c29c858100462d3c5bb88af8a122d0a011c51b0a7e008c2f985f902ba51041bc82948047146c29f815d2862008c45754418a3614e42c086e50dea19c2457c51b0a7e05740aa85d70baa22bc7cb80ef25e716f4979543f96ca2d3c7b68b74a87b1a647b14fd791da3f5aa1dc3d107a60284a1a5439813e02841e95437a86a00dc0f1941aa86b0de41bd8036a86703e4073836aa86322bca17c09d09c14f1e7d584c9278e15b29fdc33f05f94c3e21880369f870f3c7e186e4a45f053c800824a99a71b4c1b7867917761a5c5db45ab8b56152e28e81e7261e14fc0ae85390a9648bca0d86e119a54a7634c92d8a45f0de42eb86e4a3bb172435091dd245d2e360ac93fa8b574ff42d59402915f1b7c2eb85d5171a14fa415c5d70ba24a722d5c8290b56173e1ef8b0c8b57173c1ef8b0b09b22bbc2548699115e1ba41dc882b15a616ac32f8a3e90574f6c35281d305ba3dcc413882b10961ff437f8f6d0ade145c29c542d8c7a4bf2a15d20f20dd4e069c0941d87be2bca9c0d30f0b9f20a41dc938107be2b4c5858b0f161a2bfc45784a70b5619743238ae911ce2c1a2d5c6990de241bc7b38849109e211c1f683ef104a1c6c7b0867d0cf21b242d585cf022234629fbcf9505294e06352938109924fdc2655381a7b61a949c080f9099a10b4a0e542983a616529f1c6990cf21b2c3834bc38d4a0fe49f14ac783a64f6a4f0c6e90dda2f0a4e4c9c9158e2782a13c28f051a28fa63fcffb191d31e663c8ffb18fd509637b85dd0dc9508e147828d148d508656683e313cd507e05e84e0a83b1384105853ea8370f541e8834905f950661b98f568f53212c3d454178dc20f3aa0acd6713c94a2e1f0928aa8270a2c52c4f6f9ede1beaa08c6f50dc9503e1448a94a81b04fc29f481b904e) (ReplayFast.packedGroup 6 0x4d6a483c5d30d1923fe084807a91e71ca403c48e38bb24692463d1af1163079c9e7489586720fc231ac687098d161e1ec88fe86e30dc41c440f38b0e14e2078c6e10db20eba00cc019112903861b9919e80bb47b414282dd0641006607980f100ba1aec463863501c2241c471891f0cce24cc0138019053624dc32f805d0d2a24f45d6942b11620f641a9900311e5238e49989370cbe18d402e869501e603c436e86f711c61aec49e925f1ece2eb447983e5233e22c248fc933126e197c463863500da01ac31b92bd0b7e247c14694fb25f518d6984805d926e24cc31a8927127a1bac92d88471ec2213c40e8849104a197c9d1869b26ea08b41f28bad25820172497cd210bf10176458805d11e633dc49794fda34a0bcca0b4cf78d361bac46885c90cf650ac277860d04da33da5d6c65f175918d6499806d00d624f431a935699ef044468c46358dd20384483806b00da18d4333891f0cbe019c2df85d91ee224bc34c942b059e0b0c67b54fb80da01a42b78d04a9f30d2c14092aca9ef18b4a394871808621c28f1c33123c50fde11283f6a9e3062ca7853bb8d0e4eea7c7c2411f1d01160818044a30304048c05007867a401a668c06319a140b6030902ca5cb018497254f58a5e110aa79c607207e0722a78c21d294153be241804100f14ace3bf872900ee0014157520d83224acc23b8f9b107e004c001920ca9db025c65a54eb80a63f52a74c36906ce03eaa73c80f0bdd4ed61a2922a91db4ed462847098e1223b2a72c327064a0d9c18154e3862e101c1e95385816a4e12a70c68d1eea18eaa6fd4b506d553768e284d8a9b7060c1d754d9a8ea51eaa6bc6db0dba04f2a6ac113018d534e2ea85f293ef040c4fb54d18dc21b641d654cf8ec61c92a66c62b0dc9532e28c8534a993167c2d2916f047603ea5e0cbc11779531e2eb82910be953161178fe0a987085c109812d240953061bb8fe0a91b436ca464d099d8e0b1468454bf806e078ca1d54bd8a4a10c23fec6f90ff952ee75c8d27058a3b6aa5ccb5720fa2d92a5bceb31b260c2c774451f8a3e14fa9c8c6f527214f1604f80a107a93a8e9e282fa9aef09041e84d6b9ad63b946c2830b1d5535ae6b58307061e35da6b5cd6b06123a8aa27d47512a107960f2944e92a3148c4a854b5867e0d1434654b3867e0bea88ac047222952c637085f2a95f08dc0998186a95b08e47f04e6180623982a55cbcb0ae22f4aa54c5d50bf1529e1ef946ca0c30f6c83054a582e2528e005880aa943048c0b8549f86920c0aa4ec67705c95166a2c8b78a93710b426254998dbe17e2a20c6e30dc25102a4bc34d057552561a886bea92713fc23354919d22349c7848e47107a3b6aa47c4b709b1523601b948b8a560794a4587a70b49522e2cf85a1098e07947cb548981f607862dd81e10b41521e37b94750dc9521601e8078a8c3049480652bfa8c2338495f8e9aa9072d5ca40c3d917a551fe1d781370dc951f623a848f1a1951ee37c9390a8eb0dd4a3a547987261b92a3bc5530a8e1b92a36c3d915bd5186a3694609ea33d4c79987031ea151d61bb8036a8e70d3c15d4bb197622fda430c6e910c11c863748720a8e31b3429845738ae63152a37cc3f095231d2a36c2cf058633b212acd111dea0b2476941dd83ba054412a820ea8d71be429383770dc951a62d4890ca8c73274a318c56a8cf05fc1214fdb8df23f6a26ec0c109b951960c083a8a8c715c460754619d7e4afc67e47c780ca1f1a8ddc1852375517e09781310dc94ef609d86e484b7096c9de545da6f23afc1668cfca8b7084c0db821494df29bc5398c1b0c9e3092a2cc3d917c5515e09a8568a8ab0f645e85451816a084aa27c52b0b414de616582d519d94d261f38f68921b4de496c40298ba60bcc346869109fa028ca26944f0dba00a40f3934928aa0f4c89a89370ade2432014ccbf00512436a26869503ce4d241e985a9226a449495e86670c7a3d8c486402985e6174c348868d09fa5134a27837b0dba1b8c35280a31ef6131401485f3226e0f4c0ef80fb06ce0c8c104841b076e0bcca26913707a6077c07d86b30ce2161417986a528a144de1fd9136a8ab51340f3934907a64b1c89a545383be0f4aa28c563289215a40bf85bca89f028c1ea83cf03be079c1fd80fb0052131420788cea89b02d41b48322a897196452246338dea18ca666cccd08ee38daa24c5692292158aa23c6e90dda2f12a21c2dd288551160f385a49edb1b6c29c45ed8bda3db2a21c4a70cfd51062189434a87f170c33c46438c86329a9e3c6570cb21944539451196ba144241cc43b107120a621c865b24e5008e41480232701212e42593c6a7fb1b1c82753b18dea1b94983c5db260d20a6a1f88290b864ec4a1f93fd0dd243541ef8a3ea7fb4ff4a1fcb7515822de45bd86e927fe293a4bbcaf30aea25daa1bc65126f24a729ffc5c327fd4bee97d85eaa83b0cbc0888ff4a827160429d4a4994b20f7c52453ff8cb24ffaa01c45f09352d6629285db28212bd657a83df16b14fce5ae850ca5f7204c97d4d19865634629f6c1110d8a0cc482753e38c82196454b53b1961a0f7c5bc4fc787be2d5a2f6cfc70bd94ea621e843b17e54e6621e843b17d54e0658283df16e12c26584937787be2dd29a3c0dd0fe216c2979d40316c94bbe1ef8b7aa13f02f410b4b678146)) (q (ReplayFast.packedGroup 6 0x26d2ae5c143028a2af24bac97512aa05244b955c989ae13446a055c787860ba2881c10b220647f2ae2c19102e9570e10e8174ab83139c2398512ab7f00842335513824640b2a71c4eb1ac1494607f9250a8bb13448fe867724c71f643e884aca3fb1344a894a6394a60f6453150d986760b348594db3844643626b0c10b091a144c84980789ab7491c544832499d713dc8114ce7866e47f2670d03125ca004c22549e793ce3acc76982c51a21279e4f382cd058e33824f3ce9b05a633b24c1c3d504720f3a4adc95b142e051c4ef4255a8ba09524b1c9631306279a66fc285200533762de90db01f5252e09c81ec928b339c4a58d5b128a339c4a58d5b19bd252e67382d105a60b1c67549458596337231cc4770c7124ee08d88a1838a024244bc51b2821223649d8897111a239c45048d5813e538c93148a192762354450864f1295223649d89451216197c44649459276198c32e88a090cf219c6d948979ac2225c32f89449ac3358449d55bd8dba1b843184e99a2661a3a436c63d08fa21b26adc2cd05aa0b4c74c4b299ab62ca2996c6dd265956ee04e80a11a6a34c41838d36ab7334c42f38d3cab6f06ec0b051398142027c89c55b58146028434855b3a0821132ad8c7cd1ca156be34c8bacab5b00d4019837caaef1744abb4f6f9ede1e82ad5c25d02b2475aad4d5a905de2662ad4c03703d650eaad3c5d300660bcc1bd91a522420f5427e81eb0989569605080a32241568e1799003064a045c06255a18bae0a442fc559fa48e3cbc346559d896a1362acdc4fd2219509e5278b7105162b02a07d427281e2c12accc7c30fd5565e0f393daa17f42fc96050f7870243daacac2f30d49564e19682aeab230054157558f8e624c2aac6c7c30f71562e11494a0ab13042ca7755878ae231324cec5751339561650e814713c9560e2ba899eab035424644557f8b821bac86a4937809624da7f9c1111fe555f637b83b2aaf718cc9ab845f0ce547262ec868c8de71bcc8e451699da638b41c38f0e975f172434b8647175d3f0e1e691691f8555e616e93d680bb0d4c02e5577aa4e18eaabac34d252555ce216859709995366a2f80369d8b3b142b894d8aadf1b9431d8fdf2add55c617783d4aadf0d341cd82b89f4b0a847d2556d8232098aa6cc53913154ed6a6c8036a69b140c9da4ec58ae2146c4c5471f89764d321b8c3e70dda193c1b8871f20dd3a8628184fb22f935de11d8d7699eb148ca4d437185520dc2673cea119ea339a750cea105920b147564ea19d420b3c762556b82120b54363952caad3017c084832b01b9559e2a39292aacb09c46ff5563aa7e0b3c67155618a361be40c08568a45f048c10e922ea53f1084256929f0881535602794d4aabf1a6433d53e5a7ca0f52aaec6ed24b5556e17983d3079e1b8409c93550d21555628195549abb41746ae534f825a04c42d052d386720ac28fbc271074247da88ec4f5269d3a9e020842109aa4b4c72bc0ff00f5394610f810f0e8936fe1a583029ac7358c7598ef505863b4a6b1cd6305a20b1c75f4d639d4e0b2c74d4d599ab207fc0fc8d629ab335641008e5096532ca469f4db58d76447435e4db39a8636d40fd8dbe994336c40fd8dba965336f40fd8db2954f34f46998d3f09ea099c20f846d29e52a865508aa6955308040ff8e56954f32845528aaf0c7e2aa2144c28905162e02550d55b154e2a8c3238aa095ab5574594828915a95576146828b15692a9e3208651154d556e32786590cbe327a9fbc05327ed3286aad8ca30c963282aadc6450caa329a32dc65b194554fe01f953eaab30b5403f5557807e01e2aaac3510d75332e665819d032238aaaa9ce6102bd554601d80a8aa9f049c0b8554da8be057a17ac6b305ea1a32aa5c28105f5457611c83cb22b9552613c861b0575551e2d881210b1607baaa2c2811f7d550e1979008aa831854372553f859e01daa9ec339101554ee01d8078aa732b241ec8ae4aa6f1e6c81d553587420e6420d4ff386623fcc8f1478984d20c1c3c447879a6e34c43c38d34aa630874a985533843a54bca98d0bb02dd54be0c58d38aa5b0cac1b1552b8f821ce2a94c0530be60a6aa93c279068e0ae2a92c12b206e061aa91d34100a6039480a552180a2059240fc60125521e0c40f8664aa3f464c226951d801e005414f551b9e5e2a242fc551988e61432a8bc4bb0b4954561a782be839f06040e750f78dd643daa89c4e50a1d54462ed84630c6d543e36f85a10b4a10bc3d3550d89f61312a85c6e30dba159a96cc69b0c8e497a5dec69925b21bc45de550997b60f9c5da55078d325014268943ea2f708b4274917aa83b13a4116941ca0f709647fac3ff083533de261859e8f1b149c2b4460b8c5a12821e0c3b504ba106a1ddc6990dd217248378f67121a2eb4424884f045a209440e867b0c1601941dd8cf684df0f04137878d20f5208e08884e91fe901762e18813104601742f555058c0e180478f532b865a4caaa81c80f0fca17bc1c08534aa030bdc1758022a187044486154ff841607ba84ec05f2139533e01e812503f2041c0ec94cf00f14abe26892aea9f708aca5053cf89e64aaa9adc4e725554c26050834701f54b06276842308954af611090ea9a4304cc9aa4749807a1d2249ec22b02ed24de20f846d126714bc21f4927a616460c422491f8d0e) (q (ReplayFast.packedGroup 6 0x22346a08d47011a125cb248d3eacd317f435e566780ce046c07d5665843e0cbc40556639a5a0ee40f6566181320cd4823565f858a597669c83991a65596e0208d3cacb308a4b2bcd39073234aa8f3c44d23ce17f43018d491a6651cc00f9014ac93585cb24564f843a59362a68d2aac93043c122842300ca139404d80672c9a34dcaa496490fa61f6c823821f0442087410d8d3b1a8a34ac696964f2b82594e2a68d42ac9f027c27286c51a9244d48f586750962162c10b93acac9b043c27292132c9e594c10e8d2b03625932b29d64f0312484cb298d430932595649d8d38aca7043c27295192ca34bdc3ee564fa426043c2728ea92c9b350ca8c96490fb5592e35e8d48ac934104960554986520cac19683311a6a34ccaa48d48ac870b0c133832d09ce0194088850309fa35146a0809b2c8634bc110880b0fae585c2739647a4261432b22c1b11a85590e04d84e700ca585c96087cb20823ff482382ad0456089c1c28d2b22e234b2b20d6171a6e0444167803f00f61c8c3e196431a6657dcb205643ac2e34dc08882cf007e01ec395879b0e461f0cb0785fd2c7e59066a484fd25823502b1fcd37059e044419886c5248e0d7c1838d34ac7b04646589617059e00fcb14563b880e34e2b1cc4eb1a9158de13c8271064958d61388d312c62007c04684971a8e09f42fb95b9152958ce69a8d311a6e0c7c1839632ac6309f413c8d35050a039c08d8d37063e0c1cb1884971a8e17dcadc963385a22902b18c2791a6a0c1c01a84670c42351c1688a3eac5f586c699832d2572350c69e8d39218e34c413382c326b61f2c7fe82ad2c570e1c0d5561bac5635241a7861b0576007cb0d562bac4634dcb0e962aac5b0ee4202562b823234f427a92b90122350c23492ab20821b1408887db0a25589e03390b1216a34cc55387cf1a69585620f961709ce112c2f3841f0f8a1c549578d410f96200cb0b96272c4613f469b86c72c2a1992b14c10b00f558562ff8d490c0634cc1a7806b0f9a1cb4820888d09ce019408884892c2a32c408c80fb043208cc823832f1a754fc69f8844cac4f35241b096259a6e588e2098d38ac4318f408c84470ade126cb0fc0912c3b06fc69c561b9f1234e2b0cc1110d8e144ab0bc46b1a7958562fe809b1a82026469a836126423522b09c30705860d7a417cbb31a6609c4088882f2082201c27a80652c1e17f4923923f1a6a0d349208d3b045234ac15e9611873234e2b07d175106d58362ff8d3d2b7211bc8f393f1a7e219929f5d3eb0119582e9a08d30ac13549cb03c3951a7158162108d3cac07018c3a2829f0faa005425852eb81324baab00d0c71a7157fe16195db9a622ece30384f502221b141b08d472bee32c469c8bb31a86570423995db0fb557f630384f5208241742268015039157ee6a195f9838a34e2afbc11106760b2423b911cabeb043411082feabe357c469a903d0f061ed435486750cee3504af9c59b1f5557c627f824100ce47ec08c8d2f2bdf08747d4c55d1a550bfe361860105960cb486c8099012e003469a8d2d1f520abc1e58349060a1e0c17f87b50cea1aa286cc32d00c60a7c3a1904f04ca09b440383051a6a1aa48f08fbf0cea0f1ca0d48ab8c0222ac86c55ed8d52133c33a84c6abd734acaf4c55d1a89579e94a8d38abcb34bc08f821f226a34ea455c001001a22aaaf1cd3b2bc3102469c47819a56482c3c055df848a087410d8d2b1a5a085c69055dda24a34ec11292a71a5956c627395b1105e576e82095d9a2ea1132ad8c4fb014601ac10c83310d8a139c35486752b62113482087db2186133c3d392a7006634b4112821b044634ec6978d2b069a0e8407d8261030d56c620e8f930b3634b4112821b1a7653ce2088d2ea59701c469c5175883e34f28b2c2cf1a610d86273806508ea45d48f182d505960b446588d391a6634c486390831a5e34ec10f836123ce003c77c4361a2ea478c1688d3105aa32c469c90c71a5e0b2c69990831a76087c362811106620d8418284e700ca1f2c8208807208e459404c86751f7a34d28bac4750d8a0444273914d0f39450e2a684731a85215e69c8557835e06cc658847b1a8501c60388d2f21d204cc69682250357102469d40718432086c110821f1a5a351469d85570abe01c4aba8d3280e315749658d351a7e52bc0d78cb10366350c23d81890aae157c04f806900e235241a89135080a0f248b386e480e301c491e800722e901c627a860704da026419d806329e6113416487c50f96410469b8ffd10ae0e140389047228606ac697821f261b101c69d4071820e01c4697930d024243a28a1d4af1a5a086c81fc4131a5d1f3e3e78d47058e34c48a18d388f9f451c2348d3d092e34fc2758607083e40fc3e75147823620c6aea80908f9f34f408d80990676018c303885709ea107c1c287551a5e34e48a381af1a76024423495b10899142e19e84eb0e0608b435688310f9e1fc43eb85b30a16162c26784c52b91575e35692ff0fe220c2aeac1af1a71574e303841f09ea114a5d9c1c51f5d184630b8610976302d410b498b88d611dc68e45738ae62ec45d98577131557462ba8c4cab9f0b541678eb8ab9b153c2a286e4a0a715542ad8fde9c0b04448294cd59cf633540ca8e04a0b3041c82c497792ee2c324cac9631329572e2b086e492eb25d4ae589bf028e) (ReplayFast.packedGroup 6 0x49c04b821901ea1cfa4a0c0f701c603d40778cb1019e0cdc19e83311a6a34ec69b8279128208f411c8d2f1a5634b40c88f77261334c401f82d3217a4ade1c282b89eef3f9c2019224804f18b4310862f1a9217dc6a38fdf1962009c2ac8d2a804f09c4698803f05a609e469a833701320d34016802719d603ec27184ff1a8a08ac247810b213933ae11982411a5e33ac6a245f784f209c413d834d0bba00b400f82e1202a02347bb8d3f0c42573422e8d4722a217dcadc81cb080e58ca7bbc01f011a11a41708d2f202a09e469a8d49066e02642ee85fd088e13d422892b71a5606bc828861f1fbe3ddc0878d450442424295bc18905c234bc10e810f25c94ad63469572a5630cdc6a4832b1a6e1994aab52abac1234d287ad5271a69132e69582e11a5e593c08d8341070a0aec2fe84cb202a02340c4846921ea072c24a8d3d1a7e107c273844d23cf1f247cd8174a1eb046c1da901489971bdc69582e11a5e593c6a380210072014cadc92e31a720e5469d83b51a7a351c24082e11a5e043c030811b012243d424a8d3f09ce107c8f387c50f92410438a87f12cc2110469a84cf2b924ac43d384cb1a8a443e2c585b0a1eb34bc6a181931335434608e90d0a03b139421084ac9f13125c6a34ce785c234bcb248d410d2a043c273844708d212646a18d3d154e107c40295c12a321b142678d3723be339c695935b203a474a673c34105c234bc08784e71ab617f422687c90ee65844a9382b9256e472401a81890f4e09441108d44900b139c3ed904125551d563608d3d083e5832355c4fd01460d4407d82391a5a43d49908d3485c31aac1708d3f2c2a351c95a96211a851aae69c96150d56351a170d6151a8e0b8469c86aba18e34c4168969285c30b8440f96110ea90b8669c96151a8e207c033811905c2351411a888d09fe03ec1a78d49216234dc36193091a6a431c698831f060e2912170cd2b2bae542c2fe881f1f1234ec6a487030b5208a488782e1100a4bfa170c81f248e34d4aeb8d4909ee3e2469d87032c2a351c40382e109f235043608ce685c3201c3d9881f248e34d404c95d71a9213dc7c48d3b0e060cf411480612c2a351c44681192c6a42c415e8d37070a1b0c84d86ab05c24fb2aebc81f2c6a53daa85cd4909ee207c7c48d3b0e060cf469582292c2a351c36095d6a21f4ad440f8f89023203d4b1a82bb0572117ca858091037e46e240fcd332c2a351c08c910f1a92580469b961d1f6202446988469058e56e4360881eac035874b0a8d470d860b2c08c8091220211a469895b9103d443e69996151a8e588c69b910f1a7e5804b0e91012b72586e2fd9632a21f5874b0a8d4705964ad46a18d3d083e11e4301832d220234c4133910ea56b58546a381190382024488084951a624ad469f5615ac3e34fcb1292b91a86139c69e961b1a665524955962f0f9634ac7fe875503520e1488096951a614ad6b0a8d3c9f1334e41a68395256a3e22b0fc4972c3d5806280811900ce02844a0834b1a7603ec8688339045e34ac6968387251e1d647fe96012d2b099c15682c32c495a4e2098d36ac3f0464b0f569186a24a6c280802f01f55806b008d30a2eb45d4229568f845201841c392c5208e415c82e801105654b16005800d258942462fe846908be34fc0329090a71f1b149c7564f843a087c8c3cd2b074234ea332c0990c5a34fc032861b1a8e03f407380e301ca037c3328cb10232599c6978d3709ce1b1c195830705a2413c1af82210f3a35143f0964f2b82350a332c61b1a8e0b4c332480389ce13ac69f862d1a91199601f85fd0cca461c69f4665807e18846a3848f2c5217f414287230e56405c401968f1a6618b43108d491a8e0b4c24786c12b721992b47c26906660b14157568d89ce5a1e27495e91a7d555e08d8cb1023a34bc07e80e52d0e34ccaab96890575555e07e811b1962047469796871a660394b468d3f2aae0aeab46c11d1a5e046c65880fd24195a2e8928d48aaaf03f408d8cb1023a34bcb438d3304f609f401a819101ce119cae684691a86555c394877323a55a2627384e91a7e414c6a2568783220874162911f2d0b4c3469c5683831206440c38d2aad030cac1839562a2e308ac11382211a5634b469791712c835904658567f869a00c409c967f0dca51ec37a82c0acff00c41a686252c0e0b02b3ec7c32c0e3dac7ac8d3f0bfa186c228847d1a8d59ee6a386c706a603f42348245023e59dc0438d2b1a720e5c94a95271a5a34cc04b821b00c60cb4af48f7f89d23dfa7e5c06d1f9559e6b1d8d36acef046c69b8497272a351c16582d11a6659c669c90831a614e5608c8d2f023634dc0438497092a351c6a186c7032625ba7e5c3cb0b3213fc12091fb2ce235042cd93950ab63f843448fcaace313fc12091fb2ce259d62a48d42ace719d4181567181fa0184272809b01ba1dcc0c9825094cf11fc53355d3aba634f28a3c0531a620b0c69b91471a72046c04881bf1a5e24ec1638d4700c634f4010929b1a920cec695821d012206246a1810f2cde11fc2758d4109f2471437a94ed1a5a529428684cf250e33d42b354a58fb61f5c81994a4acdf139404d810f092e02443a0808d1a7a484c698802125363524b368d3300c60cec1618d391a6e24ec0d78d431a5611fc10e9012acdb125c31091e508cd59ae00d80a301be))))) (q (q (q (ReplayFast.packedGroup 6 0x53dc2fe8d3f127a13cc4d7402781c603d415c801f04e2009c0c4901519620fdc77c8d48804f549c69a809901ea0ae401a801f057e0184071807305c202346978469231659b431680271a8e352469d833709d61b04087914d1ca1462e07a82b900e609c469882bf2316186c6a382d11a6e03d415c952704e20c948ef518b9a7e03d415c801f01c601cc04695271a6a026410c8d4909ea0cdc23482e1248a34ba4d8c9b10bfa0b8469780e32316186c3108d491a7e4aac984c1890326024424c8d42a55734f41c282e11a5e13d420f810f08d6425c2268d3b0f9208e41208f9b23ea24f46a2518b856a05ac6a384cb1a6e0b44698914180a60a6c2e895289363038c07a82bb057e007c80a83b51a7111e61708d2f093259b46a18d3d1a7e570c7ce935a80e703d46588073247e0afc698965f136234aa039c4791a8e32c42fe861b0c42352469f84f500e634ac1188d2f020e1e1a81fc36b1a6d01ce23c8d470c3635243108d3f09ea32c403980f5057209c469889b1996234e41678d370826101c8c58d2e80e734fc6a485fd04320e140ba875b0f9a11442298073001e004c816833d066e4aac69d4479996203d416982d51a6234e469b934107320e54695873f207d113e07a82bb0c36351ca7b8d3f05720e142fe821901c611e422789b1196211f48a08d4509e6584469591e708a1450611f8241046a34ac39f8d2e9363351c80a805325c656e44b6444f81ea0ae40be8d2b1a8e0e1415d85fd043205d43ad8f9b0f9a1ca4afc8cb108fa01f4003844e88f353dc69f80f50576186c6a38d4308f20ae41c285fd1362351411f82351a5634bcae1875b0f9a41469928d3c936353dc69f80f5057213cc4d881851a553be669882d3059e33ae6a391411a6d26c610c80f505760ae4a7b85fd0c360e1469f8d4702ea11e44d7c75b0f9a1142123cd4301c603d40c487b519620b8469790150326007c6958d39048e34cc1cc82b8848f350c3da8cb105c234bc0c98d2b046e34b404b820f0312038c80a80531a62086419c826719d6351cadc82c71df20a7c12389af25c626c277cc7b5196206240718d4305c234bc0c98d2b046e34b419c8ceb1a8e018c04b809108d2086407b85fd1df23df469b450b81c608dc696823f1a8a08c4697823d1a760cf46758d47033a32c40c480f701ea024480a8469003e008469e86c10a1617f430082bb1a65408e9e785b50fe21f22675c19d1962062469e8091092e34fc087871887ef0fdc3dacd43241606741188d2e87ef1ed41fb8d2e8f6b33ac6a380f5032234ac69c87b51a660e6415f82b90c3e151c7ef47b589d6064469585511a7e041c10c805f047a34ec19e82371a5a025c823905d20821ed491e845300ea56423dac6070aa234fa1fbc4eb046208bc1198d2b1a5a34ec1fb8d391a661ed442c4ceba04634bc118920b19d634e2811c19d1a72350c675c4eb0c7a1a5407a8ceb1a660fdc695839905720afc13e855120a133ae30082cd067608646758d2b046234bc083848f115533ae19d81911a5e08d41198d451a760e1c158877f0f62401a1fbc1911a5e34e403083f70f6b0424b4943f7846634ec19e82351a8a1c0c27b822f1a5a025c10c80f501ba1d143d887b519d61ab42fe82bf248e0e141fb8d3499d7104c3628d368bef1a541c280e301ea0ae4a9382bf04e234d46988099066e408c67585f71961408e1c295271a6a0cdc04c80f5057209c4698801f057e08640719023011a58d42348d3f09ea49160878ce0a04732c439f90231a8e13d43108d3ea31732c407a918b070a4d0469c8d31059e105469b518b8e7e351c65881071a7603d44a08d31059e34dc8a08d49067a425c69f86210576491c69a90530132351427b9034a283038c30d9141248e0c9284bc219067a13d49729035013242360078d3508a617f492349418e7e351c658810701ea4a6491f8d3f0bfa186c6a484f50f0f3b0469e473f9962041c69d821901ea1cfc6a4878705a634c49a0950b070a34fc9848d45047647d49f647878f0e1cfc6a48cb1020e34ec10c80f701ea017c4a083851fce34c401f95150572549c03b85fd0c5618b41328d350e461c9c7ef8d3f066a5984831918b09e635046a29573047619d4ae38d2c928332c40838219128234c401f807720731c8c3a895c492831cfc6a48cb1020e34eca858d3f08fa4c2403f8d450e4608ec3a88795a12e34b23c3c73f1a9232c40838d3b043203dc07a8d3705aa25041c290390f661e6c8bf879507720c147ba86bd0d7634d43168675078634fc3c38d2d261208ec6a2494199620b5469d832f020e4d04698803f2ac60c141838d3504f23dac7ac82fd1a7e17f4343918b1a811cfe65881071a76086407a89410e7e34b411d8d450e06423469b86c305aa580481d83850f2e4d04393953f1a61423665881070e7e34b411d8d4509ee250410c80f500be42341698d3126820e1469e9089248a528c391508d9a8a13dc84683851fce34c48119609aa4e026469a508d9a763514381810704324232b00c10705aa423684683f4aa1703d4316923ea613041c10c80e301ea11f427987c7065e0cd469b8d35062e0daa39fc941043232c404b93091a7e17fc27a847d0e261cfc16982711a614c26122816b03a6090c829812701ea32c4a859308abaf1b0c1b1550b843203d46589341070a4fb69228d3c8e7f) (ReplayFast.packedGroup 6 0x352430c8d3d0826009c69980630432411c39394ef0f6a124c33843f78826009c699806304320fdc19d850ba08e1c9c227d4ef1a7910a62098073004e34cc10c881f045e08cc6588d2d1a76025c19c90b305925892209c10b021e113a039c5fd01de34fc0138d3301ee03d40398cb10852125c6a38d3d0c02352420980ef1a7e009c69980630432142c3ca80dd10161fc43eb850d099e3dec2c585bb0b6235123cac0ef1a7e109c0138d3306720ccc69d8d3504720904973450b804e34cc031821901ea3504ae484210a1a1f6c3ec87d70f7a1f4440592af095a0ccc1968d310cea34d469b8273062e0bf2214c2e11a5e03bc69f80271a6603dc0718467238a00842148d4109b6022c04d9213031205fc6958cd11a7608e41208d2d0b4e35142c78be880e717f40778d3f004e34cc031821901ee01cc2858467238a10746a08d3d0136484c0209047213a1ef416684411a8e17943394073804e34cc19c82ab054e34ec77c900500e5142e2fe850b1a7a1ed40138d3300c6086402094ef12821c8c15487511016025c0058d2d02de08dc695450b81de34fc0138d33043203dc07a84931a8e34f416688ab0082352484e84138132026c69a91891a8103be0138d3301de34ac11e8d3b0672086411b8d2d012e08c4697810f00c6104c658847709ce411c82095d90c0e352407b80f52cd1104e0778d2b0f2a142c0d88412914311ac895450b81de34ac6a1850b08e605fc4c3479589ce03bc69582371a5a025c10c80271a66018c1188d2f021e08f469d8339208e410407b80f508d2114491e85fd2c95142e6a180ef1a5608fc6a2823d1a76139c123c2470a163522355c4690932351c87f8d3c8827038c04840ef8f2a34bc08784e7004e34cc031821901c6483465888a11a7608e4696809701de104ca76904720821144234901a882703bc3ca8d2f09ce043c0138d3301ee0cec199832d1a9234d469b841308d2114469e90410fb6143448f95c888271e5469784e7021e48346588413212d03be4508d3b047234b404b87951a5e139c087920d1962104c6a180271a66038c07785fd0c06181c6a38d492c9212646a0901b196a0aac15386aa91431e5469784e7021e483465884131a86009c69980e306725a3c3018d470932228469c479589ce009c3ca8d328827139c0138d33082634bc3cac81f045e08cc6588d2d1a76042c42c44138432043c0c990bb0326009c69995c308261e5284bd6551a85406e0c48090a00f06bc0485005a00a01fa77cc233047a34bc0c88d2a92831ed40138d3300c6086481080971a5a08dc11c894091570b3419d88aa93630a041814967acb601ea4a0c7811a751e561c38d3a8e7f0c0c26683b9227918ae2478ef888f30434084844f9a5e0b846584413843208f411c89411a550fd619895d680e708cc11e82391a5e1e54695402787ea009c658961100e5009e1fa80f5004e0fdc3da8d491a720e6415f862b2acd009eb2d83f5046234bc08382371a5a08f469d802701c603d403b87230e56418c3cd84130572549c13282711a6a34c499182e31a6e0c141b54413ac220fd62278d2b01c60b8469783f5261211e21fac0730826352401380e31a8e0fd469f85ff0e7e26c44b343f59a8e01cc2098d491a56018401380f52c6a0aec26586f70c4e34dc3618d391a920cc41708d2f021a0e140138219072a0e4469d86e520761e4c3d6919107ea35043818d450b2e13847bd496788f2351c039838505c234bc2098d491a561cfc2658d37021a425c3aad6071a751cfe2098d49004e09c43aa447980e60e142098d491a56038c07a873f1a7e4aac2fe82bb003e00d423c808c8e7f009c07a96350bef188415d444f882635246958cb107ee17dc39f44139a56009c07180f508260aec15c844f29ee17f430d83851a7e26c465881911a5e34e41178235046634b48fa8d451a76259c49e49b19a8e062480a84cb0122014c69b84691a7a56e420f86c709ce4fc2209c0e3003e104c80a95f91361104e20985f71a55104e13882791a6a09ec0138d2f045e08cc69683d71a7634e41e1841319d53dde247810b1df313a484e4ceb9a6a34c469b831f060e28ea4b3c7530eb6412c3e6896704ca09c413c8d311a6a0b8c183969292cf0aeca7b85fd0c3634fc6a384f308fa114239fcd2f046634ec11a8d45045e34b401380f50e7e0ae422783851a92406c3ac87b3200d1cfe69782331a7608bc696802704f609e469a83d7078609644b345f79962009c08381910bee3524227827104f234c469a803f00ee1c8c39587510f363be469d873f264633aa77cc219047225068fa81708bef32c40c88107004e086427585f71df20004001803f205a34c41988337128234dc7bb8d349df3064401385f7020e086477c80770016490a77cc3f700be009c10c81070bee42f48108d2d067a08e469d49b180e60b844d5c3b5039501ce1708d2f004e03d415c952704f634d40398241047634ec696820f07ae0f0c0fe89aa80e7009c07a82b901c6007c80a963502fe4cf4046402781c603d40138d2b136201cc77c82b9003e4536aea90149df3009cb2b49b1804e34ac07180f5031226c46589015003e584415c4e519a86351c7548d369363009c69580f507ee352469c8ef907324d02013c0f5004e0e144d88cb100e60fdc0c880751a9234bc77c822f046a09c491f91f51a8a)) (q (ReplayFast.packedGroup 6 0x16c27d4d1c5196213a42098d3d29de3584391872d0ffe1f842d890810b16133c7bd4d6180da11a4209822b044e08841168d2b1a5a34bc69d809f1f5253bc39687e1115a13e49168d3708be35827d4c1892bcd358627c804109d23584362910d1a913cbe02f84e90826202c3eb9081115a133c7bd858b268d3b068298d4504f609f4ae68d431a9209e469a8337013213ac2098035003e3b042338469092e34f4658805f1df247e42918fdf0ac234ac905822b1fe253ba77cc4eb1a82572445686770842498a760cd491a6a039c27c845b1a821a4c33b8ec1011a32c2760c48d181139461108f7e9c0b0e1cb424db38cd62a846a34cd1866a34d265ac2290e4e018420996611a6a1c8c3e1816b0016004c4058339065e34cc69b8cb51962491c2fe862d106e34fa65ac279248e549c30d84ca97d308a40c89039154f104c2274941845201842098001000e000c01f816f1a621d6c8198a890f9a17f441b8d3f0c5a3524481c4eb067a411a47fc2c911fd1c661108d3f09ce11a438c85ff1a8e12646a19023100a1a6c82f4719844216a469f841f09ce11a42098027089a1f2482087f10fb6417c3608d470932350c81185b10d3e1c0c2c583f70e3234ec04c8d2d1a6a15ac1e581f480b734f469f841f09ce019405184690826009c27d89411a92588c697805b00ce046cb3390b1216a0d0c6998d351a76181c10f95b32cc1016e05184fb12823524b118d2f1a7e34f40138cb1093e127448185fd0c0e34cc544834121623cbc698805b248e4ce415d80312aae4ad48798d2a9207139c2098902928313ec69f8d3d004e0d14b33849d1282588c6974941804e13ec1a296671962139c20989410bfa240e4818ec09283139c03284132642449469a8d3b0132087c19a90470e4e53bc481c1912c991e6640487cd1a7a156c9ad8d3e8ab711a4209829d1a8a13a4110850d099e12968878f7a853b34f414e8497120632c46a48041033a1b14a71429d884e11a42b784131a8e129436396190a2a13ac2678d4927a249ec7bd87990cea1a1c8a285971a6234d402986c700da156ca278f9524060a746998305059609b4702490388d20914209806d06a6125c6588d3d033a53bc394872d0ee61f8445680a32bca0942456c4131a825724272850c8f3301b41a982850f32125c69e89030142028cadd831f09b657244564903848a0d4caf289028f33351c168888d050a01b41a995b90f3234ec89a967b2c351e66363841320761e643b991d31f51240e65882cf033a4252418c501004e0d14b33801b111a4d446a3473b813613a4209850105c234bc03380270326334469d83510e7634dc08d96672d2222346a3473b8326018c04d822109d2104c013832d0e761d1465a903103ee2024aa38d2c903f0cb4086821d04ce0abc3bf8ffd0fe215246a284e9251a4bac04d8d351a821a1c8878faa8eaf17f43018d47093219c2309caa72bf510a6083819d00f10fde209806505c234bc69e822108d64112163c337293908fe972844a80e701cc11f8d47048f00849a88d372a920b84697810d084e350404d8d3d09b6572427285491a8611fc28689030fae57bc405423f80e6109c69e84db2b9212045f5407389fe0b8469794930a9215746a18d2b00e634cc31686211a92351c44680ef01a713ac06940ef804e0ca4198823e81a7087403084130d82122ca52851280e713fc2ae8d2b0aaa524c2fe82e11a5e019c01380ef082601cc6a386130c323e646a4833b29da5a3c0698d2d1a76451c04f83c9011a521c7f5407381de13fc1708d2f004e223403980d306520cb411fd6671a6d034ea4985fd0aba34ac10e80d31a76104c97594ed1a6a3f2c69640ef85c234bc2ae8d2b043a524c2fe84eb1a924a6c6a3807301a634ec2058d3881a70e1c3ab92d280e70b1c1658d311f0a34da013c0271a66104c1238cb105c234bc0398d45047e090411d8d2b1a7647d41c3953100e6351411f8d2b048e32c41708d2f01de34fc0c9967480e7091c658807308d2104c0778d3f004e34cc10c80f701c613a41fb8189243e022c698802108ce34f42fe848108fe034c6b88e5087ef091c658807308d2038c1fb88311a550fde274824719620b84697807308d2104c0778d3f004e34cc1fb82391a760ce41c3881f0bfa47146a0809b20690fde1238cb100e611a40138d3307ee0cb469b8d391276350c23f8d3c87ef34b4274841329d9091e03984831a7907f67cd8729089d01ce03984e91a8a03bc69f9675004e34cc03984e91a8a090469d823f1a560e1c11a8d2f047647d420981932a6101ce2098073085234bc1fb8cb1048e34ec11e8239048234ac69691f51a8a25040fe91109283034c20980ef1a7e009c699821901c606240c9952f1a86125490f893b1a6235c469b4247882601cc06984291a5e03bc69f80271a66018c10c833901ba1dcc40f8d2b04a215446a1823f048e351240fc0271a66104c3dac3392d1d1e560c98d4281a7104c0138d33012e034c6968237047234acb478d3a87ef10a46978413004e34cc1fb80970002002c6968237047234ac69d8191264e458a1fbc4291a5e104c03980271a6608641fb8d47059a42cc19c8d3b047a08e477c8d2b1a5a01fc39481fd1b650fde20980ef1a7e009c69983f71a92186469e879506720ccc69d8d351df24c84a7795c922351e560778d3f07ee) (q (ReplayFast.packedGroup 6 0x34d433a873e8fab0a7c69f83a51a920efc3b58d33026634b404b8135019e00cc2fe860108ce351c7d98469092e351469e8f2f19611a0e0998d2d0436025c067802b004a009c1df80fb01fa1dac69980630e8a1f8414f8d3f074a352409a80330d0617f434d84671f6611a482f8d448d071dac6998063026634b404b80cf0056009401383bf01f603f406e8767053e34fc3118d410b4e1a1469d8137026a0484019902f25d60e1469a84050772076c2c584cd0d12572a14fc3a51a92169c0158025004e0efc07d80fd0ed634cc0998d2d012e033c30384f50d0634bc10d9193053e1aee00a84528d0703f41709617223a32c2311c3a51a9213c40158025004e0efc07d80fd0d0a34ec3b58d3300c604cc6968097026a033c09086231a7e060c7d984051a8a0ee4113900f2521188e1d28d490ed634cc30387d4874b0efc35e8027026604d409b86851a761aec1d28d410bfa188c3ea8d3e874b1a0c34383a50dc91aee1df86ba8fab169c0158025004e0efc07d80fd0d0a34ec3b58d33026634b4067812109da1f546a28855043634bc17096170e1a32c242ad1432a3d1f560318097044e40bc06e83850ece42ca2d3c02b077e1a1469d876b1a6604dc09a8033227a351c2d38d3f1f32125c54945a78d0a34ec3b58d330b4e446c6a445a780561dac69983bf227a351c09b81350c221af21d2c3a526050efe3428d3b0ed634cc03181331a5a025c067812109c6104c42a8d350b4e1f5469f911b077d1f563b58d330826215469a84e300c604cc6968097019e13fc27c85011a8a35046a482270b1e1d143ea885dac0a2172549ccb1059259e22d3c76b1a66104c42a8d35026634b409b90ff1a7e13fc27c85011a8a169c6a08d49044e163c33b90f3152543fe3b58d330826215469a84e300c604cc6968097019e048487f83bf9a92140c27e8d451a82089c06e8767077e4a4287fc26d09c604cc69680cf003a0724303878325d61f34113910f1a8a108c27d8d4090ab1a1469d88551a720e5c038485589c61a1469d876b1a66018c0998d2d012e033c00e80dd0e86411c3a287671ffa41043ea88551a9243fc27c8d3f0c0e443c00a81c9223757fcb3c510f89c6039c226883708d211cc6589645011543fe0998d2d012e033c271876b1a66018c06e87670e8a1f5442a8d49208e410409080311a8243cc18183b92522351427f8d3f0c0e108c8a1844ca1e735046a484e3012e033c03187450faa411c8208743100e19d4879858f1a8a13fc69f860708461aa42268509095943ce27196050961215627181210062140428184fd1a7e35146a0858f2522108c42a46858ed634cc03181331a5a025c09a80cf024200c41f2822521e6104c88787670d0a138c280850309fa1d1469f8d451a821f542c7929108460f0c87f84b08d0b443c3b390f3082604cc696822507ca1dac6998097026e04d4067802b0062446c2fe86230c2234fc6a3913d22c634d466886850cea1a1c6a28d4109e6163cb015163844a033c090803304da0f0c975903d03b613b43bd858b1a82412c266867505d144f601382cb059a34dcb338cb08d0b3344342855f0dc9446e35e90f2a08b4114ae5510f882604cc69682250ed634cc0318097019e5a3406e510d8aba34fa879c41321e543fe33a8cd11a6943ce6a481331a5a08943b58d3300c6025c06790bb01ba411c3f8904121e6574c69f50f3826634b4112855d1a8a1c0c97f50bb826a04cc27b84f51a8a3ecc69f4cd187a20c0a3b5d6110ed52ac6313862f0dc9215625883b92ce51c4e2578d4909ea17f404b86f50dca18546a3847d25961c4a1d3c0310575033e06788550eaa0ddc1d3833d066a352469a868528f5215606783290ed700c415c43a7819e0ca401882b9019e0e9c6a4833d0ea9199642a8176874f033c194812100621994280850309fa34fc6a28d410ed60b041c29617074e34ac49e88559f3a4b021d3c031019e0ca43b582c1026604dc1d383a11a7653e4668476b8cca140469f84fd1a82108c2818d45019e036c0908033003a009401585fd0c36351c23a844d0f8a1d8c3b583b9286a4a44257813b1a591dae33285fd09fa35042818d450a0234fc0678329024200c401383031a6a0cd469d840515620e1442a8d2a8ccb033c1948025005600c401380fb0ed60c0c69a83351a760aec33296708ed700ac1948025019e00cc00e8031286a149c15d84af8c4a5332067c3291a660cec6a480cf0d7634cc1998d35067234ec85d83cb006600ac012801d286a0cec6a480310d0a12bc6a285272726157c09e44af9a660ccc69a833b1a921a1c6a08675067234ec85d83cb1a5a0ee406d81210b1e4a443b587d5242612ba85dcd33065a34dc013802b0652033c19c8d3b004a03ec1998d3500620da47df40cf9a660ccc69a832d1a6e0ce469d833b1a92033c19481210062009c85d8405081a0c0c1c283771a5e101c342947f074a54cc69550bb8676352427e8d410a0635141998d35067234ec09083b9079634b42c792910ed61f549828d3ca0730ca42d48027252a0e5c8328d2d0242154469f84772072350496087c50ec642ceb169290a073419401992952072425e2038d36a08b13f43419238a0730cc41958d4925ce34d2811c19d29e540162048d2e9fd708b403883971a753f2e23484e908261f84404850d099e3dec2c58d3d1ac2) (ReplayFast.packedGroup 6 0x34ac018855b053206442758d391a5e3524901833e8ab7138c0698005070a04dc695802b0062009c2ad80e50e26351c16a82cd1a6e42c469947138c4234cc1c382c90d7759e469d455b857234cc1668d470c3258e214cc0d101b2034c2fe81371a56033c09081711f364acc0bbcd330c5a58e2069c03302ee119c23481371a5600940158413053235142a480d31962482c2ad80d9043a08a41118d2f1a7634b49168d371a7a53bc39687e10d5e143c26792872b911abe362968a8d07010420991030a1e350426792868ab70a646a28549026e034c658920b082634ac09081fd02e1034e0198177053235142a48d4308ce11a409b8d2b019e048401582e1092e0e946978d471a7a087406981711a921d6c41887e1101234dc2ad88ac8533104c019817708ce11a409b8d2b00c2033c090822b09d20a6465882e1092e0e946978d472062529482f89290c8e24e214cc03302ee119c23481371a56033c090829902e240c47cd800111e50a660028385026e34ac0c88d391a5e0a6419fd62b1a650a6601882bc82ef00141c281371a56033c090801d006203e407384e309fe13e428082c11a8a35046a48d330456026c20983871a7634e4818818902ee022c2048cb1032234ba0bbcd2b08d20e94658920b1156124c6a341739a7a53bc6584005826e34ac0678121000a138c27f84f91a8a3504115809b0826415a002c03302ee119c2fe81371a56033c20982991a8a15246a1868519621a0c0b9920b091a34dc3ac8f9b067e3ff43948d3300f20014159468585c201cc0c98d2e8d070a646a28549026e05cc7cd920b0e52157a14cc413006605dc23385fd0a4e04dc69580cf024208ac2749057012e4b146968d3302722ac20bbc13702ee3e6c394868519621a0c699833f1a6e157c9058493053234f22afc479089d0cfe018833f0682157a341c685196205dc7cd87290eb23ff423480cf0c461a0c69b80d1067d1a160bb875b0fc211a401582e1092a34bc69e8d43115a1e6469b833f106258e2341c469026e033c2d382cd1a8e124c905844e8b4f169c03d4623859223fc2d3c005055905de09b8d2b02ee08ac10e8d451a5e0b846588173826e34ac0908549241605ca0bbc1371a5604840bb43a585c212543ca8d2e867f04dc6958061019e04842d38343067e34ec69a822901320e9420990468b4f04dc69580cf024200cc012802b004e03ecb3380fd023a32c46978191043a05bc8168f9b012e00043948d2d00f204e409d8469091e3e646a3455f89d6352431682ba88930d041dfc031256d0e96819817685c7415c14fc38505790a662448d4683931da43d9838721e104de0678121006604cc09a81371a5a025c14f83a5039235241a2835106960d3c69b8d3b1a6a34cc23c83c300c60a6469f855d1a8a41146a0929109de403a14cc29f039235241a78d33077e0d2c69a826d019e007407283451a6e169c15786031a8e018c0998d2d06a234ec1e18479026a0f5c1d28097026e04840188ceb0892076c3b487670f1e037417184f3060a351414c855f222d112600e829f01ca07246a4834f1a660d1469b85a7069634d41df8d3904da033c15786231962018c23c83a5026634b404b86830e4a1cf4224965b11fd1a0e2c5829f039235241a28351026a04cc1a583d71a5a34ec69a83c3003a039469b834f1a66169c6758d3904da033c3118cb101f200cc018904b0e2a0b8c17483050cea0a6426685e51a8234f421184a908e201042204623835e40522d3c2c9229a32c21dfc29f039235241a78d3300c604cc69683511a760d2c69a83c304da0d1469b8479074a03e404b80cf024200cc3bd905d20961d8c82382e903b613b433a83be83930a7c0e48d37068234cc03183a5026634b404b80cf0b4e42ec209873c8b4f04cc696829f039234dc1a18d3b067e34d41e183411a6609b41d280f9019e0484019904b0ec60ba40ed86750cee0efe2c584cd1a81072609b81350062072469983bf1a7e2ac40c182bc877f07246998479077e32c40188135026e169c69c81331a5a04d409b80cf00620e6438982bc8b4f0b546a38d3907320af430f9540877f0a7c072801d2299072614f80e5003a072416495ff059632c469f88431a8d072623c83a5053e03e40998d2d012e033c01983bf1a8a13dc0e48cb1092234fc2d385fd0c023e2423345a7892234fc1708d2f00c611e43a1879b01ca35c49758d311a6a0d2469d903b0d863e243a0449188f2181c6b895da83930e9403181331a5a025c067904720821d0c7fe84911a7e181c35d81c889230e940998d2d012e033c14f80f9026e04d401985a708d23e646a385510922350a2d3d65b21390efe275806308f20e9414f81331a5a025c06787430f363ff41df8d3b0b4e32c41708d2f0d8a40ea2d3c3a500c604cc6968097019e411c2ae8d3f2bfa11ecb2943bf869234d413681c922190e9614f80f901ca04cc69680250056089c10d82251a8a34bc69d913505c248b41a68d49196234dc699855d2bee34fa14fc1331a5a0a7c69f83a5044e57a21d2c02b004a009c1df80fb0c4634bc1d28d4921a234dc36284eb0b4e03f43428d3b0ed634cc0998d2d012e1f5486c4623874a352427581331a5a086c3ea86231a820e946a485a70056009401383bf01f603f43b58d3300c6025c0678121006600c406e87430ece201c34192eb0d5e)))) (q (q (ReplayFast.packedGroup 6 0xe8c17181771a9207240d58d4508260a6469980051a7e04dc6958061019e009401582e1269a585c6588d3722260e943e587cd1ffa1cb4311816d00fd0e960028d3f053234ccb0b802b004a05dc6a481ab1a8a4d3469b83a305c232c499585fd026e34ac067806105c6104c0e49113258257746a043a382ee352414c8d3303563514012802b053e34bc170934d19620b2469b429f85c605dc6a481c908260a6469980051a7e04dc6958061019e048400e821d241a40c48238cb10312064c82083c282ef06ac6a282e30826001469f81371a56033c090801d0056009c0bb8d37053e34bc10e920d1962599c08d84fb202a35040c4809b20610a7e0bb8d37026e34ac14c8d330826033c0028d3f0c0e5a3c14f4177800a34fc14c8d330c0e104c09b8d2b019e57fc0bb821d1a5e0b84afb8cb085c70a6469980051a7e04dc69580cf08260b8c6a486072d1e34ec1a183491a6e34d4aff903d0f061f34ae942e3853234cc09b8d2b019e04841a8834b1a7634d4114838721810a661d28d2f05c232c417185fd026e34ac03083a3068234dc23c80cf068e34d404c834d1a7608a4823904100e634b409d8139000a34fc22886f508fa0a621d2c3a305c60d1c69a8099019e0d0469b8479026e34ac030834d1a7608a4823903302420074818883f031232c4848808e85c70e8c1a38d350132033c1a08d3708f204dc695834d1a7608a4090803105c50e8e0398d2d027604e409b8d2b019e048401884130746352425781c905820e1482b82292cfe34ea1d1c0051a7e04dc695812100620e8c6588477074e17f422887c91f360ae41c292830ea90e8e0398d2d0276001469f813700660074012802b00620ae415d94870c2a351c26583611a6d0a6637286151a8d06ae01881ab1a660a641a692b7035634cc14c834d026e34ac11580051a7e01cc696813b0272033c0908031127a1d6c3e6841320ae026404d800f1a6a350422983cb0bfa4d9c160868907461b9214ccd3b000a34fc09081371a560a6449e875b0f9a40cc0d58d3304560184067841320ae59848464299835634cc1c28137000a16a40398d2d027600c498082bc8357104c0028d3f0532352430381ab1a6e04dc69580cf2d1e5a1214cc1ab1a6e04dc695822b019e04841a284130392415c14c83871a5e0a7e2068d3a839301cc69680330062026404d8d350392350214cc1ab1a6e104c09b8d2b0456033c090903120ae0a7ca9741ab826e34ac11580051a7e01840678121003a11e40d58cb105c234bc1d28d49053240c43a2818903261f341e1cd430d56023a14cc0310132026c69a8d4105320efe3438dbe874b11e409b8d2b0456001469f80cf0c0e57fc0bb429980e634b409b8d2b02420ee41e58d3b070e24f43d7917e835711e409b8d2b0456001469f80731a5a033c0198031059205dc3038d490356026404d8d351a820d2c0e4c4fd0d0e0c0c0f584cc835704dc69580cf045634e4090903120ae06441c381ab1a5d05de8c9951d08a501d63a287cd22e901ce0028d3f09ce01d469d802b00e634dc0bb8025004e04dc0e98033003a07241c28405286a0e920e4c097026e34ac11180731a6e11e414c407580e6072469b407380ea35240398d33026e34ac1118097000a34fc0678121004a00ac013834508260efc07d9667023a32c4697819109ce34e414f902c877f01d46a481371a56088c04b80051a7e018406784e309fa1d146a087cd0846585c2254299819e0a620e4c47900e634cc09b8d2b10b200142738d3e82ef11e403a8d4900e634cc09b8d2b0446001469f8121004e0d441a58d3b1a6a0e1c1e181c902ee076c279858b20d2351203ac413000a34fc27a80731a6604dc6958223012e01d42488d3680eb04dc69580731a66381403a429f870e4c3203ac0051a7e13d409b8d2b0446033c04b80610e8a1f343a18ffd00e634cc3038121205a40bc15995ff002a099c69b844d1a6211a403a8f85196101ce0188073053e11e47828d36853f074c03983bf006210241a3834d1a6a34ec14f8176881301cc1d343bf800a34fc09b803109ea35241a782c106ee0e96293813c80e700c4039833f869a034eb0382b880e7104c09b8d2b0bfa34ec0398d470c36352430a80d3000a34fc27a8223019e025c14cc12120ad05de09b8d2b012e088c06780610e861ecc87840d3800a34fc6a484f5026e34ac111809700c2033c090803300620e142248d3708f20ae4a93873d0e8a03e469a87630f9a0f0c0ed858b0d1a13346a0842308a501ce0028d3f09ce04dc00281d30c7a01cc1a784131a56088c04b8061019e03747cd83bf251d01cea6b95bd0c621b7c09e4005800a04dc69581771a660e1c69d8d3900e608748024073826e34ac00281771a6634e41c38d3b212e04dc69580051a720e1c69d80731962034c2fe80cf024211e416484091a5e06449598f9b02e105de0398cb102ee034c0028385026e34ac03080310c5a18848389527057235246a38d371a6a0d34361847905aa34ec11492410f3654b2039c0d308be0e9409b8033003a01cc046808f01ce3e8429395f90acd05de09b8d2b003a0a6465881771a760cfc39f417781a6001409b8d2b070e05da39fc2991962138c09b8d2b004a00ac013871301f60d44b1c4713acee01cc2adc4e91a890e9609b8d2b003a0cfe0c483a5011d0a660028385026e) (ReplayFast.packedGroup 6 0x351411082ff1a760fdc69b84790d860a7481d43f7826e35141708d2f044213dc0078d47111a03bc0338027023642d469a841325d50bfe27b800f1a8e22341708d2f004e57d469b83432ccd04de0078d47111a03bc1708d2f026e036410f821b1a7634b436095f0826f003c6a3888d01de0b8469781371a6e11e4361829d207634ec27582fe853b018c0078d47111a019c00287970f2641748c882af255235041328d31084e014c01b4137801e351c44680ef00ce009c08d90b52cce34d41a1903d1a761dfc3d887f1053a0e1c69c8d2b035e04da14ed03d0efe1ec43bd87d1000a009c7fb83f11a5a0ee47f0858b0b3621746a0424785c234bc002903b1a7634e40d79064847f0cb427384750c0658643ed904120ba449a06ac0d505c234bc10e832d00c6003c6a386c708f22234033848b1efe35143429395047e13ac2728d491a8244d414e8d3b2a6e1f7a11fc32d00c63bb206ac2e11a5e0874196806308f2003c6a380d5047e350c2458193294a586211fc09b1a82025c69680991a6a03541708d2f043a0cb423c84950e89003e1fb8d2b094a35240078d3f092e186494d91c5006a00841238d4129ee023c6a28d330e7657ea007c4a51a921da469b954908260b8469783f71a56087403084e70d5e350c24c800f03123ebc69e8d3108d608fc82390410c261cfc3ab8d32847f02644458d35058634cc30d9246801f0b8469783f71a56104c3b48d372a92139c10e800f2c2e3382007c7691a6e55241fb8d2b09ce0b84697821d0826003cb0b823e8d5f139c10e819308e61d540078ce0894b1da469b954908260b8469783f71a56087403084eb0d8a129469f86af1a86064ca5295c08d5f34fc35b8d332bfe1aba3aac19308e61d52252c4eb0d2a1da469b954908260b8469783f71a56087424b8d390ed634cc25280990136025c69a8d411a5a1d168e285fd258a5a3c69d838520d9129624b83f71a5612946a286852ce9129620984eb07ee34ac03087691a6e55241708d2f043a1d1440486c50e2e133c90984a51a811dae310966d266e3b0421587fd05791da61708d2f2cd61dac6a487691a711dae1708d2f004e20c43c08d3f2c9235023b4cd3d02360b84697966b0ed6023480d893b0042350c23f87691a7e59b43c747699a8611fc275841305c234bc1fb8d2b043a111cb24841f047e1da42b5476b9a7a0b8469784971a7e1c64b248d4500b635023b4cd4109f603ba1fbc2e11a5e0fdc1108d450aba34fcb2495df1a810fde1708d2f004e1da469b811b2cd61dac3c083f71a9235142a684fb0aba350c02d96271f0a34c23b5c2e11a5e3504b248d3f0aa21dac6a143f78ed234dc69e82e11a5e59ac01387811a920fdc24b855126a2109c6a1966d08fe1e3e53591471a650fde2748d3d08260b846978d3f08d6107c22587c920821fc43ed85b50a261c6434d869f12120fda3c0c4fd068a599a3b5cd41092e0b8469787691a6e046c69e84db242659bc5334769800a009c3b48d3f1a72125c0d79007030e023c0738559072600847cc47699a7a107c23584e72a92104c69c806505c234bc0028027035e061c83283851a76112c3e490410ee61ec4823824f22fe025c0fb96628eab087411f46b7abf21ada39fc4e708d643f235bc49905c234bcb248d4109ce3aa4048808f0c2634dc07280e71a7a007c01087cb20820cc4362846b0576201c3ed90c30bfa57b2357cd3f0d5e34cc5d986071a624aa482e879723c51abe1b08d470932478c3cb90412bf2184e2738091011e039469e801f08d6107c15d85fd0899169e1708d2f09ce13f46a096492c2e58646a343a59a7e039c69983a51a621adc6a495f706c232c46a38ce70c2602421d2c32d00ca104c2718bb31a9213f42818d411a8a026c21196170d5e00140138221045634bc69582e119624b043e587cd1ffa1cb403f85a703120e9235bc3532c865902341c3531a9213f46a085031a8a585c211809b00ca104c271827104f234c469a832b0d061abe82386aba082112a341c4cb22e1157e69b86c708f2140427c8d491a820aec13882791a6234d416890e4899708ac1169186895f3b042fb447d804e13fc23e8341081a44c223ec5491a6e15748298d2b2416157c391875108f91246209834d068e0d3c69d8d351a9208a404c890288fb0af415d8385069a05d41148d3a88930644b2b440d87ea4ce2204c1d11a890fd608e8d2f078734e41c28399072a34ac5f48d3a82db00141e18d3b07ea34ac1cc882d02da087c69743f58e460f0c69d8751045205b41c2817482db03f4072816d2d120b021e1c0e5247e34c407e83951eb25a0469a43a785920cb423c8005004e1c9c82e807f0c46062490583a5870a061a1d1cd3d0082123416486af22063504171c72d0fc21c8c3a8848d0ade0b241968479238a34f47e58d450aba34ac905829f1a761abc1718171254e47d2171c0d904461a0c696429f9a5608a43c042998ba617e20e4c1b3030e151c2a994788357121c69e41778bfa414209bc005004e061c2ae83851a8a1c0c84d85b720aa0ee42c5813682db017c7ac86b71a6a34c404c8335007e4082069c34101a504de7f08d2c819f009c035872b0f36223407d90b1069e34dc6a4847905aa0fd2039c221246d009669b84151a7100160028d3f00e634b401284f309da35149538d40804b009414f8d2e804b)) (q (ReplayFast.packedGroup 6 0xabc1a78d49019e34fc1b08d4701aa19c2067c0d5055e0d1c69a834f1a92003c65880cf0c4234f48e281371a810356157834f1a92009436284eb068e34d404c834d1a760ca4075806b08f2003c658846905c234c41388365058234fc06a8d4705fe351422f847c85ff003c658805f000a08b4315880b00721f5c17f42c188d213ac23c800f19620cfc2fe93350582003cb2d8cb0867f0cfc1af4365801e32c401282af06520d1c69a809905aa351c06a83651a7d03560078cb10c42035423e8d4486cb34f40078cb1004a34e416a8d4708f20abc194834f1a920d1c69a846905c234c4275805f088e107c24e8365266a0e6469586ab09210d960078cb100be001401385fd0c2a20dc0e49041092234aa170c03f059e0c1c671807a819f351c012800f19620abc07c80cf091234f2160d65921390a7614e8d38855f01ac0128353001e32c401382af1a8e223416a848f01f60b842af8d3f06c23524341850309fa0b046a28d41070a132cb2b86652582000c3e6872d047d0b860078cb11a8e123c01286c705aa0b8469f845d14e50b862fe800f1962009436382d508f20d846a484fd0d62350485187cb0f3655ac1b28d35060a3ef2157c025001e32c401382af1a7e139c17085fd0c36187c30a8d4906621b1419f835f059e34c469c882f21064d041cc86ad0d5234ec1c88d2b0cea1c0c37282291a8a422c6a084fb0b2e2d9a1afc00f1962596c11f433f801e32c439187c32c1d0b861578d3f004a0d4c0078cb1004e48fc698803f059e08fc395879b2c7e0aec3419130855f18842578621004e1404898429d9fd608ac695423f88ee58a209bc67709e2010424195c9253e179433640d59a7a124c6a18469001e32c46b08f2e80b73f7c15d400f826e17f4007829d1a6d003e11f81370bfa035469f805b1a92003c6a3888d00ce009c27384750d8e0cfc1a780fb09fa169c6a087db084656ca11fc00f1a8e046c69b80d51a7e11d427381370bfa58643ed90410e7e34f209bc0d51a7e003c6a3888d026e34cc15780e501ce046c89e823f1a6d0abe06a8d3f001e351c09b8d330c06016c6a4888d05c234bc0338027055e0cfc69b83450f0203ec6a084e708ea140c2118d45089a3e0482f433f9a6603540078d47111a019c01382cb067e0e9407d433f801e351c16580d51a7e180c02d8d4905c234bc1a583511a6a34ec81e8fa720750abe06a8d3f001e351c09b8d330c060a743638d36853b035469f805b1a92003c6a3888d004e1e046a0841309ce11d4211844d2082091e3ed9646826f016c6a4800f1a8e22341708d2f00ce009c1a79515248e51cc91f964f1a6a007c698813701f64054046818908d258dc12386c7207d091e1708d2f0826138cb288512826f026406a8d3f00ca003c6a380fd023634dc195830705a2139c9fe40d580b6352409b80d5048e34c414e8d332c6251ca14ec00f1a8e016c6a488311a6e1b1c1238d3105a20a743ef879b08f20cb41b1424781aa003c6a3805b1a9220c469b81370d8e039423c82e11a5e014c91f8d3300c60cb4165829d0fbe1e6c81d82471a7634ac10e9677238a023c6a0818909ca529214ec0d5001e351c02d8d49106234dc09b86c708f214041708d2f053a119c234939520be57aa06ac00f1a8e016c6a488311a6e1b1c23c888d00ce00142fe862d1a660cb416580d50f2e1e7482e87e1055e09941338d3100a60bfe01b829d884e34f46a0848123f9035614e8d3500b635244188d37001e351c3168d3305960cb42fe86c708f20b84697824706be34ac18282ff1a62207c06a8d4285ff014c842429d80b635244188d37001e351c3168d3305960cb42fe81370d8e11e41708d2f207a41743cb903b2c26091c69d8d311a56014c10e967725d6023c0c48712826f016c6a48501001e351c4468067004e03ec1708d2f00b635241a88d3b043e0d2c69a8099106234dc0078d47069e34cc1658063065211e4363903b0f2e1e4c82e880b217213a41c395ea80b7003c6a3888d00ce001402d85fd0c0217fc6998d3f248e34d420984eb0d8204dc698805304e248fc01b80e5083a109c0778d3d1a8211a4a2e4137801e351c02d85ff1a7e180469985fd026e0394b1882ba826f003c6a3805b0bfa17fc69f86c109d6104c3008d33248e34d419b888d004e03bc2348d3d0a263be43ef84f90f3642c469b82d1060e0d7a077c08d23ca56fa02dc0ef1a7e003c6a383611a6e0a746a1965501de34fc0078d4706c234dc23a86c108260b846978d3d0e7e1c648208d450fb6016c09b429d81de34fc0078d4708ea1b0420984f52b821f6c8208450826f47f46a040ef801e351c07784f91a8204dc69b829d08ba3e1469e84db24264b8cadc848117d90a760078d470d82323209bc0ef09f2350404d82e11a5e13fc6a28221001e351c360841309c60cc409b889d24261c5a09bc35301ce03e40078d4705960b446998d310abe11743a040ef801e351c4468067000a04dc0778d3705960b446998d3100a609c401b842b2a5103be09b800f1a8e223407782e11a5e019c013811b216a599c8588d35068634cc04c826d0f9e34ec0318d2b043e0e1c159841320ba240a09bc00f1a8e223401381371a660a7469b811b21610a7609b8d332c6a0b84697833f1a76087c275800f1a8e1b0c44f889d1fe504de0078d47111a03bc1708d2f026e) (q (ReplayFast.packedGroup 6 0x5b469e40d581ca0ae2006c0711a76009c695802501ca02640068d3501aa34c41398d3d02ee05b4391901703564d0469941ab870e0ab20bbc02501ca003c65882c9057234ca0b6c00f026e32c206ac071004e34ac69d800f19620b3c06a8d33070e222206ad60900e334ec0388d331a7a03540058001070a009c6958229004a03f40078cb102da34dc08e8d2f09060644921807882db035404b8d2d0136350404c8d35004a03f40078cb102ee1f0c0d5872b0f3605b46a382d50d8e0d8a0b6c279004a039492385f702d906ae01280e5001e32c409b8489059e351c9238d31253205b20bbc00f1962120c01280e70e461f5c2448d47248e34e430d86150dee0e446a486e521861674267949a81ab009c6958229004a03f4072800f1962017c40590470e46410406a8d371a7a04dc24482cf1a8e34c494c923f02db34fc2fe873e81ab009400783f5196101c61c280271a5634ec114802501fa003c658805f00e2033e2858025004e34ac07e800f1962002c0fe816e80e30e140138d2b1a7608a401280fd001e32c40c88d2f023a34dc1648d3d008204dc241909d0e46003480b82ac804f009407e800f1962017c0028027019e047469780d50f865a340389683033a112469c8d431a660e5c2a88d3b1a7e087c19c8477266501c60b68d3300e25a3406a8025019e047469780fd001e32c402f81ab058a34c469c83971a76087c19c880b013234d40bb9224835705b469980d5202e01c41c290b91a6a1be401280cf023a34bc072800f19620da40bb94b32a9609942a382ad1a86035c84a417782da34cc038838501aa1eb401280cf023a34bc1dc83f91a76087c44a416dac2201c60678025001e32c40388d33081a1bd40b64071804a033c08e8d2f00e234fc2ae8d45044213a42a88d43001e32c424680d501fa017c0bb81d508be29ac5cb89090355075654b8bb7125206ae152880a82ef0094067811d1a5e01c469f85511a8615746a280d501fa003c658805f0bfa3ea46a08073054e0aac52d407181aa1f0c01280cf023a34bc07e800f1962001423b84e7247a4b042288d491a8217f49908d3506661f1c1108071081105b606a87c3004a033c072800f196210342fe92930ab234fcb46920681ab0094067800f19620354699840d0dea05b46a185471fbe41c406a965c82db00940078cb1019e1c8c08e8d2f01fa05da06ac7d70e460094067811d1a5e03f40078cb101aa0b341628d471a6234e40b68d4302ef0674227416d804a03f4073800f196200140138551039234fc2f8847709ce143469e84cf115a36cc21785d9098d035601280cf023a34bc07e800f196205b46a185510a9a34fc6a2847709ce088403f80d503120ce469c90391a7505b6246819d00fd033e0b68d3f0aa2350c0078cb1035605b469f855d1a8a15446a1800f196234dc0678d330592009407e83a70fb613a428685132c32484c3628d3d1a8e35046a481370c320b8a0b6c16d0e461f0cb0b8d37019e34cc196800f196200941649017000a047c273844b002a0ab41c290e91a7105b60078cb11a6e033c69982c9004a03f4002802702da061c0c4885700fd05b60078cb11a6e033c69982c9004a03f41c2816d1a8a15346a1847b12cd05b6196800f19620b242799617047e188c00391590f05035601280fd001e32c402f847701a9033e0028027019e58440c340d5a226000411f40cf804a03940c080cf1a7e15642b09292819f06040c48d37004a03f4072800f1962033c391953f2c15033e0c081891a6e009407e80e5001e32c43e18d390aae4d0469882cf2a7e05dc0b640758bfa1142012c02508f2033c69f826d00ea13fc14e8d4480eb003c658802500ea34cc1648027019e34fc03682af1a7647ec69a80d50bfa40f480b872303a903561578d3b04da033c69f800f1962009403a8d33059211e406a8d2b045635142a48d43241612341d1807e81ab0abc69d80d5019e34fc03a8d33004a11e40078cb10aa215746a18d45204612347d483a7048e3502157c26d019e34fc114822d2bd509b606a80cf1a7e01b401280751a660cb40078cb1059211e4013826d1a6a028469e8041090604dc84e872b01361e6c6a084f901f60d2c8f18d4884db035401280751a660cb40078cb1059211e402f8099208e1c9c0eacd3d026f0104241962881ab13a46a2802500ea34cc1968479001e32c416480d5026e0a7c69d80cf1a7e01b427584e51a9235040519134826f156c06785491a7d0356b4380cf888e009403a8d33065a003c65882c908f2009cafb83a508ee139c6a4870d0bfa033c69a80a1069603ec0348d2b026e21a406a413784520abc69d40cf80ea34cc0078cb1004a0b2419684e708f211dc38685fd2bee352422383a504da033c69d8351026e0abc6959151013e028c6968d41044e108c6a2854d292a0e9c33a878b0fa60ba40ea84b0855f08ac8928d44826f01d4699809909ce003c6588477004a0cb4164847901ab017c88940cf80ea34cc136809909ce003c6588477004a0cb4164847900be444c273800f196211dc01280751a660cb416480cf055a1e0c80b872311fe001c8ac40cf845234ac0128479070a4b2a03ac02508f2003c658805f055e0ca41a78347069a352469a8d3b013213ac36280cf1a7e11dc1708d31105e03542fe86ad0d521c0c33b8d451a8256c403a40d5804a) (ReplayFast.packedGroup 6 0xe741cd932d071e54442a4845f289e055c028805902ba0bfc8d085730996047c4f391d506a653a44b5896f12da25944b4828f1071161e1098217025a0fe4a56859b0b3201ac341809f224a459c30c861106ea01b42c38157261d161ea90840f023d01b60ae930e80d70d44120821307ca01ac83481e7080a1be4963856f0c7a1a540368fe511f6234a036c58711ad01ae036806b04820d44281906903ce101437c8db48d53139c9064685843a092a341d24d226919de0cc8ff88cdb06648854665832e533a32bc3690bc63f14944464d8c365452321cd4d1c7118ae315864314f919265a28b3f087a2d02321ca790c5610dc536462ba62229e2311c95b0c4605140a4897a8c4726340a18b5a8c3f1a648f640d18af21fac3f787c30ee2112c06c80d10495184e279844b2b3215e22fbc7c50e4a112c06880788b4f3dec24e459d890e4af482d84288abf06647fc90012215156e0928748847f08fc27391768aaf084c02a82108a17016402b82148997367c7a1914f1a4d12c609893c0895f4324a4a83ce894b04b40f7449f825a08bc0f74491822a122602a80c488fb161486544798c7618dc34a863d1ec501c6038864908f2195c3268c9e88f3192465185e50c92190a227c03505f60c041a59128889319447b3442f808e04040fd920103b110ae029808e88270bcc192440d901e1e7c4a685ea88134f6c35283f90266491c1d9417d82fa0dcc9cf42d98cbe496c83a82d887ef10f42f443f58ba21ea21e1d47515610e9e3668532874b117c95d43a39f7a55f21b4c0330042057a1b1c363028a051c4f143639436050c5af4347933a313a069c0a309f648a205ec0d31b0e35b41838d78804f009c09683a9017a07cc1b983ad0dee0d1a05ec0270752081c105841b068202f400f802105761bdc1d6836501ee138426240bd804e081c20d820b06c60ea41a0836129a202f41b580e306d102f6051806b1ab61bdc15a948727a6109c2f9863105364eec1924027804e02f41d483870836046c1a390150dee00740f9837307590e1e117956c817b009c1d494d1070e43bc10b4027a9a20ea41d1836906c65344117946b004e07cc1b991b8804f028c1d4806b06c2085c29f8589004e46e422b8f7b017a51d21d1c3610df246e42b3837306ee0e5e11d8fe0870f08bc1b4c3690dee0eb41b2c37329810d8e1d494d106c60eb437b8365045e0da692386a51fc200c401982bb28e603e434684cc86cb53441d4841b0682491c15d86a5006200d47f080f7004a567c266436387520d841ba837306ee3f8407a823b0bee46ea1b0c6db0dc60eb21afd4730d190d3e9ef85c910350d1e92386a503e607c401880f505750cfe2ef87fc85ff332c66a42e38b0614ea170c4c30d150b065ed83db16090abe76d82ab870e391a153c3d916ad0a968e483210d2a22a214fcb9507b22c9a14ec3db166509b632b85ee848f0bcc34841fd89761a420eac0bd09bd06ae37086d9075505de274822d101505ce09694fe82db01448ab40d381a63b9c1858eac81a70c3c1848ea4819f043c8a940719822487490d8c24804f127c2c440258d6a1af427e8690801f027405e94be801b12d48be4005800a0e140b98d33004e34ac0068025001e3f9c69892b121e9003e002838502e634cc0138d2b001e32c40678d2f0322003406d802501fa34dc19580711a6a34fc7ac85fd0f0d001600780cf004a047c0b98d33001a009c6958025035634ec0028d35256234c413880d2800b06ac69d81731a6605b40138d2b001e32c40678d2f0322009407e800504f205dc69690bd007200fc6988317052906ae01281731a6605b40138d2b001e32c40678d2f0322003406d80d701fa0cf44a08d4900ee1c8c65a92dc82ef48c45d891e082e734e400683391a760cb484b416d801a05b4699832d06721aea0b6c0cf1a5e003406d800f196205cc69d832f1a6e0f0c0b64173801a036c0b940cf801a009408e8d37065e34ec1958d35066235241968d3301b6003c65880cf2cfa1c8a067c025023a34dc0388d3f001a0cbc69d832d1a6658f4b384071801a0cbc69d832b1a6a0cc46a4832d1a66581c7b5400d804e009407e800f196200342738d3f00e206ac27480cf1a8a34cc2a4829f2bc501c60bb8d37001e32c416480711a6506ae0078177023e0092038c1771a6e00340078cb100e245920bbc00d09ce34fc06c80271a56009407e80e701ca037c0078cb1023a13ac6978d49019e06446998d39080e34ec88f913d1a8e18647be40cf89ce34fc0078cb109d213ac6a28d490c5a11f2038c271004a039440182ba801b00340388d33019e05ceb0380271a56009407e80e5001e32c415f8fe91a620b3c1698d371a8e04743108d2f241a34fa067c00d004e34ac0078cb102e6033a038c00d001e32c40138d2b00e205ce69c8191200901c603880cf801a009c695802501fa003c65880cf1a6e05cc394872b2bc21dcc3cd8d2f06ba08741f1905882e7009407e800f02e5033eb1d800c80e300340078a92801b009c695802501fa003c658805f1a7608a40068d37023a34bc0c880711a660e1c0674071801a34dc0388d3b02db003c6588025004e34ac08e8d2f032208a407e805f2a4e34d4b308727154d0036038800f1962003416782c902ee34c41388d32801b009407e800f1962017c0138d2b1a7608a4006880b0e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ce1c281750eb61f342398450935f26bc0ba49098456479c4844d3181461b942168b668b2f165c27d949a92df3cf426b8d9c86cb0d941e78fe0903f1a2c40f46ad9cbe3c6473e8d930446011c0fd891289eb13d4228463589d60cc436286ac8ad31be42b48d050dc6337a0bcc2710c6a4cd402982bb01ca4054a4b8f0502f205ac1da841b1a664ae4077896e96bb1394269850d16ba02b2695cf5b0a7d33ae20f8cea99bf1ff49da463584e2014c80c8d2a82f309c431a8cdf1a624504138805300ce4cd415d8179053603ac8d495289a63337c31a8d31266a09c4a4b83b51a675344a944d3199be34aa675c06509ea410a66fc27119d64cd4782805319be41aca9a4cdf8c6a33ac99a8cdf010e456c6988245135534c631a8ceb00a609c466f829b28e61794782808722b603bc2348d31218e380c6d28e091c16383c70381110096107c2978513235a110a698ce1f022234c43de87db0a2638ba698ce291c4e38ac6d3804b083e53d266fc27119d6525c7828635215a337a675c05319d5207e9b38322889b1134082810f1a9511369f9850d0fb61f748208773089a207c71b8d4f22f238fa697c6e50a5714ac29480369a5b3c9c3628ef29a5709c48a04d239c76354c7008da91c96402c7214ceb84e24062321cd4d0c86135c6a8463580a64054072923f04e218d4312c61b0c4a54a231ac63501de33aa31ad52300a64054072923f04e218d414d4ceb80a64054072923f04e2189ca944ce7a30a376a40fce711cb6207c6c14c1d84e2307414d4ce389ca0372289c4eb0d8a144a4d7c4f5135d3386182906699bf06e420d4399835e0e64a91497b8ba625ec3894cd5a63617e21d3c7e5074d332e37e8849104a1e4c183867a975f1bac5d74cbd848e13f48d24cb580ae0a6a658c35319bd27961ee83d913c932b62f082f10d1932ae179832299530e2c6494ca795ca0f744e546358cce3072310c4fd0c6903be24b966d0c4200d407780e50575329644f8ca3a31a457a319cf8d0c65327e0509344985f025c862407389ca043c0399010929708e41e4894a8cf3134433c4c29a38a1a3a4c0c9811f1930462b88ae897db518c6b58b0e97d33d446cf8b0f145a029c61f4bd5844208ac7064bb380c2018c70c4bb18c661bd47ef40d581aa02325cbc067003a020407d82b7069a0f4c1be4b6780ce0144a6c4b639b5214bc71d49b987c20f7c4dc4acd85160a345664b4582a2083a553c5230acd25fe79595051da5257e1b1895f029225fa4e6c9fb07b6273254bc4eb271d2a4e07684c10b46169489a86df0d2529f607a80e306d529e67ce834880ef00f4083819700ed1dae04c832b208d1da63b5876894db22a485b92c094cf0bcc4834a658a42057a50fd4990a710a0e17885e1050527f6896943093f308ec0f849f78a36160c29c499d82321d0249dc93b03e208e48db4995a8ea00dc2f08f5693271bac32786fc931b1724379496389fa13124a0d3c7182a25020a1c963132a287c0a18b629317060c09e496f8df225ba4c0d4931a0925ee359917c92df15a41b0834d0db525ae59e89fd02922f524b0c0970b1e13bc9a344f189e2415a0a2c9612b0a05140a18b6092c3264c4b08149130125a608080ac92cf38b470885e71c4d2596370805a92b715d4615433986720cd475e494d8dba15a24a0d3cb145d24f69b283d907c227e249dc13903e5247e1f38fd082b72ba41ef8b4282a7054c0ad8036903f086c40f447d8dea11f2204c3770811199610d86648b3b01042ce490989e6114247fc21d2b8918e623a863891f7087482c48f3813255a246bc1092ab1234e27590c2908700c442148ad844a27da455c2c9246922a62768cbc9143134480e403f891e00fa44fc4e71141227608d93ea82db06ec0b6478181461e0217ac5dd05e9225607f953a9117068ca9248898076395a434c5832ac1217627e891e831f063ca7d4859876a41ea248c20d0921127e103849e83eb08dc0fa485780ce53aa42ac5232991210e00e948a90571754415483986ea5092059c0b309c120c697c94a0905f13e48e2854515623e64319482d80b23f5240fc10122a9206e8e381628693088caa7433f86125542034c069014209cc0958059006e0d247df823d233a0f1c19f90f8807f00fc169962890070f2c07180e5295a3a8c0968bb08fbf166c7c947d586961a1c8ce47cf8326444236dc6db26511f1e3e3847313151f1e691847f091a346a15fc34d057d1ebe1e693b928691ea60d585f88f3b124c94d47998f9a1cfa3cbc2b505051e569d683d08f27483c37e478fa9860c9a3c3c45f0dea146c2b147838ae242923bfc5c10de51dae3b58ca70d4232aa3b5c6990d3632923b4cca9195e1a5c65647579cfe38bc0c88d128eab0b0c18781031ab91d1637a85688e770ec40c347198442087c3844717a9921304a4447138d221c36345834b0d791b36730931a8d871744a0846bb8ad204aca2446b787c226ea357c64b23b51aae17c828280b70eb41d7834d00b51a0e7338e15032233b2329c2731f7d143e273850e8b33011c21f952b0155161e2df86cb24da1a321a8cdc91cca35b47098eb709a6249a035c3510482084c035840503ce4c7a265c6530ca230a21c7d3a917fa10e461742ff87b22992035c2410426085c09683f9295a01ac341809f0a061a540fb86f90b0e4494aaa916712a2) (ReplayFast.packedGroup 6 0x2320b3c06710b2106c08c808d0036119407d40bda5020354317862d01ae03bc971889d2a4e0c7c24280bd02f2059c20d90ad0a8205ba0b3c62f01aa2274316817901ae4a04a93831f0c4e03bc1a682b9003e00c413d808d112e038c08c8bb10ab210140e5868d0046059a0bcc1c10a8a55d420d416f9e323cac77a8de715f23c9206ac6270c5a035c07792e3037206fc0d781c52502035400f801d203e05bc37183b5113a549c15c80f50a76148c2aa91f90d1a0f3c7f0820f02f1150e1ec8adc8a7b001404a83c31bd637ec6d48dc109ee0cf40809034890b12149e38c151826198c5514485890a309432d8aae890b198460a865514e911366cb8e8b230a38ea1e1ce4b1d2a36848c28df8873332649d98c5282df05bca938391156105be0e280d5003e006c0d786270c5a1a340b784f91f56159455885bb2be62e5a0b7d28101ae07140df81b915620e4444e8217064a14f426f816f28620f7c5868c11073105be6b5816f073226f479f86b687330f844df416f9ad62af455c8f3f15750356033808d01be05bc0188527078603520b7c1c503720234077811b01c6039406f9281035e06fc06b8067006e09ec5588279063e0ad413d853b0c4e18b497185230aaa47e4346816f1ebe0f542028179863e136c5f6817907322fa405e8ca7161a1a6447643998732219c6ab8bc107ce52ac6b3417982f20e644338db71aae2f046ac83e7090a14bc5e44399928227320bccdfd09b6348c6fd8be91e8a3a5c6d18aa90246157a0b7c20f00463f8206bc05304e205e404680e5247e035c077914081b73d0c2358f4681af014c1388179011a039491f862504e2014c0bc80d5011a037c03380d70ade34e42b440d782f210ac0b780d7037206ec78e40d782de05e4940842b01ae366c0e28d8c81af05bc06d80d700a605e404680e5247e019c21580df04e2035460e861503120e1407e899d012a0e646de8e8f024613ac81682290c863a0a1ccc16f01b601840298179250209c406a842b011a035c0c4838501fa08741cc8df31bda13ac26b804719c2423a1ccc21d012a048c493902d09d625ba0b7c0db01ae014c0bc808d01ca48fc215827101aa30742fe8189070a03f47c2899d250211341cc854308d61cfc48487c90f963e6c403816f037206ec6c8416f8c7a17f40c48385000a048c422816f1ad208a436286350e1230922a1c39902f24a042158d95038a362a1ccc27102f2014c06a842b133a023407e80e5247e17f406b80db09ce307430a86f703120e1404a83990f3206ec0e2881f1b76048c816822904563a0474485432add207e273821d205a048c6f0479989ce06241c28e87043a40b40918def03723c5a1ccc73f07321f142f28731219e0c148af444d80a611340dd8f0b1ce6361477f821d012a11ac675444d83120e1414d85e5089a00146af8d810f322112226c4e7012a0e647378dd9043a544a1ccc4d7008e11ac20f873f2b1a110206dc1790856036c0e28f85133a106c033805302f20234072923f01be09c406a8c1d0c2a190a06dcd3900a605e413880d5133a10ac4d581b91c55035e0298179085609c406a83851f0a267494080d720ce0c1406d844d073247dc0d88f31065e3c1a226c44d066236747a48e8f230a06ec6f9444d9e0e39c46c181bb19cd036e0bc8053011a019c06f827101aa15bc06d816b0ad10e6672083311c45036e2b781791f0a035c029808d01ca48fc03380df04e2035460e861520ce4a0406d881f0732337c1cf8e41067a38c21ccc27100a605e406a808d01ca48fc37b899d085647dc841839b1a62072a06dc0df06e6337a06bd06701ae014c0bc808d01ca48fc215827101aa17f40c48385133a0e6422680db135e3a4c0dd8dc302463a343cc816e935f05e4940842b00a6023413880d5060a039491f85fd135e06e40dd8f26935f0e144d79185108a36643ccc7990eb526be0028df119461cfa06dc0db01ae0624699444d8732014c0bc808d01ca48fc215827101aa035c2fe8189070a113423989ae889b0e64033805302f20234072923f0856037c13880d5183a0c1430a83851f0a2674940864306620cf46bf8e6d1df646140dd8dd6873305e42158f8507320cf4198844d1a6a47dc0d88efa9a6b014c0bc808d01ca48fc03380df04e2035460e86151f0a3884321c39b19bd11361cc8331067a014c0bc808d01ca48fc21580df04e2035460e8d35060a036c30a86f70bfa06247c2899d250215bc69b8e2121060e6c23981cb16ce34c420e881f0c860f2c2264d3786620cf406b8179085606247c2899d250247dc0d18d7f1cda375c0218cda873305e47c28d371c4a0e6477b4d3782f210ac18280db065e34ec69b91f707323c4269bcd3700a605e404680e5247e10ac13880d5183a185437b80fd133a4a046aa8e3508e6420c1cd81cb1a62391432193f322f238f269dc1b1038a38ba69bce4923ee3cd269ac30500a605e4215827101aa0e147c2899d250234d469e8d371a760e640d88f269a7b34f419b83311cd235cc77291850376373a69ecd3d06563bbc6bd8e6b037646146e94d3d9e16362473a81bb230a377a69dc1791f0a34dc69d4d3580a605e404680e5247e09c406a85fd085606247c28d351a6e34e469dce1d0656389269cc05302f209c406a8181085534de0bc8f85067a0cdc1988e1b23ee3b8269ac0db01ae)) (q (ReplayFast.packedGroup 6 0x15a23cac7950765236e51783e116fd216609583ae9097321432f8a94871f12141c746498a4a2e5a265c02313750e3e1c7815a889b0f942c3438f871e281c2658c05194e213c1c7844d00ba18b650283e116e91136602838f0996329c427871b198a1134316893b05e647a447188bb0d2a1ac4359913327562a8c25c8353079e1ebc1e9462d998a0bcc602838f0996329c427871b0c5a238c45d82a50d2a4eac7b3890d06a60f942d48cab079e0f4c9ec805706f20dec071852b03dd18b666284cb180a329c1c7893b089b213c38d8849101e1a6c9a98cb127550e3e2658ca7109e1c6c4248825108e30143748cc511b60e3c226890b0c5a30842e19405197e2fcc5a4836f0dae145c29f815902ba055432486f5172e280c2318abb094e212c8cb81e7097a0b741e983c3154519269cd86788c5b1ba442c8c1b1692170486a8a728c5715bc896444d998a132c6028ca7109e0e3c22688590a3601745ba8a71051a5034367444d871e33142658c050cd2329c427871b11b6113498986b51e563f3c1db444d994e0bcca268fcf01220edc6888ee90132301c08588471ec2213c40e8849101e4e8c34d85c126a611349ba84e90de601341f783ed21390e3e2658ca710923014662862b17fa4ecc5fe8825101e47041c784dd0182129c3168c1b10b2308492e9197050a4fe2316d02723320a142098c208c57132c653884f1092203c6028cc50c5632fc316885900ba23b2316cc1314d218b45fc462b998a132c6028ca71092213c38d880f0c5621644ea8cbf0c9127565a08a6927422fea324c80f23824c445f893a10c9123761db8f2490b322ec504462b901e1ba45cc835310b2275465f88dd0c5a18aa5ccd3ab0d36237242cc2f32006233c142902710b1237665f885997f221645f748db87722e7446d88dd17324eac576cf67121a0cbc088917a94ef2a8c4cc4a0985e6238ca2686b10d662a8ca2980fa8997305c2658b4d184e2e7c6538849101e29dc60f86ed07c228245768bff19be309c367925d027e308c29f86e319c12bb666f83df15da485c21e8cbf17e929de2e0925714ed33862ec88969737062c9174b998d2a1a6c34c8b9911c62e6a66fc28d14ed33760608212998b2f2c1ec8b4280bb1a6402e48b1827e22c2265cc170996309a653c6fd20de1bb45cf4ca38d621acc07d4c9f8d624a5c27c917c984b0c8c7ca8cb4940f281c1f08b48983b203441091ec9833146c5cb48bf850a22fa60ac1df15b9196e32d84d309a2362a32dcf1509ae363a10ac65b04292ae66c9803b01fe434a4eac87d1ede30624ddc9bb07c20f8c55c49bb93aa0f7c4dd462d8c8a18b48e7828d0c91304e53593990c5a301a00cc0191a552fb600c8c9e817b006405e4569803215a25f4c0191a5d2f2600c8cde932b00644ca482d803220b20a9c01902a52a4e00c8a928e2f006438b47af80321eba036c01900d9034e00c80d2896300642584bb180324c1a5cbc0192761003e00c800e971f0064ad44b6f8032521a5b3c01923512cbe00c8cdc95f300649c949998032266256ec01929d12b6600c948c95870064a5f425b8032096a55dc0192881215600c885495530064a274aa3803244da53ac01928e9280e00c943493bb0064a1d49cd80322e3a4e5c0192169271600c922a937b00648fd49af8032463a4d5c0191c6525be00c913481f7006407d4037803200da4a6c0191eb52506412881892772d1c1f08a0290b3194442c49278da20fda484d40126d522c606084dd042a129ca14489d8bb25382433c86707b60f6455c486795b20f7c597486581820c9202ec71b00ba1b2242cd401274d21161799417048d20c693f853e8197032c02b8298905f22c4a224807900e0f2ca8b481f8a064372403c4bb03fa1a3c2ec91248f9746c438f86df097607f48ae85a28a5700642958cf7006d1e6631486e48e130dec0af4629803218a235bc72329091ab60f18b448cc300649a591af05de14aa32dd4c5042d190e1e581f08c7f107c21f46398dc6253231bc415128918d620583b28c5f0aa43258b6e858b227c31384250a61094e6e58cc5058a371a126c253019a0932316c64525a1189e273844a8c4b19ac4a24565819a01e229ec2cf19e511362e0863f0bd10f0e12f9450875b0be41ea43a1938a2774561435193960f84564434d8dca0f34aa5431f8dc21b74371863710ca56f213dc68b0d220d2caa5417da62e18e4692416f8bae09c42fa416780a20232077d40f284d035636086c71e1502f604f937280cf03540c486270c5e18b406b80ef25c64a0405e82b5056e059c08d836b011a0c1400d801d00a212140b781b10382019c07b84f909fe05f41fc821703da1ab4691417d875a0dcc34594e480cf07040d88305070a062403394e90a9208640be83ff048614f41e1844d09d2085c49d858b04f6457c4188d5284f71cbc3ff85b082df0354033846529d2060412c81ca82cf02f415b83852502035431680d701de4b8c0338167074205bc08c90ad0466023400d848501f6138c27f8f2b1dea364c6f38e2d04f63ca41988095024608ac82b416f817a0ad4313862f02de02f40b3928101aa03bc06b83a1039618b41cd83850c4e0c7c1a68ef51b26379c7168e7d061e46121a6c82f06a10c7e971848484f704140888d7c82cf02f415b80d502cd05e66c982011cf905be0288b6701be) (q (ReplayFast.packedGroup 6 0x357615e8ccf02dd356676d8eb929760b0c8848f0894f72a5453d8a8727c624226a2c3590f2533fe62a843d187930c66a28cfe943b142450540a795f630c40538a1c9943356465080048bdb10f42f64cd7ab460154209444f8c52113c01b42e18d1e028431482e1006d140e281871285470a8c66b498381ea0bf44c14b9f8dfe2e7c37e4215817608522d2c4610e2514a60f385290986169223ac475272e4e7269dc6e31a75113e2278d5298d3039407386bc98cb53540e0821689173014ac38c8688eb31a49c18c6481b7036c245847f08e63cea06dc0db090211d479b4455884e11543894d5b9eaa30326abc61b0d191a4e27c86929aab56d45e44d5389721a424d1c57513452156260916e897b078425e88549aa3344473e81911c59353e4cb86fe9a9b1b743718567092615b26a5c559075d347e33984851a3d10de62684371869352621c843b1855351e25c91209a8722ec59444779e9611dc6944d1f8b1215cc7924d178d6a309c7954d158ce6350a247cd1f0916123a661ccc30906345a661cd1508ee3cb2594c5d90c9111c65948cb308e235640028cc303f636c2324d3910c9200da6a2c48308ee3bf2661cdbb08e236f2660ccc10586330a68fc48f08fe123468f4d3389b247140be4757984e1d5a247c48f0902120c69342af9e660abca484d1788d6345a667d5270c9a241a25ec4bd01f53336666848308d6333a613cc271a65350e6858cc4832b3b3c0ca8e149a6b4bb469a45ff8bfe18043018f208bff3b2c2ff8ed49a833c6426b8d929a3b00943464d01823a537a672c34b05f51a3e346868f014618a2247cf43091e347229ec53d259a33941648eaa8a7b3b0c29e8e9e86173a6c6b7830b1d7933be6808cee99e3039407a8262960f0c5c5834cef99de11ac6784d01890611dc76b4cbb807a00ec0024cb9997211ac65d4cff99fe11ac6804c27a62a309a436c10704a105f6436817c9a17350424784811a15350668884831e3134fea3e8d3c921f243c96b40d581aa3d4c3628f089a7b344423b8f1e9a771b842184d359a6a3c5a613d39b184d243e789890e9a730d1435c4d379e423b543018f2a9a6b343c2388f1c9a674dfc61144cd902e1bf200cc92f285e147c27080570032568406180e7099a13625b7d1ef17622dba698c6eb0dd232422f4c80f0fca17a43688534924f249ca814d2f925e56841498018916322c47e64d2ba50233b2658c5c319624972609c667182534962e486a10de5348e09f85409a37174444b4cf78b125122591c667164533ce42181e71ec933ae49785f9132305740aa8b6692bf2d5c4848b4e86c7257c1b1899099630a144324b9b821e2e6a2bbc577196126062e889808aab1bd42aa4661a4e21982289c1110a250cfe07f833e8b6b13a42da4c21821e308219ac10f06691aa608386a88e3b199c38e43a58cce0e92321c2390c85210e019884280db14dc0364ce787963f0a3aac32d0ea9337e272945c869f1a841a74cb580c2529254bc331152d32c62b78ec48e2f148c38b423f88ee08fa2adc19b0ab5329e0869664819f088406745b5844216d2610c4e72a310cd6110824e84df0cd4137474983361d221ddc64f077530466088b0c971f50e45c74999a8722662432c8652886137260fd21916e9306e78c846b1e3d30466088af2982f118ca5e4b35a0de01744274b3188c618ea2a1d0db0a462e5a1edc543157a0f6c598454387be150a572c02315ca2cd2160c0230581304e1d28db90e392ade18e91d88f0f16043c349d3a8ae1b924dacab713a626d25ffcac117fb0f8c4ed49d387b6274a4e8c3e127b926de1f089d1136d2fe61f089ea9647117ca6385d11e720e92079c94d01e6057c00c4a3983d228e42d186e31aed28e60f485a49353117c2c28bf90dc605fc6bb933c934f28e44d383df135128e61f083e314711aee7e786ba95cf41845734acf959e0f6c1ec8ab4959f2b3c1ef8b228d771bd422f85810a361aeca094bf98dea117c8664b3980b200da570c57514252ade1f183dd156d0e9637a83a493a30f7c4e84abb95760c824efcae113bd2cd656483db167121b643684750902346a171c15305c50d461a88b3507c6278a528ca4107be29425fad4d5042d0d0692383408943128495d4161a8be05825f9c05700b2085a5f8c25b042d2fbe01b8b670ff92e7e1a3864717392cd61ef835093bf2b141ed83e3166a008c4ef4ae187be0f641f08ae10046271a5ced58318a52b961ef83d906a2008c57246d58dfe21243f2879f0daa0e0a556d1cb155a1c1a425c84b17172e2c32f864f19190bfe17f8a54971300cc0108b8886830d0415d484ba85a212a539ca730c7a534c44685f30dbe1b644ea4b998ba651aa1afd24706bd2e26446863d16fb2d9c2f94b1b96360f7c5c44b4183060eca588c2bb03550d061a0832095774f641914a738c7a17ea538c1cd133a072a4c0c5d51301128606b84a094d30a041904a4b8cb2193c5888b7c83c3148c0f0496d868e193c32095d112d928ee52583d907be28ea525ca4b07b628e252cc3d914b10e8e1b983f900464f6c35293ad074528be28e86e4941325345b7440380aa0c9a200c401080603ea503c3ab075e10048a84a05817e1382318c321196a0c8a2aac6df0aaa18c24eac82d0a7d26ee1ec8bda92770dcc1fc93af27b5212e425890b8cb2194454d45698306) (ReplayFast.packedGroup 6 0x8c573443784ba25140e289b8809b06ac4d3804d267219ac21b8313876e347c78c8f251d66279ca6a84951b263c7c1898ca4886f06ac33593390556237c20a89e6809b06ac4d3866b11c201341db8d6304fb549c15e951504fa1a32026c1ab0cd6269c0fb818904ba10dc2c28f091d723d0c74895cf061a013438c8d27122653546cf44378356269c470838f146210dc42a4a3184ba19ac51889650a4647142a4859e946319ac4dc80db2a4e545461442ab9e4a3ae476d94bb080e2b540d782ab1e6526e679294bb1ab22fd24d3d381134e2ffcabf82fe93232b348e78c40931f28c41f08b82886f352421b4973ab5a2c824b2c17d038a306a4acc3df160924f652183df14a521564cb86fb1092203c3f2885525a24704497d40716b52156580907d15e9152e0c1805a8a7b04145ae42ff87c228920d5d2e107ea06aa14fc6df132214fa0d5c1ab081e0a642a5829f03560fe429e41ab85fe0a7c20a81aa85ff0bfc2a5832124ce0c9c05d8299248e0a7c49785f90df21b845a08854925f0bbca548ac28a970bfc14c88e085ff0bfc207854a8d031b7c4b2454b853e0bfc1fc829914b214f64c7832085ff4b841fa829f05fe06ac20a82ffa5c20bfc1fa829f0a9614f449e454b85fe0a644da8327064217e436f86d913620394244892e8a7b0fd41b993db0d0216048e393ad1eda0eca1a3c6a527b6491c4dc42ffa5c20fd429e8973068e256414c829f173a0bfc49e83dd07c22cdc53083bb16790bfe14c829f05fe10546988b9f109220945ce834706420b742a58a6292e7297414f453da5c20fd414f853d082a4d7c49ec6a5248e1ea637c933e8f2b08c4131453d90960a7c14c87a914be0c8492382dd0e02298c42488250fca14f437c85f90dbe16fc37083b30a9a19fc253859f0f2a25cc49e4a6396ea0f845134a5f8e02212441289b50d4a0d444e482dd0a96277a29eca5f064e0c848b992470a7a2d7a52fc84b0e0221244128299053e26d435282dd0bf216fc1a889c90a96557c64847a9a5c20fd414f87a926bd29761da818129a217e23d4c3b50d4a491c3d4498f8bf2175ca4f497392e6263a52cc3f9136928ee5b48b74946f517c66a49b9a75a0ea20d5c5f90bf6546c0d549b5937226d23cbc3750f2d255632480370dc6118c2b648e18046182246fc1bb18c91abe1fc949e8cf706040e5434f84ae3fd217fc3b512a90a7e357829f0cf60d3a14fc2ff053e0bfc14c834f10962eec46f8bc1177e0fd43748bb70d361e4c1a9832117720b745d748df85fe0a64357834f16a22eec1dc884b0e02212442388251ec22ee45df87fb253a4df434c8353065e08b48d3832107e2044427482dd0f6219f406e88df095223821a7c29905fe1abc0118ace85ff0d3c51b82ff14b20fd451d4a3794ba1abc1a78a370532212c37686fd108e3d842fc92e107ea1b842eb85d5278a297c1a98327064202ec16e8ac307ca2a645568baf1555297e3c98a990ff61a5c5554a5d869e2a6a52cca5907b2293a52cca5f0a12297251dca6314c24b6452c4a378d5e0a64011834f14751826a538a36869f1abc14c834f157e182433dd25519d518261ef802328d90e661ec8be0869f2afc1b786ed17260a641a7925b109217e42df85d107321bb46af8c7687330a645c98b87069e212c1cc83f518c230aa1ccc6ed24b6212441284750f260d4c6288321102e0b746168f7318910d3e14c8b930cf62afc1b786ed109630ec1cc83f50c12318c6258c5f09520aa41a78c9a8c13324c6388609191919ee5c385f90ba216fc5fc884b0dda1bec427881d1092209414c8c7d0cf611d416e93d70f2531f642586ed0df6212455f836f0bf216fc42085d117260a645fc851918ef31bc40b8c6c98c314245fb4bf985322afc5c9884b0dda1bec424836f0bf216fc2e8884110961bb437d884f103a2fe428c8c5297f331f463d8d2518ed2e4e5c386af24aa0a644218b510bf221562eb8b67017653920f0c1e1270a215438b8add05da0c825c3cabf294e1abc14c802296d30f7c8394abf969e0a645ba8abf115e239c5b44abf90961bb455f86fc96a3079ca8785f8946f0a7456049d985523182357c6af13b21abc51b8b2b87c22dda55fc84f103a4b841fa8b86946f1bb43578299109628d44d986fd109e207496f8a339466349451b46af957e1abc1f08b26957f27a4357cb5f157e0a6442586ed0dfa0f84427881d25be289c3578a24957f0a645ba8b5f102e2afc1fa8b72957f4b7c5a3850916a127665fc8b2a87c72afc1f189d8970f2e1c6928b9296d32ddc40b8b7296bf275c52749f582360c9a4ebc3e1135927465af8fcd16d5263e5ba8baf0c462d6c7e68b6892e70f641f0898f175e27d24aac9550aea255e4e889d692ab255c1f083df12a9255e4b983e312ad35e66b98d7793860f7c4ed4d7387c60f845604c5d8dea2be25d3c6191ef646ca545c1b30ad919ee23a867b174e31743798a8a95af205c56b4681a48e1a026b8c57120f934262ba890898b734247584afd98c2316c547933b15f90aee13e8b6701d60aea305c61b0c1535b602b80c29ad7157424e4d69896a03ea18ac3590629307660e925c9acf2f7440b8bde956f015c55b4d61989e242461b4d5f8a322102570c57513092566570895891a312a44684941aa4e4722468c8d112821aba40bd55d102e1aba00cd1bf0031)))) (q (q (ReplayFast.packedGroup 6 0x196437483e1183d19663288027050a0f8483790271092203c2f7843d08722d5c1c7887d16e5194651686e9004e0a14328884b1ee2170c5134651911e194432c89b2911f009c14286e920de3dc4424884f108e1b4c407879f0e363d842f7843d0872276c1c1813f111e504c1c7488f87be16fc4df89f105e646942c3869514360f949d583cf06a609d4318487d99c2504c13a8dfe90ab0de43554821887a14d2403c69b0c891e5e837884f103a170443e846b25e91dfe51183e116e10ace15994208cf3212441286788c8b19143bf44bd805e12f2355c5e10d5517762ee87969007177c6a9406d82aa01b2250c66709411f2e9328bf08f5f089c4b047a1821e39423c3c42119bd19fe57283508a5749c429545e9900e1f2a290c0f912f510de0738a92885f200c3214399813e1eba10ac21b085d07a616e8f72804f212c013404d83d20f4a013c399009a08540138521086e2a7c2e2c28d192e170c92e8f71101a1bb44108bbf2b2e1a9416e946f0cfd148610a81ab1911013610a8027009a0e64209843787b22f921ccc215004e0a961f08a2c842b009c0d58437042a26ec8378849101e0e641ec8a6127422f7a10ac027086e171402685e90f0e41bc427871b10920e641ec9255101e2984146840d270e04fc15291bf0a7e0bc4290821512991e1e21b80270b8a1deca2a45c5886e009c0d589ba886f17a48378849101e009c02683050356104c3d08787086e41bc42488250dd217148378849101e2a6414685ef081a10e409f9413181117162e1940521aa171454d4787986a41bc4238f611906321494e8509152a16a460283bb0f0e32023d0c04d0bd2104c01383050f4220be8378849101e1a7c21bc437051a20a692e8c388d3f41bc424880f07361a7a3d0c1ab186a06ac2098c83190a1e84abc87fa8f4341bc4238f61109220943748c83190a472c34c867d07ca3dcc253882f18d5104e8018413270a027405d8625154632f4370862903c646d23bdd06f10920e6ca40469f98a24fd454345e9a6be009c02685e90d3e0f843bd82f32b46335c00e8021237e1bec37093cd236917a62f480268ef70e845af83e120de212440793a1144d1bee1238cbd09891a7e837884f0e36212440783e1135a0a3492e90270bde1bec21e8a11141e1a7c50646fb9432286c50b869f85e60a922f4c1ab07c2288a21bd06f108e3d843748a8114fe224444791cb0ff65074a1b43a18dd226cc9c68a348737203c1d042e1851a539a013cb7b0356475421b802716ea2d3c8378849101e1bea013cb4f009a10dc34f906f109e1c6c0d585e924aa0e6c1a98367082a103c312877b004e1a543648b76804f103c3128419082a0d9c656802706321a348e48b10804f2e341098217025a057431482e10d1607d4013477b96ee215434a869b149e2ccc59388af195a2dcc1f382b90bb21bd47b48f0f092e316a312c2f3108a0f4ca7e84fd18290e6e92a938520060c8419382ed05e202ec3bd8b7707361a54284890d1686293c2d487870c490e6e4a68a4f0c4a17f42ec8a090dee45f43d086e5097e0e441cd80fb04ae106a312d2470cd618946b183b521dd189692386248ef7549c5bb88550d2a1a6c3d045e98d3e41bc42486e90356171c414877b16ae0ed412e843d121217a42b7813f0cf520a68378849101e20a442a8695195a249c83887a0924f0c84a9387a090ab3d9c59983e7164d20a62e083f716ad1e865b985d92af51dee5ab8d0912f11a7e83788490d3e2d3c4078b750df71e842e188250b8a2dda34fd35f0b8f400c1a982f320de213c38d86e916ee1e4c152869b16e5171634c8678886f06ac5b8404d809a155a159c3df07c2273a155c43d28e22422026c2ab086e01341ef8a3f109641bc424828d1d3a1032026c4370a5a0134425906f109e1e14424880f0dd20aac1c281ab15821bec526828b24e64cec7b885c50b8e2d4c1ac8bad0d3e41e416d82b309060104964877a8df7293c425906f1092203c374828b267620a47b885bf225e212c5a38b490ce61bdc1ac8bad1f4a41e221bc84b086d1aee5ab843d169d0aae0d59380809b06ac02682ab07be4752155c2ab0ca2512a155ca410cbe2c4a026c2ab0aae06ac02686fb10aa0f7c5a7938120de212440783df10522d0c35d8bfc90ab2bbc0d586fb10aa4e0246fc28d1591215683788490f3e203c0778ac115a617bc9e18439027e15042c08ae88df710dc2abd2ef161d10de0d593810aae0f7c5a783df20de2124407843716ad155e0d5906f1092203c5798aef086f10f407785ee874310f449343138dfa0f7c9ac430d887a17ba026c1ab15420134155ca3f07be293a026c1ab05560134837884f103a06ac1db938107420c34145831287430a34189c66b1d650c365628ab50efe1a6c564404d83560134155d279159a409c58d404d809a0c347e7906f109e2074424879f055626dc1ef828d07c24f0c87b89c68557203c1558ac5156a1dfc34d8350861b06ac7e783a085574cec9f4404d835601345258a510c8224f2026c9970356013490a938104fb03bc2f791cf16e63244837884907be10342978af6809b06ac4cb8a7b0356269c02686fb0cd609f499c8ae703ce0c4c12e82ab28b6155c8ec427d8356237c335827d076e3acc77a8acd061a2c5a13ec27d086e358a37dc9970df621244078afd10aa49e421e899091bf) (ReplayFast.packedGroup 6 0x253226dd28109b5194637c865088bb0ddc22e46ab80460aca2aac5230aa91a4e2e98d1c8aab174c2aa435f84e20d7a345c5d91eea355a337c66f011a279a32cc6b50ed23c321c7c4c3071e0aaa1a3caa10cd63ab2147c3f9068e1bdc49d428b8516237c522428b85160a3c52a43ff87fe06141d4463b8bb2328c07d86930c7519461bb94da8c8b4b3c663463f86d2147a1f5c3e907d6208a31bc5d908c612e4218462593ca2cec1f089fa8b8b09740ab4555897609ea295cd5b1931140e651868c896b563431f445d8a4e262a0e7c181039e059c0e54459a502138222ac18108be11f49df852306c24c7c2aa444f85de2e12141c717097a2b620a8c1510f9509e62ee837504f20a0a217c3f9267d0ff629c8a650a810f26a0f82a5097213621c7c5030d150e3625c80368387070c0de91d68557079429540b79346315a059c90b00ba0aac65f80b325b602dc02e820d09c20aaa05bc05d055602cc1c6924f0bca44bc05b838f085e44bc7e792db0792055431483fd19c2280c25c8c16885f0aac059805d016e44bc2f2838f0a363f3c1c6924f25b614e40aa844f07923f6427084d915ce082c25a83fd0dea0bd414080fb0d1e1a547b3890d07ca16a41218551076e243a1fec6691a650f267ec808a8737116422a438d82ba427a189c6730cd6117424e427d8f2e20b212bc625195502ce02e82ab197e02cc05bc05d004628ec05b884920de0c4c58740b78bca203c077925c8167017415585e50c1202cc12e926f016e104434f40b784ba0edc12f8257052e340422688132a2a19ac6b1841114b619448b440b38c12179414b82ab00ba02cc2ec869f081619ac38f40b3ab6a0174155860901660e3405b827d1fb2204a13ec5e5132e485413e438d82ae03d407b83fd03be1aec1e891a3071a277437191290d7a118c3a240b780ba0aac05981570c120e6c2f282970b8a204c05b8fc1042e1ab409f86370d2a19641a9864508360f9421783c91ece200c5248037159a1aac3268eb28c8b0d4c0dc811e8c6f44a4322868c8b8b0aac02e86090166055c40385c500ba0aac30480b302ae18dc403c0e5016e31a468e86ad2252191617c80368c6f1794335870100ba0aac05981570c120e6c22686952a2a18dc2f282970b0a03bc75c46378bca19ac14b838f011a18dc427881d10921f945438a5b08761912059c609055601742f283b70d76201c3358813016e3f04059821703c60592409cca30899201e14b871f81de3aca35dca7d07fa106a0abc157213d1a7e2f085df0dc20f3c007868909bd19663808849109e1f9438d93ab13a20f7c58545c5889a328c2e2841b2b3613622e2d59d1ef916fe4bb83df0b0f25e42ba8b56889b1a3434595011ad10e6e25d923b0e3e079c51c881e853b0f7c14e42ab804e0a14155856f089a0e6c32c86cb0dfa2124691840c873711342f283a1060a01741ec839b0b0e2f4441785c51509161e01382850cb2170c34f8c9687371134013828505560f642f28797074201741cd88a718762f4412e86cf027e4b0c37d85bf0bb2265c7b8439b889a009c14283d90bca0e8402e86590d961bf4424839b17a622442c38c568cb34db432c444d855615bc8968027050a4d6437e8849101e1aec2f742ab804e0a1438088491026103409f92db004e0a142f283a10e022124409840d027e0f6402e88bf0556492c2264797806a4e22226c7011092203c92e88471ec230fc5e8879718724bec179844d100d0aae40985e507420aac02e48bf804e0a1438088491026103402e88bf1312051c61548bf8bca0aac1d0477ba89a2a8a155c70110921f941558c570ef6161c3cb4813804e22fc5a782850bca204c897838e917f4d644af48a792b626222f5cae117a5161e83788471ec22124407839b122e229c628841305e60a14a2693530bd6161c62783e511c6514c65148a7a0de212441286e92a0d224661d839b18a5201e8378849101e1ba420982f329fa0a14a2683d326a6077c6518d608f2f30eca008c5283c30a140f042a5854a2b0a328d4af030e0dec1e843a1852e009a152c2f91331017642583a100ba0a922e3c3e113d90e865bd805da0de213c32887970742017459543a18f2e41bc328884f00ba171c1d089e28f2f171c5ba83e10b8e289a3c4c7b72021194683788471ec22124412880f0dd226d41dc86510f2e170c92e8351286e1fec8e5955f022208b413484e90f1234649d088a68f2f171c4e446518b8e41bc424880f0dd20f7c5ba85c324ba4ffc52a86e90d32332a2e3c6511af21e5c1f086e916ee4d7c2e388cb117e0bcc401888f234a280c34a80bf27aa50aa3cbc7971af241bc427881d0ca2276c9af89ad13d228a443f890905e6201c1468a1323d2289436788e326de26a465147979af2224432885e5071e23aca17892707c22ddc9af85c70f2e0bcc5b988030bb2223c37186dd06f62752493c5e5071e23ac484c9db135a28a41468e9d0d9d23ae837884912120f84a1888eb16ad24263f28a21142610ec50045e98976091c42286df0bd122467dd865087c70f8c1f089c107c5223e179919f197a47a4551464598da1914548487d8a3a48ec8d8869528d119462f286508cb33dc43768bbe887710ec6b846518cb219441f08a0a8cb32d3c328c65107c2475432883e10cb22dea409c43904da204c42793590df919663288027050a)) (q (ReplayFast.packedGroup 6 0x269a01fc32f06620cac7638ebd007e35bc7649305222a162c2c781f70c863962034c8ab111100fe75e83530a22044c08a8ced1cce26dc769825511ae00fc03b81890d063a6c6e6831b00d126de288863d1d92010426881370842228422082cf183926ce28880fd0a1a26a62688ec891173b4427480831ade044c08b81151d7e21bc6768e670a2203f4445819d134f1a0c4d1c5511d9d222e02f87db0fae1c9c067800100f121be28885132c323b54769861918d1020e76884e90a2203f404a80831c2a0184115880b10dd020e04a8ed109d2144407e80e701ca037c0418e6702324344676805f0076268c7668427111630bc0bb8e591d8e269c22b92a2934f04cc676803b1d7e144407e80df257e269c44a87250e62217622b885c934f04cc0c494af0df215442ac8ecf105a066c6e649a399da00ec02f8ebf012a13a428880fd01ca134c29e850d25460c1418487d7257e3af46178177244639641e58ec69117144407e886f8fae2056286845789ae3b22041ced104420254274851101fa020c40593470fae162c28684cf09a62052041c51101be017c676811b120a125c24a808701063b3c43788930332358ca0184570ac215646e68f950a96222a288c51113333b3c4c8c47f1d9121ae6e6897b1d991016202841a8a23144476984811d9120567bd8ecc8a23262c23480e70a22186476485510a9220548e28e151da2046c08981191d9a196c43580611d7e35bc73389890e5e1edc06788a1065619d48648ebc8a233b542888ec8880b038c07280df140629d4202451189d603f42418ced0236044c08c8ebf1ade399c36284d70a2226224c5cecb08d63b224c4c04526163a6c6e681bb1f5d260e2438ec892f707dc0fd8e59025a33624bcc7d51d7925162a68682849f33b444a86830aa2093c76548df8436092242ec0ad01560c240fb92311d79206e2a68e14902b33b4401c4831d911ea67338ced0d06065c87c8dcc82df05bc6dc47758eda0424128474584ba022a38ec5230e89188e1b181450c462ebc4ae469f94ea0ec2344d3c31771186ea5a8aba8733467c17994fd108a200c1e984fd1efa0e62303c2f329fa211427e8c691efa2aea26fd19f05e61b8468e44518e6a0f7c8c0413d8dbe1b8409e406b9f1e01aa226c96f013a01aa1a3c77120660d22144c0b10045093e89584511e36181c764418583f6364a058c1850d4a0be4058824f0ba61be41b987cb278a4f6c1fc8409085e0ecc3728417046e2fbc4a884df1ebd093e0c2884b0d4a0be41b980b10f9656549ed83f907720e143358297004e0a247598eb5082a105c1a38e65021a45fc3d987750df20ecc1278fbb2759093e75a8e65043e07dc1274289ab2a03ba0eacbf3052906169ed83f90d4a0be41b980b10f961be41d9861b275a061420485cf0c164f1420a841703aa1a243728f57179207242ac8bf30512085c84f869e8513548414c866b128a2a720eac6a505f20dcc05887cb0b9e182c20b93db07f21be41d9861b275a061420493c505121b947ab8bc9039215640ea869f1216113234fd0ef08990a269ed83f90d4a0be41b980b10f961be41d993ad2b2a174c34f8aa1051244bc295461b87f21a9417c837301621f2c37c83b30b9e5654acb89510a46174c3448aa10cd60a5c2cf854d0a72206c0a280ef1b91182e1fc87a88b9f0dcc1fc8ac681630dcc1fc8ac701610f8e013852a8163565405883e31306173c14b84d9004d173e37b85d90d4a0be41b993c527b60fe48d991450c3655f421793ad082e192426fcbf3283e009a058c98307c6176437b86a505f20dcc9e2959527b60fe48be86e50162127c305820b09be1c74a6182990512173c8ea471d82ba2532305c13b0dee4eb40f78163076640dc7f7853709be182c29540b1ab2a25e49ed83730bb20f8c8be86a505f24f140ef8ca304be085c0588bc8889b127429543e3894e260c2ec86f727b6074c1b995950dca145c226897910961c7442487f70b2a0f8a38ed06f0e02225c05b444da7b60dcc2ec86f70dca04ec35282f9278a2c8401b82f72b2a26241b5885d1306077c22680fb193e3d5c31e8f7b10ba205414b90872986014c38e8417121e15cc2c48d2d1815205601392df0513237c54e828912f60f7c58a8afb15e22054581497b96aa2d845b6881517010a264bd828928462b2a4c4c6a51306176437b82f906e64f6c1fc80e301ce1b94590949b1ebe003c27049838a461bdc1b985d90dc9237e46f8b7892f72a941448b1492f34a2ca0a488f920e46cc7bd95768c83174c9bd82f31a8e280c4474449850a009a1f5c641276e1a6c22483eb285525de32f8d4492c3212c3fd495f85262e3a4adc293052200da49eccbb00f102de05b8c9c92770964a3343d794060f5a03fc10700fd249e0878250922f0b2c557475584ce1d5416195929217085c109812d2a412426727827c8863118c2184521a242148491148eb8ba6239cace871291bf0f7c4bb48bf90961bf239fc4d71f061cfa453c4e509a24202287c46b0a1d22464c181ef283521661b4815f14ea2162279cecb09e63b42417c84b1ecd207e6f0846b1bc51d1622f81810e891a0636c86808bbb0bbc2ee48138d62241a403c525297a15b427d85bc8f97491ca4b83ce8e3f1b7c2ea854a8e2f44fc0e3454b8df229d42a580368d770a4c9704279852209e2356c6df26f6) (q (ReplayFast.packedGroup 6 0x4fcc88a419380023b44110809509d2144407e876d0eee1ffc3f085b30a1a1c0c2698ed523d63b3434383390106202c0328eca830f000476884e9007e03f40718117022a399c0b4841b026a08841ce81870b6206244048777049505a608a8e67022633b407e8e150d061a143b8872700d756247644003807e1b8436e86e301ca0c14184806a800300fc764800102d233b4ac487230e521cb43e187510f6e1dcc3f0889f1d9615242ae8ecf1c2a000c1a48ec71cb2562c11481391b9a064c733823f893e162c2cd93051d99064e87588a703ee4d54766416980023b2428880fd0236044c08c823f1d7e35bc7338ecb012a135c2a4855d1d9e3854030821d1a062a5c6e68ed500a205a4399873520661fbc3b983490af21a1472c852d03ee4d8a0b4c03f0dba44548af81f703f60c141848e591d7a339c0b4400180020464733823f1d9615242ae8ecf0326385211fcec9022635bc02384d7113e1f143e88731062100060c48ec9007e33b41278ecb09ce08fc09a854d22923b3c1ce8ee31d8e00046b7423f9d9233b41278ecb113e1f143988041083e08fc07380e301ca1a0c4d78d6f09ae190a127c5490aba0652035c34d1d79000e0358e67043a144407e883f000601ca035c03f0a22039c07180e5135e35bc44a87230ea201ac70a83491cb2097c4a5406b807e0e7409a82612291000628880fd0226045c08a8ced1d7e399c10f824f1d9e01cc000806a849f15241988eca80e706748558428807f00fc764406b833a017c10f8ca70ee900fe0358ecf00e633b401f8d6f022a399c0ce81171d7e093cac487290e5a1dcc3f0886f01b221b201fc07319da01ac767803f1d920d540ca8ee30aba3b2a1aacec908ae037c073803f01ca0d5473389c51d7e01cc676806b1d9e144444a92510e461cb4182830f06121edc3f08e9b1d7a42bc8ce8ed50cea1a1c4508ecc895f104476343559d9201cc676806b1d9e00ec28884290e5a1f843928731007e038c26b9115114e4c2c4354073807e144407e80e3022604646b78e671d92135c03981f7040207ec6e68e5912f61294766858b09ca1e249824073822635bc76484d700e63b2c0358ecf0232399c01f851101fa445439a87390ee61f8428680d91ff2064c2ae8e1480e701ac76780731d910c460898d6f0232399c9858dcd01fa038c05584af03ee07ec2c58215894a3962039c1191cce044c6b784d7100a3082035c03f01fa01cc76583551ade0c4408d8ebf1d92135c03584991da61b1c287406b82363afc288806b1daa1b14605406b80ca139c26b82151d8e01ac98f42158232399c08d8ebf012a144407e832f043e329c850872f0d8e2624769406b89ae107c27380650a22162c0358e590b3629b4766406b808e135c08c8e6702363afc28880fd03f6412410a8599065e0484092852d1d8e373403580512b6d0c461aa8d6f00e63b2c01f8ced098e144c76480df01ce039473389c51d7e144418888890c86188631087328c87037c07380e5138a3afc07e883506b2143e28787db0c43410444f43118e4a1cc418888348a270d5422b8d6e898f0cc467644af81fa038c98580ab115221aa1aac073007e044c08a8945049e3b22198c54d0d523852127c11319da3b2c28880fd008201e439181378f86227a039c549007f3b4401f8ecb00e604dc6b74077823233b401d811d1d7e01dc274851101fa115c28692a30fb24afc3988835060a0c244bc413789d2144407e80b90fb6205205cd041113e3b2203bced500ee3afc08d811d1cce019428880b9049e417c3ed87d7026e1ffc35385b4849f13a428880fd0d3a1cfc76441378a22410427a40b999da00ec7338221012a13a428880fd019e411c39190410852093c7674077812a0194274851101fa0cc436285130f421f643eb8e670e62202c0bb8c2f023208ac7638e5919da385401d813310b901ce01f8ecb00ca3b442888117022a3afc73380771d9a026c0398ed506621b143d040739d9a108c08a8e67022e3afc0898ced00ca3b4428886951d9213a402088a709a24a8c3ed87d900e64de416787bd0fa20cac2208c1d114101de08a8e670442045c75f806509d2144407e80770e461cb439387c30fc21dac05c850d0a263af420e84cf0c423b5203bc1151cce088408b8ebf00ca13a428880fd00ee1434b0c8513099e3b4c76a83551d7a1dac09b904101710d5631093210c2e2c8209bc41f1d9102e628881171d7e144c76a811319da20dc2fe8c6880ef0454733806509d214443ed87d7208201dc99880ce80ef045c75f811319da039c198832b1daa3af43438077098e00d420e83bf106e17f42574077822e3afc1958ebd06623b5408980b919d900fe76884e9111600fc766842700ee35bc089811719da3afc198832b10de3b5475e87db0c421c9c05cc0b90faa3b2495f813680ef3b4427483550e661ce439387e110de3afc08e811b00ee33b21aaced1111600fc766842701be0d54676811b02323afc733833106563b5475e86210d0e133c7d5804526163a6c6e6934f04e62ce21aac03f1d9a13a41aa8ebf023a190a1aac4270a220cc4195886f1daa3af43ed86210e4e133c44483551069190e274851101fa01dc39687e1102901de733803b00de144403b403f89d214444d987db0fb21c9c3de87d10e6200fc75f8117023a046c6b78e6719da00ec03bc8950852) (ReplayFast.packedGroup 6 0xfc6768d6f1d7e01143de803f19da3afc6b78045008e01a405080a31d7a3b34184853c808b135c39987d30fb620d402288d3060a0c2474d8ed51d7a09cc3ea834b05fa3b3433a901c80d33afc67684d7008e02540c490410e4e222403492bf00f6373402c8083113e3b2c05685590aa24a92056c05f1c2a06540568a971daa1e7420e85250a9e11042f2827c815b08ac2a48ed08107373402f8033025604b470a81951cb2088c54b8ed50f3a227c765407b83360634767806f9c2a227c2a88eca807f35bc01f805300a23a6c6e6807b1da6179c03784d7008e020c0568ecb0f7a1254222852f1d9d01be0c4806e815b000c73381890e664454054c1f703fe0e1c72c408389ae011c20f844100ff04dc3dc407b831200040488499092e3b3c7718eca807f062403d4003831200040018ced007e38540c590a91b9901ee0009014807f000c6768189000200fc769807f1d92154424c8faf1d523b2c9508e9b1d7e35bc1878ca4807f00fc0018ced00f6000c676800100ff3b3c0cc80891b9901ee08782370aa215347658ec91da213cc237889f20821f6cb0c905f0a1a3afc36084d11daa1e04766403f800633b40c4803f1b9a06647678ec91cb237340fc854d00de11a424a84f3021e093c03bd0ef1add01be0008090807f000c67680010111000e122806f033a1a0c7678551000601bc122819d1d9e25140cb8dcd0d0604ac08381891d9601fc72c8077007e058c2968ec91136107c0af80551ade07ec035c4d70b3100fe11e81f701ea03a47688221020e01bc44d8ec91d8e39642798ecb0256017c2a3855300d635bc02a803f0f320a04668407780fe01bc122819d1d9e25142798ecb0006065c6e686830256041c0c480010f521be42a3947700ee35bc04e8055172e2d9c63f85811d92226c020912b0f9a1cb403d827d0cdd01de72c84f31d9607ec03b407f80de09140ce8ecf128a13cc0018ed10442065c6e686830256041c02f81890002027c11b94af0e76020c6b7809500fe07dc9d681ed2462162c2008ebd268e16c419b87f11daa1f7427e889b1d9a134c2864083813e4a141058173080212cc244407f9d9601de4018ec922561f143989114800701bc122819d1d9e25147688221032e3734341812b020e017c00086e30dba000c6b78095007601fc1ce837306ea3b1c76488030aa23b2c27980a900ee396404f81f522d645b40fb84bd010620b41858ca480ef3b44110810703f601da054c329208e41048954083812a0bec1df83051daa02a419e902880ff000c6b7806f048a067476789451da208840cb8dcd0d06041c0c487a921f652bc2a880f51cb23b2c27981fb113601de764806b9d8e00ec04a805f000244ac3e290410e62411c054832f060a0dac75f40038dc21b740378245033a3b3c4a28ed10442065c6e686830256041c02f818900aa000c11e82371cb2154403581610e12160444d8cc480d713cc76580971d8e03dc07a8055013a1b8437181f7007e09fc01b841d1136112c8209047065e0cf475f8ed506320bf434384310d7900fe7658ebd201a598400990411136112a001c055013a1b844a28683025606243d4839d06e60dd434f85511d8e4a140af8165083a3b2c2798e5900da025c44d844b208259848238ebd067a0efc76a400181be038c01f86dd0006399c03b8d6f022633b403581f7000206240cb87a91b9a015442c400180ee35bc0898ced022e3afc0008ed10006399c110851101fa02b475e808306364afc855807e815b088427492f711e5020e03b8d6f022633b402f81171d7e000476880031cce0884274803f0dc21b7437180fd01ca09fc17d834d078e396476380972a8501ae03b8d6f022633b404187710e4e01ac01f80771ade044c67681171d7e000476884e90006399c11080830ee623cc75e827f02d204d407180e50312065c3d48dcd06e6015417d80b502bd020e0008ed100060cd4733407780023b440018e6709d2144407e84570a1a1f743b9833500ee37340018e670106038c0fb81fb042901de0008ed10006399c274851101fa080412f400380023b4401f80e701c603944d7811d1ade3afc0568dcd00ee1d9405c83050612000c75e8e59044e09fc17d81ff024a441a05cc0770e66038c07280e7135e35bc8af8ec880ef02b46e680e301ca039c4d78d6f023233b40008ed10a2241043938895031a066c70a8ecf0aa23b2c9608076815b038c07280e7135e35bc08c8ced007600fc36e86e30a22037c09780b9015a09d4416841d05360a542f283051d92135c8af952b088102b607180e501ce26bc6b7811919da00ec08e8ebf0a2203f495f8e9b11120c3c392873108ae02b205cc11d1d7e038c07280e7135e35bc08c8ced0a22016495f8e9b1d922224187907f22bd020e000803f0dc6162c2d0818703ee000476884e9007e038c09c894b03da3b1c1e68373045a3af40418d6f0226045c08a8ced1d7e399c479877310da06243d44083807e061c0fb894b1d8e04e407181ed079a0ce475e80011da208b427480fd03263afc08d8ced00be020cb3080b91d95064e01f818703ee04e407181ed079a3af44a58ec706720004768822d01fa0c241888ced0232399c0c9820104a237340c480510e110c460008ed109d203f402f803b08ae423a03bc0771d99061e0c38d6f00023b44274851101fa097e764824f89ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2c7bd95f3099e10fc00a806f13f208245cd8e6680df19d419483b905ee0ba475e404580163b442cd84fb02c235bc05180730002348409981f5041201140e8837308020ec2022c1611ade002c7688d210412399c2cd81f5026613ec764823b0002028c07d8ecf009e0114267806f0fbe0bdc152896f0d1d01be23f80731b9a14bc025841d084e10fc765805d8f7a1f6c610404582c235bc767800b1da234841048e670b363b2423f80731b9a14bc001950d250e10740688eca801705846b78ecf00e63734001804500ba08247338221021e092c3b89033031e385411b8ec9021e000c110824b0eee1f843b887ef0e961db405184a700e63734000847f0cda417c004800b00de01ec067405d808a3b3c0398dcd1d9215042978a12808b05846b78079009e3b3c27480a300e63734001800103ee45cc2678ec9009614bc23f80450a1a1f6c82090330f7a1fbc9e7818f087e11142bf8ecb1c2a107402e84f922d6158453a8a06808b043c088804480f333b40858078808b011475f41678a5e11b4309413b884e13e47d0813b26aa2a9c0f7413b884e13e47d091c5014600c400e813b0272159c59495f282cb063c7ce93ce82c301cc6e6820500d505360398dcd040201aa03ccecf00e63734676803d0006123403c87290f763b24297857880df1ffc3e184e91d9a000c27c84fd1d963b5436084f50c0a1a6c313857d0d3a1bf42d78425185e3f22035c0731b9a010c00180011d92453c88a8ced0e6641043a5806f08fe12047678ed300d6456c0a683811d3501be764800300e637340098ecf00de0584765406f8c424452035c0731b9a048c0374013a22a1ccc3a581050a5e442c009806a82c3152476881370ea61cc488a8ec8826f01cc6e680030aa253ec70a413580e6373409182010086000ca7887531f363ffc228814c82630434124412f8d8e2aba095c4950382024208ed3d9004d02e6ac49093114d022604d84e509a2404a041c041085101ee19480fa80e701cc76440758f861d44225801302e101ce0418ecf00ea11a4001800100e63b44274807b1cce02e470a808919da56242ce872d03ee1f8409590808173088408784e9000602e42da85b10b16047472c812706921f3c3ad81f70fc204ac286411d800604b408e812b03de143411c87db196a3b1c81983ed02e904760fb820b049e35ba05cc10f00061fc440487dd0eee143408e868480f701cc76884e90006000405c8e1500f608ac72c8207093e08bc2c582630b6206d44008ced022b1c9cac4407b80e63b440418ecf01723854274807508d201ec0018227069204a43ad8f9b1d961fcc40487290afa16c4ac4858b0b1e33b476681b5092e3eac7699403228a25b205cc001034208c40448263017233b2039c0731cce42b40008075010601cc73381151c2a000c67695890e461d443db823f025d01ce0418075000201cc70a8115811235aa039c07301063b3c08791d280e70454095807500e633b40418ecf021e11a400187710eee410481987e126b6143428a8ecb09d6139424b8ed51d9a3b4c3638ebf0f0208ec097c3491cb1045610e800303ee3fe43b78731222a35bc10583471cb101ce10e80831d9e043c03a8469008201ca041c083036e06ec0d38e6719da385408a8ec8823b07dc0954115800656243948773043a249a041c001022a0474041412994f2227a08ec11d025104ae00084cf09ae12246b7412980f6058a08ec0031d92562439487731cce043c0fb914f1ade082c46f8e58822b3b2408a90ad19d9045603d81630173000c0fb820d229e35ba03acec9017201ec2c481bb19da01047c38e67020e069c70a856f027e000c03a80790e461c943a8871511fe20fc0098129022a179496a8443099e14cc3f488511eba14aa03ac0b900ea3b2205cc0b9022b19cc2428ed281733b3c03d943100f602e47648ecf19da121c020800307be0f84608884d2b4235bc970809d00aa0c7484384b11d7e3af4084832b00f21c8c39587c30f360d7412a86710bfa1bd408a9325105a118c76541178202092208ac12f0ba24e4203dc11519da01ec76789910a5a3b2400195890e521eec2bc4115a25e02e60008166815b227c02384d7096901ee2c0807a810742a4676407b8b063b2403a8003130d01d6000846b09063b2c0b68cec80d311ec85f8894807f058c0af81310a71000e01f818921de01a476580031cce00040c4807b04c608c470a822f1cb2025c1198ec704323e8c67884e700ca00fc676889b021606346e684910832133c75f8a97065e3b5482386bd208201d203dc0691d96139c032803f0006399c0fb820d0412373472c812500f633b444d810b031a066c70a8ecf0462020c764841f0a9a3b442088ec70896025c3e290410ec6411c48181d906523b542c789af09fa3b32041c2270a9a3b4203dd025007d01a601f818921de00fc0018e67031200040348dcd041a01540418f7900f6109c8e284f90dea098c11792390bb25532041c03f0006399c0348dcd041a06240008795007e000c73380691b9a216c182820d19da3b24020810b00be06240008e15032a3de42498ed11da613a41158263045e08cc72c8ec7012e020c75f8255065e4ff2041c97d0632279c19c8f7680f71364248406999da06340cd89a31c2900fe7648189000200fc2348483012233b201fc03f0006011620c8e66807f) (ReplayFast.packedGroup 6 0x12438782650012399c11a84ed0fa212b433a88a90b1611a4000806f1d8e08a41f983b9298a07c400e874480df0f2ca4f405d9c2a01cc6e680091cce000c02e405f80e637340048e6700061f247cd805dab1612ba027ce151d96002c76680731b9a000c676803d11364b043e487cd1f361cb42b294a0808b002c4d48ecc80133b24004814d1ade002c7668003017234aa004c009021e002c76684ef00e637340018469008a3b2c764804b0842134405c850d19da1f6c24a87bd12663b3a022c4691d92002c76684230012043c27784d10a1a1f6c820862680231354731400980163b342728ec9008a3b3c004898319da3b442368ecb009e35bc2ae81351c2900260398dcd1da2004476a800100ba3b1c087800900be0ce45f6823b1cb207e4092821f008a3b3c2af8ec880130114767800b1d9a01cc6e6806100123854764852f00ed017e02e8ec7043e002c766809b00064022008cec900ba3b1c19e821f008a3b3c0058ecd013601cc6e680030a5e017c676801100c2002470a806f1ade013c03bc4d100163b3421080731b9a012c001843f0f721efc3db874d0956053c2c581f703f24eb472c406f89aa3592008c00b1d9a026c0228ecf00ba3b1c10f833d00be33b40398dcd0022013c6b7810109aa563c39e404f88d24a02008c0451d9e0174763810f00163b3404d821f067a017c676842100e63734297804b0006411c39e91910e961ef4825876d087e133c26a8d6f009e45cca6a81f7060a04c48858ebf002248cc1638ebc80bf017c24381071fe2020a02ec14d1ade0114767810f1da2002c76680731b9a26640378ecb1d92134402e84d1126d01be000809d12de3b54120800b1d9a13fc07d89bd06863af475f86c50f0e3b22022ced10a9201bc022814d11364a046b740459da21524765800b1d9a01cc0228dcc80df1524765800b1d9a01cc6e68469008b153496080771c29002e0228e671d92002c0398dcd00de15242a68ecb1c2a139c235912b00ef3e74a78406f808a399c08780731b9a000c768822121ae01bc3b640459d92002c001806f0e46562467681c1008901be764800b0f861d4444f8ecb0a9204dc768404580ee002c0398dcd008a0704054806a808b029404a8ec9001601cc6e68003000233b407f806b03fe396402284f9084e15242a880bd1da238541948137024608ac7cd90310e5213dc8448ed50f3a3b4a022cced1d92002c0398dcd00063b2c44d893d0e461f0c3a8912b01b213cca50881a801705846b78079008a3b440058e591d9e01cc6e680031d9211fc297857900e6373409280030fda1fac7ff87512216063c0fc80c2808b01cc6e6800b1cb204940b08d6f1d9e000c000806f099e3b2402280c100f633b4ac4810b0e4a1d2438a81f9126e399c765823504c615740e6407b80de3b242678ecf00e6373403f807b1d95030e70a90ed1ccd01fe03781611ade011405f80c100e637347678ec90a5e012c23f8541099e002c72c81250006109c03f8e9b0186442c4ff874f092e1f0476985e70889030e7648ecf08fe133c04b80731b9a00040fc8e67046a098c0d48e1500c2088c061849726a24a6c75f8a971da9030e0398dcd1d363b3c764852f0a823b4c2fd85e71096316203fc06f02c235bc02280c100e637347678ec90a5e11fc2a084fb00163964000897d214e3afc76986c700fe07e4733823504c606a46058c670b7a148c23e8b8a80ff3afc0b08d6f00de3b4c3638045018201cc6e68ecf1d9214bc2a08a1a808b01cc2a08ec91b9a3b3c297804507b501be27d80731b9a002c72c812502c235bc767800300023b2403780c9018e53540fb802119da442c2ad84c50e8e03342c5911880df01cc6e68ec909f6002c72c81611ade3b3c0018001060a01bc010804f00ae13143d38ced1d36162c33a84870cca399c069832905da3af413482e5022a1e2a037cec90b2e13ec0398dcd0016396409281611ade3b3c0018001018a07dc88587470ec201fc733806f0992210ca87858b03b2033411182250e9238547638ced2246438203fc0731b9a3b3c0058e59024a086c2af406f8cea07dc72c80730002084406982ed1d7a44ec25740459d9e01cc6e6806f008a14bc764406f80e637340258ec8808b0ee40398dcd00163964001806f1cce01fc3b287270e963b2400080d3008a01cc6e6800b1cb204940b08d6f1d9e000c88581f70186562467640c38146013c3bc917305d612dc50183d480ff000406980450b160ee40398dcd0016396409281db044a0fec7634045877213ec0058e591d9e01cc6e6800300023b24025852f00de399c06980451f56132476584cf00f701fc49b406f824a07e490490e6808b19d40398dcd1d9e05846b78ec90a5e012c1dc800b1cb20494051800300020ca417b8ebd008a053c3a39063227601bc1738ec704ca09a4182896f1d36241c7e9404582c235bc00081f7008a0314010950c808b01cc6e6800b02c235bc17b8ebd1d9e3b2429780a30a8212e402286e1140652d402780bf00ae3afc74d92bf060e28f2022c2f707a9002e0b08d6f014600040058ed109f6166c11d80fb008a07dc9aa81f100620074019813901861f7c8cf82eb12de0d0c4728630808b3b3c0b08d6f00163b4427d859b1d9211fc0398dcd0a5e012c11d8001014603ec00180451c2a048c88587470e9e418c3e187c126b6)) (q (ReplayFast.packedGroup 6 0x2e7e38af318aa002c5438c2b000a2e8c5ab8c570dda1bf41ec884f17a60f8440e8a13005231446928c4f18a614244738bf680173f1c5798b57197e4dc2002cc551f8e2bcc002959529050016628884b070a244448a8c5318ae258434c890d105e08b419784e9022203743d882a707e1000601f83a50bf6000423483850ca2002402280150016212c5c48c8f0c06017c02e8a57009e35d465b8d8d2172012480b80370e4600e402c807d282600140a38a8c80bb002c01f8009074a212c64786030c02000412a82cd1a1a344c22d805c80bf00fc32885fb008a002c5c4895b0df209cc8a283011f6a4cfa027c03f0ca217ec0228001074a002c5c4895b1096291c0048c8f0c0618040278d0d19f2344c22d830919fa01768a28d38809f002c01f8009074a212c6478601070a11a40278eeb228a1ad2024c6f904ea352c7ca400b802a00fc0048385000211a468880490016364c0278ee8802b00fc2fd80450ca2015c5be400b80920004688803f074a17ec00483850bca11a48438d93228a3c6401d8889160e3a9c39187251dea3c8c80b8715065a0ac415680150882133c9e893210015012602480010df217ec02e827704ea3e54a3b855909450176022803f074a17ec02e82930e3e17ca02ec03f074a3c648a280490012000412a85fb052a50cc02c8d392826379c79584750a5e3c942a8800b13bd012601f86f929620eba022c03f00120e14000809f0142024c04e80a3111a364c6888ee91e46397c07f8333008a01247168f2b0446049c278404fa20a2222022c001007e0e9402280090142223477483331a2202746c980ff013e397c0518f2300c60124005855d0f5e3ca2024c0ed01d600fc1d286bc808b028c44695a501da028444c894904aa34e498c403f91ce17ec138800108d22a24923883b266a48fca3980eb01ea0114027839f030606045f7805700b20a4ca09803f1096295c5238a8d009225c2027c5fb266a1a042f940458be617ec99a8001247e03ac07a827128e620ec9238a8908d21b84a68871f236e060c02b80590526504c01f884b191e192c0228b91134a2c7c024c147000a37441848dd4807f364c6888f0f1dea3ba47958de724ee25d40fb833f109a22b4397819b1cbe1ffc79283650a9a162c2db8f28807b00f401f8d29059e3aea01fc2d505a233a201ecf0d1a0e0b4c75740018bf600f406b83a50002014c06b802d2492499ca9488d50dc23f6c9e28886800300040298b7c807b0004029901501be2df2015c02b006215a2005d5051a6d000601e817b006600c401582e30b0a035c0059145074a54a4682803f10961ad40c480011e563c947168f19067611d4275852f1bce06d40968e7d1cbe043ca76403f9cc21da435a80d7000200fc795831d1dee0b2c097403f991e13849e887690d6a196c7958a830c96311201ec0d7001645141d2805321de40547d8910101ca039c730832305ba1ae401e912f298600fc0248769028a37a201ec053202a039407386b92202035c87784950b02530c0b1803d0093212c3118de6807b323c3b48d368017002c2c2803d03060eda01ec00b0b0a3ec402990ef228a00cc01580d7076e1be453a803d0765002e019802b01ae014c00586f9030629d41d983b5228a43bc7d8803d80621abc1918e608017002c0bd83b68017149c01e85670b52126c22d90c7228a0484019802b0062035c1d2805308d21ad47308305076e54a40c482e3010e06e409e800b01f61f7c56e83290092212c5d9804f00ba11d44868edf151e27645d5405d80be2d8c02e8f010a5e377202fce8b0a5e370202ec10d043a41348e9404f9ea6391c7a68f431d223c2410e809b09a22a5a024c6b5191e1da402e804f0092035476e89171e15013e6ef8dab1b86013c6fa405d8ed21ad432c8f4f1c9a3a5c027c10d013608748ff4049808a14bc71e8ed91e063d047468061043a043416584e50d8e026c827404598ce192c546403d80621b64a94400b81d208ec09e80368013002c7668ec9000233b400180b880030004767803d00163b340398dcd00063b24025842108fe1344297843f0f7e1eec00484971da6212c2bf400980e63734764800b1d9a13440008ecf0a5e11fc00484db17cd002600080730a81000601e80091cce0004095403d931600f40048e6703ee01ac6b78045009e042c024404f80163b3476592c10f9a1cb401e80091cce07dc0358d6f008a01cc6e68003290a01268768cec807b002473380450462002c7668ecb084601cc6e6800300023e2c1318ced035a00f4767806908f635bc96085f70f921c5476487bb126e14bc267811d0af50116027804500e6373470a812300163b34765842309da01940048e670136017c960805d0ea61f4439888a9095a162c33a80491da2163c72c807703ee08246b780430156040c057870f1d7e0c1413282df27f63af203bc0091cce08bc23480731b9a07bc00e91f11d9e059476440499d96002c766842309da3854022805f08a601743a987d1095a19d402485fd0d690126765800b1d9a108c2768e15008a017c229805d0ea61f4425685c90cea22a43ac87b3258211a402780731b9a048c032809b00023b5445186a30c0a1a5c35087411d360124387826504d601dc72c82230b2221043d2807907ca1abc1c48bc480f33b1c1de83f280ef01940058ecd013601cc6e681230846) (q (ReplayFast.packedGroup 6 0x20b4201815e807b00f423b8a6a827b212c3804139889e008a06cc6f908be036209bc053093904d61fb86d1104104ce031953c8263149c4e9412f84a6330416782c91b8904ae1ef805c815b174c346869318d2186a020c12b25b601044a78d28808304ac28d85390a5a3d1426780411e961544726898703223a5c20b8f2a8083107c056889f1b461f1495087151a52010421f412b8b1215cc7a941298032287c02c83fc824f0f9c2d5412185de1a92061d5a5018502b623580ac823b19340b741158a3618da087c5d10575042e0588bc2821350bc697400d8d620032083c6f512a903fe545858881df11a469940db92ca036a074c62b0ae5038605883a281b312841fa40d580523012068c84b20dd033e02e80cd87b202ba062c3e100b902a62e4925880bb2ddc019c05d00662dca02ecb7900ba213c375934280bb2de401f8b2700662dcc02e80af149e0dc45bd405d96f200cc5b98647007e02cc5b88b270dda20740688b75018e299c0148695149e0aa44c986f3108e1b4c3d1838907ca0e64303403381a22dd45bc803f01662dc42e98b27018e232c527865f2aba211c7b080a90532091c65e864100ba1314473803281532dec05780b316e2031c593925f123e1a542d48cad26be32fc37a81ab111e0a4c155403f96f203445ba80c72b2a02bc0628b73019e2dc401f83dd0152276a062c84b018e17f437580c5019a2dc2068cb7901a22dc4063884b166a2dea068c0d1070a23144648a4f16f2212c06a83b90d4a0b745bd86990ff63d9c486906f06b60d5c116884907e220943d88ce30cf9035606a80cf018d03565bc8b73149e192c06880c70dd62ebc9f780cc81a3293c5bc80d516e22c9c40b8b7301b2199c5a180d116f22c9c37680c701aa2dc465f935f102e2dcc2e8937b01b2199caae88471ec2232c5bd80330d321c1c50183e5079e0bbc62e40d981aa2dc45bc8b27102e4bf45b940d581662de2064c40101c101163f287f70089031e5bc80c716e61bac5608b7b16ee1a6c32380c8818f03545278ac116e22dec37493ff16ea031c5b840d581aa212c5bd86e915822ddc14c88e71686293c6a286950a12241c5a79085283e2ffa06ac8e117fd00ce5bb8b43006603462848b4e80672dec3748b43149e198c37e88471ec221243f28b270bb610740108033006a17f446588c51192133c65f80d516ea258494e91cb0a0e0d5c1ad85a907de411c40590410fae523c37a80d108c61494034895508a652e42b18cf702fe42040e481b11a190356a6985db0c8244a466780af0c32185c9a440d18ade239c4fe40cf815e4d742e88b77197e2d3c28492751685033605786fd108e3d8442487e516ee0c1446588c511922dcc5bd93a326ea1a6c2d4822d07ca0fa43c983531046044427483bb208e2dd482085d305320a4414983dd13b632fc1e082ab169e14244578b991aaa17cc8978d4d077a256c005858703ea0e4c1cd82c51cb903266a28a4e818b2dcc057935d204e00fc65f85e501dd02a665f8ac105120a7201fcb79109623144648b4f16ee2dec374906f018a21245ba880f00fe031c057830507ba00fc4ed8b73019a03240548b64818b2ddc42580c50d322dea066cb4f16f244bc5a18439089209b2054c7e516f2212c005843b280210f4a658b430b0e04fc1da80a881932de4425906f10922ddc064800b26be03345a794010ade50c438e8586819b12ec26e40c9860a01fc057884b118a23245bd803f16e6176443e80c8807f212c2e0902707d6027434d82c3007d032628e85e51072009ca05829a818f2de403f8608818b170c33a86fd0cf20122061c05d053102f62e981fd210e23a2001cbe10002000c59940b980562f8a057cbe317c20004599802b00062f6a015c0b300032f8c000912f015500065f08b330156002c00080af0056051c0a4898513e602a612e85850cf500ae057800b109602ac6f380a9017215bc2f585750302073438b8da7010a125c12c825d1bc2378c01581ed025236b205cc00b166623dc1f0870113e6212430487e5074e3f3436a81e117ad02be005884b16660ed44c285eb028e1c0430480af26c10006005884b166604fc00083b502c617ac3808609015f21241d386d5050a32fc013400197c20004054c84b070a23c447a8bdf17ca258434c8aec800304fc5f08b3300020a645ed80a90d9d000637c813f17c22ccc05588f7050a01643678bdb0002174c5cc866706be481498d83ff0b0a06047ed86db1f6e0dd41c78a748007000c53040aba3a24d7c65f8bd1179614245f040a585020c92001c00317ba0f7c56f88e717960f844f98cbf0a122f42001cbe301662f6c5f0800317c6193c5ca82a90bfa1bb447888f52aba0f7c6b382991092213c4238adf050a1e7c3c287a305b24f0c16b8b1926c204241ab8cbf17a2029428481770d6d000e5ca82a90bfa06245f183b71ace357400140a9851a2982052cbe517ba2f8c9db8be0813b1a6c323942a810f04141274083899e009a03fc0b1016501f61c983b680f70164aa940799cbe061473e407781d603b435f40739fc64214997406b8bfe25fa034c9f70c7d017e1938321017e0bbc01b405d8ba6091c14882932b4e130c01b404f85d60fec1e9404996ea212ca0240458a3222c201fc6eb099a183200ac0bb0645002e0058c4d18aa0014059400b98aa2a1c005865f18a5) (ReplayFast.packedGroup 6 0x22f401480990c82230c28488e71181026e04a80771092022c1ec809b015e00a4498409b812621d404c888110ea024c32088e707c221e4284887681331ad404bc2f30c8202b204ac0771092022c3d58095012e02645ba88b911b2299c1e288bc812b0f644988a67015d022e412809b013219f449f4077909201dc4128099013619f445b83df11b101de03b9377116901de45983df127202cc42488cd110a174c3c8808b050a17e2015c849104a01dc8cd809f00ee01741ec802b127101de424809500ee0174066809f816224c203bc7f71272024c04b809b01322ebc03b892911b20f641ef8901116e0dcc35283f905de31e4356891907c246544418e851235025646683d911f202c44a18077128d022e04a8099062901de49c809b01324da40684071a4ba470c8cd406f8042177c60b838e80db32f4179877a80b70f7c06340598142028c07580ed1d3100be02d829a804b4b6c28d8539197e44bc295805d00b20094037806d07a20f94017406d909615bc38088490f3e04fc1b684490705016603781550a3600948d58058805f01b4425856f007a1c04424879f005e01c40598c8880e3055409f851b235644bc675829f0be60a14338838306da3062036c03d00de0094027912f0ade055428d91ab10c21a5402c802f00da33ac14f85f30ce24d0437a8b3080db00f48978fcf004a146c8d5806d016601c4602405993ba0164208924e80e30edc086406f804a44bc7e7851b235601b40aa803d00e201dc44b806f06fa1054ad08d1480ef2ec42e8926a80e344bc0128fcf0a3646ac036803d0ce233141db8d0a80df00f428d86f5112e0df413a8a6880db3e7c04581130425009696d820b02aa057404f803d0a36009437a8bb1112e01b41be8275014901b604f815d02aa2ec437a8fcf295e079c0ef8a0308c6201a012d2db1f9e44bc4a7806b004a4b6c1038fcf007a52bc897806d225e19c40358d0a80db1ad43ab898680d73f3c01e83b6804b3f3c01e83b725b6055404f815d0c52082c7e7803d295e146c03583230d220c943478367254e009437a8f95020d01ae96d8155013e05743148207225e00f483682f1083605bc18b83e280d33094190405b806a1784178816480b300dc5019570808327dc0208059016a3d5c32b92da807b1be401e851b1f2a010409e403d93ee44bc28d803d0a7d015637c818308ba01bc1d9403d807a015427083e2807b00f492a804100b202d437c851b02a63d5c02d80691fbe00dc2f1812d056e1854558848500d646e49568415064101ae1ca8c1b130e10446a84069807a1be402c83b31eae102c078405b80b23d5c01e80350bb6016c07886f900b201a202dc0591eae176c01a8340807b00f40c1815f140a0f8a01ec05b030649540208059016a146c29c815d0aa22dbc01e8071183601b201ec15300e205f435a8c27082a00f202dc673008301647ab912f00b601049704069868218d202dc1810b062602020c0591eae016c034804125b501a6934829e8083016c897842b00b23d5c2f8851b0d8602d437c914b082a102c1d986b5247e491c0728abb01de309c537804080b744bc37c80590a361b0c02d81831eae175c2ea80b50ce21aec2a5810f105624ac03b806a80b302fc37085f9225e17cc034863d050a01641b6851b0a7e03a409f852b0e0221243cf838300b901a689786e1017e17cc9bd806910d2160c338846314ea037c1da81ce817f44bc02c83770a3614fc37c890907c501661bb837506e602d402c80be827b502414d4059a85e01644fb92db006e057c21384dc817f21a4034837706ea0dcc37080b50a3650bc02c92db006e057ca5e8cdd096e0582034c0b506e60dd4034813d00b3146c05f853f00b2539209ec14d00d104363398d0a80db01c43348d1680d301a453a841924cd01a6034851b0a7e105c20c834f06ea00bc20883730dc202d437c851b041a458419189b126ce03e41d48cbf021a01b42a689cd21b901b628d91cd099201b42b1410d8a36438a05ac6f90a360514370837506ee4b6c09f816902e2028c01b84c3084e21a4952912f0ade05cc14280b5048a3e7c086856d046a201a086c36d02d60e4c4878987033e1d743af879f10a60e0c09e8b4a816b05cc0b4814506ea0ddc0b892db014600dc213886902be146c26181610dc2084c18d831d016a1a340ba810d0b52052497841758df2448c226856c821b05140b9851b02e205a41ba8377014600dc21384c302c24b6c434815f04260c7408681498726106a086c1450dc205cc28d817102d20dd41bb80a3006e109c261816125b621a40af821306361a34897831d254a15bc1b986f90ada41a407a810d0722106a086c31b0d1a1a54950831d070a1e5c539869328b217f423c8149054633bc6618ccd1862043441e87b50efa139c67d417382d205141bb92db06ea44bc370816f07c505c60b4814506ea0ddc3708691014200dca5e846108c61c320b7c16d0d22028401b89f709ba0da20b6c0a3071905a696d805509c205140a6c37325b601640ae814c82cb1a344b1869082c30ddc1b9839723763f820a9d2a113ea022a0a6c0270c4905264868bce828b4b6c7ab85df0ba6178467086f90a3605240a28415081e24241a083aa828b146c93381530f3205740a2414999c2146c7ab81830ba6178437c8149076655941a041498816016a0a2d26706d2)))) (q (q (ReplayFast.packedGroup 6 0x265205accad02d902b60628a208137239c05040898bc200c417c8379013607f49e64045921a16a47b3822d07ca1ba437e884f103a21243fb87e50b162474491805d00163f7428c899b015a2ed4a8483ed07c2288c12e80c1008a32148eb8cdd04ae15c409f81d3190614d48ca896106b60222056c1810efe01142b7848b27c215ac70b844708be0a843078c80814f53c48c1930a814b133c985409780b2025a050c15b00ba029c0508c0d07b202bc03f80d481430284056862d181a028405689ef014a02cc35282dd00ca2124412861f1815028660680a501660194424880f10962d3461180a124b902b660680a5016601944248825101e212c05685c324ba0a1405f80b510ca008a05ac0b5181a0294059806510922094056884b0dd202da05fc0b5014a303405980651092203c42580ad0dd220944338cb1016f2cfca838c0a816b029460680ad0b861ba486a8a6a815b303437480a501662dd41ec83df179a2bacacb8c03004a173c5fd8fdd130d029660480a5014f031450040a5819e303c60680a5180a302c65f81ab05260a441428a6b03ee212c83787fb0d320eec424835306b620bc486879f0fee209493383e50b522b0c33084e9004a2fdc02e890517d6301c6008b591ee6334c1b6946107050296265886681430a34535409f8ba619c42f9409b86f20eb204cc52914062fa204ac5710015024e5a291f3277902468428164808b31ac022800a811f07141db4087800e34fa042c5c71659020e17f805c810302042e8837322724dec5e44047822213a402340818522177203cc42b0bf101d63558ae680cb019401e884b20de155a033c8bf0dd641bc648406580ca06041da884b0e0215bc45f86eb0dce41bca318c9108be115493080d9277e1e34291852506c21b6c98e82b51f2e0214189406590961c0483780b6805700ac4114063805640c2030c02b01b901460159046808f00ac3a1403980561c4200ec6f70215006e3568538802f12e4475401387b22f62008c2a906b241dcaae4007a502364c00880e301fa046c08c8ef5003600740c48081002e06ec0d180131cfa38b47928d93007207dc03c84a50276162c79184e509a6001c3b791d2800f1f4439884ab000e25a201cc21d1226011c78c401780220074040801b023239f408d92811bce005c0bc80391c5a072c10e80928073364c6f391810e6a1dcc0d88f250cee08842ae8f28803b006c00881191cfa046c77a80e701ca4a046c9808f0856253c00f80211d66379c23388710bfa1ccc3aa9033001253c415c8e2d073e1564558401b802204649408d931e3e139c00d894f1bce3c6460d8179010d006e00884e7023239f408d80fd25020624040801b1e4a11cc00e81a31c5a087403a90de803b39f46c98de7002e05e48c087350ee6093200dc0110102046473e811b250206c4716821d0126005e77a8d9300270c141879277210a3aca008d2811b260244046818900a23c646f380131e52004478f80650ee2005c79281b103822f5473e8179022d005e20f818902cd00460098f29011a014401c801d0e820244940801b002207dc00b40119e32379c792852f0312364c00881a91c5a063c3a987d11ffe4ba472f822f03de04ec2c58f2309aa108427784aa80233c646f38f250a5e364c73e81790442398c4898011099e020c1828f231ef646fc053401b80263ca404680511bce02449408d93036207047168bd51cfa04040c48d02802f00ac0098f29011a01446f38f190e823acc01c8021003602440c492811b26025423380670012018c13380611e4a06c40e08e2d17aa39f409194f1002e1d4c3988fff261610d40a740619d66364c2fe80090eaa3bd479481890ade018473e81cb044205fc48989cb296d018612d81a9068a18ca009c08d00a2379c78c87411d66008400e801b003e02440c492810136026403080131e3e15742a4949305c638b40e58f250bfa4b8c033812304b6002488583292862122c1338747051a394a009c0912502023400d801d00420144009809b9bce3c646c981f702f207fc0e082351cbe3c940f681ef26aa162c8df8f2309aa026c78f846d14d9026e11a81a909fe524c07d806727ce0fec8b48bc080c300ac04680511bce3c643a08eb30072008400d801f012206240098f1f0aba1524a4982e31c5a3c94971806700c2048c297910b142a00244ff874704ce10cc385409989fe026204ac08d00a2379c78c809103124a040fb80951cbe083c09281c103523c94716910b0e8e1d441a4409583ee023400f9281012a02660098f1e80cb06248209033279e3c940d894fb1c59004e0158f19083e019404680511bce1d047598039012206249408d9309ae4454235873314d6004c3de8f25088206c44b3828702461c4204ac02b09c603e478c8d9309f2140427f8f231e563ca46a08421020a445439787ad0f6e12b433a931906060f2c1dc8f0f045a426c09983852a4e0022049c189250206ec6c9922119b6379a045c49d0ce101de2fc866a80e3349440c881d104a218c8ee402b927200ac45f89390dd2236449c86e90dda23bc1ec89390dd624a4374802b10961c0403b808b06e6173c0388873128e15d468d8918811724e4374890080ef24e437480b1120101c64528953051a01c2015c935005624e4059892100ee212404588471ec2024c04a869501362dd445c88d9024e) (q (ReplayFast.packedGroup 6 0x20c1dd88170109015601e80090046265c4ef89c906a201fc1dd8ad6807b0004059803d00870dcc2e8808112a2038201ec0b30d4a0b741b993c5015a000400492470b9e058c311860b0086009c01e86d90baa102420a805f025e1de4270404382c601944238f61109220941398043052601545f740b3a6be02b600080cf00460dcc35293db278a32fc17781e303560a4c5f740ab80460dcc09087cb0c15026e3c1809a80ff1a5c4bb40778be2494c7f18aa8809344bc00c40018002011e002877e8003212c004800500921ba483788471ec201dc1c280010772565c009807f123a321494e8961239616b41ab804680ff0014641400180ee01741ec800080ef001416080051906212c024906f108e3d8403b80130dd200146428bbd239616a41f288c72b0101de425804920de211c7b08849104a1ba40028c8512c21a648e5835307ca560465f8139186a07a43184049800a322201fc1e7005500f603b85f4806b44bc970400980122d7a015c50b1f710026449803d00ca211c7b08a9f0dd2002454c8035060a2a6c94e91cb12c208b4197802a806b00d401e4009801200f602e800507b22a5405783e107be28fc54d89ad0052224c52d8a9f1096031c54c4005807a02cc002806510921f94407884b017200fc09a843d07ee0c343658381009100fe01f8027007e212c0328849101e02e41428828807f00f401f80b30156173c65f807e807b02ac01e80b2807f02b49b0803e815b32fc055407f807e212c05580ad06c6050c1ec8b3512ba01fc05740ad807e02cc03288491096103414689d6807f02cc01f8b76815702cc03288471ec22124412880f10960e1409580ad01a2170c92e92110dd21a64a1b861f239650fc2d4822d04de129c36b85170b1a02aa068c12b01722dd41ec89c900462b8a05cc009016502b609580b300ca2124407884b0516497458e80b12a7102ae2cf8012813301946a7408d9ae6270a043c1e7235e5114031804f0786034c679406383ce0bcc1e9944d086e2a8a01dc7c7093a028201ac289019d002605880ce800f029401a899d006a029406b80091f0a00c405080070362068c7928ef31cf63c5c6f2832d022211ac94086711e3a364430e86190ab2135c69693f726160c148158736800f00d400380190e0221240528031050a00ec538813f0036002a01dc0a5006a1d0407e8671250200640188701109e207442480d700123e140298189050a00cc05081bb0076021c046846b09ce39dc7138ef102460874031408d9cf238a46c6821d1a05021e2f895cd08c6101201dc79f103e006c1c184470a8a00ea031c32d00c500d601a938b014100d600c8035001500ee369836d06de1b0c5d48bab25ea2e9201ac0a5050a1c04424801b006a342c050403587c204fc01880a1006a071c2a8890e806b02941ec80ab006617c401880a104ba21fc1ef867113861bd4149829115f2118c4874031806a006405083b7006216249134035814a00641db80310856162468740318142006404a402da7862b4200dc3a70da900660528019085600b405280191f0a014c019829524ce014c4a6801b037614fa016c0a50032014c04c8033014200b401880350bae09cc13a8291015a023407280e301ce00ec28e8a2f1f42160c05c853b0372021a01dc1ef26060f5c4da40198032026406a401993ee026405280330142212c01d801902523eb429b83b70d8619c4a6e8d3c807745142e9867100761aec08486f52a9900ee006863f1cc2034401d40d5814201741f08a1d145102e692982950ce209d45cb4099814a00cc05c80d50ba602640ac851f237e05948438b8c813302e401980d50ba6569405280a125b615dc1db815d02aa253c487938b0aa215142a495cd0a9e09d41be8099105a041c7bd85a481ab009402e867f014202e41ec83df0046142456d40b988b202e44fb83b68173029405c959d197e02847308fe3121e0346a178fa10a36275205cccbf11c10296970803280f72a6c5bb83e1146627aa021c075136a27248ee89de807702841db8d3500f63322019c03b006602cc4ac403b807602cc3bf403b81663224059803b004e010c1db93c90856009405080578b124e2a021c03b04ba009c05084850ce6010c2478d0b01b606f42a785451f2a0a6c02b8216807702840fb8305018202e40c4825d2b56475c04a80a5090a19cc01d84150816070c0d288cf2a4e0aba01dcd111b2639f401d8719122502e605993c9090a19cc46e80250b1100ce059803316fd02960dc84850ce6001a021d2810142212c00383b7035e06e40c481bf038a02e404a8d9f1c8e37dc74880430402040410e891304920c143b783a10e62029205cc84b000e0edc0e281b90a7502b6331865d1535016e08e8940808f0fc43d98046802702e402d8c7301a202b403f8012815b02e4639805b01660194424880f109602b4013828524ba31ea056d2f3017231cc02d80b300ca2124412880f109602b46588c7a81a32dac05cc0d100ba016c1ec80b881a331cc02d80b300ca21244128c7501621a9416e861f18dd016e63580d115fe31ac02d80d1952202b465f8c3318e631d40688c7118de0eec284809b18d903460568029019d031e83788471ec21ba48e589610de20fbc1f6802a80e7174c8908165097e00840398298818b1acc34640bf84e6398444840b7ab4a2e642e9851b1062) (ReplayFast.packedGroup 6 0x31415c40078032001a006c6e5197a091ca4d824705e64f92003c001000e006c00685d92b6a007407180c9019d007600080070036007417980ce803b000400e85d92b6a00348f480fa803b1764ada80e501ea0bb4281401b800600149c04007800e000c1d04007800217644a887fd0df6033a001c001228a000400185d9000e254400cc373019d001e00381ab0032014c1498021003e000400188e70dee17645d3816500365064672889c803700ec050890f076a162200cc0070356000400188e70bb2006c00c80770121006e04080ce800f00040018b990bb2001c9bd801b0c3209e45cc95a5006e05b4a5e401b816a46ca003c0010006001c00688e70dee176400d801d0aaa1a2c0118fdb28ca0604371931d2a8a4bc430c89068047028404a807900ad006e000800311ce001c37b85d9003601e42c480b10aaa008c14c85d90dee1b943458521007618642ac91f90ca655f2011c6f70aaa001c47385890bb21b8c03e863904f63edc14c861923f203d4911401b876a000a00ccfe325c1001e08a80b680074bf400095a50006001c00c864126bd006600380010006006430c8a6726bd0066473800100b6015400c801b000e000c1498291014202542ec86f51a8628dc37180230076243c32280ff0b5211e402e83d912d6030c98e955a80474a044ce8f850e8232ac7f6837d0836023c098401b8bb21ac48d984f926ad001e001800100aa0a4c14888e7006200a412e8007210e006c07b8ea1055649f200dc00100060154473800705da421c018825d00361bd4001800100aa239c0039087006209740148293052217646a1837d03ba024a00dc2930522569415581510426256c953806e800f32fc014829305225694483912110265134359861712e60a0c26240038002015400488e70142198c00c80950e0221243fb80310006003405e8013000e09742e29085052a1164483912104ea0bd430c84a70c22145c2c985950b52074c4d5817f0486102c48740078002000c00688e7006256942ec800704b2098428180fb05ee4d7a003c00100aa239c0508019000602f40098d770d9a133c73080090cc6025438088490fee00c402d801b210e421402980070c3246cc253802303a632842418cb2804746544ab40078142000423881f303de0bdc07180068037239c00c800100aa1b3400180bd099e398400480a10cc600c402d89070d2a1acc30c800701c607bc4da83d307ca3d9c1594007814200243a0836b121e00ec3228cef054630c40d982c9199a029c6b68cb88007000402a8fe31cc2239c018805b2b4a17640018007120e204c35986190c2e006c01a89b500462a8c026863a806b39845f981d504ea150a011d1210142569406589b527ca1b8c42b890f082a047a00dc25904c218ea003c0030002239c01895a5000e097412c8261194646cc26080fb05ee26d2003c00100aa421402982731066421c00188e71cc2028400c809500620a1402d95a50bb2002410b800708ca148c361837d079a0f1c17b801b06a6047c07d85bb1275006e3318701109e1e1416d801b0906328200dca1d06a1001e0508019012a243c01d86f50a464d5c07f86950b521c8415940038002015414288e70032028404a8fe30012198c380884f0f0a00c40c485d9174e05941399087210a20cc029890f007619147c881b305463334101821d294240cc3b888fb04920b6c0818cb88003000400180070086033a001c0cf0006006c003802300d602aa00dc0070006000400d80cf0d4a4f6c0f5803511fa502c139803701e619c4a69401b800e000c0678041000e00041b986a527b60fe41478705275a0ecc36c80bf0bf1001e02480038002212c01e803900a20154142805d07b20f84057800b0006511c5148bbb0dfa32fc4248c3b0f3e1f949e1813f028e017c4cf400380720024000803d00a2000c02e83d907c2002c03086f5197e02bc02a8291050a17449bd884b1826028401880950e02001c42487e5003604fc03f924b0a622be44d0852508c650f42d480ff0ac50186057805505220a142e8937b109621fc4f4887b145a557434c8961109220bc486835b06ae1e7c3fb83e5045a4f0c0a084e900c21d9c0eb88e7014228740328013232a31743248463094e34ea032d48f12bd017e12e92c30136004a02ac3f50149000e02f8b7507b20154001405f964623b202acb7507c2212c4f086fd10921f9447380a1014a0a1400586d5027e017c284805480bf28d465f807f2132310a02acc39197e289a028cb090012014401180750cfe56bc046405195ce19fc000800310961a6400495af007a0f6492f8ab4807300e4000805d07b2000a01cc0550002017c65f81ab05260a14425806710921e7c005803d001201945ba8689007a002c000805500be32fc0d5828500120a4c0328c93007a002c00080551096019c02f8cbf03560a14004829300ca2dd4645899706fe212409f807f108217342e58141029630e45dc8c97125a18bc04e803907de0fb4088850500a101964258067109e2074032807a80ff145c28c801321b64b0c12e808680f73234654898d1775019603388471ec2213c38d88490fee1e7c02e838b0d920d6c1ab80650776205c5df406583ee0ee44cb8925192230dc5db929d239614149e185a9045a0504330806100261d9c0eb8cd280bf212c033884f103a00f40048a6300f6))) (q (ReplayFast.packedGroup 5 0x18f437c8009000d003e65f8027006217f400786a506e644e40908409248e10bc20a8417076a2fbc05d878e801f00a42fe8023000a32fc00f8009801e004400c88d10011003e01a800a800700e400780030026028c36f842d0085003e01c803e800f00840038071001d010e4ad85f880830004146805c80271684009403f8b46004a01ec5b9002500ee2dd80128073079c00940378a46004a01ac5c90dde02a42548519104e3f5c9d28ffa8067091c42285d907ca4dd4016403191ce00b2017c5190bd900761f0801c80030004643402d8002323a015c00119fd009e000852a804700043b4402180022e8200fc001187900760008a2a8037000454e401980022aca00bc001161900560008c9880230004657400f8002311a006c001193900260008bc6800f0004541400580023252001c1e5002500060678001001a003c00380292b4a00240098005225e000c00b959d1fb22a8c15285c50b7d000e0048013000a15bc000800d001e0a6400380290ba6000c0399085228a014c2d391b30e26140404540098002003c14c8007005200fa002c003000e00040078029013221243f280051f9a162c3cf800d05320a1400c912f00060024497864f005a274459280111579001600a80030002003c04c88490fca00342e984690cea001400d907d094e012c38984e309a24a7a00ac13f0006001c000800f0052003414c85d3002a129c89091b30e26421428081370b02002a00ac015003a001c000800f0052569414c800303a63f8c2088289054a265c37f88490fee002c8d585170b2900760038001001e00a4ad282991fc6007410b909f2b3a3f648438a76803b001c2c58001001e0a64014807305f2075200dc0031096019c42487f7232a074c00ac00f00020a6400380290055003e006800300320054335801b003a36bca198f7d052e001c0008009004e21548979129082a103c20c800f13ce0a940ab890a803b000c0038019003619ac00a800100120a5c1d080591ac6102c1e4401baa4e0af415f8b84802b0004179800703ee000c0048aa10cd601640318067109e1e14209801b119e0054017401b850a0bcc182867506a60d9c18e82d705b6137c2038ab91dd100660588000801b000400680b100650036001809f0001001e023805d000235e400180970199000e00180052702000406788e30d2a0bcc2ec8247197a000c002800700661bd422f8019001a33d418f837b00d218f41a9802712121e5c55b86fb237a236ca15898e8033000406782f31176006406088cf081e095a00cc001019e17a400985d9000600140038033225e238c34a8009011200643f1863d008a263a00cc5d92a4e) (q (ReplayFast.packedGroup 2 0x2c72a94cb07020172004c00905e646d402c83d30dc201b2004c01b197e000c00681d30082017400a8001004a007c32a802b00160b842f7802f10be203400287f50ff200ca003c0370012004a001c0070072000c02783c3001300ec01e8b2e800f00940078029197e1b7401386d9000a239c2f9802d0046) (ReplayFast.packedGroup 1 0x17400e800300020332001c60907be005c000c0010072013c1e180068003005465f800d0006000400480050d32007c254943f104e009440887e70056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36737 : (runProg 6 (evenMask 217) (s36737,get4 s36737 0) p36737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h48 h64 h84 h90 h96 h98 h104 h107 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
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
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s36737 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z663,(R (R Z4995 u48 48) u112 112),Z663,Z663⟩,⟨Z1590,(R (R Z5680 u48 48) u112 112),Z1590,Z1590⟩,⟨Z2620,Z7186,Z2620,Z2620⟩⟩,⟨⟨Z178,Z4107,Z178,Z178⟩,⟨(R u65 Z856 65),(R (R Z5145 u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1830 40),(R (R Z5838 u48 48) u112 112),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2745 u61 61),(R Z7453 u98 98),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4419 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1074,Z5286,Z1074,Z1074⟩,⟨(R u71 Z2022 71),Z6832,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7710 u98 98),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4797 u90 90) u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u30 Z1305 30),(R (R Z5406 u90 90) u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2270 107),(R Z6984 u98 98),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z714 7),(R (R Z5029 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5702 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,Z7239,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4180 u84 84) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z917,(R Z5178 u84 84),Z917,Z917⟩,⟨(R Z1868 u98 98),(R Z5855 u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2836,Z7499,Z2836,Z2836⟩⟩,⟨⟨Z387,(R (R Z4651 u48 48) u112 112),Z387,Z387⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5312 u124 124) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z6862 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,(R Z7753 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z573,(R (R (R Z4887 u48 48) u112 112) u124 124),Z573,Z573⟩,⟨Z1384,(R Z5462 u124 124),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),Z7034,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),(R Z5067 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R Z5746 u127 127),Z1735,Z1735⟩,⟨Z2668,Z7277,Z2668,Z2668⟩⟩,⟨⟨Z293,(R Z4267 u90 90),Z293,Z293⟩,⟨Z969,(R (R (R Z5201 u48 48) u90 90) u112 112),Z969,Z969⟩,⟨Z1911,Z6734,Z1911,Z1911⟩,⟨(R u40 Z2884 40),Z7581,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z450,Z4676,Z450,Z450⟩,⟨(R u71 Z1161 71),(R Z5353 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z6895,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3386,(R Z7807 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z590,Z4929,Z590,Z590⟩,⟨Z1458,(R Z5502 u127 127),Z1458,Z1458⟩,⟨(R u57 Z2509 57),Z7080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z801 96),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u107 Z1802 107),(R Z5782 u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2685,Z7367,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z319 71),Z4337,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,Z5230,Z1032,Z1032⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R Z6796 u28 28),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2962 121),Z7634,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z488,(R Z4749 u124 124),Z488,Z488⟩,⟨(R Z1206 u32 32),(R (R Z5380 u90 90) u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u107 Z2235 107),Z6937,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3441⟩,⟨⟨Z629,(R Z4948 u90 90),Z629,Z629⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5569 u48 48) u112 112) u120 120),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2551 121),(R (R Z7129 u28 28) u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z680,(R Z5001 u127 127),Z680,Z680⟩,⟨(R u96 Z1638 96),(R (R Z5689 u48 48) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2633,Z7195,Z2633,Z2633⟩⟩,⟨⟨(R Z188 u84 84),(R Z4131 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z875,(R Z5151 u84 84),Z875,Z875⟩,⟨Z1834,(R (R (R Z5842 u48 48) u112 112) u127 127),Z1834,Z1834⟩,⟨Z2764,(R Z7465 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4487 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R (R Z5294 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u40 Z2042 40),(R Z6839 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7728,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4852 u48 48) u112 112),Z546,Z546⟩,⟨(R Z1363 u28 28),(R (R Z5411 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6991,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z722 7),(R (R (R Z5039 u48 48) u112 112) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5707 u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,(R Z7250 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z268,(R Z4192 u90 90),Z268,Z268⟩,⟨Z926,(R (R Z5185 u84 84) u124 124),Z926,Z926⟩,⟨Z1879,(R (R Z5868 u124 124) u127 127),Z1879,Z1879⟩,⟨Z2848,Z7515,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4655 u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1129,(R Z5321 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6883,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R Z7766 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z577,(R (R Z4905 u84 84) u90 90),Z577,Z577⟩,⟨Z1388,(R Z5470 u120 120),Z1388,Z1388⟩,⟨Z2401,Z7051,Z2401,Z2401⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z779 u32 32),(R (R Z5072 u84 84) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1771,Z5763,Z1771,Z1771⟩,⟨Z2672,Z7289,Z2672,Z2672⟩⟩,⟨⟨Z297,(R (R (R Z4287 u48 48) u90 90) u112 112),Z297,Z297⟩,⟨Z976,(R (R Z5205 u90 90) u120 120),Z976,Z976⟩,⟨Z1921,Z6741,Z1921,Z1921⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7589 u28 28) u98 98),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z459,Z4696,Z459,Z459⟩,⟨(R u71 Z1169 71),(R (R Z5360 u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2220 107),Z6900,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3413,Z7829,Z3413,Z3413⟩⟩,⟨⟨Z594,Z4933,Z594,Z594⟩,⟨Z1485,Z5522,Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z7093,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z817 1),(R Z5128 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R (R Z5787 u120 120) u127 127),Z1818,Z1818⟩,⟨(R (R Z2713 u120 120) u124 124),Z7423,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z324 71),Z4356,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1049,(R (R Z5251 u48 48) u112 112),Z1049,Z1049⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6805,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3019 57),(R Z7650 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4756 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u96 Z1222 96),(R Z5392 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2239 107),Z6945,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3447⟩,⟨⟨Z641,(R (R Z4959 u48 48) u112 112),Z641,Z641⟩,⟨Z1568,Z5655,Z1568,Z1568⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7136 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z5009 u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5693,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2640,(R Z7205 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R Z192 u84 84),(R Z4147 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z897,(R (R (R Z5165 u48 48) u84 84) u112 112),Z897,Z897⟩,⟨Z1838,(R (R (R Z5846 u48 48) u112 112) u127 127),Z1838,Z1838⟩,⟨(R (R Z2770 u118 118) u125 125),Z7484,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4561 u48 48) u112 112),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u30 Z1090 30),Z5298,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6846 u28 28),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3321,(R Z7740 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z551,(R Z4865 u120 120),Z551,Z551⟩,⟨Z1369,(R (R (R Z5415 u90 90) u120 120) u124 124),Z1369,Z1369⟩,⟨Z2313,(R Z6997 u28 28),Z2313,Z2313⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3822,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),(R Z5046 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1706 u98 98),(R Z5715 u124 124),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2660,Z7258,Z2660,Z2660⟩⟩,⟨⟨Z284,(R (R Z4226 u48 48) u112 112),Z284,Z284⟩,⟨Z942,(R (R (R Z5191 u84 84) u120 120) u127 127),Z942,Z942⟩,⟨Z1897,Z6713,Z1897,Z1897⟩,⟨Z2863,(R Z7522 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4659 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R Z5330 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6887,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,Z7778,Z3373,Z3373⟩⟩,⟨⟨Z581,(R Z4916 u84 84),Z581,Z581⟩,⟨Z1392,(R Z5485 u120 120),Z1392,Z1392⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z7060 u98 98),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z5082 u84 84) u90 90),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1790 u43 43),(R (R Z5770 u48 48) u112 112),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2677,(R Z7299 u98 98),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4304 u90 90) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z983,Z5212,Z983,Z983⟩,⟨(R u40 Z1925 40),Z6764,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2945 57),(R Z7594 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z467,(R Z4716 u124 124),Z467,Z467⟩,⟨(R u71 Z1175 71),(R Z5368 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2224 107),Z6911,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3422,Z7849,Z3422,Z3422⟩⟩,⟨⟨Z598,(R Z4937 u90 90),Z598,Z598⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5535 u48 48) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z7108 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩⟩,⟨⟨⟨Z153,(R (R Z4022 u48 48) u112 112),Z153,Z153⟩,⟨(R u65 Z840 65),(R Z5134 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R (R (R Z5820 u48 48) u112 112) u120 120),Z1822,Z1822⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z7437,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4393 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,(R Z5266 u124 124),Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z6811,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R (R Z7689 u28 28) u98 98),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4766 u84 84) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1248 57),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z6965,Z2256,Z2256⟩,Z3471⟩,⟨⟨Z649,Z4969,Z649,Z649⟩,⟨(R Z1574 u32 32),Z5659,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2590,(R Z7151 u98 98),Z2590,Z2590⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z705,Z5017,Z705,Z705⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5698,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2645,Z7225,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z913 u84 84),(R (R (R Z5174 u48 48) u84 84) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,(R (R (R (R Z5850 u48 48) u112 112) u120 120) u124 124),Z1864,Z1864⟩,⟨Z2827,Z7490,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z365 71),(R Z4587 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R Z5305 u124 124),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6852,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,(R (R Z7746 u28 28) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z559,(R Z4882 u127 127),Z559,Z559⟩,⟨Z1375,Z5449,Z1375,Z1375⟩,⟨Z2334,(R Z7015 u98 98),Z2334,Z2334⟩,Z3548⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R u71 Z745 71),(R (R Z5057 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R (R Z5734 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2664,(R Z7266 u98 98),Z2664,Z2664⟩⟩,⟨⟨Z289,(R Z4255 u90 90),Z289,Z289⟩,⟨(R Z964 u84 84),(R Z5196 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,(R Z6723 u98 98),Z1903,Z1903⟩,⟨(R Z2874 u120 120),Z7562,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R (R Z5337 u90 90) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z6891 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3380,(R Z7800 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z586,Z4923,Z586,Z586⟩,⟨Z1447,(R (R Z5490 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u107 Z2438 107),Z7073,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z790 96),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1794,(R Z5777 u124 124),Z1794,Z1794⟩,⟨Z2681,(R Z7322 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4311 u90 90) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z994 u28 28),Z5223,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),Z6786,(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7611 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z479,(R (R Z4744 u48 48) u112 112),Z479,Z479⟩,⟨Z1195,(R Z5376 u90 90),Z1195,Z1195⟩,⟨(R u107 Z2230 107),(R Z6924 u98 98),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3428⟩,⟨⟨Z621,(R Z4944 u90 90),Z621,Z621⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5563 u120 120),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2544 121),(R Z7120 u98 98),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3690⟩⟩,⟨⟨⟨Z163,Z4079,Z163,Z163⟩,⟨(R u65 Z849 65),(R Z5138 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R Z5830 u124 124),Z1826,Z1826⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7446 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4399,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1067,(R Z5274 u120 120),Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R Z6819 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7698,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z522,(R (R (R Z4792 u48 48) u90 90) u112 112),Z522,Z522⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u43 43) u48 48),Z6980,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,Z3498⟩,⟨⟨Z653,(R Z4976 u120 120),Z653,Z653⟩,⟨(R u96 Z1580 96),Z5667,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7170,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z664 30),Z4997,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1591,Z5683,Z1591,Z1591⟩,⟨Z2623,Z7191,Z2623,Z2623⟩⟩,⟨⟨Z180,(R Z4119 u127 127),Z180,Z180⟩,⟨Z859,(R (R Z5146 u84 84) u124 124),Z859,Z859⟩,⟨(R u40 Z1831 40),(R (R Z5839 u48 48) u112 112),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2757,Z7454,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),Z4469,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1075,(R Z5290 u124 124),Z1075,Z1075⟩,⟨(R u71 Z2023 71),Z6835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,(R Z7711 u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4798 u90 90) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5407 u90 90) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2272 107),Z6985,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z716 7),(R (R Z5036 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5704 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z7241,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4184 u84 84) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z919,(R (R Z5180 u84 84) u120 120),Z919,Z919⟩,⟨(R Z1869 u104 104),(R (R Z5860 u120 120) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2838,Z7508,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4652 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5313 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6865,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3351,(R Z7757 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z574,(R (R (R Z4888 u48 48) u112 112) u127 127),Z574,Z574⟩,⟨Z1385,(R (R Z5466 u48 48) u112 112),Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),Z7036,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z754,(R Z5068 u84 84),Z754,Z754⟩,⟨Z1736,(R Z5747 u120 120),Z1736,Z1736⟩,⟨Z2669,Z7281,Z2669,Z2669⟩⟩,⟨⟨Z294,(R Z4271 u90 90),Z294,Z294⟩,⟨Z971,(R Z5202 u90 90),Z971,Z971⟩,⟨Z1914,Z6735,Z1914,Z1914⟩,⟨Z2885,Z7584,Z2885,Z2885⟩⟩,⟨⟨Z452,Z4679,Z452,Z452⟩,⟨(R u71 Z1163 71),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2216 107),Z6897,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3388,(R Z7813 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z591,(R (R Z4930 u48 48) u112 112),Z591,Z591⟩,⟨Z1461,(R Z5505 u127 127),Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z7081,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z806 u112 112),(R Z5110 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u107 Z1805 107),(R Z5783 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2686,(R Z7370 u98 98),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4342 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1044,Z5231,Z1044,Z1044⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z7636,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4750 u127 127),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1207 u32 32),(R (R Z5381 u90 90) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2236 107),(R Z6938 u98 98),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3443⟩,⟨⟨Z631,(R (R Z4949 u90 90) u120 120),Z631,Z631⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5570 u48 48) u112 112) u124 124),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2556,(R Z7130 u28 28),Z2556,Z2556⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z683,(R (R Z5005 u48 48) u112 112),Z683,Z683⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5690 u48 48) u112 112) u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2634,Z7198,Z2634,Z2634⟩⟩,⟨⟨Z189,(R Z4143 u84 84),Z189,Z189⟩,⟨Z877,(R Z5153 u84 84),Z877,Z877⟩,⟨(R u40 Z1835 40),(R (R Z5843 u48 48) u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7466 u98 98),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4504 u120 120),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1082,(R (R (R Z5295 u48 48) u112 112) u120 120),Z1082,Z1082⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z6840 u28 28) u98 98),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3317,Z7729,Z3317,Z3317⟩⟩,⟨⟨Z547,(R (R Z4861 u48 48) u112 112),Z547,Z547⟩,⟨(R Z1364 u28 28),(R (R Z5412 u90 90) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R (R Z6993 u28 28) u98 98),Z2295,Z2295⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z723 7),(R (R (R Z5040 u48 48) u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R Z5710 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,(R Z7253 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z269,Z4200,Z269,Z269⟩,⟨Z935,(R (R Z5186 u84 84) u127 127),Z935,Z935⟩,⟨Z1893,(R (R Z5869 u120 120) u124 124),Z1893,Z1893⟩,⟨Z2849,Z7518,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4656 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R (R Z5324 u90 90) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6884,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R Z7768 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z578,(R Z4907 u84 84),Z578,Z578⟩,⟨Z1389,(R Z5472 u127 127),Z1389,Z1389⟩,⟨Z2415,Z7052,Z2415,Z2415⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z780 u48 48),(R (R Z5074 u84 84) u90 90),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1787 u43 43),(R Z5765 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2673,Z7290,Z2673,Z2673⟩⟩,⟨⟨Z298,(R (R (R Z4288 u48 48) u90 90) u112 112),Z298,Z298⟩,⟨Z977,(R (R Z5206 u90 90) u124 124),Z977,Z977⟩,⟨Z1922,(R Z6754 u28 28),Z1922,Z1922⟩,⟨(R u57 Z2939 57),(R Z7590 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z460,(R Z4700 u120 120),Z460,Z460⟩,⟨(R u71 Z1171 71),(R (R Z5361 u90 90) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2221 107),Z6902,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3415,Z7832,Z3415,Z3415⟩⟩,⟨⟨Z595,(R Z4934 u120 120),Z595,Z595⟩,⟨Z1487,(R (R Z5525 u48 48) u112 112),Z1487,Z1487⟩,⟨(R u57 Z2521 57),Z7096,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z819 1),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u40 Z1819 40),(R (R Z5817 u48 48) u112 112),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7433,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4360 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1051,Z5254,Z1051,Z1051⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6807,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3020 57),(R Z7651 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R Z4758 u84 84),Z493,Z493⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5394 u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2240 107),Z6955,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3449⟩,⟨⟨Z644,(R Z4963 u120 120),Z644,Z644⟩,⟨Z1569,(R (R Z5656 u48 48) u112 112),Z1569,Z1569⟩,⟨(R (R Z2582 u54 54) u58 58),Z7143,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z5014 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u96 Z1649 96),(R Z5695 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2642,Z7213,Z2642,Z2642⟩⟩,⟨⟨Z194,(R (R (R Z4161 u48 48) u84 84) u112 112),Z194,Z194⟩,⟨Z909,(R Z5168 u84 84),Z909,Z909⟩,⟨Z1852,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1852,Z1852⟩,⟨(R Z2771 u125 125),Z7485,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4562 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1093 30),(R Z5300 u120 120),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6847 u28 28),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3322,(R (R Z7741 u28 28) u98 98),Z3322,Z3322⟩⟩,⟨⟨Z553,(R Z4866 u124 124),Z553,Z553⟩,⟨Z1370,(R (R (R Z5416 u90 90) u120 120) u127 127),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6999 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),(R Z5048 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1715,(R (R Z5725 u48 48) u112 112),Z1715,Z1715⟩,⟨Z2661,Z7262,Z2661,Z2661⟩⟩,⟨⟨Z286,(R (R Z4227 u48 48) u112 112),Z286,Z286⟩,⟨Z943,(R (R (R Z5192 u84 84) u124 124) u127 127),Z943,Z943⟩,⟨Z1899,Z6715,Z1899,Z1899⟩,⟨Z2864,(R Z7529 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4662 u48 48) u112 112) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6888,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩,⟨⟨Z582,(R (R Z4918 u84 84) u120 120),Z582,Z582⟩,⟨Z1393,(R Z5487 u127 127),Z1393,Z1393⟩,⟨(R Z2425 u48 48),Z7061,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R Z5083 u84 84) u90 90),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R Z1791 u43 43),(R (R (R Z5771 u48 48) u112 112) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2678,Z7300,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4306 u90 90) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z986,(R (R Z5215 u48 48) u112 112),Z986,Z986⟩,⟨(R u40 Z1928 40),Z6772,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2946 57),(R Z7595 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z470,(R Z4719 u127 127),Z470,Z470⟩,⟨Z1182,(R (R Z5370 u90 90) u120 120),Z1182,Z1182⟩,⟨(R u107 Z2225 107),Z6915,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3424,Z7851,Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4938 u90 90),Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5544 u48 48) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z7117,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩⟩,⟨⟨⟨Z160,(R Z4047 u127 127),Z160,Z160⟩,⟨(R u65 Z843 65),(R (R Z5135 u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1823 40),(R (R (R Z5821 u48 48) u112 112) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z7440,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4394 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1058,(R (R Z5270 u48 48) u112 112),Z1058,Z1058⟩,⟨(R u7 Z1995 7),Z6814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7693 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4768 u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1274 121),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2257,Z6971,Z2257,Z2257⟩,Z3472⟩,⟨⟨Z650,(R (R Z4972 u48 48) u112 112),Z650,Z650⟩,⟨(R Z1577 u32 32),(R Z5660 u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z7157,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z707 7),(R Z5018 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5699 u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2646,Z7227,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5175 u48 48) u84 84) u112 112) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R (R Z5851 u48 48) u112 112) u120 120) u127 127),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2830,(R Z7491 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),(R Z4647 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,(R Z5306 u127 127),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6856 u98 98),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3335,(R (R Z7747 u28 28) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z561,(R (R Z4883 u48 48) u112 112),Z561,Z561⟩,⟨Z1378,Z5450,Z1378,Z1378⟩,⟨Z2336,Z7018,Z2336,Z2336⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),(R Z5059 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R (R (R Z5735 u48 48) u112 112) u120 120),Z1726,Z1726⟩,⟨Z2665,(R Z7270 u98 98),Z2665,Z2665⟩⟩,⟨⟨Z290,(R Z4256 u90 90),Z290,Z290⟩,⟨(R Z966 u84 84),(R Z5197 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z6724,Z1905,Z1905⟩,⟨(R (R Z2875 u120 120) u127 127),Z7566,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4668 u48 48) u112 112) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R (R Z5338 u90 90) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6892,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3382,(R Z7801 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z587,Z4925,Z587,Z587⟩,⟨(R u30 Z1449 30),(R (R (R Z5491 u48 48) u112 112) u120 120),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u107 Z2440 107),(R Z7074 u98 98),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3633⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3880,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z795,(R (R (R Z5095 u48 48) u84 84) u112 112),Z795,Z795⟩,⟨(R u107 Z1796 107),(R Z5778 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2682,Z7346,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z316 7),Z4321,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z996 u28 28),Z5224,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z6789,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z7628,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,Z4746,Z481,Z481⟩,⟨Z1201,(R Z5377 u90 90),Z1201,Z1201⟩,⟨(R u107 Z2232 107),Z6925,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3430⟩,⟨⟨Z625,(R (R (R Z4945 u48 48) u90 90) u112 112),Z625,Z625⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5566 u48 48) u112 112),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2547 121),Z7121,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩⟩,⟨⟨⟨Z164,(R (R Z4093 u48 48) u112 112),Z164,Z164⟩,⟨(R u65 Z851 65),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,(R Z5832 u120 120),Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7449 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4414 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1070,(R Z5275 u124 124),Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z6822,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7701,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4794 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u43 43),Z6981,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3500⟩,⟨⟨Z654,(R Z4977 u124 124),Z654,Z654⟩,⟨(R u96 Z1581 96),Z5668,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z7172,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3755,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z669 30),Z4998,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1605 u127 127),(R (R Z5687 u48 48) u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2630,(R Z7192 u28 28),Z2630,Z2630⟩⟩,⟨⟨Z182,(R (R Z4127 u84 84) u90 90),Z182,Z182⟩,⟨Z864,(R (R Z5147 u84 84) u127 127),Z864,Z864⟩,⟨Z1832,(R (R (R Z5840 u48 48) u112 112) u120 120),Z1832,Z1832⟩,⟨Z2758,(R Z7461 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4485 u48 48) u112 112),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1076,(R (R Z5292 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u40 Z2033 40),Z6837,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7712,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4819 u48 48) u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1341,(R Z5408 u90 90),Z1341,Z1341⟩,⟨(R u107 Z2277 107),Z6988,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z719 7),(R (R Z5037 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R (R Z5705 u120 120) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,Z7247,Z2652,Z2652⟩⟩,⟨⟨Z247,(R (R Z4187 u84 84) u127 127),Z247,Z247⟩,⟨Z922,(R (R Z5181 u84 84) u124 124),Z922,Z922⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5864 u124 124),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2839,Z7510,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4653 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5317 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6867,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3352,(R Z7764 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z575,(R (R Z4901 u120 120) u124 124),Z575,Z575⟩,⟨Z1386,Z5468,Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),Z7038,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,(R (R Z5070 u84 84) u120 120),Z758,Z758⟩,⟨Z1738,(R (R Z5750 u120 120) u124 124),Z1738,Z1738⟩,⟨Z2670,Z7282,Z2670,Z2670⟩⟩,⟨⟨Z295,(R (R (R Z4285 u48 48) u90 90) u112 112),Z295,Z295⟩,⟨Z973,(R Z5203 u90 90),Z973,Z973⟩,⟨Z1919,Z6737,Z1919,Z1919⟩,⟨(R u40 Z2888 40),Z7586,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z453,(R Z4684 u120 120),Z453,Z453⟩,⟨(R u71 Z1165 71),(R Z5357 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2217 107),Z6898,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3390,(R Z7817 u98 98),Z3390,Z3390⟩⟩,⟨⟨Z592,Z4931,Z592,Z592⟩,⟨(R Z1473 u61 61),(R (R Z5507 u120 120) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2515 57),Z7082,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z811,(R (R Z5112 u84 84) u120 120),Z811,Z811⟩,⟨(R u107 Z1808 107),(R Z5785 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2689,Z7409,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z321 71),Z4348,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,(R Z5232 u120 120),Z1046,Z1046⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6802,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7639,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4751 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1208 u32 32),(R (R (R Z5390 u48 48) u90 90) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u107 Z2237 107),Z6939,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3445⟩,⟨⟨Z632,(R (R Z4950 u90 90) u124 124),Z632,Z632⟩,⟨Z1553,(R (R (R Z5571 u48 48) u112 112) u127 127),Z1553,Z1553⟩,⟨Z2560,(R Z7133 u28 28),Z2560,Z2560⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z689,Z5007,Z689,Z689⟩,⟨(R u96 Z1640 96),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2635,Z7200,Z2635,Z2635⟩⟩,⟨⟨(R Z190 u84 84),(R Z4144 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z879,(R (R Z5155 u84 84) u124 124),Z879,Z879⟩,⟨(R u40 Z1836 40),(R (R (R Z5844 u48 48) u112 112) u120 120),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7467 u98 98),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4510 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1087 30),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6841 u28 28),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3318,Z7732,Z3318,Z3318⟩⟩,⟨⟨Z548,Z4863,Z548,Z548⟩,⟨(R Z1365 u28 28),(R (R Z5413 u90 90) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,(R Z6994 u28 28),Z2306,Z2306⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z725 7),(R (R (R Z5041 u48 48) u112 112) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5712,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z7255 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z270,Z4212,Z270,Z270⟩,⟨Z938,(R (R Z5187 u84 84) u120 120),Z938,Z938⟩,⟨Z1894,(R (R Z5871 u124 124) u127 127),Z1894,Z1894⟩,⟨Z2850,Z7520,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4657 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R (R Z5326 u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,⟨Z3359,(R Z7769 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z579,(R (R (R Z4914 u48 48) u84 84) u112 112),Z579,Z579⟩,⟨Z1390,(R (R Z5481 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2417,(R Z7058 u28 28),Z2417,Z2417⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R Z5077 u84 84) u90 90),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨Z1788,(R (R Z5768 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2674,Z7292,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z304 7),(R Z4291 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z980,(R (R Z5207 u90 90) u127 127),Z980,Z980⟩,⟨Z1923,(R Z6756 u98 98),Z1923,Z1923⟩,⟨(R u57 Z2940 57),(R Z7591 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z461,(R Z4704 u124 124),Z461,Z461⟩,⟨(R u71 Z1172 71),(R (R Z5362 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2222 107),(R Z6909 u98 98),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3417,Z7838,Z3417,Z3417⟩⟩,⟨⟨Z596,(R Z4935 u124 124),Z596,Z596⟩,⟨Z1490,Z5528,Z1490,Z1490⟩,⟨(R u57 Z2522 57),(R Z7097 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3947 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),(R Z5132 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R (R Z5818 u48 48) u112 112),Z1820,Z1820⟩,⟨(R (R Z2715 u84 84) u120 120),Z7435,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4364 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1053,(R Z5257 u127 127),Z1053,Z1053⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z7667,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z499,(R Z4762 u84 84),Z499,Z499⟩,⟨Z1235,(R (R Z5395 u90 90) u124 124),Z1235,Z1235⟩,⟨(R u107 Z2241 107),Z6957,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3469⟩,⟨⟨Z646,(R Z4965 u127 127),Z646,Z646⟩,⟨Z1571,Z5657,Z1571,Z1571⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7145 u98 98),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z5015,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5696 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2643,(R Z7217 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5172 u48 48) u84 84) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1853,Z1853⟩,⟨Z2825,Z7486,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4563 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1099 u54 54),(R Z5301 u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z6848 u98 98),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3323,(R (R Z7742 u28 28) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z555,(R Z4867 u127 127),Z555,Z555⟩,⟨Z1372,(R (R Z5424 u48 48) u112 112),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7012 u98 98),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),(R Z5051 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,(R (R Z5732 u48 48) u112 112),Z1717,Z1717⟩,⟨Z2662,Z7264,Z2662,Z2662⟩⟩,⟨⟨Z287,Z4239,Z287,Z287⟩,⟨Z958,(R Z5193 u90 90),Z958,Z958⟩,⟨Z1900,Z6716,Z1900,Z1900⟩,⟨(R (R Z2872 u120 120) u127 127),Z7537,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4663 u48 48) u112 112) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z5335 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6889,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3376,Z7793,Z3376,Z3376⟩⟩,⟨⟨Z583,(R Z4921 u90 90),Z583,Z583⟩,⟨(R u96 Z1426 96),(R (R Z5488 u48 48) u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2426 u43 43) u48 48),Z7064,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,(R (R (R Z5085 u84 84) u90 90) u120 120),Z785,Z785⟩,⟨Z1792,(R (R (R Z5772 u48 48) u112 112) u124 124),Z1792,Z1792⟩,⟨Z2679,Z7303,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4308 u90 90) u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z989,Z5216,Z989,Z989⟩,⟨Z1931,(R Z6783 u28 28),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z7596 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,Z4734,Z473,Z473⟩,⟨Z1183,(R (R Z5371 u90 90) u124 124),Z1183,Z1183⟩,⟨(R u107 Z2226 107),Z6916,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3425⟩,⟨⟨Z615,(R Z4940 u90 90),Z615,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5550 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z7118 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,⟨(R u65 Z845 65),(R (R Z5136 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1824 40),(R (R (R Z5822 u48 48) u112 112) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2719,Z7443,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4395 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1062,Z5271,Z1062,Z1062⟩,⟨(R u7 Z1996 7),Z6816,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7695 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4774,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1276 121),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z6972 u28 28),Z2258,Z2258⟩,Z3473⟩,⟨⟨Z651,Z4974,Z651,Z651⟩,⟨(R Z1578 u32 32),(R Z5662 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7162,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z710 7),(R Z5019 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5700 u124 124),Z1659,Z1659⟩,⟨Z2647,Z7237,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4177 u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z915 u90 90),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2832,Z7494,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4649 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5307 u120 120),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z6859 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,(R Z7750 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z564,(R (R Z4884 u48 48) u112 112),Z564,Z564⟩,⟨Z1379,(R Z5451 u120 120),Z1379,Z1379⟩,⟨Z2339,Z7021,Z2339,Z2339⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),(R Z5063 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R (R (R Z5736 u48 48) u112 112) u124 124),Z1729,Z1729⟩,⟨Z2666,(R Z7271 u98 98),Z2666,Z2666⟩⟩,⟨⟨Z291,(R Z4259 u90 90),Z291,Z291⟩,⟨(R Z967 u84 84),(R Z5198 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1908,Z6732,Z1908,Z1908⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7568 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z436,(R (R (R Z4670 u48 48) u112 112) u127 127),Z436,Z436⟩,⟨(R u7 Z1149 7),(R (R Z5339 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6893 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3384,(R Z7802 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z588,Z4926,Z588,Z588⟩,⟨(R u30 Z1450 30),(R (R (R Z5492 u48 48) u112 112) u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7075,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R u96 Z796 96),(R Z5103 u84 84),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1797,Z5779,Z1797,Z1797⟩,⟨Z2683,(R Z7355 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z317 7),Z4323,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,Z5225,Z1023,Z1023⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6793,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z7629,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4747,Z484,Z484⟩,⟨(R Z1203 u32 32),(R Z5378 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2233 107),Z6928,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3433⟩,⟨⟨Z626,(R Z4946 u90 90),Z626,Z626⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5567 u48 48) u112 112),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2548 121),Z7126,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩⟩,⟨⟨⟨Z165,(R (R Z4094 u48 48) u112 112),Z165,Z165⟩,⟨(R u65 Z853 65),(R Z5142 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,(R (R Z5836 u120 120) u127 127),Z1828,Z1828⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7451 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4416 u124 124),Z334,Z334⟩,⟨Z1072,(R Z5276 u127 127),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R Z6829 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7705 u98 98),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z525,(R Z4795 u90 90),Z525,Z525⟩,⟨(R Z1282 u90 90),(R Z5403 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z6982 u28 28),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3501⟩,⟨⟨(R u30 Z655 30),(R Z4978 u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 Z1582 96),(R Z5669 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2613,Z7179,Z2613,Z2613⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z679,(R Z4999 u120 120),Z679,Z679⟩,⟨(R u96 Z1637 96),(R (R Z5688 u48 48) u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2632,(R Z7194 u98 98),Z2632,Z2632⟩⟩,⟨⟨Z185,(R (R Z4128 u84 84) u90 90),Z185,Z185⟩,⟨Z868,(R (R (R Z5150 u48 48) u84 84) u112 112),Z868,Z868⟩,⟨Z1833,(R (R (R Z5841 u48 48) u112 112) u124 124),Z1833,Z1833⟩,⟨Z2761,(R Z7464 u98 98),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4486 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,(R (R Z5293 u48 48) u112 112),Z1077,Z1077⟩,⟨(R u40 Z2036 40),Z6838,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7714,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z540,(R (R Z4842 u48 48) u112 112),Z540,Z540⟩,⟨Z1358,(R (R Z5409 u90 90) u120 120),Z1358,Z1358⟩,⟨Z2283,Z6990,Z2283,Z2283⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z720 7),(R (R Z5038 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R Z5706 u120 120) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R (R Z7249 u28 28) u98 98),Z2655,Z2655⟩⟩,⟨⟨Z267,(R Z4189 u90 90),Z267,Z267⟩,⟨Z924,(R (R Z5184 u84 84) u120 120),Z924,Z924⟩,⟨Z1871,(R (R Z5866 u120 120) u124 124),Z1871,Z1871⟩,⟨Z2843,(R Z7512 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4654 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5320 u48 48) u90 90) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6879,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3353,(R Z7765 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z576,(R Z4904 u84 84),Z576,Z576⟩,⟨Z1387,Z5469,Z1387,Z1387⟩,⟨(R Z2347 u125 125),(R Z7043 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z769,(R (R Z5071 u84 84) u124 124),Z769,Z769⟩,⟨Z1765,(R (R Z5752 u124 124) u127 127),Z1765,Z1765⟩,⟨Z2671,Z7288,Z2671,Z2671⟩⟩,⟨⟨Z296,(R (R (R Z4286 u48 48) u90 90) u112 112),Z296,Z296⟩,⟨Z974,(R Z5204 u90 90),Z974,Z974⟩,⟨Z1920,(R Z6740 u98 98),Z1920,Z1920⟩,⟨(R u40 Z2897 40),(R Z7588 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z456,(R Z4691 u127 127),Z456,Z456⟩,⟨(R u71 Z1167 71),(R Z5358 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2219 107),Z6899,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3412,Z7828,Z3412,Z3412⟩⟩,⟨⟨Z593,Z4932,Z593,Z593⟩,⟨Z1484,(R (R Z5508 u124 124) u127 127),Z1484,Z1484⟩,⟨(R u57 Z2516 57),Z7084,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3895,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z814 1),(R Z5127 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R (R Z5786 u120 120) u124 124),Z1814,Z1814⟩,⟨Z2695,(R Z7413 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),Z4352,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1047,(R Z5234 u127 127),Z1047,Z1047⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6804,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3018,Z7641,Z3018,Z3018⟩⟩,⟨⟨(R Z491 u90 90),(R Z4754 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u96 Z1210 96),(R Z5391 u90 90),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u107 Z2238 107),Z6942,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3446⟩,⟨⟨Z635,(R (R Z4951 u90 90) u127 127),Z635,Z635⟩,⟨Z1566,Z5653,Z1566,Z1566⟩,⟨Z2576,(R Z7135 u28 28),Z2576,Z2576⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z699 u94 94),Z5008,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2638,Z7201,Z2638,Z2638⟩⟩,⟨⟨(R Z191 u84 84),(R Z4145 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z882,(R (R Z5156 u84 84) u127 127),Z882,Z882⟩,⟨(R u40 Z1837 40),(R (R (R Z5845 u48 48) u112 112) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7473,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4526 u48 48) u112 112),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1088,(R (R (R Z5297 u48 48) u112 112) u127 127),Z1088,Z1088⟩,⟨(R u40 Z2053 40),(R Z6844 u28 28),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3319,(R Z7739 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z550,Z4864,Z550,Z550⟩,⟨Z1368,(R (R Z5414 u90 90) u127 127),Z1368,Z1368⟩,⟨Z2310,(R Z6995 u28 28),Z2310,Z2310⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z733 71),(R Z5044 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R Z5714 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,(R Z7256 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z272,(R (R Z4225 u48 48) u112 112),Z272,Z272⟩,⟨Z940,(R (R (R Z5190 u84 84) u120 120) u124 124),Z940,Z940⟩,⟨Z1895,(R (R (R Z5872 u120 120) u124 124) u127 127),Z1895,Z1895⟩,⟨Z2851,Z7521,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4658 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R Z5328 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6886,Z2151,Z2151⟩,⟨Z3372,Z7776,Z3372,Z3372⟩⟩,⟨⟨Z580,(R Z4915 u84 84),Z580,Z580⟩,⟨Z1391,Z5483,Z1391,Z1391⟩,⟨(R (R Z2422 u43 43) u48 48),Z7059,(R (R Z2422 u43 43) u48 48),(R (R Z2422 u43 43) u48 48)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R Z1789 u43 43),(R (R Z5769 u48 48) u112 112),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2675,Z7298,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z305 7),(R Z4296 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z982,Z5208,Z982,Z982⟩,⟨Z1924,Z6757,Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z7593 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,(R Z4712 u120 120),Z462,Z462⟩,⟨(R u71 Z1174 71),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2223 107),Z6910,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3420,Z7842,Z3420,Z3420⟩⟩,⟨⟨Z597,(R Z4936 u127 127),Z597,Z597⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5531 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2525 57),Z7107,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3661⟩⟩,⟨⟨⟨Z141,(R (R Z4021 u48 48) u112 112),Z141,Z141⟩,⟨(R u1 Z828 1),(R Z5133 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1821,(R (R Z5819 u48 48) u112 112),Z1821,Z1821⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7436 u98 98),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4367 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1054,(R (R Z5261 u48 48) u112 112),Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R Z6810 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z7684,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z514,(R (R Z4765 u84 84) u120 120),Z514,Z514⟩,⟨(R u57 Z1239 57),(R (R Z5396 u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z6961 u28 28),Z2242,Z2242⟩,Z3470⟩,⟨⟨Z647,Z4967,Z647,Z647⟩,⟨Z1572,Z5658,Z1572,Z1572⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7148 u98 98),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z5016,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5697 u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2644,Z7220,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5173 u48 48) u84 84) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1854,(R (R (R Z5849 u48 48) u112 112) u127 127),Z1854,Z1854⟩,⟨Z2826,Z7488,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4564 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,(R Z5302 u127 127),Z1103,Z1103⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,⟨Z3326,(R (R Z7744 u28 28) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z557,(R Z4880 u120 120),Z557,Z557⟩,⟨Z1373,(R (R Z5447 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2332,(R Z7014 u98 98),Z2332,Z2332⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z742 71),(R (R Z5055 u120 120) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R (R Z5733 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2663,(R Z7265 u98 98),Z2663,Z2663⟩⟩,⟨⟨Z288,(R Z4251 u127 127),Z288,Z288⟩,⟨Z961,(R Z5194 u90 90),Z961,Z961⟩,⟨Z1902,(R Z6721 u28 28),Z1902,Z1902⟩,⟨(R (R Z2873 u120 120) u127 127),Z7555,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R Z5336 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z6890,Z2166,Z2166⟩,⟨Z3378,(R Z7799 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z585,Z4922,Z585,Z585⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5489 u48 48) u112 112),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R Z2427 u43 43),Z7067,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z787 96),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u107 Z1793 107),(R (R (R Z5773 u48 48) u112 112) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2680,Z7305,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4310 u90 90) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z992 u28 28),(R Z5221 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u40 Z1937 40),(R Z6785 u98 98),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7605 u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z477,(R Z4735 u90 90),Z477,Z477⟩,⟨Z1189,(R (R (R Z5375 u48 48) u90 90) u112 112),Z1189,Z1189⟩,⟨(R u107 Z2228 107),Z6923,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3427⟩,⟨⟨Z620,(R Z4942 u90 90),Z620,Z620⟩,⟨(R Z1499 u125 125),(R (R Z5559 u48 48) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2542 121),Z7119,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩⟩,⟨⟨⟨Z162,Z4075,Z162,Z162⟩,⟨(R u65 Z847 65),(R (R Z5137 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1825 40),(R Z5829 u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2735,(R (R Z7445 u28 28) u98 98),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4396 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1064,Z5272,Z1064,Z1064⟩,⟨(R u7 Z1997 7),Z6817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7696 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4777 u48 48) u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z6978,Z2262,Z2262⟩,Z3475⟩,⟨⟨Z652,Z4975,Z652,Z652⟩,⟨Z1579,(R (R Z5665 u48 48) u112 112),Z1579,Z1579⟩,⟨(R (R Z2610 u98 98) u122 122),Z7168,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z713 7),(R Z5020 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5701 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,(R Z7238 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4179 u84 84) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5854 u120 120),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2834,Z7497,Z2834,Z2834⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4650 u48 48) u112 112),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1123 u94 94),(R (R Z5310 u120 120) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6861 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z7752 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4886 u48 48) u112 112) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1381,(R Z5453 u127 127),Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z7032,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R (R (R Z5737 u48 48) u112 112) u127 127),Z1734,Z1734⟩,⟨Z2667,Z7272,Z2667,Z2667⟩⟩,⟨⟨Z292,(R Z4260 u90 90),Z292,Z292⟩,⟨(R Z968 u84 84),(R Z5200 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1909,Z6733,Z1909,Z1909⟩,⟨(R Z2877 u127 127),(R Z7578 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z440,(R (R (R Z4671 u48 48) u112 112) u127 127),Z440,Z440⟩,⟨(R u71 Z1158 71),(R Z5352 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6894,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3385,(R Z7804 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z589,Z4927,Z589,Z589⟩,⟨(R u30 Z1455 30),(R (R (R Z5493 u48 48) u112 112) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2507,Z7078,Z2507,Z2507⟩,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z798 96),(R Z5104 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u107 Z1799 107),(R Z5780 u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2684,(R Z7360 u28 28),Z2684,Z2684⟩⟩,⟨⟨(R u71 Z318 71),Z4325,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1030,(R (R Z5228 u48 48) u112 112),Z1030,Z1030⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z6795,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7632,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4748 u120 120),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1205,(R (R Z5379 u90 90) u120 120),Z1205,Z1205⟩,⟨(R u107 Z2234 107),Z6935,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3439⟩,⟨⟨Z628,(R Z4947 u90 90),Z628,Z628⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5568 u48 48) u112 112),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2550 121),Z7127,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3694⟩⟩,⟨⟨⟨Z166,(R (R Z4096 u48 48) u112 112),Z166,Z166⟩,⟨(R u65 Z854 65),(R Z5144 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1829 40),(R (R Z5837 u124 124) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7452 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4418 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1073,(R (R Z5285 u48 48) u112 112),Z1073,Z1073⟩,⟨(R u71 Z2021 71),(R Z6831 u98 98),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7708 u98 98),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4796 u90 90) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u30 Z1294 30),(R (R Z5405 u90 90) u120 120),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2268 u48 48),Z6983,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3503⟩,⟨⟨Z657,Z4992,Z657,Z657⟩,⟨(R u96 Z1585 96),(R Z5671 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2619,Z7185,Z2619,Z2619⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36737 ok36737)
