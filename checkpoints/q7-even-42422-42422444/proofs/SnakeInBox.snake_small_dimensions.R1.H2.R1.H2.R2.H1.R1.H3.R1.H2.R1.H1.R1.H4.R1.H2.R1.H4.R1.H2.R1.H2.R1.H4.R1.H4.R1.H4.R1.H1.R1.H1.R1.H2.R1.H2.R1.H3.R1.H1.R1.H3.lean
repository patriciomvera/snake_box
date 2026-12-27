import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s27164 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117004866834595916) (lf 155653) (lf 155653)) (node (lf 2751782921) (lf 1035947767908483112) (lf 2751782921) (lf 2751782921)) (node (lf 123709085573321) (lf 8855473095452583051340) (lf 123709085573321) (lf 123709085573321)) (node (lf 13651140118578578866258) (lf 6125057710773940551712) (lf 13651140118578578866258) (lf 13651140118578578866258))) (node (node (lf 774704907479523460) (lf 8043681219631762702360) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1080961229026328720) (lf 8486529189186280128556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769369) (lf 8855491124144743727206) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 891820483057057854) (lf 3293455) (lf 3293455))) (node (node (lf 117658348609670) (lf 1053928081825644572) (lf 117658348609670) (lf 117658348609670)) (node (lf 125907840344261) (lf 954873077803057210) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944727638820388896) (lf 7305649318299359805448) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342681)) (node (node (lf 6375596059) (lf 1035922479140667432) (lf 6375596059) (lf 6375596059)) (node (lf 120410416455883) (lf 8855446067257749012544) (lf 120410416455883) (lf 120410416455883)) (node (lf 129758144315562) (lf 6493929535256949604372) (lf 129758144315562) (lf 129758144315562)) (lf 1116976279532273688))) (node (node (node (lf 2483134469) (lf 1035951068658057312) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 1117021358502264872) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 17181909176) (lf 747687704002871332) (lf 17181909176) (lf 17181909176))) (node (node (lf 927837191354318982) (lf 8265105198911463276568) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 136902151184537) (lf 1053947873035026486) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241869909) (lf 101165808132128) (lf 6241869909) (lf 6241869909)) (lf 3375389)) (node (node (lf 101715631349911) (lf 8855301932278463594524) (lf 101715631349911) (lf 101715631349911)) (node (lf 47834058006599) (lf 1026937269984591930) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181492323) (lf 999900281473581064) (lf 7181492323) (lf 7181492323)) (lf 3424613)) (node (node (lf 87045020344130017658339344) (lf 119852807700520) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 59928820162629) (lf 9150503904843137646664) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726061) (lf 891794095985967124) (lf 15906726061) (lf 15906726061)) (lf 109960223064104))) (node (node (node (lf 188423) (lf 774702701744554008) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 1080958476085575724) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 120960574849172) (lf 8855464093750886432854) (lf 120960574849172) (lf 120960574849172)) (node (lf 17181819102) (lf 909828290939273254) (lf 17181819102) (lf 17181819102))) (node (node (lf 11879587985) (lf 8855491081263790243864) (lf 11879587985) (lf 11879587985)) (node (lf 34638576148527) (lf 963886874261880886) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045)) (lf 3408183)) (node (node (lf 10604478619) (lf 8265096193911231774748) (lf 10604478619) (lf 10604478619)) (node (lf 1646665) (lf 1117018059967332410) (lf 1646665) (lf 1646665)) (node (lf 15973802150) (lf 5903633720499123699724) (lf 15973802150) (lf 15973802150)) (lf 3252619)) (node (node (lf 123708011454617) (lf 1116998268757737512) (lf 123708011454617) (lf 123708011454617)) (node (lf 130306155323533) (lf 8855446071655795523656) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194319) (lf 828753600967917590) (lf 16175194319) (lf 16175194319)) (lf 116557292929078))) (node (node (node (lf 900803497552822404) (lf 954846689523843096) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416605737) (lf 8486421102795223040044) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 9150639022727563657306) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 936849889374634032) (lf 3318163) (lf 3318163))) (node (node (lf 117108525703317) (lf 774704901707366428) (lf 117108525703317) (lf 117108525703317)) (node (lf 13356277955) (lf 1035953265466703926) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 828744803935240200) (lf 15101321375) (lf 15101321375)) (lf 3162439)) (node (node (lf 85837127663781805736230924) (lf 8855464061865049227292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4899512329) (lf 8486421113790339317824) (lf 4899512329) (lf 4899512329)) (node (lf 7584129065) (lf 828759097855049740) (lf 7584129065) (lf 7584129065)) (lf 3383707)) (node (node (lf 15369281669) (lf 1080976068271767592) (lf 15369281669) (lf 15369281669)) (node (lf 14966989007) (lf 9150539935839179931724) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 891795195497594902) (lf 132507191877809) (lf 132507191877809)) (lf 1080969472745799744)))) (node (node (node (node (lf 286739) (lf 1026937272333533268) (lf 286739) (lf 286739)) (node (lf 3288670217) (lf 1026943867054456872) (lf 3288670217) (lf 3288670217)) (node (lf 114912724066449) (lf 9150666036628746534988) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 828753601639006240) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828892453707908) (lf 9150485864056349065240) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515685) (lf 8855473077860397006892) (lf 1515685) (lf 1515685)) (node (lf 52232909840411) (lf 720650715424620552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 7453376426261984362564) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346069) (lf 900805692213379100) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907571875973) (lf 1026930672914726970) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025113761) (lf 7305658325498614562824) (lf 123710025113761) (lf 123710025113761)) (lf 3473755)) (node (node (lf 10805829783) (lf 109955995058216) (lf 10805829783) (lf 10805829783)) (node (lf 120410416439491) (lf 9150611986836148224064) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742821) (lf 828750302298767380) (lf 7315742821) (lf 7315742821)) (lf 918820094950866972))) (node (node (node (lf 10000343173) (lf 1080989262411497479) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 900814488306368556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 9150611997831264501844) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 101166076330020) (lf 1007725) (lf 1007725))) (node (node (lf 2214731785) (lf 9150548914451132366872) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751533025091626) (lf 981894675969933366) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6510321741) (lf 792724802137096230) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 6789122479188201341064) (lf 8043681221830785957916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 118210990497987) (lf 1080981565829988410) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637)) (lf 3359083)) (node (node (lf 123705863954589) (lf 131948912001064) (lf 123705863954589) (lf 123705863954589)) (node (lf 100344827939109294114897932) (lf 8634031099575349706824) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 6272586621870053474326) (lf 15906676941) (lf 15906676941)) (lf 123154362794024))) (node (node (node (lf 1237127) (lf 963853888912687128) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 8486367059599694495788) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 8855491115348650704982) (lf 48934106488855) (lf 48934106488855)) (node (lf 1949918) (lf 882796792335859750) (lf 1949918) (lf 1949918))) (node (node (lf 1543675923) (lf 85765531172892) (lf 1543675923) (lf 1543675923)) (node (lf 11806208975238779502624) (lf 1053958868151468086) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1826911) (lf 5682263782215928414216) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 14631026843) (lf 9150539909450900865052) (lf 14631026843) (lf 14631026843)) (node (lf 40136939708425) (lf 1080992560946430010) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584145509) (lf 693631312589963276) (lf 7584145509) (lf 7584145509)) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 981894675969933352) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8117504253868195217548) (lf 9150611991234194735176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 828759098526138390) (lf 16040943791) (lf 16040943791)) (lf 126452897726518))) (node (node (node (lf 352267) (lf 1053925882802389016) (lf 352267) (lf 352267)) (node (lf 62126769446953) (lf 7896161321232462676012) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348761) (lf 9150612004428334268512) (lf 53332287348761) (lf 53332287348761)) (node (lf 3383707) (lf 882802289893998640) (lf 3383707) (lf 3383707))) (node (node (lf 10537312389) (lf 7822194192156302082076) (lf 10537312389) (lf 10537312389)) (node (lf 1613893) (lf 1053968763756265526) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 828747002958528520) (lf 14967070927) (lf 14967070927)) (lf 3490125)) (node (node (lf 88521223348365) (lf 8855491083462813499420) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973286921) (lf 8043735284817523802176) (lf 5973286921) (lf 5973286921)) (node (lf 8121098313) (lf 882806691430170636) (lf 8121098313) (lf 8121098313)) (lf 83571943735320)) (node (node (lf 30239724199971) (lf 1008922871206674472) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714443) (lf 8486484170782192386124) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731837104) (lf 999881586957287446) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 963880280480464968)))) (node (node (node (node (lf 1106053) (lf 981902375571374166) (lf 1106053) (lf 1106053)) (node (lf 11678351531) (lf 1035953265466703912) (lf 11678351531) (lf 11678351531)) (node (lf 132505178546321) (lf 8855401042256591503444) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 891813892027105312) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 9150503878454858579992) (lf 1433745) (lf 1433745)) (node (lf 12349374612) (lf 9150666019036560490540) (lf 12349374612) (lf 12349374612)) (node (lf 104576584816600607743361050) (lf 720652914447876108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 909834882774548548) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 1026906483658801180) (lf 18143619751945) (lf 18143619751945)) (node (lf 125908377182341) (lf 1117002666804314170) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 828759097586614280) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342687)) (node (node (lf 14966579351) (lf 125351036895272) (lf 14966579351) (lf 14966579351)) (node (lf 1053955576194228418) (lf 9150639008433912496192) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7584194637) (lf 747678907909849108) (lf 7584194637) (lf 7584194637)) (lf 1026906486007955484))) (node (node (node (lf 11074117765) (lf 1117019160485757030) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1080958476085542956) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 8855491114249139077204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 893021) (lf 936838888352776228) (lf 893021) (lf 893021))) (node (node (lf 5436088337) (lf 8855446045267516456984) (lf 5436088337) (lf 5436088337)) (node (lf 4094124077) (lf 1080973869248479286) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 936845487368699952) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 828750302635278472) (lf 9150485866255372320796) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 127007486173379) (lf 1080983764853276730) (lf 127007486173379) (lf 127007486173379)) (node (lf 15839568036) (lf 891787498916200456) (lf 15839568036) (lf 15839568036)) (lf 3408241)) (node (node (lf 88521223381137) (lf 954868679756480552) (lf 88521223381137) (lf 88521223381137)) (node (lf 114912724082829) (lf 8265105225299742343240) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999)) (lf 136348502523944))) (node (node (node (lf 79790579942186610048679940) (lf 1053925882802274328) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 9150593986731289870426) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105537) (lf 936839987864404006) (lf 2105537) (lf 2105537))) (node (node (lf 46731190509587) (lf 954848888546983964) (lf 46731190509587) (lf 46731190509587)) (node (lf 141300197695665) (lf 1053959967663112246) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690001999) (lf 828743704423596040) (lf 53332690001999) (lf 53332690001999)) (lf 3522875)) (node (node (lf 33537319477275) (lf 8855419025868775440412) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973286983) (lf 7822320312737077985344) (lf 5973286983) (lf 5973286983)) (node (lf 8121098343) (lf 738667310608580620) (lf 8121098343) (lf 8121098343)) (lf 3219847)) (node (node (lf 2617548835) (lf 1053952271081603112) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898083468) (lf 8855491107652069310536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 936849887629803542) (lf 1974385) (lf 1974385)) (lf 109960223064122))) (node (node (node (lf 42334217805837) (lf 1116976278525132824) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 8855392013067104190508) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332425) (lf 9150639026026098540640) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 108863999754302) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 8855211860285916020764) (lf 1237015) (lf 1237015)) (node (lf 55531042086981) (lf 1117021358502264886) (lf 55531042086981) (lf 55531042086981)) (node (lf 8265145767599913156766) (lf 6125039683181291503624) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424597)) (node (node (lf 720662262378037388) (lf 94561892663336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 936859236700815496) (lf 8855392024062220468288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076604459) (lf 882782498684698636) (lf 61030076604459) (lf 61030076604459)) (lf 918817895927611416)) (node (node (lf 11678310534) (lf 1080980466318344232) (lf 11678310534) (lf 11678310534)) (node (lf 1712209) (lf 8486511192379956658252) (lf 1712209) (lf 1712209)) (node (lf 1153054011597390000) (lf 828753601236353050) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1035937874518523976)))) (node (node (node (node (lf 872488965) (lf 1035947770123173978) (lf 872488965) (lf 872488965)) (node (lf 15704899755) (lf 1053968763756265512) (lf 15704899755) (lf 15704899755)) (node (lf 8855378520966094717072) (lf 8412724220483030745172) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2097401) (lf 891800693055733792) (lf 2097401) (lf 2097401))) (node (node (lf 1695879) (lf 8486457120597125791768) (lf 1695879) (lf 1695879)) (node (lf 1396180759362191382) (lf 125351036928054) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 120960977551514) (lf 909809595953266710) (lf 120960977551514) (lf 120960977551514)) (node (lf 3490073) (lf 999907975236354118) (lf 3490073) (lf 3490073))) (node (node (lf 10330573011789929414664) (lf 7527136358968959959068) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 1035940071326974010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564843680) (lf 882806691161735176) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490145)) (node (node (lf 53328528777241) (lf 136347495350312) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 101165002588180) (lf 7315497005) (lf 7315497005)) (lf 94567060045864))) (node (node (node (lf 13221798021) (lf 8412417942723020161048) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 981879282807029804) (lf 130303739076749) (lf 130303739076749)) (node (lf 14765695172) (lf 8412724221582542372950) (lf 14765695172) (lf 14765695172)) (node (lf 2105565) (lf 7453277330577507614758) (lf 2105565) (lf 2105565))) (node (node (lf 14026940557) (lf 8855464059666025971736) (lf 14026940557) (lf 14026940557)) (node (lf 4094009373) (lf 1035940071326974006) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 5903588682303826657288) (lf 14832853149) (lf 14832853149)) (lf 3522861)) (node (node (lf 85231410240267290920763402) (lf 8486421093999130017820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8486430125394151096454) (lf 1117015860944044090) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 8191291192222633558024) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 123705863938193) (lf 1026926274868150312) (lf 123705863938193) (lf 123705863938193)) (node (lf 121510062301381) (lf 8855419050058031251528) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192090831) (lf 828752501456273430) (lf 132507192090831) (lf 132507192090831)) (lf 1080958477629521964))) (node (node (node (lf 110511187435657) (lf 7822194189957278826520) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452199) (lf 8855337969871575646252) (lf 11745452199) (lf 11745452199)) (node (lf 122060220711062) (lf 9150612001129799385178) (lf 122060220711062) (lf 122060220711062)) (node (lf 17248952545) (lf 792726998811541546) (lf 17248952545) (lf 17248952545))) (node (node (lf 83418980732527781374738436) (lf 1035913683047612444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140750441873568) (lf 1053962166686400566) (lf 140750441873568) (lf 140750441873568)) (node (lf 15101321435) (lf 666607517547266056) (lf 15101321435) (lf 15101321435)) (lf 3440961)) (node (node (lf 33537319477269) (lf 8855446047466539712540) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436416069) (lf 8855337980866691924032) (lf 5436416069) (lf 5436416069)) (node (lf 8121016361) (lf 7453232280287582666764) (lf 8121016361) (lf 8121016361)) (lf 3441021)) (node (node (lf 10773096719422698307588) (lf 1008918473160097832) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449731147) (lf 8265096220299510841420) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107217) (lf 82469278171158) (lf 132507192107217) (lf 132507192107217)) (lf 136348502523962))) (node (node (node (lf 112710479126669) (lf 9150449835259330035736) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 9150566939844758159404) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972287513) (lf 9150621013826612281444) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 107764488273988) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279848181766) (lf 918820090991263772) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 117111747289283) (lf 1035933474257109050) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 720650713075810312) (lf 53332287299617) (lf 53332287299617)) (lf 3359063)) (node (node (lf 990879889489035404) (lf 954857684640038952) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 114362699776136) (lf 8855401031261475225664) (lf 114362699776136) (lf 114362699776136)) (node (lf 109412288167125515646877738) (lf 8781541968785162420236) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1008889888475185176)) (node (node (lf 22542605918217) (lf 1035945568885194792) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192777) (lf 8634103159368411021388) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 936849887898239002) (lf 974947) (lf 974947)) (lf 963882479503720524))))) (node (node (node (node (node (lf 286725) (lf 963886877550231636) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 1053962166686400552) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178595529) (lf 9150621000632472748108) (lf 132505178595529) (lf 132505178595529)) (node (lf 991349) (lf 6493992592248802672672) (lf 991349) (lf 991349))) (node (node (lf 918820095555379332) (lf 8265042148516679974936) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8855301943827497320592) (lf 8634103141776224976940) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426767385) (lf 9150639029324633423974) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178773) (lf 107758045659198) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 1080949679992520732) (lf 1253401) (lf 1253401)) (node (lf 112713432342661) (lf 963880277192015930) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212113) (lf 738665111585325064) (lf 123710025212113) (lf 123710025212113)) (lf 3359067)) (node (node (lf 4228112407) (lf 1080958476085461032) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 9150593972437638709312) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857655943338) (lf 828744804740546580) (lf 130857655943338) (lf 130857655943338)) (lf 85770966990876))) (node (node (node (lf 2483200005) (lf 1080987064931844192) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 1117024657037197352) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 828755800930730020) (lf 1007723) (lf 1007723))) (node (node (lf 1140957193) (lf 8412679151501408124952) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261784) (lf 1116998268757737526) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869901) (lf 101165808181280) (lf 6241869901) (lf 6241869901)) (lf 3391773)) (node (node (lf 88520954912905) (lf 9150449837458353291292) (lf 88520954912905) (lf 88520954912905)) (node (lf 56630687899719) (lf 1035944469373550650) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 891787497708175368) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 87046200935750735069642768) (lf 125351036928040) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 100344827939109294114947140) (lf 7896161336625625464904) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 8781541973183208931348) (lf 16175177957) (lf 16175177957)) (lf 112159246352424))) (node (node (node (lf 319495) (lf 864774695634141208) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 1116987273641410604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 9150611998930776129622) (lf 1761367) (lf 1761367)) (node (lf 2097390) (lf 101166210547750) (lf 2097390) (lf 2097390))) (node (node (lf 14027071633) (lf 9150638986443679940632) (lf 14027071633) (lf 14027071633)) (node (lf 1581121) (lf 1008922871206674486) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 828739306377019400) (lf 14832803997) (lf 14832803997)) (lf 3424567)) (node (node (lf 119857371906203) (lf 8412670146501176623132) (lf 119857371906203) (lf 119857371906203)) (node (lf 44535120453701) (lf 1053968763756265530) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503769766) (lf 7305586270103599759372) (lf 15503769766) (lf 15503769766)) (lf 3375481)) (node (node (lf 123708011454609) (lf 918844280247222312) (lf 123708011454609) (lf 123708011454609)) (node (lf 121509793800333) (lf 9150593976835685220424) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 7305658333195195957270) (lf 16175194287) (lf 16175194287)) (lf 117656804573238))) (node (node (node (lf 900803498022609030) (lf 963853888912801816) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 62125695672361) (lf 8633995055385167888428) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106603545) (lf 9150666044325327929434) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 101166881636400) (lf 3482023) (lf 3482023))) (node (node (lf 10268876933) (lf 7084324429206577840156) (lf 10268876933) (lf 10268876933)) (node (lf 13624713411) (lf 1053967664244621366) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 7305586267904576503816) (lf 122610245099727) (lf 122610245099727)) (lf 3227975)) (node (node (lf 88521223397525) (lf 9150611967044938924060) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973352521) (lf 8855355995265201438784) (lf 5973352521) (lf 5973352521)) (node (lf 8121000009) (lf 7305703363693911605260) (lf 8121000009) (lf 8121000009)) (lf 83571943604235)) (node (node (lf 125355869642884) (lf 1117004865827602472) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040730831) (lf 9150548943038434689100) (lf 16040730831) (lf 16040730831)) (node (lf 132507057660081) (lf 8191246163922941165590) (lf 132507057660081) (lf 132507057660081)) (lf 1116998269764829248)))) (node (node (node (node (lf 548883) (lf 1035944471588290644) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1035951066443415592) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 8265105231896812109908) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147479) (lf 747685504979615776) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 8265060162915189489688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515669) (lf 9150620983040286703660) (lf 1515669) (lf 1515669)) (node (lf 104576584825608357357961290) (lf 792708309462679560) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 7674737355146901635140) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 918820090991296540) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377247941) (lf 1035937872303685690) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345490593) (lf 747672310840082440) (lf 141302345490593) (lf 141302345490593)) (lf 3490139)) (node (node (lf 14966595743) (lf 112155286749224) (lf 14966595743) (lf 14966595743)) (node (lf 129207314800843) (lf 8855473088855513284672) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742797) (lf 720657310145576980) (lf 7315742797) (lf 7315742797)) (lf 954848891969896476))) (node (node (node (lf 11074084997) (lf 1080989263955099748) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 918828887084285996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972254741) (lf 8634112170965712289876) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007709) (lf 882795692824231972) (lf 1007709) (lf 1007709))) (node (node (lf 3288473609) (lf 9150566928849641881624) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751533025091610) (lf 1008916274136809526) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6510321693) (lf 909820591069544490) (lf 6510321693) (lf 6510321693)) (lf 3244321)) (node (node (lf 720660063086346376) (lf 8265042150715703230492) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127007083520195) (lf 1117010363385823290) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076771388835266596) (lf 882780299661443080) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441003)) (node (node (lf 106113677910169) (lf 136347495383080) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912724082885) (lf 8855392028460266979400) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 828747003898052630) (lf 15906676909) (lf 15906676909)) (lf 125353386082344))) (node (node (node (lf 1368199) (lf 1008889885857480728) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 8855301941074556616748) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 9150639020528540401750) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105593) (lf 7453376409769309945894) (lf 2105593) (lf 2105593))) (node (node (lf 1812111379) (lf 864776894657396764) (lf 1812111379) (lf 1812111379)) (node (lf 1441187619047604256) (lf 1080980466318344246) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034775) (lf 5903624711100845686792) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 1286173) (lf 9150548916650155622428) (lf 1286173) (lf 1286173)) (node (lf 48933703852103) (lf 1117021358502264890) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121016421) (lf 693631314334793740) (lf 8121016421) (lf 8121016421)) (lf 3506553)) (node (node (lf 8265006124671624773776) (lf 1008916274136809512) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8707800064226900869260) (lf 8634112164368642523208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 792716003695263766) (lf 16040911055) (lf 16040911055)) (lf 128651921014838))) (node (node (node (lf 614411) (lf 1080947480969265176) (lf 614411) (lf 614411)) (node (lf 91880723694654925561987088) (lf 8265096202707324796972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 8855473106447699329120) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 7674737344151785357360) (lf 3178761) (lf 3178761))) (node (node (lf 14295474325) (lf 8043555121041219354652) (lf 14295474325) (lf 14295474325)) (node (lf 46734412161093) (lf 1080990361923141686) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 7305604282303086018568) (lf 14967070879) (lf 14967070879)) (lf 3178833)) (node (node (lf 121506840682645) (lf 9150638988642703196188) (lf 121506840682645) (lf 121506840682645)) (node (lf 114912455614661) (lf 8265096213702441074752) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121098281) (lf 936849886958714892) (lf 8121098281) (lf 8121098281)) (lf 83571943850008)) (node (node (lf 56628540203047) (lf 1026937269984591912) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972615) (lf 8855419052257054507084) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919390896) (lf 828750302701420570) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 981894678989979720)))) (node (node (node (node (lf 1597573) (lf 1008923973335646294) (lf 1597573) (lf 1597573)) (node (lf 128654538801323) (lf 1053967664244621352) (lf 128654538801323) (lf 128654538801323)) (node (lf 132506252353681) (lf 9150548947436481200212) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 909828290536620064) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 7896161310237346398232) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 105557411708982) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 76974069055500) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 936856480538820676) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 1080949679992553500) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412670172896167502018) (lf 981896874993221690) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714698912) (lf 7305703361494888349704) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375457)) (node (node (lf 1318945) (lf 126450682740776) (lf 1318945) (lf 1318945)) (node (lf 1053962173398221003) (lf 9150666030031676768320) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584194605) (lf 7305703368091958116372) (lf 7584194605) (lf 7584194605)) (lf 1035913685262712860))) (node (node (node (lf 13221601413) (lf 1117024658043895920) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 1116987273641377836) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726246480931749908) (lf 9150639019429028773972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 761917) (lf 7453250308979743342630) (lf 761917) (lf 761917))) (node (node (lf 9731940489) (lf 9150593950447406153752) (lf 9731940489) (lf 9731940489)) (node (lf 4094124061) (lf 1117002666804314166) (lf 4094124061) (lf 4094124061)) (node (lf 15101305051) (lf 936856482887630916) (lf 15101305051) (lf 15101305051)) (lf 3309863)) (node (node (lf 828750302635262088) (lf 7822338307344378200092) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 127008023044291) (lf 1117012562409111610) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369535652) (lf 8191246156226359771144) (lf 15369535652) (lf 15369535652)) (lf 3457393)) (node (node (lf 106113677893785) (lf 963875879145439272) (lf 106113677893785) (lf 106113677893785)) (node (lf 121509793849541) (lf 8486466154184659615816) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929895) (lf 720658409657204758) (lf 62129856929895) (lf 62129856929895)) (lf 94567060127788))) (node (node (node (lf 79791760533807327459983364) (lf 1080947480969150488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 8265042159511796252716) (lf 11879702699) (lf 11879702699)) (node (lf 14899929286) (lf 8486529214475047567450) (lf 14899929286) (lf 14899929286)) (node (lf 17249018097) (lf 999890383050309670) (lf 17249018097) (lf 17249018097))) (node (node (lf 46731190542357) (lf 981870486713860124) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197695649) (lf 1080981565829988406) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690001951) (lf 7231790284410349322248) (lf 53332690001951) (lf 53332690001951)) (lf 3350935)) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 7896107289032050409536) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584145481) (lf 6272640659568023879692) (lf 7584145481) (lf 7584145481)) (lf 3375485)) (node (node (lf 2886000675) (lf 1080973869248479272) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 9150639012831959007304) (lf 5436465223) (lf 5436465223)) (node (lf 7584194641) (lf 101165136805910) (lf 7584194641) (lf 7584194641)) (lf 116557292929082))) (node (node (node (lf 80999653353768227677749252) (lf 7822284261949826400280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607919) (lf 9150539918246993887276) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 9150666047623862812768) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 12348751934) (lf 3293449) (lf 3293449))) (node (node (lf 47832447000599) (lf 9150359765465805717532) (lf 47832447000599) (lf 47832447000599)) (node (lf 112713432342723) (lf 1117024657037197366) (lf 112713432342723) (lf 112713432342723)) (node (lf 1843297) (lf 6493974564656153624584) (lf 1843297) (lf 1843297)) (lf 3473749)) (node (node (lf 990879889489084564) (lf 864785690750451752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 936859236700815496) (lf 9150539929242110165056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 109412288176133265261609034) (lf 7453376395475658784780) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 954846692946640920)) (node (node (lf 15436406918) (lf 1117009263874179112) (lf 15436406918) (lf 15436406918)) (node (lf 53331750395977) (lf 8855446073854818779212) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 7453232287984164061210) (lf 958563) (lf 958563)) (lf 1080973870792310856)))) (node (node (node (node (lf 1409359877) (lf 1080983766396960858) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1080990361923141672) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906966672) (lf 8486511196778003169364) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17181909176) (lf 936836689329520672) (lf 17181909176) (lf 17181909176))) (node (node (lf 1433759) (lf 8855392002071987912728) (lf 1433759) (lf 1433759)) (node (lf 12953526425) (lf 128649974464566) (lf 12953526425) (lf 12953526425)) (node (lf 122060489179290) (lf 82471224541206) (lf 122060489179290) (lf 122060489179290)) (lf 3522841)) (node (node (lf 10330573015638421454856) (lf 8043645193033766928412) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8412670172895966150788) (lf 1080976068271767610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214430625952) (lf 891813890416492552) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3514795)) (node (node (lf 35736342732817) (lf 109955995090984) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535388921925) (lf 8486421118188385828936) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177963) (lf 7305793440084505690132) (lf 16175177963) (lf 16175177963)) (lf 9060139048))) (node (node (node (lf 7231862348606289805445) (lf 8486204919017992585240) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 1008900880973905964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14765695124) (lf 8855446079352376918102) (lf 14765695124) (lf 14765695124)) (node (lf 1941725) (lf 792724799788285990) (lf 1941725) (lf 1941725))) (node (node (lf 10805715081) (lf 9150611964845915668504) (lf 10805715081) (lf 10805715081)) (node (lf 35738356244535) (lf 1053954470104891446) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 6051162634893771505672) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 8855355975473992138780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486466154191170060422) (lf 1035953265466703930) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 999873890375893000) (lf 7449927719) (lf 7449927719)) (lf 3424627)) (node (node (lf 123708011454621) (lf 1035933474257109032) (lf 123708011454621) (lf 123708011454621)) (node (lf 130306155323589) (lf 9150566955237920948296) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 738672808166719510) (lf 132507192090799) (lf 132507192090799)) (lf 1116987274648551468))) (node (node (node (lf 684626317392527492) (lf 7895981166252251250712) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 9150485875051465343020) (lf 16040452267) (lf 16040452267)) (node (lf 122060220711062) (lf 8634112174264247173210) (lf 122060220711062) (lf 122060220711062)) (node (lf 17248952513) (lf 101166478983210) (lf 17248952513) (lf 17248952513))) (node (node (lf 10182981044251920580612) (lf 1053928081825529884) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140750441808032) (lf 1117012562409111606) (lf 140750441808032) (lf 140750441808032)) (node (lf 123710025195679) (lf 6051207670890045292552) (lf 123710025195679) (lf 123710025195679)) (lf 3506497)) (node (node (lf 85837127663781805736280084) (lf 9150593952646429409308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535120437257) (lf 9150485886046581620800) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912811049) (lf 747674509863337996) (lf 6912811049) (lf 6912811049)) (lf 3473789)) (node (node (lf 11611185285) (lf 1026932871938015272) (lf 11611185285) (lf 11611185285)) (node (lf 6375989319) (lf 8412670172889455689804) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 7305793441184017317910) (lf 132507192107185) (lf 132507192107185)) (lf 954868683179196480))) (node (node (node (lf 95118293049477) (lf 7527172385566955733016) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607889) (lf 8412724198492798189612) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865689) (lf 8855491123045232099428) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 936857586492899398) (lf 3244301) (lf 3244301))) (node (node (lf 86871620378758) (lf 981870486713974812) (lf 86871620378758) (lf 86871620378758)) (node (lf 125907840311491) (lf 1080969471201902650) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 6125057697579801018376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408215)) (node (node (lf 2214846487) (lf 963864884028997672) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 9150548936441364922432) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 936825694213242892) (lf 131407411765419) (lf 131407411765419)) (lf 1026904286984699928)) (node (node (lf 2751782949) (lf 1080981565829988392) (lf 2751782949) (lf 2751782949)) (node (lf 101553901283135817486237712) (lf 8855464088253328293964) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 7305793443383040573466) (lf 974931) (lf 974931)) (lf 1026932874287022156))))) (node (node (node (node (node (lf 286731) (lf 981901276059746388) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 1080983764853276712) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556937) (lf 8855491109851092566092) (lf 123709085556937) (lf 123709085556937)) (node (lf 958565) (lf 738678305724858400) (lf 958565) (lf 958565))) (node (node (lf 918828891648401540) (lf 8486403077401597247512) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080969475564880016) (lf 8855464070661142249516) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103972048137830297584074776) (lf 9150666050922397696102) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195157) (lf 936857579513495614) (lf 3195157) (lf 3195157))) (node (node (lf 18143619768341) (lf 1116978477548355612) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377215173) (lf 981894675969933370) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212065) (lf 6494001586253917896712) (lf 123710025212065) (lf 123710025212065)) (lf 3391835)) (node (node (lf 6375596055) (lf 1116987273641295912) (lf 6375596055) (lf 6375596055)) (node (lf 129206375243971) (lf 8486529200181396406336) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941613) (lf 675621313871790100) (lf 1941613) (lf 1941613)) (lf 85770967105564))) (node (node (node (lf 4630683653) (lf 1117015861950873696) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 94561892745260) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 8634103163766457532500) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 765702102512386084) (lf 1007707) (lf 1007707))) (node (node (lf 2214731789) (lf 8486466127796380549144) (lf 2214731789) (lf 2214731789)) (node (lf 33539064422427) (lf 918844280247222326) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869853) (lf 87969185333280) (lf 6241869853) (lf 6241869853)) (lf 3440925)) (node (node (lf 101715631349909) (lf 7527172387765978988572) (lf 101715631349909) (lf 101715631349909)) (node (lf 98531217785703672605851654) (lf 1080980466318344250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693667) (lf 74772696776712) (lf 7315693667) (lf 7315693667)) (lf 3506533)) (node (node (lf 88521357631641) (lf 126450682773544) (lf 88521357631641) (lf 88521357631641)) (node (lf 100344827939109294114947084) (lf 8265096218100487585864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 936830092259754004) (lf 16175177933) (lf 16175177933)) (lf 116557292929064))) (node (node (node (lf 581639) (lf 900803493189976088) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 7379562415175108132908) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 8855473100950141190230) (lf 52232775721031) (lf 52232775721031)) (node (lf 2097374) (lf 7305793449980110340134) (lf 2097374) (lf 2097374))) (node (node (lf 14027202705) (lf 9150666008041444212760) (lf 14027202705) (lf 14027202705)) (node (lf 1441187619047702576) (lf 1026937269984591926) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 7305541231908302716936) (lf 14832738461) (lf 14832738461)) (lf 3522871)) (node (node (lf 119857371906203) (lf 8486457122796149047324) (lf 119857371906203) (lf 119857371906203)) (node (lf 48933166964805) (lf 1080990361923141690) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857387475110) (lf 6125012663782550487052) (lf 130857387475110) (lf 130857387475110)) (lf 3408249)) (node (node (lf 7084274890716363292816) (lf 954873077803057192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 130305886822541) (lf 8486529204579442917448) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943847) (lf 747680007421476886) (lf 16040943847) (lf 16040943847)) (lf 119855827861558))) (node (node (node (lf 106507) (lf 1026904284635512856) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 8855355984270085161004) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348809) (lf 8486529217773582450784) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 96762929332272) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235077) (lf 7379472334386467536924) (lf 117108257235077) (lf 117108257235077)) (node (lf 13624729795) (lf 1080989262411497526) (lf 13624729795) (lf 13624729795)) (node (lf 14967070935) (lf 675614716802023432) (lf 14967070935) (lf 14967070935)) (lf 3293511)) (node (node (lf 88521223397517) (lf 8855473069064303984668) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852041) (lf 9150503900445091135552) (lf 48933703852041) (lf 48933703852041)) (node (lf 8120999977) (lf 792710506137124876) (lf 8120999977) (lf 8120999977)) (lf 123154362793995)) (node (node (lf 30239724216359) (lf 963886874261880872) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893198023) (lf 8265123241897275113548) (lf 13893198023) (lf 13893198023)) (node (lf 141303419117745) (lf 909809594007109654) (lf 141303419117745) (lf 141303419117745)) (lf 918844284206678088)))) (node (node (node (node (lf 548899) (lf 1080980467862077524) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 1080987063388209192) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353737) (lf 8412679184486756958292) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147447) (lf 828755800662294560) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 8412634115505134338072) (lf 1187975) (lf 1187975)) (node (lf 1351829) (lf 8855491092258906521644) (lf 1351829) (lf 1351829)) (node (lf 104576584825608357357961242) (lf 74775045799944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 891820484265033796) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233367) (lf 981870486714007580) (lf 48930482233367) (lf 48930482233367)) (node (lf 117111747289221) (lf 1053952271081603130) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 6494019600652427411464) (lf 123709890896033) (lf 123709890896033)) (lf 3539291)) (node (node (lf 10671579287) (lf 116553870131240) (lf 10671579287) (lf 10671579287)) (node (lf 129207314768067) (lf 9150620994035402981440) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 6494001592850987663380) (lf 7315742765) (lf 7315742765)) (lf 963856091224653852))) (node (node (node (lf 13221568645) (lf 1080989262411497483) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 1026915279751790636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632900) (lf 8855473099850629562452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007677) (lf 7674737337554715590692) (lf 1007677) (lf 1007677))) (node (node (lf 5435957257) (lf 8412724187497681911832) (lf 5435957257) (lf 5435957257)) (node (lf 11585104750433446215706) (lf 1035937872303685686) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6241820749) (lf 101166881873968) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 828750302635278484) (lf 8486403079600620503068) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 127007486189767) (lf 1035947767908483130) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307497435301) (lf 7453376393276635529224) (lf 130307497435301) (lf 130307497435301)) (lf 3457387)) (node (node (lf 123705863954585) (lf 900825483422728232) (lf 123705863954585) (lf 123705863954585)) (node (lf 121510062301387) (lf 9150539933640156676168) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 7453178242589612261398) (lf 15906480301) (lf 15906480301)) (lf 126452897726504))) (node (node (node (lf 1630343) (lf 1026904284635398168) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 9150449846254446313516) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105585) (lf 7674737338654227218470) (lf 2105585) (lf 2105585))) (node (node (lf 1812127763) (lf 900805692213231644) (lf 1812127763) (lf 1812127763)) (node (lf 1441187618913386528) (lf 1117009263874179126) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690034767) (lf 6124985639985762959368) (lf 53332690034767) (lf 53332690034767)) (lf 3473723)) (node (node (lf 18143888236565) (lf 8265123215508996046876) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436416071) (lf 1117024657037197370) (lf 5436416071) (lf 5436416071)) (node (lf 6913040457) (lf 828750301761896460) (lf 6913040457) (lf 6913040457)) (lf 3539321)) (node (node (lf 8265006124671624741008) (lf 1026930672914726952) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8707854109071898132620) (lf 8855473093253559795784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 101165136592918) (lf 16040911023) (lf 16040911023)) (lf 131950455947318))) (node (node (node (lf 1155085) (lf 1116976278525100056) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 8412670155297269645356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106505241) (lf 9150621011627589025888) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 891809489148756016) (lf 3211529) (lf 3211529))) (node (node (lf 14295408773) (lf 8412490002516081475612) (lf 14295408773) (lf 14295408773)) (node (lf 55530505183301) (lf 1117019159478976566) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038159) (lf 693629115311538184) (lf 14967038159) (lf 14967038159)) (lf 3375445)) (node (node (lf 121506840682637) (lf 9150666010240467468316) (lf 121506840682637) (lf 121506840682637)) (node (lf 114912455598217) (lf 8412670166292385923136) (lf 114912455598217) (lf 114912455598217)) (node (lf 7583899689) (lf 101164465717260) (lf 7583899689) (lf 7583899689)) (lf 83571943882776)) (node (node (lf 88858040197222780681601030) (lf 1035944469373550632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714439) (lf 9150566957436944203852) (lf 16040714439) (lf 16040714439)) (node (lf 9445818464107209818288) (lf 720660608680460314) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1008916276754251848)))) (node (node (node (node (lf 1597575) (lf 1080981567373705302) (lf 1597575) (lf 1597575)) (node (lf 128654538801323) (lf 1080989262411497512) (lf 128654538801323) (lf 128654538801323)) (node (lf 8855446076609906966728) (lf 8265123246295321624660) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2039929) (lf 936849888300892192) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 8265096191712208519192) (lf 1302663) (lf 1302663)) (node (lf 1396180759832092710) (lf 109955995090998) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 122060556427466) (lf 720657312494387220) (lf 122060556427466) (lf 122060556427466)) (node (lf 3326231) (lf 909835982286176326) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233353) (lf 1116978477548388380) (lf 48930482233353) (lf 48930482233353)) (node (lf 7822338331541218279556) (lf 1008918473160097850) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564941984) (lf 792708307113869320) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408225)) (node (node (lf 53328528793625) (lf 128649974431784) (lf 53328528793625) (lf 53328528793625)) (node (lf 1053962173263995074) (lf 7822338331533634011208) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7315693645) (lf 792714904183635988) (lf 7315693645) (lf 7315693645)) (lf 1080949681536499740))) (node (node (node (lf 11074183301) (lf 702645107438092312) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 864785690750566444) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400518164) (lf 9150666041026793046100) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020074998952721350716) (lf 828759099599880230) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10805715085) (lf 8486529178191163850776) (lf 10805715085) (lf 10805715085)) (node (lf 4362575917) (lf 981896874993221686) (lf 4362575917) (lf 4362575917)) (node (lf 14832853205) (lf 5460866824533992112136) (lf 14832853205) (lf 14832853205)) (lf 3375405)) (node (node (lf 1269787) (lf 8265060165114212745244) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 1026943867054456890) (lf 127008023109831) (lf 127008023109831)) (node (lf 129757741613220) (lf 909801897425715208) (lf 129757741613220) (lf 129757741613220)) (lf 3482023)) (node (node (lf 123705863938201) (lf 981890277923356712) (lf 123705863938201) (lf 123705863938201)) (node (lf 130305886871749) (lf 8855401035659521736776) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090855) (lf 6125057705276382412822) (lf 132507192090855) (lf 132507192090855)) (lf 900814492534374444))) (node (node (node (lf 79791760605869320014209030) (lf 1116976278524985368) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879702695) (lf 8486403088396713525292) (lf 11879702695) (lf 11879702695)) (node (lf 14899929238) (lf 8634103167064992415834) (lf 14899929238) (lf 14899929238)) (node (lf 17249018081) (lf 828759099868315690) (lf 17249018081) (lf 17249018081))) (node (node (lf 46731190509573) (lf 1008892084880736284) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115221553312) (lf 1117010363385823286) (lf 106115221553312) (lf 106115221553312)) (node (lf 105784551419033653416149022) (lf 7305577260705321746440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375425)) (node (node (lf 33537051025429) (lf 8412724189696705167388) (lf 33537051025429) (lf 33537051025429)) (node (lf 4899528713) (lf 8265042170506912530496) (lf 4899528713) (lf 4899528713)) (node (lf 7584145449) (lf 6494001588452941152268) (lf 7584145449) (lf 7584145449)) (lf 3391869)) (node (node (lf 1351717) (lf 1117002666804314152) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 9150666034429723279432) (lf 6376005711) (lf 6376005711)) (node (lf 7583965233) (lf 999900282413105174) (lf 7583965233) (lf 7583965233)) (lf 117656804573242))) (node (node (node (lf 81000833945388945089052676) (lf 7896071238244798824472) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 8855401020266358947884) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 8634112179761805312100) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 122058139484222) (lf 3326217) (lf 3326217))) (node (node (lf 84022336846697872777953286) (lf 864776894657511452) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111478853827) (lf 900825483422728250) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018337) (lf 828750301493461000) (lf 53332690018337) (lf 53332690018337)) (lf 3490133)) (node (node (lf 990879889489084556) (lf 900814488306286632) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 110514207752328) (lf 8043744292016778559552) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261609002) (lf 891789697939456012) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 963853892201398296)) (node (node (lf 126455515504774) (lf 1008923970718318632) (lf 126455515504774) (lf 126455515504774)) (node (lf 62127843418185) (lf 9150593979034708475980) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 6494019610548032061466) (lf 958547) (lf 958547)) (lf 1117002667811340360)))) (node (node (node (node (lf 2483101701) (lf 1117012563415990362) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1117019159478976552) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906933904) (lf 8634085149367948017748) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17181909176) (lf 6494001601647080685604) (lf 17181909176) (lf 17181909176))) (node (node (lf 1695903) (lf 9150539907251877609496) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 131948912001078) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 747682208390889498) (lf 1810525) (lf 1810525)) (lf 3195163)) (node (node (lf 10330573015638421438472) (lf 8412580074508629049372) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8412670172896167501956) (lf 1117004865827602490) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 936849886690279432) (lf 6913040483) (lf 6913040483)) (lf 3539297)) (node (node (lf 53330676293661) (lf 116553870164008) (lf 53330676293661) (lf 53330676293661)) (node (lf 59928820162635) (lf 8633995070778330677320) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726117) (lf 882786896731209748) (lf 15906726117) (lf 15906726117)) (lf 9060171816))) (node (node (node (lf 1105927) (lf 8855139800492854706200) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907620) (lf 1026915279751823404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295793812) (lf 9150593984532266614870) (lf 14295793812) (lf 14295793812)) (node (lf 17181802716) (lf 101166210334758) (lf 17181802716) (lf 17181802716))) (node (node (lf 11879456905) (lf 8855473066865280729112) (lf 11879456905) (lf 11879456905)) (node (lf 35738356211759) (lf 1080976068271767606) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305037) (lf 6124949611188743929864) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 85232590957989897410068490) (lf 9150503880653881835548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486466157489772093574) (lf 1053967664244621370) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6912794663) (lf 666609716570521612) (lf 6912794663) (lf 6912794663)) (lf 3506547)) (node (node (lf 106113677861009) (lf 1053947873035026472) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912724033677) (lf 8486511190180933402696) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 6272640665065582018582) (lf 16175194343) (lf 16175194343)) (lf 109960223064118))) (node (node (node (lf 7379382255801213173892) (lf 8264916047727113371672) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 8043699245025388494892) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 9150621008329054142554) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 936842186887659562) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981046451145187332) (lf 1080949679992406044) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1153027619828400288) (lf 1080987063388209206) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321431) (lf 6124994647185017716744) (lf 15101321431) (lf 15101321431)) (lf 3522881)) (node (node (lf 85837127663781805736280076) (lf 8486529180390187106332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5973286981) (lf 8043699256020504772672) (lf 5973286981) (lf 5973286981)) (node (lf 8121098341) (lf 7453250294686092181516) (lf 8121098341) (lf 8121098341)) (lf 3506557)) (node (node (lf 15369347237) (lf 1035940071326973992) (lf 15369347237) (lf 15369347237)) (node (lf 14027448523) (lf 8486457149184428113996) (lf 14027448523) (lf 14027448523)) (node (lf 141303419363537) (lf 882787996242837526) (lf 141303419363537) (lf 141303419363537)) (lf 963875882433953856))) (node (node (node (lf 112710479093893) (lf 7822320290746845429784) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 8855446056262632734764) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 9150639028225121796196) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 108863999901766) (lf 3162383) (lf 3162383))) (node (node (lf 963857191877664902) (lf 1008892084880850972) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 125908377182403) (lf 1116998268757737530) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 6272631650169745866760) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424599)) (node (node (lf 6375612447) (lf 1008900880973791272) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 9150566950839874437184) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857723322570) (lf 5903633724897170210836) (lf 130857723322570) (lf 130857723322570)) (lf 1035911486239457304)) (node (node (lf 26940786663433) (lf 1117010363385823272) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858317001) (lf 9150611993433217990732) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007699) (lf 7674737332057157451802) (lf 1007699) (lf 1007699)) (lf 1035940073541779532))))) (node (node (node (node (node (lf 548875) (lf 1008922873824018516) (lf 548875) (lf 548875)) (node (lf 2751766537) (lf 1117012562409111592) (lf 2751766537) (lf 2751766537)) (node (lf 132505178579145) (lf 9150639015030982262860) (lf 132505178579145) (lf 132505178579145)) (node (lf 958549) (lf 6494001599448057430048) (lf 958549) (lf 958549))) (node (node (lf 918828892453732493) (lf 8855337958876459368472) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1080969475564863632) (lf 9150611975841031946284) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794139) (lf 9150666053121420951658) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 108857557303358) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 864776894657544220) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111478853765) (lf 1008916274136809530) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490641) (lf 828753600028393480) (lf 141302345490641) (lf 141302345490641)) (lf 3440987)) (node (node (lf 10805829787) (lf 3892756520) (lf 10805829787) (lf 10805829787)) (node (lf 129207314784459) (lf 8855464081656258527296) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194667) (lf 693635712381304852) (lf 7584194667) (lf 7584194667)) (lf 900805696441352220))) (node (node (node (lf 9463472261) (lf 1035953267681312868) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 864785690750533676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151123) (lf 8855464092651374805076) (lf 5839151123) (lf 5839151123)) (node (lf 1007675) (lf 792723700276658212) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 8855401009271242670104) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 954873077803057206) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 1071944680097038368) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 101715631349897) (lf 7822320292945868685340) (lf 101715631349897) (lf 101715631349897)) (node (lf 98531217821735768159698950) (lf 1117009263874179130) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778806341) (lf 7305793433487435923464) (lf 6778806341) (lf 6778806341)) (lf 3539301)) (node (node (lf 106113677910173) (lf 128649974464552) (lf 106113677910173) (lf 106113677910173)) (node (lf 100344827939107644646129676) (lf 8486457146985404858440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177901) (lf 5903651740395191353366) (lf 16175177901) (lf 16175177901)) (lf 117656804573224))) (node (node (node (lf 1122439) (lf 954846689523728408) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 8412580083304722071596) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 9150621006130030886998) (lf 52232775720983) (lf 52232775720983)) (node (lf 17181819102) (lf 7453367402570055188518) (lf 17181819102) (lf 17181819102))) (node (node (lf 7674638256168252833928) (lf 774704900767809564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1441187619047702560) (lf 1035944469373550646) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8265136760400524181660) (lf 630578720528236552) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359035)) (node (node (lf 14631010459) (lf 8855392004271011168284) (lf 14631010459) (lf 14631010459)) (node (lf 4899528773) (lf 1117019159478976570) (lf 4899528773) (lf 4899528773)) (node (lf 130857387475110) (lf 6272586616372495335436) (lf 130857387475110) (lf 130857387475110)) (lf 3424633)) (node (node (lf 8264866511433774596240) (lf 963880277192015912) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8707854109071898132676) (lf 8855464086054305038408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943823) (lf 765694405930991638) (lf 16040943823) (lf 16040943823)) (lf 125353386082358))) (node (node (node (lf 221195) (lf 1035911484024471576) (lf 221195) (lf 221195)) (node (lf 35737416572945) (lf 9150503889449974857772) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567))) (node (node (lf 14295441557) (lf 7527046286976412385308) (lf 14295441557) (lf 14295441557)) (node (lf 111063963566275) (lf 1117018059967332406) (lf 111063963566275) (lf 111063963566275)) (node (lf 122610245099679) (lf 5903651732698609958920) (lf 122610245099679) (lf 122610245099679)) (lf 3457357)) (node (node (lf 121506572230797) (lf 9150620974244193681436) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436416009) (lf 7896161332227578953792) (lf 5436416009) (lf 5436416009)) (node (lf 6778593321) (lf 101164465504268) (lf 6778593321) (lf 6778593321)) (lf 702645113813434392)) (node (node (lf 56628540153895) (lf 981901273039798312) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 8412697194487219961932) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837136) (lf 936831191771381782) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 954873081225707592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009264881107028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 1117015860944044072) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085524113) (lf 8486466160781729382484) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 828759099197227040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 8855355973274968883224) (lf 1302673) (lf 1302673)) (node (lf 12416491669) (lf 9150638997438796218412) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825608357357895706) (lf 720652914045222924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 8781541999571487998020) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 1008892084880883740) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907840311429) (lf 1080973869248479290) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345375905) (lf 765686709349597192) (lf 141302345375905) (lf 141302345375905)) (lf 3318163)) (node (node (lf 14966579355) (lf 117653515976744) (lf 14966579355) (lf 14966579355)) (node (lf 981897982156300482) (lf 8855491103254022799424) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584194661) (lf 7305658332095684329492) (lf 7584194661) (lf 7584194661)) (lf 981870489734168604))) (node (node (node (lf 10000375941) (lf 1117018060974129252) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1053936877918666796) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 9150621005030519259220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958525) (lf 891802892078989348) (lf 958525) (lf 958525))) (node (node (lf 3288604689) (lf 8486511163792654336024) (lf 3288604689) (lf 3288604689)) (node (lf 4362575931) (lf 1053952271081603126) (lf 4362575931) (lf 4362575931)) (node (lf 6241820701) (lf 96764875489328) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 828746454143238280) (lf 8855337961075482624028) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 127008023060679) (lf 1053962166686400570) (lf 127008023060679) (lf 127008023060679)) (node (lf 15839568068) (lf 7674737322161552801800) (lf 15839568068) (lf 15839568068)) (lf 3285391)) (node (node (lf 123708011454623) (lf 918839882200645672) (lf 123708011454623) (lf 123708011454623)) (node (lf 130306155323595) (lf 8043744296414825070664) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855504637150434525356) (lf 6493974572352735019030) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 131950455947304))) (node (node (node (lf 40134926082057) (lf 1035911484024356888) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243495) (lf 7527172396562072010796) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 8486511200076538052698) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2105569) (lf 891803991590617126) (lf 2105569) (lf 2105569))) (node (node (lf 1220629) (lf 918820090991149084) (lf 1220629) (lf 1220629)) (node (lf 106115288670369) (lf 1035945568885194806) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034719) (lf 6493920521460625080328) (lf 53332690034719) (lf 53332690034719)) (lf 3506491)) (node (node (lf 18143888236557) (lf 8412697168098940895260) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 7527172407557188288576) (lf 44535120453641) (lf 44535120453641)) (node (lf 6913040425) (lf 720652912099065868) (lf 6913040425) (lf 6913040425)) (lf 3187075)) (node (node (lf 8265006124671490523280) (lf 1035937872303685672) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8707854107422429315212) (lf 9150620998433449492552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855513644349823500462) (lf 891813891356016662) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 136348502523958))) (node (node (node (lf 42334217707533) (lf 900803493190123544) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783085) (lf 8486457131592242069548) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882073) (lf 8855491120846208843872) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 936845485422542896) (lf 3227913) (lf 3227913))) (node (node (lf 954848893111279748) (lf 8633850931400998748188) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 55531042054213) (lf 1080992560946430006) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038111) (lf 6051252706886319079432) (lf 14967038111) (lf 14967038111)) (lf 3391829)) (node (node (lf 121506572181645) (lf 94561624227880) (lf 121506572181645) (lf 121506572181645)) (node (lf 114362699792580) (lf 8486457142587358347328) (lf 114362699792580) (lf 114362699792580)) (node (lf 8120770601) (lf 7305793435686459179020) (lf 8120770601) (lf 8120770601)) (lf 900803497418096664)) (node (node (lf 88859811084653856798556166) (lf 1053958868151468072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 8412724216084984234060) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731607728) (lf 6272640667264605274138) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1026930675263766600)))) (node (node (node (node (lf 13020217476) (lf 1117010364392734806) (lf 13020217476) (lf 13020217476)) (node (lf 15704883371) (lf 1117018059967332392) (lf 15704883371) (lf 15704883371)) (node (lf 8265082710607389065360) (lf 9150566961834990714964) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264583256) (lf 101165807894560) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433735) (lf 8412670144302153367576) (lf 1433735) (lf 1433735)) (node (lf 1396180759832092694) (lf 119852807700534) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 122060556427418) (lf 101165137043478) (lf 122060556427418) (lf 122060556427418)) (node (lf 3424537) (lf 936857580050448454) (lf 3424537) (lf 3424537))) (node (node (lf 10330573015638421454868) (lf 7379562406379015110684) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8412634141899923931268) (lf 1026932871938015290) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005126304) (lf 101164197068808) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440993)) (node (node (lf 35736342732825) (lf 131948911968296) (lf 35736342732825) (lf 35736342732825)) (node (lf 1053962173398212802) (lf 8043699260418551283784) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315693613) (lf 936849887495585812) (lf 7315693613) (lf 7315693613)) (lf 1116978478555529244))) (node (node (node (lf 13221666949) (lf 702645108377616408) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 900814488306401324) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 9150566962934502342742) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105581) (lf 7305703377987562766374) (lf 2105581) (lf 2105581))) (node (node (lf 11879456909) (lf 8634103130781108699160) (lf 11879456909) (lf 11879456909)) (node (lf 4362575901) (lf 1026932871938015286) (lf 4362575901) (lf 4362575901)) (node (lf 14832853197) (lf 5682227753418909384712) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 50031738724379) (lf 8412634117704157593628) (lf 50031738724379) (lf 50031738724379)) (node (lf 7896134315035445444742) (lf 1080987063388209210) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 129757741613220) (lf 936823495189987336) (lf 129757741613220) (lf 129757741613220)) (lf 3359091)) (node (node (lf 106113677893777) (lf 1008911876090232872) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713566560397) (lf 9150548940839411433544) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 6493992586751244533782) (lf 16175194347) (lf 16175194347)) (lf 954857688062918700))) (node (node (node (lf 110511187370117) (lf 7379472332187444281368) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468655) (lf 8633977040986658373676) (lf 16040468655) (lf 16040468655)) (node (lf 14430027926) (lf 8855464095949909688410) (lf 14430027926) (lf 14430027926)) (node (lf 17249018049) (lf 7674638261661448142890) (lf 17249018049) (lf 17249018049))) (node (node (lf 10182728842672787832836) (lf 1026906483658653724) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 140750441873584) (lf 1035947767908483126) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025195735) (lf 7674512142180183867400) (lf 123710025195735) (lf 123710025195735)) (lf 3408193)) (node (node (lf 18143888187405) (lf 8486511165991677591580) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852101) (lf 8486403099391829803072) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121016393) (lf 7305658327697637818380) (lf 8121016393) (lf 8121016393)) (lf 3416479)) (node (node (lf 55528357437477) (lf 954875276826345512) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989323) (lf 8043735291414593568844) (lf 6375989323) (lf 6375989323)) (node (lf 13577312605488510795824) (lf 891795194289569814) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 131950455947322))) (node (node (node (lf 95118293082253) (lf 8412580072309605793816) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607917) (lf 9150548925446248644652) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426865737) (lf 8855473108646722584676) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 891820490707484740) (lf 3178765) (lf 3178765))) (node (node (lf 84023517438318590189256710) (lf 900805692213346332) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907571876035) (lf 1026926274868150330) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 7305631303900850290696) (lf 53332689952801) (lf 53332689952801)) (lf 3539285)) (node (node (lf 990878240020267148) (lf 918828887084204072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114362699792520) (lf 8265105220901695832128) (lf 114362699792520) (lf 114362699792520)) (node (lf 109412288176133265261412394) (lf 8191246158425383026700) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 981868290710913048)) (node (node (lf 26940786663461) (lf 1026938369496236072) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192781) (lf 8486529206778466173004) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007735) (lf 7453250302382673575962) (lf 1007735) (lf 1007735)) (lf 954875280248963148)))) (node (node (node (node (lf 1409392645) (lf 1026943869403299936) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1080992560946429992) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609772716176) (lf 8855446078252865290324) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2039992) (lf 7453232293481722200100) (lf 2039992) (lf 2039992))) (node (node (lf 1695919) (lf 8043744270026546003992) (lf 1695919) (lf 1695919)) (node (lf 16711622809) (lf 136347495383094) (lf 16711622809) (lf 16711622809)) (node (lf 6510321755) (lf 738678308073668640) (lf 6510321755) (lf 6510321755)) (lf 3244315)) (node (node (lf 101715094462613) (lf 8486367050803601473564) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630279) (lf 1008922871206674490) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 101164197281800) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 53330676293657) (lf 117653516009512) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388921869) (lf 8855355999663247949896) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726093) (lf 7674737328758622568468) (lf 15906726093) (lf 15906726093)) (lf 105562176487464))) (node (node (node (lf 73735) (lf 9150287705672744402968) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 1035922479140782124) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120960574849172) (lf 8486529212276024311894) (lf 120960574849172) (lf 120960574849172)) (node (lf 17248936159) (lf 891813892429758502) (lf 17248936159) (lf 17248936159))) (node (node (lf 14026940553) (lf 9150620972045170425880) (lf 14026940553) (lf 14026940553)) (node (lf 35738356211743) (lf 1117004865827602486) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304989) (lf 6272523563778688778248) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 120407194837147) (lf 8043735265026314502172) (lf 120407194837147) (lf 120407194837147)) (node (lf 8486466157489704943750) (lf 1080989262411497530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15973802182) (lf 5682272791614206427148) (lf 15973802182) (lf 15973802182)) (lf 3539315)) (node (node (lf 123705863905425) (lf 1080969471201902632) (lf 123705863905425) (lf 123705863905425)) (node (lf 121510062301325) (lf 8634085142770878251080) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058063) (lf 6494001593950499291158) (lf 132507192058063) (lf 132507192058063)) (lf 112159246352438))) (node (node (node (lf 900799099506311300) (lf 9150359763266782461976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 8412634126500250615852) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 8855491117547673960538) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 891813893100847152) (lf 3227907) (lf 3227907))) (node (node (lf 10537345173) (lf 1116978477548240924) (lf 10537345173) (lf 10537345173)) (node (lf 5033746499) (lf 1117015860944044086) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 6493929528659879837704) (lf 15101321423) (lf 15101321423)) (lf 3547567)) (node (node (lf 85837127663780156267462668) (lf 8634103132980131954716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166948361) (lf 8412634137495366893632) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584129097) (lf 765688908372852748) (lf 7584129097) (lf 7584129097)) (lf 3539325)) (node (node (lf 125905692565637) (lf 1053954470104891432) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 8855392030659290234956) (lf 14027448519) (lf 14027448519)) (node (lf 141303419363505) (lf 7674737329858134196246) (lf 141303419363505) (lf 141303419363505)) (lf 1035933476472012864))) (node (node (node (lf 112711552966797) (lf 7896107267041817853976) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 9150593961442522431532) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287234073) (lf 9150666049822886068324) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 114361558040656) (lf 3244303) (lf 3244303))) (node (node (lf 117657945956486) (lf 1026906483658768412) (lf 117657945956486) (lf 117657945956486)) (node (lf 117111747322053) (lf 918844280247222330) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600452128) (lf 6493992579054663139336) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490135)) (node (node (lf 2080595991) (lf 1026915279751708712) (lf 2080595991) (lf 2080595991)) (node (lf 113813212455107) (lf 8412724209487914467392) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857723322538) (lf 6124994653782087483412) (lf 130857723322538) (lf 130857723322538)) (lf 1080947482513244184)) (node (node (lf 3288670247) (lf 1026940568519524392) (lf 3288670247) (lf 3288670247)) (node (lf 132505178595533) (lf 8634112166567665778764) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 891797394520850458) (lf 811091) (lf 811091)) (lf 1053954472051294284))))))
set_option maxRecDepth 524288 in
private def p27164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ca245c625091d0c96312848a82731814295406780ce04e209dc067027504f6033813c808b0114192407380ca01ca193c045064d07be02181ee81ef010407b40f9808203e207ac04101e901d603280748e770fdc5bb44318c0e10c221ac607086910ce3038432885f181c21742a98c4e0aa2248c62509211236312848c8e6b189475642ad8c4e0ab2155c627055510b6303842c8e5b0ad474e47218e921cea37ec7490df91b0e3a486c28d2f1d2434b471b8e921c8236fc7570ea91a8e3ab86a2801f1d0400746878e821a1a33ec74f0cf91b7636f86dc8da31b7c36846b98dbe1ae2354c6df0d511a6e36f869a8e331c6c38c470b8e361c2a37fc71b0dfd1bd638d86f48dd31c6c37446a78e361a9a394c7350e591b9e39a86e68e471cd4391465f8ec2197a388c7610e511b4e36987108e031b4c38046ad8ea21ab231ac75f0c691d663ae86348eab1d5431a47538ea618d239fc75b0c691cf63ac86348c031cfc30047378e7a180232fc7370c01003e32f800e9eb718947ad41f1809607c20f9c04b03e507d602581f48673013419c40fb809203ea080c04902010176023805c80c7011c03140ff809203fa07ec04901f9017e023805e8677013419d433d809a0cf219bc04d066d3b961728ee49da300ac7684f6f8c9e18f20d0c6ab03413db60248189024203ea35bc7350d6d1aee05586ba9ed71974758433f809a0cfa7b4c5b71ecf19343234f658c720b5a7abc6390c893cfe023802b00bd3ce62108eba9e6b0314397c3e101411a2639786888e730df44e4470f84f20282045c08b1e7203da001c29300051bae29181e287f71bac1fd46bd9e7e01ca359c03f021603da349c2fb0a691a060858f568cfb19f404546738d0207ba0f6c7570e721802004c10b015207f41238003807e19cc38786b303da00240018f348ce700fc33986930d793d8e347869e9e7f3cfc0454f6184ae179a7afcf5305993d7601f80a300e6014c337867a9eb7127c21284cb09193d360258f4c98a7314c1be8bf69eb30ad413082cc8d931d5c3644f57807e02a40bd81a101ea1a3c3554f55816e08cc13e4f538e8e1b627a8c6350e8a1d5c3aa4f4f865e116a30bc603084611ec25086168ccb199437a4f4d84aa07c220fc41f09f91c163ab87048dab09a416246c78d8e1d8436a47478e921d1a377c7570ddd3d2e2a58b3c9e930b14334c6690d8d3d1e0dd82da9e8b1aac337c7410cdd1aee02181fd0d753d0e08581a09e831d843634ee980523ba235dc01b00a119e63a8867884db1aec1364ebb8c0218d475d873683a7010c0e94f3f8cfa1d3c33b467f8cfe022a371c7410dc5074e0e981ee9e7b0b7c22583269e77287c10689a88d7b014400080f484d701cc13586790ea21af2347c7410d1d3ce634787410cfd1a2e3a7868a9e6f010400e80a902161cce028808b0e6619aa02dc04700b51a763a8869c8dc31d3c37046b1811e09f2348c6910e5e1ac279ac0f500a23cce345874f0cd51a163a886848cc3198435946818d66022c33086808d77022c35d87338e9e19f2030c04700c1198e331873286db00b41b64f318c9a16f43214f2f85fe1b1626084388ccf199c3624079898a01e230bc42f0dea185c332c6650e953cb6255819909f91b5636a82c69e5704dc0ad4f2981be04aa784cf090d8d3c9e38c86650db60b1a792c6530c313c8e31982c68cd319a436a4f2189fa181c21087170de210ba78fc03103c53c7626180eb08753c6e36a86bf8ec21afa78cc6ef0eae1c5278bc4c301c210ea78ac6030c2d3c4e25b863c9e2303cc14b473b8e761802787c6a50de31d2437847038e061d8435046998cca1a62367c70b0e361b3a786c6ed1e171d843814f098ec21d0a783c0c104f93c1624686010e0e1d2439d4f038dda1be63b086f89e0309ec13980a080f306dc03c81749dff184c23480f308993bf632a86189df713ec20fc7470e921c5a20ac4150126107a77cc52f0c7610e230dc64b0c353bde303845f084210b2767c2e51d9d3bd61f282e5072d3bce4eb8be10aca2f6a778cb450ab226a2777ceef1a6e0d3469846218caa1882777c36306a234ba776c6510c793bae049809d038d3ba602380bb02460172773c6350e421d243ac4ee5809a0f9419b4ee387ce0e5a770c5e70be2095c1f780a09dbf12f41e64edd831613c276dc6570c413b6605d8047024e016a76bc4bd07a1073e0468095039507260e7808f03913b562d6863c9da70a1404d81ca9da3011c05e805e9d9f0f941c7450f8a1e143431e4ecd8a0e140c31e4ecb831607140e3865d0a0a18f2764c2e31d910db602380bf06da017a764c3ab07ba0e3a763c635058a1d543ab86d69d8b078400b4ec38c1a120430b4ec18b5a3afe262863c9d7b128c312837d0b16122c31a87031d771d843a94eb984b608522bbc6250b160df42bb4eb78c4a128c2cc82271d6b18d435b87350eb53ace2d68eb1897a18f2757c62509460df42484ead893e1232200c401081e0282755c6030c1611bc30b4c3b9d56307c2308c3a9d57119c2398c109d53180c30686169d4f3a9c15782b712253a9e49082b315f53a96752858d143d3a960ee89829d47189c15d82af05513a8624f8625099610942454b778b2212a41d14b5396a6119c2358b5496a72d4c23e8b769d3f2dec5c1846516b53a761328593044d3a6e1fa83f917e9) (q (ReplayFast.packedGroup 6 0x36c2859c099011a105c78990b18132023420e85a5082d42be026804b0b7a1512856c3b90c7942ae026804b06aa080472650a9a15233c40ff8cf2a15308041048e06a14f12e431e4ccf999e08046c650a58ed21e9c079879aa14716ac850c1dd0a69186e14f861aa13f01340258542a13b01340238d1b03fa397a84dc2470009426678d82c6a12f12e40bc405d804e02cc02e4f918c9a3e421dbc3b70bdf0b8c1c7413d891204f22f5c5eb0c6e17ba271c4b70702138a09dc17f019a0534082813aa12b02cc02f50939f12219a848c511203e1002847c0c30a2905d60a48174a11b06a484348678c16183456947098e521c22432c8670a962192782c4a50c4a04dc782507b80e20ae483d508b8b7a190279bc3751e6e0de2844c02900c1421e25f851682c7142424b81631fed420615c9080a10b18ec841c17502e600bc04243cf870e0f3a7ffc5310a5e00e47ff50818b3201c41d4c73f0dce0ea23a8c4a90ea21cea83fc5ad00fe08fa83ec2f70612005a83dc1611e1e10ca83cc597056a075c130822ca0ef00cc04450758c0611f42559054a0e71bb437c844ca0e312bc069904ca0df18442908ebaa0db033c217504b8b16412a835c51d0c0a3aea834c28105b9419e80e84fca0cb101428d47378e6e1bd42165063895a4152830c6f50e6d396e1068e5aa0bf168c31e505d86fa3a8282dc4c920b33f4427e50578c7608fa6a4c4bb0875351669f8d450526352282ac6e50e793f3e253860308e61d6439e86f51f9d414e1be8324a0a311d4827c423085d37a62658de89e23184c788504d8842118c2174f03895e184c079846301a61134781842ea097147c106837d0ae5412631d8174a08f0df46fb4def841a37ba822c6510c891b3639486cca08708347e5cfcb0a5540be31382b1205d198e39f86630bad4106313902ea07b183481e503f8d921b0281ec2971e2a199c3a6503b9da20b7281cc6f50e963aa27ebcfd70e7940de7fe842c9a9f054c6a750358b2a3aea12ac25503e940ce0198084a06327ac4eb82ed138940be2c6820d0ea63d04154502d8e0a1c5427e502b818a106a69cc4f509f234e20ecc1f903a20762814c0c103160282813c3ed067908be129822f04214096015805ca03f012480f50238a3e04e2810c2f105d61fba3fdc51f0ff51c063018ea9056a3d4233ac2b504ca3b1a242c4850e0219d280fc04d08b1407638c8758a0370f0404285a70835022e020808aa0330634080501787d60cf2802c3e520090a1e11b80b7010909fe143809104fd4056262807f02f1404e0e082d89e4318cc22e8f20a023108422e842ea01f147432f500d897618f2805c4bb0871402617f8440a00f166c31e4ffb8172106a32bc6571ff540161728338a0071c6c395431d8b4617c2189c31300260c72800c0b901093ffe17183149ffb1bd43ac461d853e18727fdc29b0c393fe624f84fc9fef12d421d4ff585360a427f9c30b087d3fc6182843c9fdf0c142204fed8cba14427f5c659081a146a7f4c73f0e5215ca7f3cfdb085d3f9632e81bb05b13f8e25b838709293f8635387589fbf1c5427d4fdd860a3be27edc6f50e963c527ecc7071faf1bc42174fd58e8a3c527e9c65b0c793f4638a87170dde3f3e3a3842f0bf63c527e6c3f70b220e927e5c7110ea53f26239842f085a033c174817907a2064c1f885008e1f09c43874fc783261452330c4a10cc13d4e2e180a083733d4c16341a9837206a40504fc58b3a18f27e1c4d90c893f0613b82da9f7f13243224fbd84ee17c27ddc6350bee3c527dcc5b10c8505760ce815c9f6f3d6c38386e58e8e3c52371c51f0ae519fe32e863c8cc3108c248400580861b9437186610cfe00140f743d980d60f6433e4fb5816a02827d9c07901413ec625b84989f5f00cc041439787260e5c1718ed69f03030c7c0472f8316030c3974fad82ae01ca734c4bf02f1399e7348e6d06be399a734c34906a639a27d5c02701053ea612b85e107c6173a271c4e309293e9e0c681408a33146431c85129db73b6c31081ca9f4b060c14980f49f4712cc26b849482c7061c0b181409f4316742c04f9f8502027c20c4f9d898618f27cdc4c501093e6626e85109f2f0efc0b680829f2b1c8438383249f270b4431e4f918b8219027c7c2811f1b196c16c4f8b8a1207327c4c64f09ba19127c3c19101f53e162cf85808bcb17942f1863c9f07030420b84190bc6143a7c0c50903953dfe32886429efb169431e4b53898218f234fc64d0c79019e0338b530d3d3dee2d28ebe9ef316e40504f778d0a03627a2cf4503451d7e33786870d1e1d7c0294f7587be0cda7b9c3df082d3dc607b868b0d050fee33e83fa9ec71b44300413b81ee3d8c09d4f5d85c20cfa79ec65105b93cde1ef833e9da71b7431a4ead881a17c274fc4070be13a762cf863c96ef16a475f46ff8dfe1cda5a9c68701ad1d8605c83bd01091d7e06c845f01ed1d7606181c68eb718d436e82c6878b12f40e54239806208e41e280848eaf12f47b7426b8c9e137432041238176048c014805a8043091c0fb80a70042089413547558186105a3a8c6e90eb109ae032826a8ce7010c339474f82f63cda3a4c3d71e791d060328f5c8d670304769457996a63a7a2bac17b0d6500260bd800880a300fc0284053807e014a02ac03f00a915ce31185788a57188c2ba448f8c46) (ReplayFast.packedGroup 6 0x34ac1d583bd1a6a331c3a480a721353a36125804d008e3a34698804919ca112c0258d0b05063454264901f03fe1e9a746c24b09920a0c80f834121fe442c18b8e8d088a18f433f86591b3d3a360268049008e338c31e84470caa1964746510b809a011c87cc35106ba349a878c04d008e43c26cfd0cf0f4d0a0e02680470506367c878ccd506a233626cfc28306aa01348784cd7809a335c6cf8353069e369266bc04d008e335c66a50e599c633dc22384f510250a0e12584c9203e0d0404c808d009a012402382831cf6439468d8ce11a3e0d142f28d19083a0c5c287813121c633d273dc04d21f239ec1a9834f1cfd39ee73e83651cf50a0e0268047050644248798eee8507092c14182d1012e02342f282849d1b20542b488169a730d841b48e8c850713241a0804d0c7a0a0c28a90b11a7244261aa90eb809a011c7774e998992407c024804719f234dc67284f70896204a69cd0f306b7132480f804d0092011c67b8d311a72338c2238812850718f404c8097012a023409282cf039a14447c185e50b5a0a0a125d0eb06aa43ac125804d21e5092e1ad90eb1d32193c1a0804d0a06442c1b091091d19074e12581d2a2170da487551098c7a0c5e04c808d07760c5c20c51078f5e09943cf47db8fb60994406510588d6117c4074e99809a0da474c4e2f851e38ba001c183000543ae026804721d63bba881c4bd062943e602680471a36347c1a58d1ca1d70d6c87c804d0092011c28490eb1a36338468f8cf50262137487150eb86b643e41a08099011a013402390eb0832440c1a8835d1a4e0c5c7665103811a0d0404c84190a06141c023804d1a620d0431e83170d8943f6008900121f7169c31e50eb86b643ac87c90fd009a011c87d91018d8a34c287dc28f08160d447668047009a34040258d09012e02342d6859f07820a041098cc51a2643ec0fb8798a1ff01340238d1306a2345287ec3bb06b63b3487c50fb843e089467e50f9809a011c69d83511a6543de00a8011077210dc18a50f5812e023414250c78942413a40fc01500220c642d483148a770d1c68c435b86b60d5429d90b9104a43dc1a08099011a013402390af083a3bba362c3471a550d6e29d90b9104a0134023881f06b6201c23b8d3106c23a321adc04d008e0d6c87c8d3086b7207c1a08099011a013487c8e8d06b63a5c3628416903f14ec875804d008e207c1f890c7219a43e487a4021812a02340268125038e07340a58169058600846ba50c787e242e4412804d008e201c23b90f52199207e29d90b9104a207c4038477068242e441290c721ef155c410481f8a7643ac85c882521ee0c2c2b1881ea1f314ec85c882521d6120c07387789d0b0a4c74250f7a1ee11ac85e8812a1ef0d0404c808d082e4334026804721eb34c473e90ef851e43bc71650cd809a012c72790cd1c9938b671783651c5943ce1b383691d2d367e1b38d9ea1d743ac023804d19aa43c61b48da0a1d70d5487550ef83f21ea20f2c14f03c943ae1a8804719b1438e08684490ee9335e66c834b19ad363e0c9812a8a77011c279853b21c6336487184f30a7601340238d8f1a61438e85c90e29b1f42e46c790ef21d614ec023828f1a0543be023853b1a3d43ae29d8341217243ac85881d506a243bc0fd87b10ac614c43d550ef8096011c68550ed80223afc07750eb869a42e402390e31a6d43a61ec866a849f093c0014d8f88fa11c423f880f01ce1e0229dc34d0a76012c026854506820da41b083551b1d431e04c808d009a3a5c857841c9b1f0264046804d1d1a3a5c20e841721621774856453b8a7643941a6834101320254046804d06aa0da41b08d8f1d1a3a5c70c841d082e42c40928da3839a0ee47e94d8f81520d841b4834121720264046804d0096012474c8de11c9e3a3474b810b0402105c1cc83bd1aea0064028866d0cf201d40a58d8f0f02155c3be4d8f8536431a29dc355069a0d0404c808d009a012c6cf8d8f083a105c85883610402366c1dc853b1b46177431e453b809a012c6c785b10a7615143d650e7898210ea872c04d09f1438e23e846521c342f440b44f986d20d5473e434d809a011c1a684f906ce346a27cc36709f10796032801900ea19ec33b866f0d1e19f402881e501e93fce0858d8499cf13047f944f9869a0fcc85c804d008e339c23e847108fe13e4400880f0f0233dc26081250875339e1a68047009a34c2665c5ad00fe0f4218bc015002216942d183169993025475f8142997312d431e4cb5996e332c65a814f199132de65b8cb902a6339a65bc157029a32da86fc04d008e0d3468d50dd894e13f2839c613084241cc21850db8b4614ba86cc27705b942ee85d87a4a1af163c83350d58b5618f2862c1f903fa43141678e26a1a7108421650d1853a187a867c7dd04d22052866c04d0096011c1a583651a11432e865845d08e21fa2865c7ed08be204a413c7c703ce209a864c1f703f23452863c79f012a01347c08783033a3862862c049008e38166dd8d0302163812861c04b0092011c6858dc50216382a860c04b0092011c8608cdd022635fa860c04b008e043c0848ccca17f42fc860881308fe1fa2860c46908da1fb285fc7790ede11943ba50bd809a012422b50bb9016079c3e050b98c96186285bcd1f021a338285ac10519c136266c4810b0222360a6c4cd89020e))) (q (q (ReplayFast.packedGroup 6 0xf431e85dd02ca09441b082011d1243a40284239813202341a0841700460134010804b0472355c1de83611c8908e6024804d0096370c0648099011a105c1cc81110152006c0ab8075069619ea0b2c3611d1d0366011802102ca1aac11c80d90cde0444054801b009a012c02482a11b8603241a5c75f1c9d0a8606c8111008e033c1a08099011a012435d812b0ece0a8425f84190cb243f2150c097011a013480a840b077a0a0473342398046008408880cf0092011c734813d02cf04ac3b3416589e6008c01081110152068c09ec04d0042008c06c81570222033c1a0813d062e0d846b7413d809201346a180471d9a35dc0958d75203e059206cc14d02960254046801101060ef406c813d028505962238774827b0234008808307820ec425e8ecd092903660268dfb06be37fa011c04d008e008468d834b004634c203ac157014a01d2011c047009a0d0404a808d002a0044011842908e210ac23b8d27062a04f406c8165097a072c0e382a110490366023804d0092338c08480cf012a04ac06c87750ef233ac22c84d70285059640f863d05a6073c2858655203e205a09ec341004610a400a8011009a011c2158d27062a207c23b84710092338c08484c5027a0594067817882cb18f416981650992407c3ba81b52195059604a808d009a011c699850b039a186c412413d868200540088315009a011c1de83631a5d008e023804d0092338c08480cf012a0f541b28cc5004633ac0a1816702ca04ac21d87728047011c026804919c6042406783d506ca3314064834101320234008817f01ee1a3434e8023010602042d680d904720d5c1eb88031022110409b83b71a5a04f431e8d330a163b721ebc5ad009a012422c863d05a6142c0e74357809a011c1df83c31a5e0d5c6934239a1ce1e2a06cc047009a01246718109019e33dc095814d0ecd008e023804d0092338c08480c902fe03dc346868506ca3314067814b01b200940118d271a0208e40958773098610ea11cc08d0472011c0268097002a00440b6863d05a63d54689843b0c9a1f6c18a807f0f6d0d96023804d0092338c06483d719d605fc7b8836487af007c023804d0092338c064804b1a1202540a1814b01b21a0c3458fa51a450f5602680491fee200c22c84d72172201c23e880e8697011c026834b1a5e0d8c6984365803e054c06c435b802a004425d910286970d2c023804d0092338c01080cf06b633dc082835b008e01340248ce31a6204ac223846b1a661e04283861886b7011c026804919c6142469984471a610d2e023804d1a620d26232846b068b42e4412426d898210fa125c637013202341e090fd0831079675f81c682d7042c7a28050814f0834751402186820264046801500220084053816b03ca092c1dc83150976105a125c04d008e092c68d835f1ced092e1a983451a3107960b580a700420d0402680471b32347c73e90f7069239e20b5c0a70042127431c824b0992407c1a08099011a01340258015002205ac25984bd097e12ec20c831504da0794077829f06960d6c84590bb10160c8c727435b8496132480f8021093a05ac25984bd097612fc1a0801500220c5413681e501de0a7c1a5828f0096011c210842f0dea1d2c1a788010f620bac6958e4903f238aa1a7c60b1e290d2e4018811102e1f0c3fc84231d520bac332842c84db004413680ef053e44144018477102d09b6026804704da33541af8d9a84db0d4c1a28cd282d7029c010824b0992407c1a08099011a0124023841707721304262816b03ca42fc136812b0542073a0f2c04d008e33646d083491b3905ae010863b0682029c04c808d082e18e48598cc9075a0efc26284c107720e641f8849d0496132480f8049008e05ac8768103053e0a6c13681e50696112c67283491bb90d2e40988030f1a205c3ee8fd105070674280426d8682432c882880283cb01340258049008e00f46988de11c9e38646ba8e951bfe061405483d7019a0792053c0210496132480f804d1cf6335c053816b04da0d6c86682831d2e386427b90ee85070d04026804921960d7c1b28e8b1bbe10dc223880284db1324053816b203e0d04023826d21960d4c1a58445068a200c21b8d2884db132480f804b00923a641a78e511bce0a3c2258e3103f21e9a0b5c095011a05ac09281c6814f004428c84bf09760494077402184960a0c0538cd721d639ec264901f009a01241aa90cd00420d946ef8e6b088e3a32010c04d219a13240248e971cda378405683d503fa091c0c2828f1c5a007413680211c3213dc3b2874e84db0254046804d007a1444289865d024a07140a581691aea019411286bc814f029c1aa826c8e930da46f0426d814e092c141874904da0d04026864f0c7a174618b8d38800302ac0fe82470cfa022c335800100a109b61aa8369068202640468417083a1744026804b009200f46d08e6d1bc2393c69c80ab030a07f412383ab077a3a546ba806b07ae09b41128e2e8e93029c02682830496132480f804b00921d2473e8dd31c86398c2258e8d83fa1e9a3a4c04d0496132480f804b00920d4c6e78e3f213a111c3d340a7809a011c0538d1b06a2347a053d0f10506092c264901f06823a3405390bf024a0d440268049008e4392053c3410132023420b804d00960124023803d1a2a34c46728d0b07b606141a3853d03fe) (ReplayFast.packedGroup 6 0x1bd439244f789ee17cc2fa857319d71c2424844f78ea61f9c78584f6977f11cc23b8bbe99c711cc23b8bc099af0c0429740c38186107266ac46120a9334e7f08160999714843f346c588ea1b12664c46708fa2e8a663c4230cc23c3421647139e161c4a30bc0d30c2d331632c851699870cbc215487788e610d240fc1010261204e76982c88e5714847b1430f8e421cac2b941b983723aa20efc30f03be14d2403c40706020dca3fcc27706851f9e3118fe88fbb067404547db8b0e31fa3c3c25305091de60cc88768ecb096c2f5475f80061e1a3a7c0030fcd1b9630586e48e93096410c4741833a2e4a369c47108e611745db46c588e2117443f46bd88ce224a35dc5870b122582357c7470d491ab6643858f18f91a7623390548d2b12bc83d4175897e05d2346c4b12101121e0608486878316241e043ab8c160eaa1a4c2b306910d561aa8d388d0b128482843cf896e0f3a0b1c4bb02c51a0e05c901a83b300740ec468188423c0a33ec01f1f5919e632c8eac8cef169474f466f80321d02336c4c51995195632d90d88ca7162481145dd894e40422e8c18b1f0115d62d185308abf02d47cb453d8c063b0a29dc59d0af9144e326908a8a17009c84a45078c96190a281c259042113e61c882e3087d13de2ff849089ab06ec843448985d20dca243c2cf0395111e2ce8530886f02e4043442b89ca114a1ecc4e5092d0f5e327864487ab1bbc21743c58aba154459d43c185e2408a1dbc3b7078216442c78bf887830edc63d859518090ede2c3858b0b122fea1d5c4610842113a010c0211a9e37b21b2c0c5018214621a9c55f06a50d7e1af85510ad6273a1afc9d50aaa2f3a1adceef06aa43ca1abc353179215ac4e643538ada15a450b435185e20bbc4e1434d985e0bc4601434b81663eaa1a4c4a51e550d1e1708f748687196c2f643218ca6187218bc59f070a15f216fc27d0b4e0a12150c4bf04a3196487d424f803602ac028424b8d5a1aba123c033010108e6231846908de30820f2c1e5100e119c40141e588e61184409400f811a00447cd80808007000c00783550092011c1a88ce4830713140bc416783fa080c6da413d8b521d5a07ac4a1084610b206cc6ef0e2a1402045d01d0a0101d60bd80af011500860ab814d1a95003e06c800f06a2000a007c0210006033c024804701ea01d4095800f064200f685e8774801f03d40238021019e012403a812b19f2012c685800306820264046803d027a0d1c695823902ce34d466382df001e055c1cc87671cd2105a09ec0470042033c024812b00060d0469b8343069a34ac3bc835b0c9e146a03ac003221203d403a800300420d0404c808d03ca107409e865b0536060a09ec003011a008407a81e50682026420b813d083a42c434f41e98e321b6a0f2c0c9012a0234023801109e6142480f8d3b030a0f6c22580230eea1a540da86d30f1a1354243814319da054c2448cc71a6a0ec404140f5808e000c07a86c48307026404a808d082e42c40f240f580060d040108103008e041467c9109062e143c18b8099012a023407a40758042011c03a8183020e042468f4183800601240238ce106a6374a07ac4171b46107203ac04701b201d486f8d1c80eb000c023807501b214ea03ac04701b2012c683800306820264046824b0772060c20e85e5215e344429e81ff0f59003e00f8065019205ec03a80a50cf619dc347800f0cfa07a407a418384960e64010804701b20d040b38cc3003e012467080c9048e33d40c1817b00ea110c33d868f01ed091e06c80030042033c02480470a12347c097901f048d092e01080cf0682026404680150022105c6a48314848f348422287748307011c02480d919c2000c01080cf025233d48718d1e82cf0c5c04c808d077a105c20c865906b618f206cc3550005008e0c2844b01ed000e011804d09f20364011804d02ce000c1b48e6c80070084011818306d2041c0014239802a00441d58ec91fee0c520c1c04d00921d220b5c265056a0b32001c0ab009a012c0248de11c9e3a1c0fe82470005059e0b38341009a17448794167809a0d0404c81671f0643ca0b3c2cf027a01341a090f30132023428785e5083905960c1824e827b025404684c50789036601180d9009a0da470c40d98046013402480d902ca059c09e817b06ce377a09ec02300420444054801b009a012c024813d1c9a377c73580c90d7607f4335816b0d1613cc2ba83491d2d059e09e816702ca03640118021009a012c0248e4d1bbe032411c82c31d0a1a0211cc0cf009201346ef80c9022202a400d8341012e023400a801104fa40541b090ab1d16014418a866d08523dda0b3c1650046008408880cf0092011c0b3416581b2008404a804d0296053409e81411bf904f61b3802281b303640bd8049009a05f46f180230042044402380cf068205947668503027a04ac12581790ecd0596024804d0096370c08880a900360d0404c808d082e0e641b082011bb601441de866d1a8619e403a40d980460084088801b0682026404680d9082e42c420e83990472059412883b906c201340248d6f1bb601d4064867b1d021a3c7d2425187320444054801b009a00f431e85e50bba0d8410080510cd619b433c80751ac635e46b7824707560f646b94165813202341a0841d2162105c1de83b1077e0444054801b009a)) (q (ReplayFast.packedGroup 6 0x118423d885a94d329a42378858a213108c2508fdaa20b304c44e846d17593e1e444845f1151348e5398a7708c6217a229c4571f0e114a02dc3771a46016a3dac0030f69440e0da851a86770b8419d50ff881a0dda87ec5630aca15744e950f781e6374a879c2f1095a378a878c565137d2dd6211842116e9421e2b289f09f33193c7cc506d8cba06ec25f851a8ae715cc07a4fdb9fb61d4a37dc4a10842184c0799087089a04d437d81730dde41b2877d0ef0942128c5f050ef982e12b45f650ed986a15844f950eb89be191a79cc6131e7143a6211842518251c263848eaea1cb0ba41ba50e388ce303234ec6030d3934267ef8d08a1bf196c78082dc8917123c384848a9d1b188c2518e8c85f30be421f50d98072078a7dbc4671f6d227e2338481113d422e212908aa19b165c2c48a8e8a27144c19250cb8cca177285fcf0b0e6942ee2b2898ca16719347bd50ab8a961594505509d8a9e31721e0c6050c460f02450c47b08c2228284dcc630ac2281a84acb930ac22702845c61301e6422a843c613210d422e2658408a10f03cc20450819d120282204c409091915ce2b98652a0f701f40c15075826a05ca816c49f08d240b4750505187ee022a81bc3f7084a0df426584691a012a0e54185870b1a1624542502381e6013c08d850120131a6c38e4c5f8c4a188c62f4c558c4a188c62a4fc9898a03ac8044e7b85fe0382204ce7b08990ff61fe84088cc31984748c709091d0f061e0873c9ae3033c21a4d4f8df21d4a6a5cd4b1a9d1bf621284cb0dfa3d6a1cfc2eb1d263a441cf8d709f773eec5d1846910f92ec67e48bb108c6220a80ec47f17593ede3058fb6a037027420b501184b63dfa7fec56b1311198e13282b50cc526d613282631369340624f8d0106493fa615a819f1b43368431a4fdf87ce0e4a7edcf0b09193f2622f847911413eee232847f11253eb621284cb1dfd3eae18485329def0bac77b4fa58b82100c2f34f9b8a7e09740f84f9783aa14ca7c1c32f0a7d33563058cd497cb168c29b4bd797ca2f5a373c6e708593e06211837d08e20bac1f9842d07470e8c373c6e70de53dc63068f708a2713242894f7789924112515ca2b0b32162c5174a2b957616345154f719fb603d27b0c3f31df73bec78a473588461cd2663c17302ee02d40424c1586fa331a5ecc4231d5d2f5e5ec84a9093e2f5a5eccbd9094630527afcb9509522e927a2cf450aae15644e24f039e0633227aac47308ee11ec4414f45974e15bc4f64f2b8c1a18245634f0388ea11e45e14eef95be11c45594b6b894e12846284b5196a22daa76ec26105892d4623e8b5095872b0c23b8aaa999322cc444847111391dbe001876e8da73bbc3698cc91db921de2538876998f12846634ef5910e15ac4224eef9e063bd47774f0d893e305a781cc0b184211ac5d24ef588c211dc5d84eef9786117c61e4edd982611945d64ecd89863b32769c60320a93b3607584409d9322ac2348c369d871204233847d10fd3afe75f846f09062ec275fc88308d62282756c4cb18993a7e0d88179016604aa684cef50726342422d4e9982e605dc05a81cc9d2f18943118ad89d2b1d347dd4e8f8c6e190a746c7531e163aba34fc5a30d3d298e531858b0b1a161c5324a8d951a16342c38a909d173a2c2c5858d14cd3a2e5478599180d038626180e108813a260db82da9d0f150c2a08e8587da0cda66bc5a919ad378e3128de29d031b7c73ec6d705990e961fb807107492a366438593151d298e5318c050b322a3237ec7070dfa3bfa531c5910b26298a73dc6fd0e0d2a0e73d85930b1e2a0a73dcc7b0b2e2a3273bc0fb08b523be4af859711dd35060798d409cd739ac251849f17e939ae62884a917d9399e7338c51094a256a733c49f0956254a20fc41f1e29262e2b2898a9ca316242c688ec9c9b393449e84a912b5393625884ab17e92fbe5f784a9095624da722c4b111a92fbe5f784b112a938be25a8039006a10fa716c2611d8d25062c5858917b51fe62d387f8927f24fc24f84a5128124fe60a84ab127d38ae2cb86de9bf712846fd4dff884637f62108c36929b12bc4a64dfb85e2331a6a1cd430725149e2938eba9bdb16541788d9a929b1284253894c9bc30f746f04de38846366a5f2c4a1095a129c5f24de188160e4a6efc01300b5376e20685ea9b87184432f4db58b1a41d26d1cf610be1368636e8f589b37181c81b4d798aca236a6bbc40b0a2d35d637b869b023935ce07986f70d36045a6b7c40b0bcd358e0188088987311842398c389a9716246a54d43813e024c6a14d57881a179a38dc07104550f0638d83c09a9f353c2cb859514c5353e541859917f1352e2c6858b14bd350e13e83e8926b3ad411543a780e21d6437483a6926724d46a18933095225026a1c4ab09622f6249ac4ad094e12bc49a4d3b8062020a69cc94909622f8269ac19d0eb534ce12f823c9a63162c2c48bfc81b3036421a4d2f833a33da1f4c3dd07d217b2665c58b199534b67fe84349a5331a422e8c429a4f0b941f283909a470dbc01683769a4315bc2ab8a10915b06740cb88ac8ef31de448e4d1b833a0aec0dc4d1980061fd2689c6cf0559342604e80fa8d3b182c34e4d018e0a3f7a204c409014133de7af8f148dc716243714ced834a02822fac4c50e8a1d2c37787191f9117ce32886408ae7) (ReplayFast.packedGroup 6 0x5020c8c19101f90f9671f82931ce10b964ab883b033e247a12cc25903e1011674c818902e500366328c2308e631e2003c3e505ca0cfa002c005008a001c0068672a2ff16742bf517d8b4e08f28bdc11f01fd097612e81f4a2f311ec2578ed2a2ef12d41ec4ff989963fe2332c665069d45d62559066a2e725dc8b9917514ce15ac7988a64a2eb187c4bb917514ca15ac85c8a66a2eb25dc7928a670aca297c1448574a2e725dc53085590aaa299c7928a6494d7039c21e485d81d63fda42cca6b10ba11cc42c4d2394e629fc23a885e94d7120423d8a6a90b7216c691517181be3a7a8b7c38d092945b615986dea2d7196c16d415d89560acc0ae82bb22d31a84894cf4105553fee01c912887630ec47fd511789ca445a367c6cf0919022e31381990566022a4efc59113bd459663e91618b2a301a0c3c187028144de2d285ad04fd44562db85e8a1af16dc2bf506f821636ea82ace43052639ca809c4c909f9386602680491b66112c70c4fd587e20dda3a8c5910ea13ea625390d315b2140277ec04d009211643e144278192109c2264ef780061fa274bc1371eb538ae3e683f70f7d37860f686c10531208618290da883f129c239841e8f53013402484e508b50d163d48345104244526b2c2bb05292ba62db853a9047169c32d82770bd12086857909f104615544104ad985d22b461f8837295930c14297482588860794407845d10490e5e1c985a51bc20e5a534c10514d1253632882d8927f166c6b244d58cba135233ec94d127d077e2d681de879f167c1e740a5814a19f2550c62320dd2a6e30290d68797197480943c9879618ec1e44a6982f644da480c02b002d09d63028e2a84df09d413780a090d3128c39e46198c9e12cc8b2439b806e03ba0d4c619073606a4327851b0a32127425984bb097e132426e8ad915922404568842508c6034c21786ed1e16123409b8a9a8c43065c78746198c321034557862115de3bf48b44621955e3bf45348af087371884434839b053e2bc2282c5cd0c850e6e1cd8aa10a092aee1348ec694573ea432346218c422bc41cd8a2b154310345578a698aae3cc45744a2b8c422bc4282c50515dd1f2e2568ef68c3b00dc18a439b90d2193c1cd861d15e10e6e7c48ad10352193c28d8519093a12cc25d84bf097a132456c8ac922c2240455d84250f961bbc38280f5085e1234192814d0736386a3e5c60b1fa906a60d4861995de3bf457885058ad626520d4c3d70c9e186432786430a0a3e24568860b0c06136456c8e970a12137c270864f0f96170c7a981a91f6a070c0df8901154221a415b84a508de41542c28a6921f628aa7a9c5c11ea5141628283d68c33186457851698ad22bc2787c4a50846034c2178f0f069140a612b9028a2cf070c16d516589b2145a8b1c19d095613f28b0cac908c22b4260ec56f143d2efe2b589d097532efc5d4847d1839457e8af8c870b22301a8afc5870b1630228aecd991a3e041c6e9402d805a01828adc033006e05c2880c355220145660598084a2af0bf42974de38942378a8aac171203204a28a9c1bb1cd145462908b8c9ebf168c7ff91269a233d7c25384ad17312a9e5538d10a24b0c44892514f89521a728a6c1870291450e1be8cca84e30904121827104311fb63a7800308e61fb22f6c5bb228617b2113c20d044d42d62ac8b56976715645d94d899b1233d485a8cd0a2970874162514985fa10fa6b2c5b50afd357e6af8c2109522f826afc4a7095a2fd26a8cd511cb235941118e269aa3354410e82251abd35466a8821f1c49451e2538500a28b023404b827c842b094c10a513b813e44ea8a1c25304ae15fa8a0cfff0a75406e047901aa27f3d142398477227b2ef42ac89ca8d63026c358513b812609f289cc18d01f544a6171801687d30b8c1f4838e963f44a45838477163d44a62399128872b0e5417185349fe73f046c58ff319b144de06480f6a26b09dc1214fc19f8233940888db29f8304140838cf89587196c7e04aa7958611f45534edd856a3b72899c3eb0671449e2d191270a7544c6253902e84570834115512f871a14ea6fed0e91bfa305a896c13f092d2a9e5538aab08e62aca20bc5f1082e17a2895c7110a553b0e17080169d7f3b0c75f512988fa2c02893c5810b760842528ca5308e62942892c2fd002d1d860198760882f0f8c20b512387c2105a890c0030f41010e021887d09022e92021c47b08e6220a000c0430001447e2fd842ca03b12a41f985009e070a8c1484cc99e06332480e8c209f03162c7c0511d85760abc0dc487581d60a420d2c13f034a05ca439c87310e9446e0bc8177034a05227ddc1dd048538d606f82909a233bbc5664b5196a22d6c5b9847117052d465a8847708e62d52362c6c51f7505b60b6863c99db06c46764d079a0e38d41008d10a2330d7c4e98bcd0ab22f5288bc4b9092944563d485591041444e3cf85590fbd1f263e4879b0ab21f3a887c3f3221d44460d480a100ee05d2683c1ff0412341a831c60308c2418a887c2eb08e23a4a885c4bf0cfd21d68858b7290e721cc230887308f621d2882c31b06e13e1e0088015008e013418d83749dbf11bc44d487396ce11bc4394479a20a3e1c23c8463176d0dfe1bf8edea21b30d446284631899442e5bd846310f129a61e6837f872e0dfc771489388ee120c449485b94d2)))) (q (q (q (ReplayFast.packedGroup 6 0x7ae178842101a61a5207cce2f03c5019632d8c90807f361c20c85108033146c1b6812a8017028c00c80510cd61a2c3708065007e06141ed802308961ccc00580f903d60c9a5d8c3870c6e1602273c4e71aa908b615c807109623ad411645838b8a15f42c185a10a052e8e0ee8f02912b166484048938602436a43ec87d08d6224a43ec87d08de11ec5d1487d90fa118443f46c58d8a2ec45d2889508da302a8b4c1370566065c15d91690691123e1be8709091d470609b82aa8e171c2c38287590e2a056427e42959e360a52471c8e3208946fe06f81329fc7167429a41ed8c4e07b208dc4e51fc50106020803f02354676233834ea25b1174896517b9e0245aa2efc5df0bb618f2818c51d0c1e180267fccff1ea540a626f85cb0c81241e180918691c7194416c82d72052190a470c90711c60abc4704907856a0ac44834ec385720acc5214d2d809a3b0a1e9c6071a59079611c81e50f01051e0a08147031e12521a8c35113b640c41a882eb13990d461a89030800b0f4c002516d8c4e45b288fd11f1e29047e8bd811f231a03ea366cb07033e2bd2295c52b0d9a0aa27f0c2b31fc20d22816c4cb033240b28cdc1dd22bb18ec89285349c0719648034e018b6e19a6326864285930aec751866905910c5e108821704b60c5a677ccef1c0233cc0fc8e069c03080c0fb8cf099df380c67781fd1c012cbe2d38b2e9f7b00ac0304f798c4e0acc7694eb18b4a196475845bb8cb6169c7de430d8b763de2136c30d04d9228625788a09daf13841eb48a181a63f5a11cc239114211ec2408c0a9b07466c8ce4cd38c6e0b5a450c239114230f2668c4051dad228611c847518251af66e88d97020e3472087c6bd1166227422e88a8821345740848d8302263382084c10f0212334235ec6bd1142225235ec4730d79324613b82d6991f323c6488cd29afb042c6be43a7857216641d349358572166403884b1126946f617f826ca37716ac29a51a98aca27d2896c42105e212b42164275856a09d2786d1a9095e12ac6104b6b96d63c3461051098c4a181c88446b58b2616cc29086b4a10b18e40bc4fd985c20cda33fc4191fb210742d6867e9fb3106425e841c9e6720ec28d40559e6601526c5c2af1b1515ee2bd8540907718ec2f843ed815620ea19fc3ed067d33260098e8497b7011c05e80a080ef01dc0bc4b2f8b4a4212446c623165d010e66480431eaa120c23e88948c43223449b8be717b62d7c3108b169e8711ec2408c189afb385c67a810f1b6104560878113022a35f2691c0a91e85216642c8d229aab12e48964cff8c9a4632597c6250c4e2cba67ec4c5078d0d361a68c7899f7137c7c84ccf80720c6a660c473141132f6623856513f1093612683fa8fbb0adc3ee49b78b6a15020d6c1ad0a311436286875491ab06b428a4843908633040ff8cbc908708041048d54906b210c41a41fb83f638041008cee83f7081c0fd8cf09197108c7ec83249097129c25588d09087210c0cf81991195210e4db819711a920d64258843033a20d2666cccf19fa07fc6664225a376089467d91bb044a33fa8ddc205040e07ec6824cfb83fe33ea8dcc2b5056e23928dbc4af09622f72746c58b1d1946d625f81b51fd5410615782bb208139561068e54a0c7182c831505189524142372c5010dca1c5a8d9c42108c210ba8d8c2b1041a09946c551af88464036069842e9e133aa47848ea2829f196480640218042053a895c4bf1edd3a4625d8fee90270abc4094d8d81ce439a686c37d0b163a441924cfd840208246c64cbf841a332a35ac227041a44ac35a46758b2619d265dcf411d4508961008209040e3872111c4ab0566189c0ce8e80843f43fc0e5421d844a087c65d821d1981087e10f822319fd1f7625587dc844b32fc67e82251a1946b62d48530a35716a42974fb18c46162c25886de8ce73ec43398494a3532524253895aa34f12ac2538942a34b188c2c38ed2a1030ae425586dea04b02ec812426f84de42028d1c1bb0a2902ce1ba837701660ef61de8faea34313b47c8519f83ca205a8cecc1b090222628cdc47308f622ba8ccc47308f622c28cbc6bf0ea5228e23d88a299d710442f840b3817202cc1bb45778a1604aa245c48b06fa15dc2ff8cea8917162c1be84a3091546562d0857e84bb097412a85e89a670abc15d8ea3058a082c69951938576464631382af1d8d089e15882268a7f171429f402f805e02228c7c5ab03ba14c221cc4c1061610e2814c3ef205146362778644a31717142a0515983ce0a52013c02722b1462601890009ee311cc7b85053884a414a8c3c5a90a6d4616261843ea307311c45f8463185d46061c182e6a16f096c10c508f8c22079c6b24f4987be0cf26c5cea305763d226c3d08f0a2134f630384af0dbd053e69e8d87029e362a837cc7720de285c5118549143931de63b90b7142a154450850b78a96157450d4c778ab215942b58c76a0df41bc63f855518f141be2a7856119093e6e2b38c7e9d330a3c16e483b803a20ea71fc01d00a534560fe8dc4821742dc08a810b1ba5043608681150216372a086c10d19bd336e66d811520dd04360868d1499b7340c0868cda9847033407b49578aca237248fcf9b0a8517be34380dc87cf0f9c2f74409884a128c204483b840601421b5c63d077617940628418868f0dac1a34673831e) (ReplayFast.packedGroup 6 0x1e7c3f08fa71e4a1f8a7d3c79f0fc242bc88947df89ba407a3cfd09f0fbe15543cf4f9b809a012c2e285469dbf11848694d698406342a67fc0e71fed324e25d8fea966b182c30687c2962b0ac415988f2947728ec58a8c790ace2f3a58ac55b0a9e2f2251dc9d5142e153450e465781ce0a6c32b890f808e28ea32bc0e71fea10f401c829b0cae33fc00b82fd121e0d5a2c0c57d0b02096e12d8210921f00e403281e28dd716ec1ab401b85360f2c00d8a6a85f30be457f83f7161d0be61f983f91635006e14d80e70cae3fd401c86eb03ba2c5417a801b168226ac2b38b1080370a6c0738ff500721bac58a82f503ba006c4cd85651611006e487829b01ce3fd401c86eb162a0be417a81dd085211f459a860d1e2a1d2c38c8563162e0fcc80e801b0326195420a4b358ac62a62375c0e71fea00e4487829b0dd62c5407382e90cae0bd417c82fd162e3c5c51e8b0916820fcc488907708fa180c0388c930d192c5600b89011477012409746eb81ce3fd401c86ea921f243c0738ff5068a00e400b82fd166a33fc58386570ac62ce2487c3450cae2ce467f8b07121e428c2b18b34921f0a6c1a280e71fea33fc583890f087e18ec00b86eb22ae2cd2487c26d03c2076c01c8031162a2cd451d918505da243c0388d6899ff039400b82f514d52f1e25780d3236519a667f866886af3b7c87e8357178e3e3e2b78a149dbf3b7c5ea8f9b14453b7e1a983570ac22752730c14902e10c6618c91ad06292eae5d5856b138931162308c449bf70df46fd4e5f89920f5a722c6050c0e30a270ac5a70cf108e625d8440821f08e40874d399a72398a5b4c42516d137e632785049ba311cc4f84dc995e62e4c15d8b4c9b2f15945fd4d6b8cf218ec6624cd18b5a33424fac46108e627d269cce5f0892372268eca23130a09944e04d0d970e43c45c94ac18a36062c2884863894614842d98d0c87870f0c7d748618952391235ecc3b18e6313422e8c3480ab015407b467b88c23b7a2f7d159127612ac5f9424f849e237c2a588d8849f153c2b28966846712c42568926830f34e425784ad1279044601581e281b71a0462640a5814a036c436846110c5036e231847b15a902964308ac108de2b32039c09b011e06247c786b080a305c484b818c80370d0410d8d970bde347400d810302221af407d81891c29006e10d83410bde347400d805101ba036c0a580c9019637447d38df880a3086c1a085ef1a3a006c34386890cf619c40288e15014a35ac05180730296054c0c38df8814b086c1a085ef1a3a08cc7308209049d014634486710d0e19ec10d83410bde347400d80a9014a01446b58233041239822f7c50b00c202bc6b581031c2a02940ab801f0bde19ea79fc0c508393afe2218ebf178611a44444a698c7618dc88143cd8ca20b6a123c659097a102c2f883cd016e091a389c64d22291b1e2d5907d0a5d0f1e75f88a9176e11fc61e4247879a091c1e346a98d522ff42cc8a868d53165c2ca8a668d4b4334543858d18f9123e2128137091d1a862c887528d2f13641eb4295852a0b1a2e9c1990ba51a3e09b824c8ba711d478744cf826e11c2266d099211d0c0623882aba07e423a126c2bb0d8e11c2122c6051a6901ae1808e948083066424086270c0604dc1a48fe10d4a1a8435487470d2e3c2c7a0871d1e2a010408e8f2d0a0217ec2e98367015a133c266849105560ab4035839d0499068e23990c682fb17142be413b8e6a1c4c8b140af81763cfa03ac92d0ab22332034c2bb1d5206e481e87450e9a04140be80c914d21b2436e868f1d460aac16286ab00d209140a6813b015e01d426681a2a3870aec8d151af91be09a44b651a3895e04dc21186cf8d9e0aaa69ac4ab1a6945f659c84ab1229456625484b112b111c615d82aa875334f438a860705d60fcc23883d30a02055c1d45135833a45d286bcc7308ea30d278cc40b0be1308e27283d91f4e11525c7cb870b122e3a3a0c7411172162446048b789ca19123a0c58f0b0e22da348cc730e8225b2154c5011e3221da0e9c2ab0552308c34881d28e931d2485b8540a103051c24c507589823df2829c4a1235d232e25088ca8ce70e0c33942278b1a089a691c4a320a505ee0bd8d229f17062c7c546958cba1a5278fc5ad1e2508c61188f1e85f3130417c43dd84ee45f21d8c3dd076141962cd90d6a053169c89a4ec98c9e40a274ac59d0a5d06360c68148877b02e41de46fb88c61bea480c047120133563038cd48e6f181c39b44f78c4a13da138c5a704e10f062ca83c0913f180c74a43a589560e92331c5930cc521f644f8ec88bdb166c2f6447990fa11e2827c4bd20c9069625c81a49f9b12a47e64f8189423e027d2c64d1f4934862b18d209faf0b8421f4f918b163aea611c17f1845204e31388129ebb27bc2b28c2499fb13ec19283f106f633f275ac4c11da93a0627284b50856349c24a4e2f8b4e3e726bbc2bb1e2135c630282691d0133ae0798de6992318448ac44e98cb609ec2d18cea884f13a47c841a18842182c23984a71e2a107c3a287430e961bbc37c87192366434c226842709f600940bd810501ae02c434381a098170de47ae837681cb0394183843c9577181c7eb48a1894a04dc7ed448d8846413c24680cf20e91cce1748d708dc3181c4504695897e468a1b6c2b715750c9e32c84bd1aed)) (q (ReplayFast.packedGroup 6 0x25c0468285008e01343cf8001056e02ac16683770dae1a8c257804900aa04ac2e88459014720542b587a680ab040c001804b0092011c067812502b605846d78cf3215205fc06680a300a902ae0008097011a012c0248047032604ac1478285044a1ebc2a8909f0f5902a60cd812908c2008c10f90f50096012471d8dcb05263992011c19b043e04a43cf8049008e11c42578485068a008c0c9812b019e02a423090392365008e094819b0f3e087c2388485068a008c23080a9809a012405480ab0f4d02a602680490156433a011c79f056e00043068103000601340258049008e06e415d82bf0cca04943998d911c9e342c6e280d501a202a4029866b0d16008c07b8e530866142424447338092011c1498ce503fa1e72332c04b0092382c1498db2890b1e7c15b804b009213cc239819d039e382c81f8db288e31e0c13487948337087c094800108e20a7c0cd4449809a01246ca8d810892364a0cdc095011a19940cd81cb0fbe205c04b808d009a012c02487b1050a079c6df8e37089238ea0cdc6650f3e1e5c0008003012e0234026804b0092011c3d8828503ce381c6df8e371a0a06740cd812b02060a3c71d8e1d0892121471f466590661e7c293c2690f61135e3278642891b14241bb44718002427c14f8830843f073423884d708e2149c09487e1095e3aa43a286ef009a011c10f873306e9087e04a808d009a0124023821e88e31234094866508e21d8a10fc21f025511c63cf804b088a10342038345039e1e8c239819d08e11d8e0e6848d009a011c400840706ed19960e68797009a011c2468789100e152c3c84527a15e1e4a26bd0af106112360008399085201240238445081a073c095828f0aea3e1a238c1e71c151116026804706ed10ce230866507b504a609481cd0f9e0d3c3e6856b0f350f6e2578ede869f013402390fe839b0a7c0004169836a3ca2094c1290092011c09580cf02d21f040c2c0470092039c0954169830a0d14000845d0bba1bd43a5834f02d10616094879f068a01240238efd099204ac85c80cf0f9e039c3e084a708e63f448b180df0f0904a609490bd0f8504a6000812503260d140948169853e1f3a094c04d008e467423387450e961bbc38c8ff90f8a3fdc7d487c08017149c6cd40018fa2013402383750c3e05a400587810fa200043b983050ef6152c3be90af0aba1dfa059c2af08e1002e0058095011a3f8480e400b8016243c07380010f3e1f043f182bb0fa501a602680491b9e374c2228dd4800305a43e8861f0f3e0134024804700021e0403480b3121e04c406780df03261e5c15b84af0252108c210881d102e135c22c4129858e013402386d70dde439421940b38c3e00040b487810092011c05980df025d02ce30f800102d21e040e7901c80d31f3c004c2bb0fb100060b487d10f3e0004034818501660d1404a804b0092011c3ef877508c20d3c09487450e9a1b2437786dd039a1d9c15b84af0eda050416291b3029a33a42388df1001236aa0e6c3450fbe1dd4230834f0e8a1c1437784bf039a193c28b840d0efe15ac3b441cd897e132426c8777094212320c2c16900d200041a2879f032602cc09487df0ee904a6230834f0e9a1b7416382af0ed902ce3b582bb0ed901a600083450f3e012c0248047121e04c406780df0326002c230834f00d2374c721874505261bbc6eb87848017243c06f8047009204c4005879f1f121f0c15d87d48157137422c400b82d21f44026804b0092011c6e68e711c7a345c10080b306ee359c2e8800b1ce901a6230834f0e8a1d3437786dd1e4646ca000c4730f3e2b44034800101562cd43e18f150e9a1b743ea82af05760b1a055c473094e01340248459121e13240679058800301a4568847309e61e7c0b48095011a01340258049008e1d8c0e6876b1b6238447048cf50c1a3aa4149841f0e9a0f6c0c286dd00020b2a034cad108e61e7c0b48193033a04a480e87670ed6183475487450dde33443b682af00d202aa668c169218e1ea43bb41298092011c3ba878d01be04a2568c473094e05a40248047069e10843a286ef085e033c568819302521dac1f2c3e51ba52b462538473069e1d1437790d305d21d2c38c87d1009a011c568850087432cd420f40ab894e3bec78a87450e961bbc38287190f521ddc312842301ea3b4c17483a10b0a33f43b840a9815202ac67b47b3a0aa374a0b4c169207907163d4881c82d3040c3e8861f011a01340238169038a205c80f8f8b06ed071630f90cd02d2203c0e2843181e61f3a0e2c4630092374a0b4d0f1019e064c866879f02d207143d9860d1e2a1d2c34c811701e644743ea41c5812a023408187df039905a604a808d020607343ef8095011a040c0e290f102d2033c0e68193219a1f4430f84310f3d1ece23d846f100510c659a87c30f82029478a84210e8a1d3437786dd236610c425682e90f7e334475887b302d61f32878c049008e0422866c103012a02340248047207a07140758108a07f0a4c0dc503d8092011c6be501d8092011c0984fe183963e9e06f890e9e4b039c4874e738f521faa6c4c049008e04a46c4876e8fa3000c85e87bd00061fa43cf87e305761f421f2c7e3009a012c1f282930892390a3f1c0490fc637342248e729baf12bc8d947e3809a012c02483e51bad1f86026804708e60ddc20683448f3f) (ReplayFast.packedGroup 6 0x19440c98099012a01340238011059e066c3d48645103a052426484fd0e2a1bbc0b0868505d2033c31e81770d060dca0cdc80f068a1e0423a881708620372066c0010ca200540d9819300120d1406682cf033607a47df83a083d30d1423984a70002194404c8095009a011c00887a90c8a0524264841f09fa17ec38a8fd10dde033c216817705d20dcc341863c83371f041a2877309023aa43a587190336200c07980dc8337000432881e8819b000432881b303260d1406687730f821204754874b0e32066c0f4c7a9100a127c0e7cfbf09f9066e0dc8802819b0d140668167012f0004328863d012e023411a86430bbe0a02066c473094e000432881930522033c82d8644802b000400a829b1f4d00560008097011a013402380150022194431e819b0f02073c06682810bca417c2d29104819b00042d582770199073e1e68000833700240cd8345207a073c407847500dd073e004903d03360d14240806e839b15ac40d406f822601ba0cdc3450092011c3e7876b0f8212040cd87c31f82432c8ce419b8002194431e80950f5205240468b2f0335041602580470bfe10bc14c8105020e33c20e2c5a51fa500261a78008833715ac3e6406988461b82004c00900d1059e02580471a0d01a63e6856b0f9d0026000806905360022086c4bb1edd00260cd8009217a071440b406f809601240238ff3051e33bc086806f19b5044e0008049008e0b3c8618ff3051e431467282931a49002603480010096012402380f3039a01a4000865d012e023423784631066203c25d863d00120a042d58561105d0026079804b0092073c089828f02ce0022089c113218207f422441cf809601240238cdd03fe337a06ec049008e037467241cd99ca371406e90c5059e0a3c7f941cb81a635fa0cdc1cb0f0101a60cd806902fe072e2b5877e837301241f24069833605fc0008049008e00440848d7d00d206ec07781b9038b15ac40a41b98976000432e8097012a0134023848d2121066e0bf878121c201a600080110092011c084817f1afa06ec32e80ef097618f4026804b01e601a46e08ce10a1207e40fe83711b7234e4182823503c50616210873682db0004046801122a60a840b6417f8002012402381c1026105b6758808482c3203c0b080f5038a205a0b4c4c70c79058641290d282530124008810301e6034c0778d84824b132479640f7896a10fa06ec04b009234546e54009809601246db81f91b7d0006004800121720a8a06acbc70f0903363bf855d0ef5028e15a82bb22963a8a037c04b008e080c0fb8d0a803f161c75d40098002000c004801f053e1fd200fc00300121e8400f8559215e1fc2029c5650fdd007e0048003003e1fca011c62510d1007e00180090ad61e82004c0010252002405180f7019a180c14781dd003e008c18280d50309007e046809704fa040c001879f009a012c02480470022201c2d18ff10fee021433c87a50f6e16644218345199a0ad4130801f00de01c425480dd0d1219c40298cdf191634141498ec6819b002400080cd02c103de0518009000200440f1829f01ee1ec4407882f030a04942b08832824b025404685a7024903de00880a303c6002407b8169101215943d241698b4e02540468185024b053c0e5864d1f3903de09280f70f5d04962ae856b0f5503560708239039d028e05180d50012025c046804b008e0a1411281850f49028e0518001024a025404681cb1a920354004880d00021e942b58161853e203a06ac79f01460024066878b0096011c3d2834f068a073c0ce81fa819b028c04a808d0092011c073812b1a92072a051cf17039a0024026804b101e1e942ac85431015008e3d2856b1019002609480090146008c06a804d0092033423084571b3d0336306825f1e2a058429180cc82c31d3436e87450d921e7c0b491070f3a1eac0b0879882d31d3436e87450d921e7c13482610fae20ac3dc81618b5634ca06ac0230146002412f8575019b01340258047044a150c3d5854b0f59008e01180d5236a008c06f8129014618340248047068a129c2398f150e961c64066812a82b7152c85787ac819b064c06640d581461e7c00480d50f5e09843dc81dd01ef159441540d58f3e0994134879903ba02ae2ae87aa8147002405180aa81a301fc2d68242815700043cf829f0a4e20ca051c1cd0012097c214879f0f6209843dd804d0096011c00a8011044a0ddc1ba81dd080e0c6a02ac58d1541002602a81cd004604a4024804701be002409580ab0f62052c21481030006025c046804b008e06d441280a3228a0b7c10d90af0c9a20c40b681e71ab619bc685400980aa073409480230156037c0268049008e205c22c91b502560d14253834503261324026804700121b6c38c8fd509fd00260c9879f00120b2a055c60d0156064c0da8345094e11cc78a874b0e32033628083f1088902ae06f8049008e04aa054c64d21f5015602a80230252025c04682850147037c000829f08521e7c026804b0092011c0958193036a0d144128e6d1c76372c225829321ba07a4165405580aa0734051909f1061028e02a81cd106615543d840558252008c051860d009a0124023845902d213240248047068a107c06f8d8e804710a4094804d0092011c10f819b0c1a008c05480550f1a116426487a909ba1e3c33e83451ee211cc56c8efa80ab))) (q (q (ReplayFast.packedGroup 6 0x186c325862705861894582886f01062c1c366806f039222dc5818469194901be3128627160a01bc42e8b0080df189c0418b070c96188c5868625160a023425c8fc500dd0236313886f01060b0c36689090392034c6518c95051e327c4cd9089040e3222041c6270c4a1a5c582406f8c4e2c2427984290c462c34803863d0b3e2bfc17c841506260bc4659405389ca1152026cf270a01012e8a6817880930adc2528fda808f2d5c0e08884807b00040748016803703043c340038cb2355a000c00100060a7430f8002802b17f41ea401188422aea004c29b0795000e001912100220d1400187b10012000400a829b0f361da429e87450e961bbc38c834507e20264046804d008e0dd4174801b0f4a0c1417f87ab02b6106a00dc4810092011c25388770a02064c7e04015800600243d88011068a0fc404a808d009a012402380150ed212041ba8d7d0212042c17481c7019e03ac3d284a7055100561f88fa71e4a212c3d28473009a01240238375025e04c417480cf03260362008c0030f62002489080110fbe1e9a008c01b0ed211bc20687af009a011c3b48eab0e8a1bbc1ba82e900221e0c1ed87a5060a02aa008c76908860004024804703761a547f98fc109921e6c85280eb20e61e92007c5a91ed50026023804d06ee4484001c0091a32002400780030f7a00543a7847b1d521d14377804b068a00f43a780030206000432d8eb10fca12b4008816d0ebe034c82984350fd64084259905e802312b4000865b0022033c0778435097e417c810404b801e002400a874f08f6000c3de84a71d521d2c38c80030092011c06e87e9203e132427e819300de042a00ac00f000600243de86030002012c1a2853d0e8a014c3da80150106196c7e98cb916a6130c3f587e50ebe189444a40838012000c01e40538006002402580d500a600f4000808d0022196c7ce8b530106077481440538012000c02940d58012000485885ab0dd5012e000865d097618f400ac0030012005401ec56b0fe5005600185a300a5003e004876f0036005400480010092011c1a2800f007a20948ce874f0e8a129c21086ef085e033c14d812e807b002477b800f002a002400187bd068a1fb4000829b1d521d14377860d0e9e000c01e81a31ce500f63a780cf1b12064c20f84c9203d00560048015217a3bda00ac009002a1dbc00dc001053605fa00ac00f068a00248ce87450e0a000c233860b00020a6c7d3801b0ebe12ac7bc8e970b0a1fac3288cb8801f1dbc004c009068a005424e804b001e00f4233860b233a1d143a587050e32035408284c1098612d43b887670eee18942658fb71d423fe477d8151073a453a082c04b01aa00f40078009068a46743a286ef08ce005424e804d008e1dcc87290d281ab00f40078009068a012c8ce874b0e321d143778467002a041409480dd0f8a1f0425c80d481bb01240798dd302260372094c345012a023426184b5038e1e3c0cc8e191e5904168ce874b0e321d0c37c846700020b0c26584251e5a3bfc0d0878509861f0201ec00f0886012c00a8009068a026404a80490f021f3c23480f3007a20742788de8807b0d143c08469096a12e440781290f2d003e870804b007a012c00a849d00120d1404a808d0092011c008848102c2003c26084c3217a020c0e3814310221e340cc87d5008204dc65b81071b4d003e00483450902058400a8167098a00241a28481093a18ec00787c10f7e05c408284c91ead05c638a87170dde1d1c88f82e905e214bc3e34105890213ec71590af0f91003e240853d0e961c64007849d0c72064c0e7400f801e15ac40690af0ab2202a007c00f0ab2206485781cc801f14f43a286ef0e86183424086030c4a068c21180f5019e1afc37784c5093a18ec04a814902e2003c32f82e9020a079c0cd82f1213e4284413419b8ffa3e6c29787fb0ffd059e00483450902012c04a808d0092011c00881c701de3fca0b0c04b002a002404a808d0f5212e43e18161038e01ba0b0c095011a012402384b9038e35f2025c00105363c947d38009009a01240238131121e064c067804b033611642648161101e1e5c1a287a9103a1f6409b83490e061cd20b0c00900020a6c792804b0336012448780cf008e04c40c98fa7002a0d1423987c10f161ea426388050fa60e641a486af02c1012e000829b0096011c72182011a3d058602680471d5215ac239880d0aca202440387f682b316b47764015802a002404c808d009a012c023837506ee0c1417f841b02b2179411241598002196c00890fb03c5005600480950096005485e819b02b20584104820102ce121c71d41678096390a0b0c009217a066c00a804d0092011c008816101de3fcc3c087670ee61dd48728432819b132c0664159801242f40cd81b9001242f400a815902cd06e602380010536347a0cdc825233d059e04a808d008e071c0f28cf882b342f400a8009068a000402480470022064c328816701de079431e8ff3191a33642c287810ece1dcc3ba84ab02b233520b3c19302c300040248047053604c2066c2b31141025e15991a280830acc0204015800200540d98009068a03343c0880f08ea05843e780970372205a04bc00103661e0425384750ca2064c3d4881d02ce191426484fd0e2a1bbc34280cf012e0a420b0c0cd00120d1440784a7000200540d9878108ea) (ReplayFast.packedGroup 6 0xadc8ba46619346284446b8a1313fe27ac290858b06fa04dc33044138dba104a3c1c2af0c4e3efc83347758b4e0d142f846eb911a152c2b2876713ba286450086eb13d9093e30a86030a961594855824f134a088c4dd47718ee2152c2b290ab0902213a3b8c77109021d8a006c4730eea00323c0c54b0aca42ac3bfc47313d91df65c2855913711abe47086af05660ae451a477b8026078a3bbc54b0aca16544ee47758ab227aa3b9c1c11fd5197e313865e8d3b1dcc3b7876317de1a723b9c54b0aca42ac3b3914f13b91d8e3b18a088ee321342ac88b48edf27dc2ac8c3e8edb2a042ac897e8ed72fdc2ac89da8ed32fbc2a5856510c227723b3c6150a9632f23b1c55918c904fe0d384b9027e420a0b0cd830ab2152c7a1884c825334840b08d2102511d7e32d8cd30bd11d3e25a908082e316940b882468e7324fc2da89b71046140a39ac1af05b11cce25384ad13b11cbe16580a1038635aa38bc59b0b6a179a389c1b702e51c3e09b8e8c8e170c1c1bc802908811c26201841101411c0e38187050aca438c60c470593ca119c4f447039872118423991a88dd7182c0a146e186b6044a36dc46b09062122366c0ed002d1b1e4e3846113891abe15b88e086ff169431480b706fd1a8e32c85a51add1a2e4a08f5c8827196416382c50326097c79943658cb20d94209883b1b0d1a1631d86390bd11a0e15b91348cf3188c769466f8c9e3b246fc84d907b1002e2578421001519ae2cc822c8cd311bc23088968ccb3c4c62b465f8c462cf209dc1370275192e8d384af12a918b62b58587142517fe4b0856b11ad1236613856b13d5122615b8d3c83cb07942ff892684671234244892883ef07dc1198b948c5724b415c8a548c53169478c45ff83ca12ac5d24133897a146a088c1b301be0a6c7fa8655022204ca24bc5ff092d186e1c6857c8bff44e422a45f78cba3d1a2efc99b12ea27244e389d1119a270c25285d1841a12422c1c4cb1e09149e0ce852580e2323a291c06d135a05b44e54511899610947824509841a37da187c20d061d140609b84250a0112461be8425026e344c248450789c22352280c709209513ee0758d4889e704dc84544ed826e3aba246c4a509622e5a244c4a31249121e255819d0c060adc44f87dd0dba17541664485890a12c42558b98890b24ac254892488e305e4019828688b313b4050444b89c2173c32341779dae0522025c04b02ed11268c68148888b2eec440846f175d110e15d819f21323c420e9c74d0dba1d143648b0717822d540e98aaa886701fc88d4431841a362a084c10915ea0ad451b4045a272011220fc65109c2107c8b3839c883f09ec328841e8853169c561850f0b75107e165839d21d510060e180a087fb02dc043400180021b1a1f2c00111c50f6e000919a87b3000484643d5800245721e5c00122f50c36000830c878f000433443a180023fea137c00104dd0e760008f5286ef00046764375800244921b9c00122210dc600083fc869f000486f4349800241f21a2c0010e1d0c6e0008fb485ff00047d942f980021cba16fc0011e690b2e0008f00857f000477042a980023b12050c00101410a7e0008400802f000400b4297916e131a149c73913a108e625b83d8807f09ac26e864f1f320f8c01f4235a372245c15c8a44843f165469a421b8b32453a103cd27085507fe1588ed283f712e406e41f7895e12b449241e9826a0f620f2c4af094e24aa005c00b0a4a14a439b41d385763a8c162820b04be099483f8a52839f366c2fd8ed28277132c09d41cd83ce0a520dcc27b0be1068e58f8b1083431834769419b8a4241820bfd0b70c8505c604080131dc50556868835682a3132c0aa90c71e421bb40a890be82ab0554385873482db0aec69a4167826e44a20b1c5ad00fe09020adc2af057618346b28ea919aa0a5c23d81d2822742e40898f3102b628ec0b0c5650a96273a0adcf31179204a60948bc48287147c21182f109461cda094c5591399044e85c8356821714fc8c58ecf0b05042615882af148904167a086a081bb193480340d98b8a192206ac00122de005a04ccb590ad626b204acbbf17a5023675f83c68107166c389406d8c4e188c5868e0100d901be2cf8f1280db189c5878623161a020c588806f0c4e01b47bf8af48107189c3118b0d0a0e17145858555133501be2e28551161501b63138623161a1894582806f1622020c25c806d0c7a401c2ce8b0f0aba2c22036c06d0c4e020c0378b110c4a2c14327864d0132025442e804280db189c4cd81930c4a189c5828083097201bc58882c30c462c34036886f0d9a380c055406d8c4a189c5828083097201bc58880df00da025426c864f0a2901b63128627160a020c25c817900da01bc5888623161a18ac314862d113e1ae4046863d0c9a02ae2b58b0e811b16742d08b0920f228da041c6270c4a2c140418b0709b2193c2598fc70c5a189c0378b110c4a2c140418b07015613643118b0d0bee33dc7b4808d161d02ae259864f09b214542888c2302c62c0c2308b008133189c587806f162217dc3168cf7011b09a44cd40838c4e24240ce84f300de2c443128b0501060254046899a812b33fc58f408d8c4e01bc5888623161a18ac2fb862d1e2a33dc3a582690e322c3c8098f688107189c484819d09e601bc58882c310de07242408ca480df)) (q (ReplayFast.packedGroup 6 0x13ec7988483021215a42b78a1f13c21f344d4881511ba12c47c489fb09221a5c50244839e6215a42b1856f007e10e450a410987a6463c1e9803f08723cc42b486030e020d74241836308fa22c453e8c6f17e63c5c08489588e033cc42b4861d07a600fc21c8a630ade265c3ec89e1130626a425484878562068223bc2fd0d990f4e79885690ac63e3a18cc20d00e235720e9c4b1094a2ad20e7c94f094624da0d1c4a517cd0426311868c807f1fdc8c78f31007e2eac01f856f1e6215a44f8403f9e621fdc23b8319090e1e940ea8109097e068c23082a907a61fa401f8bb483470264406806d027a073c2b589751312068c4e141cf80da2ac452c8b9f034712b4380410981321f3408481a319c50426084880d00da180c0e78d110dbe18d476987450d7218343e1872d1451073e084880d00da0e648d581d305d2129c0e747a5890e3cc423b8319101a1fdc299853105d216a43d287af0faa11841e947d5821220242568b4f149e2e7455287fb15fd1ebe174880d102e11ec44380df10211e96406806d1a2204243d781a3039d121e79884770632203403682350132121c3ea856b119a12bc3d247d580da24bc2578cd51f122ed2243c06d0c06079436f87450f8615ac4e588cd08e6121a3e1cab119c63aa23d2ccd507a715ac7c489c6863311dc40d856b0f4a0c641e984bf03763f9414d828f1f7a1f0c422817322723fca1e9c9890c1a27444ba89cb133611cc25382b123490c663d2881b08ee3cc43fb85330a620ba42d483d306320b8448f43d38ad620346888415042e0f4c14d89c313961f343e187d487a701b471a82911eaa033c1e984350dea1d2c3f882b11d5228a23f8cb07152a14f443747a5903615ac798847700da1fdc30187f103aa206400787cd0f49206623b881b0ad61fdc3f888cd12ea078479889cb08e6005c3f489c30112105403883f71af51fc623b8f31101a206c2b587f110321fda3f8c06d053625d44c488cd108a18343f8481b9e6211dc55887f70c1a2964406881b104a207423d8fe50536221a40ec8250cba2964406806d1e2a1d143778827173e12b440e48278b5246ac78982e901ea2ee2412ca59101a01b46718bc1094e20760ff8b0e90372ac4306806d125e206c15c91791da6221c0048ce28f5f2964406806d19c6073c1588b0e88ef3cc42b7856908ee1ebc4df8983132e287c3fd89a882ef3f0c0bb4817902e12b46028a65157a2d8c3fd8b1a902f18740e787dd8fba0abc15a8a408fbb292c1588afa8f5f15a42b78f310fee1ebc32e898313520ac43ee84ad0942278450285a91e251f7679885690ade1fdc4cb860d102e11dc3ee47af8ad215bc79887af0fee3cc42b78569102e11dc4c189971352183415887dc903712bc2538807001e256240cc533052200dc696891e902f16147528530902b237415c89828fbb1f7476941a38c2a2a9c5d48b5114a2099421881a2902306d453487611cd1074e5558b9903a63aa230ec6270c462d2218cc3190c3a00cc8a9480f8c460ea2406c80d17a2163452c480d8b0e164c52b480b9ffa2ac2404c06d039d201e25784ad1275201615c82b712e5200e4ba899b0562177a400c5e7068e15123ffc2b30562231a3fec2af056a28f23fdc20d1e111fde30a87f59e620d5a3f9c1a715851fc615c9178869f06f41a747c38f8621123f6c65b0fda0b5a3f7c91f0666005a3f6c2d903560b2a3f5c02702f11fa617d91aa871f45fc7d085c7071d1f963e4855918591f8e018803502f10dde1bb81788a87150c1708e868fc32f6c60547a9906a15643d447b58f6a15ac3efc55917151f763118c1d00d91f665e0856f1419125627284948faf164c2c88a608fab0fdc72e47d38b1a3b4a3c5c78b17e212b460d47d1a332307c240889a8f9f03d421684ad17d51f363e685690ad625d44e8820d13351f363e6856f17a22c3c1068a588f9b3cec4c147c993da1f1e2a889f08f8b1c142a889ed08c227e2382c9f108c227ea237c70513ca11bc423470588c211ec38247c388f6120c4e247c193ae12c446847bf895a233a3cec9bd135e26c43ce89b28f7b16ac7dd47b98ab22a223bfc7b90f7615443bf8a0a8f77374450647b98ad61564635847318591ed63da89be8f6f213c2a888528f6b15444dd47b18f6215ac2ac8c2d094e31aa3d8c7af0aa2282c25389ec8f5f283425389f08f5b1eb430a835f13a615645e647ad8ade15a42ab8a1a8e0b229c2b588488a2f27d438244db89b6145a3d5c9c30ab22e6a3b2cbcb0b1a2952363c6230d8d07de0fb8557236d1b1e36f8fb10b1a45ca235cf4508d61b1c2308bb28a5f180c2b785571302236434689dc88d715bc2ab846b13f1084e10982530ec90cfe1a4852e80b70cfc02d40e1860a0382399c7330f16129c254855913ad1cce3d58733095a15645f8433f867e179a3d5cc1b0ab227a23d4c2e5032e067445747a7938e119c4e5423f9a7608fa3d2c975119a24d44e147a3a16a26b23d0c7a10ab215bc44247a1908a155c427412d825e02bc096479f8ade155c505479d8c46418a334c669114630323cdc2b5056e23b23ccd077004e0de23cbc4ad1da51e563ca8c0f08de22623cac47b08c222923c9c4211bd91e4625689388f1f13ac322478d948e0ac457b478b894e12a45ee478994920ac457c478798a631d23c2c4cb0f090dfe32c837e8f0b) (ReplayFast.packedGroup 6 0x1ff43c642938a961e241578275147d084e5918c2b158e2dbc3fd8a6e810f3cc404341118222000a0b8c8b717ad021e00180750cb218ac15790b31a961ccc12740758c4e188c7a5837a80b72b146128a6d014e2db2001c03f1e62016c0b88d4b000618ac20080870a46103430186590c4e104c31a807506fe08b40af82930d7211840388935045208147c4898e810f148c2354003807e016c67d840d000618ec04385eb0b86107c39781af1989021e16585db09c23d9a001cf31007e016c20684bd042619642fd8cfb02e219347e985f1000612cc13d85b107260f1c04386eb0ed619842ac895d150231d43c383188bf7192c334836589ba0d941e344db8c9619a2209c6270576104c31a424789b618ec6698273048d136e206864d0be21cd416544bd881a1dcc0e0863b0a32107c0014171881a19342d284bd046a19dc7d2827b0596136c0b8405b9e6218a4006868d00b6352c235c6590c4e093c1d3c2b3072d093e76985fb0c1a1824795822d1bda2b8202dc03f0c9a19dc12f8f310c521a34006865900b61abc315824f074e346c235424f8c56196431386290c063b4c12782230c1a23fa02dc5a51f4a193433b840704f60f1c02d829b0fd91a368d3856510950d76304835c80b7302c6ef805a8cf30d2486d46598cb2268c2a589a48cb315942ac8b3a8a471854291464b8a9615944f6847b109d10de8db89448803100421b462b8efa152c2b289ba89db108c276400d8f0218540068629a1561d8a305cecd060f0c1c2efc2f5002d15e6197845289cf139c73b456f85e21cda01ec03d052115a62b482b5055e28922b4ca930562289a291c1f70aca148a2abc86113b212ac46745238a463bcc25889428a4712bc256893689b706bc26d4491826e3052235c46b145a1624517446b8b1a165c57144459af2257a21bc2b50f361594463440185720adc4028565148d0a4e1498047041a057a1e9c8d30aca253a1d3ce5111dd0e5e3ff82b10aca23b21bfc8c90aca23fa123c40d0cb63fac560840082e3169412381af072e05c41934293930e159454c422d93162ada0fbc7c1095e1efa0f2d1a70c9630620afca2d0aca25ba084c32f123d026621b879880eb42ec562404795c615944ca403f807e1eb401f804707a6011c0af803f074e044c34f84b90986127403a84910c0602643d58569227e04242ac897513360a4c10682b119950426306806d14aa07fc5854075898a1a7c0894047807e057c03a83a7008e15644ba82b903ca1eac25880990c1a15a40fb81090b4612140a78f8908d5011e0af856903ca00fc0fb83a70922042404c89cf00ea1eac1d38a550c5612c4306806d0c061b7c24286d7008e1e8c76e82bb1615011e30183a700ea1eac52a86590b46011c23d814f1e89011e161806d110a011c14d82dd0a62097c0ea822c83ef057c0f2803f074e1244084806d0c0601d404c87ab227a07dc2ac8975057222543a2853d0f420dfc291899a86ff25d42d1806d0cb60a6c29881d5045a097c16b41f7807e057c89e809903ca1eac03a806d074e180c52a81f7139e225436b87450a7a221432b87a304fb06747ac41e58212168c01f83a703ca12f47e982358d46170c32c862908163c1c13e83270c320dfa0f2c03f074e057c084843903ee18242ac81e500da25d403a8569227e0ae43e941f783ca01b455687650c562ef45d3860d08e63b4a0afc03f074e07dc11a81090d3e130c25f84b9007e057c7a24235807e0e9c0fb84c504690e9e8c7812883ef07dc22284bb0cb2417c084437b8c4e188c5a1435d8c16183456741f78aae00fc2ef835d03ee1e444a2435d8bbe0d7433c436397fe0d8c55c435d8aae15bc01f86031e8a260446c89dd06ba28642bc82eb0c4616641d38de31b360dec50084211f4627e233cc5df0aae15bc01f8f450f3e260446c89dd143215e42cc880e8bbf3ac4222c5570ade00fc222857993020ae446c44458af2183401f84448af3155c2b7803f132515a601f89d10ab22f2a2b1c5b1208514be30686788933128c2548c4e86c729845b087fb16310d761b1835d0aae15bc50c86230a5d12163018f150d8e1d12222c5570ade1e7c50c898111b2188c6da43d3897e08d634f812882bf155c2b7879f143227747c08a00821300fc09440ab894e3b4a04cc9890ab22ab201fc109007e463c089408d866e027c0f8403f807e3c7401f81091e62044c21c83d302be023408482351e622034036803f02263e2421c86970c06202c3a98f41100602643e680aa82bf023408482351e6200fc0898439101a01b430184850ea61d647a086a70dd2057c3068ed3011a1854222857902123cc43e687a701573a8c05544458212044c2b1803e82bf12145578a29156223dc552815f155502360468f1d007d023601f81091e62044c21c808d07a711142b583d2888b2e7c258892e811b0424798803f0c2a044c2b486570932183421c880d00da180c7698753011a3c2c7c4869707ae177c22284c90ad62f445cf8d23176915a62b4856b12ea0ae4466456994b20ae4497408d8c2a044c04685639df20c443f7449982123cc4405415f80e20ae403683f71f9a1a341bd837d05d22aa407b84b50932033c09a815e89231244527858b14ad12462c6859917390f4e46684b113850426084918f07a5120e241893b09462542241c4b1094a2faa084c109007e))))) (q (q (q (ReplayFast.packedGroup 6 0xb3430a906f007e180c2bc84351d561d147d88f2f08cf365c4f0443593f6159462042099e5e0eda0d6c1ad001a08241098445074e11ec00682930c1a0b3431191790826034c30a906f007e10d47548fd10cba1d143a581230dde1a640cc85dd1e5a045c62084c901e23d3a21ac0d3001a3aa430b87450dde10bc21a85fd1da616141db85290cc908260068466835b00340d690930c2a34341098445041211ec1d3c8530aca22e2104c4af059a188c0068ed31e2a1d04209874b01a6065c50a8699023a082467b41ad801a18543e881c90546048c6868213033a385a0adc539001a00fc301835d035a463c66b8a6300123e2425e856b074e07dc31a86d10f3a056c4c689ef12f2029c4ce415b8c061cf43a386350da2199c66a898f02b6267a25ec03f001a0d740d68f890012463c66b9093073a021c53186030c6a3b4c36884bd08c230c45658b7114e2029c59244bd95a631245bc8a75014e2ca20d6c35d035a15ac2ae83a713d6235c31684af19aa11ae7c489f6835b00340d68467842612bc222d087184d06b6006835d073a3e240069093088a06b47694445801a16143ab83b686bb00fc1ae843784ce0fee0f08faa86bb079400682350ad615745048a13091a2644239835c846b079400682930c1a0b3431183991da60b3400682350d750e6609187bb08e6159461341238246319a166c00d18f6159450f4235807e0424006829308262854633848d076e0e6454181e5007e0d0461d8c411d521d143a5874d0dde1c6436e85dd019e08d45c78ff5057b076c133c91f0656005a11ac829105a319c11a819d22c60b1c16684d309a20af413383fa882700342b28589143d0a7e1f083e30c81073e14f85510ad623620d1c1cf0962068a200c1c307a737e405043cb917a156442943a78c4a188c34b8a02873b1a5c62f43978b9a15021bfc67b182211ec453437b95ba11cc565421392ae25820f2c00d007e24cc1098cd70aba07921b1c437236e1e42043c807010d0d7630691a4868b235c25889da864f28ac16d43198b0e277a14fc8dd0ab225920afc15f132d0a4e5728565132d0a0e82284e11bf20a7a0d6c7050aca06b2127c9f708ce2822116c22d0aca283423389fa848f15ac2ae8cc1091908fe0068c76846b319c1418960845b319c2338c408427084c4a384ab183d084e25384af12b106e63e28559188a30b20d6cc2708c231020afc55915d5048e2b28a0c810f2f7c2588946801b00fc006860b010d031e0758307087d021e0208f31001a169c3269075029e32e404385bb0be2463c3158279078e048c109869d055e1962043c00d0c9a010483a803f0822021c13b8823216e031a043cf31007e003402085a7010e0d741f8864d0c7a127483a8cb9029e463c31581230c52084c0dc869d08ce0adc77d84cb07a5021e20883c680eb07c42a0400d801a00fc0438041080e19b418182f3002d003604380411e62057c2dd918f0c56196403a82af02460a84399800d049d057e0438041007e10442018047007e103479887330082463c006862b0cb201d4157824f02471ddc3b5858b1426156463a40e58c12264a023c7f3008d021e020803f010e023c04984110c9a1dd2043c0410b4e00fc7d28086818f169c11f83dc810f021c1e380411e62011c01f80e5018e103427081ad09b60104798862b0cb20abc03a803f1c2a097c206835d1e2a33dc3a681930dba186419382c50dd61884291824f0576162c0d440c79e6218ac1ae864d0e0618a478a874b0e321a3402085a7007e196403a82af1da6031c12f86770be21ddc34583f10ed6451c2c5819d0889031e1578f150e9a1b741628cf70576031a072cf310372193413b85bb1c2a19dc1f88ac30e0618a429181930dc9031e0ce837e808f19342d38345073a17a2020c03f0006182c01f8f310006011c4108040808f10347c48c9319f6302c0918d488083000c798803f00821dc407285df14d501060208f310c56185402382a303921ea470b404780823cc401f80031e5e1da431584011a96180c03a82930cb21cfc306860919fe1ca4116804702be2b5c8258ae08083000c798803f008210347c48c93097633ec123870b1db2302a020c03f1e62000c4108f2f0c5201042338771013206e41e38411037a09ec02cc059018d06e63b3876e808300fc79880031e5e06e431d8d4b00ea196432b83a70c521da434e8ed308763a043068609019e0dfc432804115ad06e6798803f00063cbc3b481b8842718943118c550a96316a0dccf31007e19340dc83c706ba000c7978d4b00ea19647698f79072d06e620881b882e30b5c16c81a705950586290837d061d000e00180878cf200fa02dc6270c46269a001cf31007e000c043840d236a3e240b0817106ba084c33482351e2a1d14364831900b612b48b98ab716be1fec5fc4319964212b458b4235842619a403a8d4b0469084e6a5854b0f2a0d8c18c84ad04250c6603a823586ba0a4a0b8c23502c3135420f84e109be044616585ea810f3cc4043800300ea19347bd8d4b02e2058408841719e62193400181711ef6352c03a854b0f1615942a586590ece26044f682b119a905c6798808702c201d4326831906f6352c0b88293049e18342b4437ba166000a18cd1a100060f1c04781b70795044632c8733049e0ac43b640879e620034088808685273c543a28ed30526) (q (ReplayFast.packedGroup 6 0xfe070800480570e742a8856b130100160158615001a41bc1498005007e424c00a8009074e04fc27d80b0827f084c159813e82472d142a58b3e807f0014006802b002a00fc30a906f1a1a0adc10984bf0246037c0da817303ee4064233812a827f26a42b28b3e8247185400680150056343415b821320de0a4c002909309f60e9c058c44508f63c543a186f903ee10d4079831f075500ae2b5855d134615ac2ae89910c1a1854006906f0056001400a803f055e26e4004884d09f6123423d8f150e861be408489f701e6108472f844c805715ac2ae8015001a02c2002c00d000a0a4c09f8005801a18548378005007e048c0ad81950056048c0ad8565002a003430a8d0d055e26a20cac565002a003410982b31351056e091800d000a005401f8b3f055e0acc5c3802b12c1048e2b5855d000a0054006803f024600ac4dc82af1345048e2b5855d016317fc15989a2810f021c48882b715ed0016006861520de005401f8341001a056c1d38123016210d40ca8565135203cc29e87430d7e120429c860d0c660abc7888005137d065600681230a7a1d0c37c84351f5a005462b8b3f0c2a0abc15882b31a1a2a1410986510c8a141432183ef09d609ba0adc015007e0d042ae856b141221340e780b113ee268c079853d0e861afc29c860d0c660abc78889b9000b0a6416086510c8a132400240b1821200fa002cf150e961c643a186f91df613f422880b1032a0012043c2af0566247200ac15b007e00542a8856b010e10dc4c9415b810e005409fc56b0aba2642043c0150aba04fc043865e827f021c09f81e5007e056c30680150ad6157400680e7237a0edc10481b91da5082604381f702b600542b5855d049d07de006803f0c2a042483741e582b604fc04380150ad61574006803f1e5e0edc78e8f2f0c062fbc36f87451d52073e5048481109906e650484a9237a276a0adc13f079604fc0438015037213ec01f856b0aba056a0dcc0150c0600fc006813f010e082436f87450ad6157463b8579109a3aac4fb415b9e5e0d1209fc087002a003409f8247027e021c00a855d001a056c246856b0aba129c50441ad86560bcc8c0413f827e021c00a856b0aba0034246846108d504fe09f8087002a056c2b5855d001a00fc24684af094212b42ff89ff13b61014337415b810e183400a856b0aba4694509413f810e08fa070c437007d02ae047813e810f00fc21b80150ad6154450c8623007e00340558087141603843db815b02bf2b24073863b1fdd056e00a856b001a00fc2a880ab010e2864311860d045903863068481045a3b4c18284ab1d9a073a055ccd70631021e25e803f010e0c148054087807e02ac04384bf036a037c0b98e6909a2335c7c4918f010a40648b84087802a15ac043805b002a00fc0d084370ad6154400687c9095a04f44ee40ab802a15ac2a8800d0156056c0e78a190f92188c69e87451d523e243e240ab807e00542b580e10c1a02ac2fe862310a2236c4f780d308f63f9a055c03f002a15ac07080ab0341038666b81f681570054043c56b001a3e242374015801a021c149800d0372021c01f801502be02ac070837b15ba335c55e84a909a502ae0dc801503ca0d72043c087035a06e400a800d007e1854091906f059a188c05585850c620edc54184131cf601fc61383991d5217d42108423086a330c62b40ab8c1a3c5c091839901561112015c0df053606cc7fa891f04ce0cbc015803122a9021e0d6860d007e12f478e8437037200340438623045b1ec43bf8ed2835b18340dc8015001a00fc30181ad09b608d40738cff237a317c24183b70dbe1d1478a81090459136e11f81ad837200540f2835d0c0612f40438623001a073c0dc81ad09561b7c3a2860d089f1dfc78a41b99f1200fc00a800d0c2a06e422780df036a12fc0b99019025641bc233c05704cd113e00a81b9001a1854837815b0797039c6a441b9801a424c01f80150372037c0da84bf02e639a426890191d3e335c8c78084837300540068603097a07940ad81b9039e1f940438f15095e188c7a84015802a3c7400a800d007e18541e5844520de0a4c16683a70c1a188c23d844f0246129c29e84671da61614541807f0bea10840848434889f00342278f890869119e1668623001a0a4c30683b70f2e119a227c00d074e11ec1498ea90e861be4306861520de1084079844f063f0c7c48f44d3801a12f48c7861d1da6003430e803f0c0617e4306886715de28c454e85631f050f2e01f8437001a1f940438623001a057c1e5860d08f600fc25e8ed3095a335c24244d186121f8c299448593c21564600439d8f72260a0d6ca0d0ab231aa00ac1ad002a07967ee803e810f003450f8559190100560d684bd001a00fc0f29093002a20f44a3896908f6188c66b80871da5005600681e5212606b425e8485073a1f94257847b01a645e400a8f14873b07940d684bd001a00fc66b839d02120dfa1cec00d010e424c1ce8ed2890b06b425e800d007e230444d83cb0c4612bc66a8109114d07960d684bd001a07943e88485120614bc4b44485835a12f4006848515ba2b2c577886b0c46034c7e744bd801a00fc66b918f14c5005600a8744890b183400687d103ca06b401f8cd7231e12f475484851da61d1461885fd0dde403225ec60d001a121446041ad801a084c0d6800d074e) (ReplayFast.packedGroup 6 0x143c2af81c70432415a16fc50f0eb90afe0898f49220107061df901a815f0a247c680c0806b030414d803500520a6c32d80ae806b030401a829b025e038c00b8575064204a448f83310fd900d60608035025f0a6c32d8073035604ba039c29b05b100d614d80c10cb600d403981ab037a070476d82d71e9a0504165843505be04a42d1905f05520ccc15f84c70712126a16fc0c10536196c16b82730bc20b7c7b344358cb60a6c16b82cb0b7e1514198801680e70a6c060865500e510ae057802887970ee418940c18182434400283ca812b02545e8412f820204ba18ac315082a0b841ad41c78122026c0e344098ca202ba1ddc5a90d25030600280c086bf0ccc20a407380e60b5202fc35f17a900a614880291dd2017c05e8f3c8263071c04d828080e704c4039881e815f02bc81d4037806e00e414840c381824344061436b90be11b453b429f90aa11b44fe42038cba0b3c1b583e10a2904767f6835b07d63f62061c0c3023a402a0fcc0c51f3d06be1f58fec823b0dd41ab40c38cae030c08e847f08ca22a208ec8b308da30f207ed0891f7a0a42061c6570ca2030c08b8f7f01fa3a141708119851610f208bd089005a10f207ed10106b610541dd8b528187194432b829f0186045c73f8e9b07f2130459c8ed5042a396c53f409f813e024c77590688183104c06090d108f1030606090d1023a2edc4988bad1112034c83886f70d3606bc4ea80fd156603cc6c28119051e36ec0fc82031b8a3d346e541af91122edc07f90f7156503f632e80fd0322026c047809d035e0b6c28c867f05010f0607989fc8747310c45d835381e62b9a16ecc1301e62b3208ec11d0182434416e8ec90d2e0f5c1e08353027a061c1c983a3081210ac079856d13f910ae2b68998881337942b683da87af06441eb43db93c60df450343a38b0e22a444888ab07ea0bac3e5837d07450f062b689f285bb15b42a98a1c823b4344462896d189a30d406990710dee1a6c5798a2301e6013c08c40c181820a7408e86c5176e24c45d68bc311122acc0cc907101a635ca08ec29d05ba1b141e0811d053a066c328856d10aa26647df868087833c344a4889d1842066444e8c2118262b344f983f9204504764548c3d129604744fe42dd8d8a288c5ea8c73118a25b46268c35009e06640698d7520e103063628651053e030c16c80c1038e062c32240c38ca20b747318eeb0186175473f429f8c3e231462680ff21ee2bca0cdc56d11bd04961068a72823f12bc2508952812f258c5a0809718b1045e328829f01873cfc06182dc81e3177421086070c26066a029c3c107b610247c4841321a225ac204805307ca230c6438c71033203c45108651023e3fc42b08c7c81e331c46438f2f180e0fdc4b584b122be2bc45108e8108ae1154630832f099213bc64181f309fe05140f38b4b0e2a04dc64e916c80a7434420480531f1231c2029d0d11866104c86888c312d6066423a80d30812194402980f1022e1a6c38e81250c89014e4b5805318c2174c5a544098826434462588c3190e2884204846308d230cc63884bb086a10063288ec90506146c56084008813104c86888c318962bc4079896b085630cc2218f2f180e2bc4309869707ae31842648409026e2d2a221c41321a2230c4b58c4b15e210ac2218c32885703cc06990710d021bdc264869b022e06642158c708887104c8688af1118625ac6388199189603cc2218117019e2d2c4618c710956312c2798ff718c1110e34d871d1eee3cb221ac555190510ae32e864488270a6c1f243ef895e189c1598aba87b70f0486883cb97a6321c2b68a208737428c0ee839b052104761fc8199009e034c8a3900902390f0685c8b908757445c802842a874f12645f4849f17e10e961d284b1094623aa1d2c8e7094a2972129c2530962128c486425396261294485406780ce2d74252891882c7234c25088d081a303440b1825304310e7624a83258706005a0e9c1d311f2128c47d41df86fa04dc10684f68303079c65440cb83ba16b434981df002d019e25884a31235009621190c701ea2f641be8325004a032c0c08066804f06d406f8e6902e640640138576873304dc059435d8c9e05da1a2c289020204b2136d14904da10fa01dc303007500565ba801486830f6c851914904d90cce3f482a92359009e0da80df097e05e40958001027a009a128c4b304a10bd618882f48527065c149432988ee428a18fc0f312f50c6619984528037034400d816286233b3417e81d0860b0abc15a897082df05bc138430183ce382217ac87521b23b32179c4c1015107a625b81e8859b114c1948016859313bc22c42c18c9a38ba0dcc1b911e90a4e490819f12b109be8ab853704db0c4400b41cf839e22b43bc8b7e84cf193c283424f855e110a125c2af060104a60948a3a84930dd47664247896e19ca11fc6031c8908d631388a0845b188c7e5408b8956022a109c2af05910826302903083ef1e548c141ef8946122a0f2c4ad078107662cc83a483a30aa401e41cf923a20e40cf8954837323f40cf8836832b12dc0adc4e5092d04fe14590e681c337646dd8dcb1b8a339412481d103b2092c0f7400d801a402a058c6cd04da005a01fc51b021d00565b48b66801b0bd43668d48800b00148c78015001a00fc01582b11de2003401f801500560ac42a8856b1349))) (q (q (ReplayFast.packedGroup 6 0xc4c03281c105b607f47758f6d06a21d546958d9d1d263a0c6ee8e49015a041c0b240658cb60d5a01cc00305160a6c229829d087610f431c83d505c20b6c77587f50671000e01c800300ca037c844406580ca00e400182911da20b540d9902480cb00e4001829b2112018c28581b7017a017e84282da80734344001803900ca05c41ab4039800602e40278f1d00ca017c01c815508f214b488583150742077407f808d000a01d412d8fa080bf02e4001804f1e3a055423c8065088e03fc02f8fe5006e0c54002808d882a047202fc0030172017c25f906d040617da02fc0030172013c2238065082a023419d835b00bd023605c891f0a860b84046404f9e3a0c4a00ec2c3009e34dc6f38e311b4a007406480d70d0e1a24355867102f60fb470d82cf1cdd02e608b8e9500063b340aa847900ca02e47f280ff03a21fa41af80c3000a047608e88888173045c00180b902e319445bb40b98006045c766815508f205c474a8065017241b402e80ff000a047205cc4150d2a0f8420c80b922a60626147853282e3019400180c322023dd48c785330fd24624147915306bd055614d81b3237d04765db8ab300da33aa08bc06506ad038e08980c3867a0d641b08d3680db2f545d083f717850196032865b21a201b41708e85066e0fac32040c189861314189406d800601b478e869f00ca196c7be831280db019432d80030c76130c25c84c5062601b40ee827707ba0fa48088ae9043101b600184c50cb612fc31d806d0182179c2e0817081830f2c13d85e122463d9a036c0030cb601cc2618065098a03fc23c84bf0972030c14780c11fe601b41ad876120363982060c4bf098a18ec32d82cf0181030e00184c300ca13142ba831280e706cc0394065a1b60192036c06d10ae21bc43d8889110621fc158821a818306dc20b40038006195c08b80c107ca0a3c001843b0182000c0c480c30982038c17e82a881c7436441185bb07c6143456140c18186196c001815509760624060811d037903060718003031205541f280c30cb612ec803829d0cae0ef482f8203022640a4060822504b201041b4821d06d5038e1f281550006352407680c30cb612ec0c4829d20ea053c82f90fb01121b3417080e30cb6417c8038203045e09640208d5114b626142b38a8682ab000c32b83e50312030c32d829d02aa10ec82f863d0d9a0b840e086e1045f17642a2812883830afc0e381f082ab000c1f280c303120a7432d863b07aa044c0aa835b05c207020aac34702a906261f2818901862f94032cf3100c907067ba8e850bcd06f682f8112835721541e08998818706ac061800306ea044a061c3e5053a0d5c00181ab05fa0c2c36680c31a9210541ad8ee51d0a14ea061c005018506ae1f2829d035614cc1ab41af853a0d5a0d5c3e50313000c147843c81870b0c0618052809f013c45883f51115055648f8128825f083409b8da881c70474089405f800a017a070ce6710be29e45198a4314fe29dc27988f281831b6c14f4065a1a204a2027c3f307f2223a001c00300ca142c027865b01823ef403190290122084483240c1853610aa040ce9b181230d48878c7280cb000c0278083009e020403290d10006111c32d80c10e2e04a2060cf4d08f20302032c0810006013c32d90070b360384032829d059e11e434285f10b7216d47a4850d07723a540d74065809e196c16b804f00ca000c32d90070b3608bc49f857f204e17841ad80e281c3013c32d82db0102000c027865b04ee09cc4a6829d0b6e0382071c1131d2a3d7c1d9912681c307c42cd85e708f208448bf80c18642044a057c5b706850206027800301024344223873902510206027812f01c60a6c001859b010206f40d58065061a01d2040c04f05363e3203ac1e306664502027c003009e4344223835680bb3bd4444404f800605548c780359d2a0e847d0825b0a75000e0608075006a000c02e902901fa4224031829d011e09ec05d84790282085c0108d51008223ca001c081006a01d4060865b0006013c2d1831d015e14da027c0c10cb600d403a90d1077e000c112847902260d9c08980c10cb6013c18985a52159013e04080c10cb600d403a90d107120efc0018225042e11e402791010bb2409c31e82df0a7207040c48d5101c225bc18f88408797196c16b4003818201d41c483bf0aea000a1dfcf3103e50e261ee90b710450d9e2f885a506260d4419e40818182196c15f8ac301020b6c001d0d1006a030432d827b0005020603a85750181000e10b84790226000c190835b01020c4c170833b0b4a3a14400408186b63b9419e83510b4a0f242f38cc901010cf674983671a550c862f085e50796013e88083df0a820cf2001c56700062d0463e8a87117608340278d0e857f3d3416d41fd857e432468181fd1c4d0afe71d8d691c41070616f850f038101d601a8fbd051201d20d7d101022502be82f82df0a1e0ee480d4075815e0c8401a80c100ea0afc31d85a303c6044c00981af06b50afe03a803501fe0c8486884790182196c2f885e7057e3d343d9833106b6010455943319d0a0b8486d42bf83c6044c0098e8506b501d606080750bb2178c3af4075815e00d486880c10cb618f416f850f0136406c16b83b90bc246ac23c8075057d0c8605780350182196c13b85bb03b6169c19090fa835f0cdc0d78eea8643) (ReplayFast.packedGroup 6 0x22fc454889d0c220d5628e84210add0d4e0e48a4d12462a8c1a98b64868f0d1c43c435396f609cc0388d40851f28cc1478a7e86a324144a58915049e256a08ecbf5163a2afc1278be280cf0474526892316ca2dec57e806716fa17445c8433d832e0cf21a3ce4d10be224441f852711650b860e48e4d023a0b821a1c35318850cf6482894b1aee245219ccc8718123134548896d0906318c2e88b4c866f0a1c2a48b47171a31b46238aed049e22fa0e7cb89039e0c6a19acc2908ea31a2190c6270c462d2a18fceb90c850c764b18197063731644b18b410d1e2b9a18bc8b3107e0b5469a4315841a084a186c871118a217c43688792362230a143c28717110c2e59c82bb15bd0ade15b82af12290b861708a4c85df0bbc10ec675043a1d6a17ecc6918b2310c45d86fd15cd0be65a688c517262bcc626824f18e50bbe17782ec85af25b45a688c505ae2e4a177c29d05a90bb631a875b0dba05ac52182bb14650b864918b6504e6149216fca4d1486217c51988f322d229e2143c28718d10b5e579916918c502366e4808c831f06443224145828a063c32242d590e20aec436421d843a217a162c07105890b4e2cc859318110b462758d54858b04dc6a242b58c9e160434b83e70c890a7e30d801684eb102c1ff90650422026c110c4f11ed1030606086cc838317142818e8f0afd048e3578123056a3c5476987450e9a0a7c36481c10dba0b0c13a82bb1d464474162819d044223b2167c4e51eae308a161cc670b2629ea091c3c502450afe25a80eb21010ae625a8c2284eb28b42c98ae48383163c13a81c11482447451842b58c12183457086090c1a157457541c1838206740fc429f853e164c2cb8b86853f292c2c78a46853b067c0cb895a851f290c42f824f14ed0a1e45d8ae71682093c6214117822e09cc0cf895a82d334c48b0411d823a293408e816884e721e408b892284db25ac2588c0684b70abc36f86350dae1b4469942438a960e9a02fc06300be2a2a117cc3314e62c9c56680a716e508760cb88f284373b1c8c882b7122908661bf910c840731fc33a8b88835f09946c5414181c62312010c0211522163c543408181020504749418b835e062a0fcc5970b1e29f20e2cb41041a2a1a0e0c58f0b2e23c20c4c189163906f60fb80a50c22403a0d7c2b1056a2bf20d3cc35002231320cdcc350942318a0c5ca43055e29320c4cb65157e299c0538c06824b30cc0928b2682f72e4c1578b4c828f041c0a38c7e80cb0c5c0324171855e37b20b4c2b711e5057609b815c828f163c2ca8c08828305040a38c28823f047c60b84a5129105966198c070f26312a0aac59f1f0a096c2be414785d60bbc5fe414185da0bbc5f0406d9d3601b208ec2b9056a248a08bc199032e2e0a083c5910b1e2ff2071caf301e6313206dc93d163a2afc5f6916916c902ee00b83170175035e461883f115222ac43888bb1122140442f40c992922c9c5398be1182e0b7403881371a7d03166ff8aba818716bc0b4401d803a31cc6268469118903061c6874e812f025c61440bd8c4a189c59940bb80ca005a056c6250c4e2cc2049cc35118a25b46318f0f1699023661a896d18c6468c5a64075986a2bcc06d896c80d330d4631857318fd01961c28f8480c722fc617847518d9018686b88c480bf259c45f8c2f18ba0ae4034405d85e230d2016c02d0b2616442c78a5e805b00b4542859917f500b62ca859714c900a64b68c3518c62d3446285d318e500862c9859718fd00764b68c4d118a2bcc5a68c7309e6318a001c0031f120074014829b00c602ec05e916b00520a6c00e8fbd2112018403180910a1602f402e8211011e02ec02f8141002602fc049802d053a06bc0328fe3230e010c1c88d510042239c472839f11d1017611d82430b420862014c01d081200a400e4051807a076c00b404f962a3b0c48a401d803a0f9201cc1492091007600e803902e20a7400e8039098a07141ab401d80060a6c01c804f003a0a2c16784531a5a00cc8ad909700a205240c78454803b000c01c804f00ea03248c781f920da000c14e829b0072013c16780750192062420a8ecd0086052c046863b02f205cc14391390fc63fcc00e805c811b0a2429a4075809e0b3c01c807501820c4c7c980eb08e101d601c804f00ea0b3c16884bf0a36145406285e507c2106203ac04f053a000c01c8ecd0536010c064808c809f013c01c829b00060a2c22982e11a5a00cc02f8f6d08aa44cc001829b0072013c14584531a5a00cc02f81b705a6069c19a85050141013e14485330072013c01c829b053a3c74056906d008601d2056c0031f1200e420a865b1d123dcc056403980720ccc06b40398512030c07180d700720b44167829b053a000c22385310c76168c2d5851b20ee0a2c03284530086349c0a38021000a24c40cd896c8187038c06b8039018618ec144853081c7035c144853281af00e414e800306ae032613d83c68187080c2f28414815b02b408940b987b62882056d10106aa43e201cc2890071023620a80758626038a01cc0391f12000a01cc039235a194414e8357053600e400185a505b6071c7b6845505f217c2032c3d504d900e6145829b053a000c01c8043126601941e682d3038e3bac7b681c108aa07f4264818b06361ef41088d5112de25f44bb898512ea18347b040658086)) (q (ReplayFast.packedGroup 6 0x674185836c880f46bc2224243938210ec51140838106090c20385a50c9a114433b4243800a1abc08982431382156c5c642438d4a2234226822104c210c4121846504460674302831a88cb31b42a78c688487156c5a34221940e283c50b88df13fa1194302819d0f09020e041913b0d6208820aec6af1c02001444686a500ce399c0ae844d0c0a090c23582610c6a10c436e827c88d7281c46f84a508d5115e226846104c2115c218c915120a10c44b5445784c22234125860708ae1634236822318a211be56f81b918d911b65998b2b1672132c89a445788ae2d2a230ca07141e27f4265846088d7281c51088df13fa26ac2e889e288af115c578446788ae2d2a230ca0713e6237c4cc91c313550aae0f982aa883302f44a9893d129624544b3896b21d20df4307841885571134130824b07fa117c22b80a705560ee222fcab3157e2b5456d8af108b30bac22f849088af31840dc8c8287fb2d1c54f8b33163a2d2c0f3837d00e238e41fe8d5888a7168c326840d0be211466d18fa50d621f82226c4431309112e51089f3133226ac1068607073d07e605e81f917122704526892316ca18140eb866b04c62e4a0fcce67004202f4357815d0c0a18d41bf86670da206741e588df122a423c48241238c6207e423e8122811b318c0468ead18e511164a48915120a181c8c9444394662a2c52188f3037229e221dca0f13e6237c4c289ab1a3a181c2c98222886b057c00243dd94fa0f7476e415f80d61eb2066c15f01990b965108a1d130a26ac68e86b4819b15b488c4015817a2df45b9892316f62bf45c180150c0e0332125cc17159a30bc4f98b27037304dc1254157839235b47218d991c2e20d40ab81b903ce0b92217c4930be5071e0e382da8397072c455440998e21024461442b9906153c51044198a420c3a20bcfc500090d661ac88ba88171554545409d91be15544b3409b8ca2026c04e844a8397072c60b42c5912220fc438886d11560b1442f41cb940e2b6c62e8c3712a6079c07981ca85a70b4c53385911521101609b8df28487101453f40418486010402780e101ae0ef420283ff0a9e32f45a3896715da13cc62e44099696312c578896b09e63182202cc3d16723144638895b0a022fd21ffca0713fa266446f84f313550fe613186b4848739341218bee87eb189431389a087e7164c2c8897684234044108427584ea41942f6821087db0df470943eb8972125a0d7cc7f150e07145c48b41035e2b9a1f0c96318fe2a1c0e28c6917122d04573819d04ca084a18bcadf1eb62b52101c32115e631346438c35032e1084309851f1ec5024e34b811f0642062c3ac86f5062e0c8408f821d0125059e15b892305662bf2043c08702cd036e06d889083532d2c0d488c31aee312a0cdca87067a080a0b5c3d90336128456d8b3307c22df2099c635018a1b7423c885b10e644340b58405032604ca08ecb65023a22421f4cc35074b017418ec6130587108428f873684db0c845518b6516f62df45c8887316e6050e309814284a707048c541d386420c340c5814700ce0ce418e8605043a074c1d28253236209b20fcc1f905850f9e0ce891287c71ab42c487da80eb01d446242dd8c0e326c16e889c87c329e48d88c6087b32c9c5668b7314e630d409281ae87ab2d345488dc918e644c464342098cce08220a0ca910282321c1068dc6878b02f45b580c486d32dcc1b4889c870f167c26280bb0b0201f41c3804a877f24542528b3286c315341b08b8c874f02f411f8b8918f230a457383a718fa37fc308872a86c302f430286350da20f5219ec3c51711025e62c8c43012e132c634419792da2d346e491c118c5025e5c483c5012d024e5c9896d221a23140cb8092862f21e41df8360851f0a3c52642d58c9a380418f421d8d5e0dfc10e875305aa1afc19e42938d5e0c5c1bf82ef05250efe491887901a62dca135c26b09ba46842e185d907b100fe74590ef02c200fc6ff842f0de61bb43918f41074e0efc0c4435d897e0d7466343df8972139406a43dd966e2e0415d8adc87b739344918b6517062dcc1d48b5a87ab15341e543b987722d1a1e6cc47185e300c8968c6c87972d1c4b38c5d099e2bb202ec05d1811059e05e8bfd17122d0463f896318b20f140b386a0878b2d0415d8ae687832e2463e8b4115ce410454341c5838a31f21dfc2f102710e9e1d38ae6877b2ff463e8b4112c6316454385d118850ee64b38c4718ba300c2e88a8a874f31f45a080a7150d0c4e6238c2f08ba31b2040c31302261b4c20a808082bb2ff45a0896315ce31a462c8a8700e205721a3c1c9068d0e7e15b8cbb0ea50e4669384e6809b2ff445d8ae718d22d0463f83f7066a0aec0cf82af00990e26604817b186a01848798c62839f0adc1c48605039d0e2615b83170dbe0a7473e4385817a357c5c4887915462e345b28b7316fa2e0c178851d0c22108c23a873686ff062c3ad82ed1b910dae303835b11390da65668c13164e093c6104367953e2b9c5198adb20962bc201fc0bd182e304c6178c2906ce43a43688208807312fc327803f0a2a4004270803882c302f45268aa3171a2d945b98afd002a2df45c886110c0e05821b3cacd186629cc0538b2686c32dec8268b7286bf0bb40b5860714e50d6e3038c1718660b745f0837d193104e609c86530a3a320a1acc86d1122) (ReplayFast.packedGroup 6 0xc3fc841115863b2c32341eb86520d020e6cae7037b153c576400b8c4e02c411f81bd0396002c2a783128017189c05881cb039a153c4b3800b188d07365f08c211292087c5b941cb943a27f44f9847106aa278a0deca1718f212340e68b88834734a4614415d81c241ba0a8c47f15a9025e04b841304a9053605e823f0cfa24545998b2b16822ce45938b4d099611742c78151078a2a6c0a6910882af02c46148a1712c631e46218ae71176079c83883430dda1afc14c4105971a04141e5415585760db209fc24b16e504c62a78b408233030400380e183ba111a020c0910162399c02080e1016204dc08c80d716f5046609b8605084a132c78286cf0a3a0aec5c640918162024450340f198b2285c4b18c7915ce06e45c44035806a2ce2045c0a920dd020e37f8fac8093254c455887d01162fb2017c605017a001c017803501062b5456d8aa3120a10942658137009216542c78abf05e62bca041c03502ce02c405e80410122020c070c9231296259c2128209211d020e0588167006a0104302813701ae2e340418b7a81af0674126409f833a09ca048c605143a27f446f80838a3a1442020cc5d12a62df450381e70576067414a403597063144507846f12b500be5a3854f1355001e01a802f0006194406b804101e2024400380830826027a058c0b115aa183c57640b18c22184c623409f8cfa085c0f9810f04aa10240fa80e103ae027c86c877b12023cda04fce211c4a08345a381e7153d001e00184b71e2642041da8007075e0dba048c6510cae41d45a980b1027e04c41238091011e027a078c1551d3a001c1d683b306dd010606b802f006a020c0ab804108260c8410b8e4d0d5207cc07f810f06b203c417e83ff02721c9437a840681e3283c4f1898513fa27cc46f8a17033207aa020c041005e030e00184b5060e10fc14583e48083035c01a802f0ca2055c07880c30826043c02040f1805e0f9400183070231027e328809f01e1035e01a80d71d6241ba06bc02f07ca1a5c041815708d600d40d180bd0d5200bc001800d047e07cc145829b01fe035c0e590e907fe04e40ae81bd0e3d05760d186a9009e08fc09c841903ae1c9439386f50d72414c1a8408382ae0012017c035005e055c002815d0106091c058805b047e3c3422b4083806a00bc0ae808320dd05760178eb104dd00be01a824302ae00146a58e4d04de0574213802f0906016a017c005096a420427c828b01ce00ba0aec26f048600d40ae426f806a41ba121c0350d2e055c00281a308d6114c094854f001a0d8c1dc4157806a0306700906e806b00d4060810d85120f92078c5cf09e217ca060c03500060d2429940bb941e278c4d588df01170fdc04540358d5e00d48d681d505120a340f0813d0176001467382430c9a1a7c25b8274806b07cc08680f103aa0a246b180350182193434f826f098e055c3c7810082af0a3414486790da604b40ab426f8b46193465c88211a860aa41ba82e70662405c32040c1800a0304121c3f905c900d601a80f1821a111c2ba826f00b6001412180cf052603c2121c2910556090c151426f8182168c13740c185560dd407b828b01810aae0028e4d08d60c2c229410d8d2e0ad4146810d05520aac25d9148821b16742c0810d08990ad615a869707e60aaa15ac59d056a3f8a1f9c3750a650d4e5078a1d135627f44f988df1442281c29084210b050d4653981250e362f820d3ca8d111a03140d38555185d0d1e6258c7108ba30ca185c04f067215541dc42d98b3a0012098c65119a604c416c42e1971211ec4e0429d84c2088a078c00506422e0c5518b8d16f62dcc0788b9082db00141908a730c0e05b2149cf0d07b210c4303830a84cb0fcc4c1859913c100be14781c901fe1abc067802f023a0d1c1a98351053a01c46a640c184fe039c060800506422a3417c828f0872033c01782e11c9a0a4c1328cac88a700145788b9108ce25aa226c33f1ffd0aae002818706423a2c357864f00ce11ac226824b0c0e106424883390b46114c6a182aa89231d4c7a085550795092e12589488887110c52642df94962904544908f1461036e01780cf0d2e09fc00283211d161abc06d8067067211ac16f82691ac232b41de84a304390ffe2a78a8a85fb31e46218ae7117607140f380f31b79095617e8c59168204dc4b141f590aa399c1ff8a0e838f09540e381f4891b31a44b1819d1711120e11f84578782115c23d413983ae120c09c43bd92a601c45f641a3809e068c1de448ba006412a0b1c163094a12bc4f344838a9e0d3223cc14116990ee602783b888d7013c2354457800a0c84352843108f205b213ac8930da607cc22b8274827704ec56d4457800a115c7218aa303ce2e321fcc3f9186a181c1ea43f9890629345c68afd07f22e42241ca8d1e1a09fc1348445090332b4185447f88ba2b7a23ec5590fad09d613a8005064228844e08a1d13fa26644c289ab13e6148430780a70c0e37fc7b1446b88d62612172c2e5144511ee2a78b8c88f30984232822308ef153c5a3416d8d5e28cc52188f3149a05b453f44718a2e283c4fe845d13e51146491843191e60984218444b84c2362a02dc00500b628844e089851e1a163422544078a9e0f32121c29b000a2a347268cff07b2090c303843b0616101a21dc005171a15545c9430b800a0c84546837f0d22)))) (q (q (q (ReplayFast.packedGroup 6 0x4564d58b4d0ac22d02077c64f0002051400580071d923acc1c9800d231e08fc0178187010e31f44b18c5917fa002409b837d07ae22ec1a18dac801b002c0f5800d06ad034e4e08399140d01662178eec805f002c0008005001f16842e2857f04b2462a005c0011e620164005800f0826043c005802f001e04640278a8d1e1a000402c807501920c84328831f002215840c7847880233c346148963188622ec0698010819308fc1908a21133227f44f98a170147147c79c4089941e27f446f8091140d01d621b8002801f01640518119005e0024328831f07ae0514044800f0016191426480750ac230a44b18ae718861a0445d4089930a28844d588df035604bc503400f8002016400180a3023219440a2800907ae3b24005800f07f63dfc04480ef0b9a19140f884e1058a028406481c305b62f6c7f98463022a32d44a540a389b2411204ad17f0a7609642bd40678b8a190a02cc0011e62002c000805900ce00bc02d809505262e4a04ac05b151a0c8478686af02da0f6414982630c0e248c57e8b7b17222e0c31a820d0842117435c86d1055a08a40a983ee8127083472c4091899608d2033c2530009016600580010d2e019c3278253063e001413f814502ae024c002864f063e0514051811f151a0c841ec8607012a135c2e685b1000a193c18f814501462a341908ec904c602441bf86630c8a064c1f884e1209e026402c80a0812709fc12980050c9e0c7c0a281570126028e5488b4d12da321c5c98c63041a04dc1308df4812700141ec860702ae047c5468321012602565268a33148609a415d821a812700141ec860702ae047c546832104fe1abc1318091088a122439f87530ada1b5c35b8f41012a2acc58880a3044d02464918afd172205445be406784a6001454683d90c0e024a005c0011e620464017800b00ce000c32886571fba024412a8e67003300742b0801910a9019e005802f0232019c67f827f0546072417c828f061a036c13181171c1d036e5078999135627f412789c080cf002c0178119151a0c840278e6701b606fc03383e10c0a1d4c7a08561032d019e54680db037e039c13f8321009e10e4033833904d23fc4733841500da32c43a9856d1e162c445dd8bc312623a5c5db41bf81ce0c8423589c1087246f4110811281b7399c13f8a8d0642013c15181c905f20a3c186801904c632b470782ef04e5006650789fd08d207d2005c0010976002c000802f0c9e12ec764811901b6074c07382670202110400c81bf07a5074e34b81d3030b3cbc1ab40db89ae000425d864f1d92173406d80e704ce11040808019037e028206dc119005e193c18f8697028a055c13f82a307ae061466b80db1d2106160f681850ada2aca0c2c1ed061a2a34190804f030a07f415d8269195a3b1c2b68439046507f65268b9104c639520f6c04f06720b5c0678ce6830b2cac5a68afd077e03cc64b821c82af09fc4c28a211356237c68e8a0702a3083409b8df4827717147bf4119805e0012048ccb91fee0afc2d780ed064900be12980008017100400140078b8a135a000c007023200bc00580030ca200040548277093a024409d821f0642054408781ed02ae19dc058842b0a3e153c6238c2f069a06120f6c0b1064208fc50b83531e3e072a0a8c007001610a4000413b85363d92048c2770b4e000c0ee84e90f7a0f0c29b40418a3e14845084001a0de002c0018001000d002e0178119000e0014048864d015212740f6824700162b3456a8a9f15be2414551815100823c7c09d4041800a2b3456a842102a20c840b381fd157e37b4573400b800e046401780910c9a02a424e81ed048e0014190816700163c7c09f803508a6092c04b85890082181c0b3891516562bf422e846c8497001c08c802f012219340f680a9093a091c065800b800a059c0fe813100160aec23d833c826304c45a341fd8b4e0774138800103e60d2c36981fd04f23ebc29a4247800a059c5108a1d133227f44f989c10842181c2308f1f1542162c4f141ed800a02c41908eb304a204fc6fe86070412114c12380f1037a147c30380b102ce06e423b81ed0e422e3436583ca848f00140588dfd027e181c10484530b4e0c840ee8395000207cc1238a9f08be2412123c1b9048e07b44b38c4718ba11645e741ed8c0e14840f687210d821c1c8478b7d09da248a123cb4716562ccc58881e706fa0bac1918e470676392a0dccb1d127a300c5b281b917d908260028321144228744cc89ab11be27045038521026e180436880b2812304640178007012241bc00281671e1a007c19085ab03ba032c8af8105159a2b7c4828af315462afc0a88607033a4142082c00522be3c341908167048604143038c2f0aaa30d2082c6df0ea61b5c7a08d330875007e0588321144228744fe89f3144614842108607003d02460178119000e193c7598697000a457c0c380b10642059c09f8dfd0c0e024422981050a42059c3908555041104160b38c03020a3212104c6cb032d053e151839a812300145108a1d15422662017c119000e07ac10f82470c9a02a42d39075029e12d40178657041209542d88169012211dc215854f0a3e259c6238c03091e3172048ca0f012226aa017c007048e02a425a85a7029e087c0f5802f01e303c45a04247800e07ac8374243968e15545a6421f82320012104c5a70ca2) (ReplayFast.packedGroup 6 0x8e4631400980220024006808d172500360088ea7001200040068089000a0c841f18dc912da31fc3028d351f1231ca006c0111d4e0024000800f000a0c848af8dc915e62d344b6800d18e634d406b8607026a04dc61a917718c5003e2e2801d0a76003c2a340118122004406d808701220044000800901120f8c1908167001a00540c2823f1e1a18d436880971332034c0f480b2810f0044048808701b72704066c5611711025e134844502aa158457340878002002404880111f1202241678167010e1814246831a810f059c1908107002a025c7268561010d025e083899911be285c50782bb0489004604880111382025c66b80b78ada2d6a04bc091012e00445c885870642059c0048001001a02dc08483da816f00340488011012e002400083752146270405b80c384c62932008c091012e0044061800d0872032c14940c38022024404b8009000200348c78269016f09fc726915f0642059c10b8109082a01b472b8cb10dbe18d43ac87310da21ba42b685d703122f4c4988a5b178615c40ec40a386423b1c30383d880230244051800d01960042051c097012228842c388df064200240b3800113c612c40068011141e04240ee91bb13aa0dd41d489f2812f02240044091801202360028089a31600762e28259232a0702007cecf09ca0362004c001001e059c0048dc9190a2bcc5118b9303ce18447c4869105290026004801d019641ba00ec00f003a00be5c68555138100760078009000200bc83785ab03ba00747c481eb020a0062017c00f02ce00240008a1d133226ac46f89e3057612c42c8906f0b56077400e8f891442283c29085b30a5606741058241047a02dc12f86b3050a204c12b8ca6803b0384004400f801205740024009800200247c48005001e2a445798b4d14462e4c3488c8704c20c52007c00100123e24002801100b200040048f89000a004413f8269052610c40078d8d05720a8c733848080331554576400f801200140008f891c9a0044134827f052610c415c8481006a0a8c06681f880131abc0068009001e37246428af3169a288c5c986910999003e004800d0022016400680090022000400e811b0886098c7338019001e00bc222400f801a00240088001003a046c2218263017a399c00c8d8d001e073a00ec009001a004400e80598aaa2e3200ec00d0012004413480010032393400e8445059e00be01a813f017a0674303837e803b003400480010572003c0fc803480330b4c2c9811b0885004613f8985141e26644d588df1a3a27042c982bb0956067465788128013003435780010c06002400c801d023602b402c802f0e7a004433e4059801a002400c80590fbe1abc0448aeb14620dec4818add0c12098469740898c1a113c3a1874d0d7e1b7416f83dd1dba3d6415d83e680b30024000801d023602b40068f2f001e048c089401d801a002400c86030d5e17bc00e802f0db21cf43138b3714822bec13e8912805f180c361855905be31ac5a28965053a2e2a00ec0090015006630186af137e26a4506899711ba189c15d8d3500320992004c56b00020b3c006800902c600442ab401982be41ba008cf2f001e04a2004c6af001a00ac2c980090c4e180c39e874720de003c3bf85511d52264a007c3751d2900367c48000801700ac2cc8484801315444d2400180023cc4005802f0012463c08a82b311be25b42b08962801300bc00480191e1a00340058001001e19448c78f1f028e014c19080c9003a004435e8c7f15e60fa462640118ac2051c0d184130021007600e8c7c80a716842e2805902f9003e017800900323c340058001011208fc007832107c6032400a86350dba014c5c98dc90d220b1a029c321047e3c34077805316e62e2455180a316f5014e11f8f0d04d2111411180528113463c0054053941e2b7c5c18c210c0e055200cc00d005e0064061816680330034061802f001607ac000800f07c60c84006800900321814029896d18e62e4c6e48d3480a7002c0178009001a00642b08cff0093036c42a401983d633fc14340159356245459c917d169a2d0457e819d1ae10036004802f0016003400c80150566237c4b6918f0ac2025a00ac001001600bc004800d003237f47338015231e08fc04b813b07c60324024851f0ac2318c579896d189a31cc3098582809325ac6258c61012231c200ec34702c90056005802f0012003400c8dfd017a399c046918f047e025c2c78753002a02247858269088a045c0aa8137062d00668c7814c801b00240178e67001600040f5800f07c6003431782b702ce194432b8eb500a6007400c82b30092256c4a5893d206e20fa00cc91516562ce45998871163a0df4816400d805e0004005800f03d60f8c0048e67022a003408c86570031046630280bd1cce18d436881970ac2034e4cc80d311bd01260248c5081df03bc5c84117940e055456d40ef92d628840aa8af0801b0954634896315ce316432b813701ae2e22004c697001600348c7802f022e04640b3811500120acc07782190ac2237a08cc117001a0004005864f1d66001c8c7823f005e04540778119001208642b089fd13e6118c42a41199bfa080c2b08a2111be281c38789e2822f0004005864f1d66001c006918f005e0c8408a80ef022e1584631896d186a321c60481371bf5045e510899913fa27cc503814313c5)) (q (ReplayFast.packedGroup 6 0x24007800d000244ac2d782a300a200b648f832b06ad0036000800f0052002400282a3001a074418c918f002100360008009000a003c014915f111a193c25f912b1d923e241eb90d507260f64186800d06b6033c074818b21de1b7c06286d7043221cc01c819306bd00a615182f501d6130c0288fd7123d003e83780010012001444682a30622463c0b583d9151a0c34303800f027a07441dd81d505ca10ec1bf819f011a31ca007c00900020a8c1888005231e0f64303830d151a05ac0f9888d010e003c7c482171a1210ec05a837f033e036a007c2a3231e00041888009000a003c008c10f0021003e00082a306220024002918f151a021c895800d019e03a40028a8d02c20f64303818b02d622341bf81a7032600e2006c0011e0607841ae40099c020224837800100120034151859d231e003c2268580801b0a8c17a8f8901d63b3426180510b4201147eb82e30c7a116c31f857c8013380404480011e3a0024087800d05f200448c783368023012417c82a304fe0a3c1318e62801f038403281d0801b41bc2ce833f0f590026000912b0b3a41ba000c0010012003400882cf001d00468d083c70536023c1a7400f80123cc40048001001a0d9401480051cce059c446800f1b1a04fc303802d08a6004444980f10b12013c4a98967120a108c550404f9cce059c23b81bd0b12181c8b687530d823d0401a8423026e2a840598b8c806b2df48478c5c802300a4000800d001e363400483650c9a00440658128805b181c0028a1d1332281c308842304110046002813f0c0e00d47338167111a016c2298443009e1634008802d15463bbc0ce8782805b181c7dc820d0b1a399c0b3839f22a208b2008c58d0c0e2bf40ce8da0801f002400083650052001401a8e6702ce2234326814523420e4c008813f098e181c05482d500b63a2c2298443009e00b400780f11dce04e2007c0050886114c74581670b46097404c800f041a014c5768abf15b614841be87e680a706e40388d471aa604dc029402d88863efc7dc802c809f0014228402d805a181c0278aa31dde1a0a027c20d0372013c5be819d04c2084a027c13703dd00b658e8b331f022c42008c001001a039c21e800906ca00a4002837501e205a40088307022500460028e6702ce0d82006c0090c9a000445b80091e6200b400180090c9a00041e3827b0cee00240168001078e09ec001841100d60034274823f0c9a3e240e391a10726131c0548d4b012e027402780870022035c28e83ff0272075c38f87270e221ae404f8091127a412c4b54091911a0d4404884231b85027e63083bd04550276004802d00020f1c13d8003082201ac0024097800a0272035c59b015d00b60068009000200a4446800502ce047c09f8f89039200d40168011012e053c0f980f100d6254c482896b084618442c4906a80d70724151806b013e0c040484097800a047c151864d028a0b5402d809708a100b615181f3005902d658e8b4713562a7c5998b4b03ce0df472040299c020022006c0010572002479880090c9a00040a281f30052000c0068f2f1c0234240bf80b5000a027405d88df12ce153c4b140bb8176073405d80ed01de299c5478a8b01a629e2077c42b041a153c6018c5d026e411a076cbfd18f2316463e81c503ce0df471940db95be31b45fa8c5118e229fc0f3837d041a38ca05dc0b9140e288405d8984813b2c745a389ab153e24545998b4b1682027452140d383ce0df420240bb826e142205ac3c704f619340549057016a0b6a04ec07106fa079c0eb8d591ac6387a014c0090c9a41d401440978392027c6f58e0d194204dc1538c61205e29e2016cafd168e26ac54f8915033a0c02014c0011f12072415181f3001219340a28e01000a22346848167006a00b48c780f10c0a05a404b817f0052254c46f8967120a248c49e8023a11e1b0c011409795fa2c7448a8b33169606741f6402d800a00d40b3888d054619340a282d51d16003c014845111bd00a60e4809f1bd638346508137054e34d45be400f800a2bf452189ab122a09841fe40098012104c0008009000600b41978f89001e335c79781950a7e0014014811501ae158446f806b812e27ca02fc6510a09014e0f38c5c805b002420980090ca2000400788b71f12000c797906f120e00b40ee8005111a00a4546809d00a6017c2aa806b012f283c42a8475012d02460488ade812f283c42a8a0703323c3a035c55513e5014e5a38555135500b6004800300d6003e00480030002003c04b80d3047e3e24209802d00a6330c014811501ae15844f98a0f10aa11d405d40d781ae258a05dc0bb10a9035e6348c591852174c45d40538012000c0008097065e14fc002402d8ca216141db802d0c7a014c26340d38002002404b80030cae15e204bc00f20dd024656d85d310d9004662e88bf185e259c2e98c6c801f0024328800300023e2408481f3001a003c45b817f098e051431e90d50b0a00440438091190a321c6318a9115e62d344b681e7026e37ba048c087009e39341218555013a300c62e8c8303be2a2a046c55518d9021e1908a1d133226ac51089f3140e02e44c286110a42181c00ac423061d004600080091f120034002800f8ca2167414b863c801b000c32b8ff101da0b32004c00900223a9c000809115e62d344b68b931f1231cc06b8135026e) (ReplayFast.packedGroup 6 0x260048004801719e40014009801200040038f1d17ae463c700800d001e002c01080230056189c158855903422baa011c4130fa100862b5800c801f003470085590ad62d12006cbd71c0209940068627001e282c4c089ed132611cc243400f801a38041328bd70c121f1c2a88627141a260c23981fe801b38044d2855113510026000800705b2442a003c001000e1934859800d001202a42d38e2f093a00840028f3105c2010c446823f001e04c415780250046300c55f86df0d82423a011c2af0046153c5768c8304b607540f24023855e2b3460b8023185d009615791970089003e05e823f143a26644d589e313e6281c50b851d0c220abc21190348013001c7988001000e42cc0108005001239ac0c5800d001e2e345be8afd16ca2e245268b9106fa0092007ce6b031600a4007860516822b9c0e2844b150d003e0c58e8b111a0f0436f873f0ea61b043948f41007e06241b38477014e003a014ce6b143a26ac4f18a17130a02e451080258c0a32fa004c001000e003400491b5025100867008006801b463c00080070d3e130c79890b31c0200144468e8b001a2e345be8afd15462d945b98a4d17220076290842306fa1844303830e801b001c2d18001216619348958e011a86002479880050d3e130c7458087093a040c0a582d5003a062c745888d0dbe1d4c3608f41007e08bc0c4800d001e029c1068aed22862b6a00ec607182e2f84619812506fa32aa007ca8b211e28ca006c88d0ea63c2c39e86f1148600946d040078002002406f800f098a10cc0078001001200340178007017a00840c5801d047e00a45b583c10ea63d041178031006b15841ea4031933226ac4e08985014e288200ec0df21cd003e0008009001e00340178007006a00c4026801d008203345c94041847e39ac0a3804118122d340bd8dc9186a31fc64381e5040a4642020c14700820abc08a4041847e39ac05e8040803b168400e404d847e02f451189ab1382278c4f98a0f142e0abc1788751011202e2020c2690ac20cf47634035800e0004004800d005e39ac018823f00520f0484a8007001a02f40008009001e00bc735818b028e00c411f873f0e5200a43a98f4103120d9c11787590dea3c2c36f86d70206052c01a837f004a0aec36a83d4806b26644d58985014e0224510403180023c5c004402f81be193c25f81b502ee05ca006c007001a335c0178b93016e2702017c0010012001c78e800d19ae04f406f80cb098a00a45468b6b017a0f64303837f0326060c0b9850b031a04aa014c089001d0036000800f1e3a001c004800d1cd600a45c989c117062dcc303918f16ca0fdc2c88b7d017a062c52686df0ea6098c3988f0b0bae15b42d8810b16b63e0c5c8905d16f500a68c78028803b171400e817d1d9e151a014c00703160b4c0008009001a39ac78e80bd0052288c6e48c351522181c7164029800e062c16980010012003c0068e6b1e3a02f4081814b006209a42b6810b07b2028c30387530eb20dfc7858f410dea062401282bb086e2aca012c60716722ccc5a584231d7a13d4012400fa0de003c00380bd027a10e45b5802f0872032c014400fa0de001c007802f805e2e4a007c00f231e001c0138e6b017a00a601a80310aaa00a201fc04d169500a65a38aed185e00a4545403595e6288c6e48c8515223b7478d8c90806326644d589f3130a00a615d86070ce9009e78e8000801f0004004800d897e3e240134007800a02248378435000a042c83787b500020014070827f000e09245eb81f3001a003c01880290c4a189c0568a39136a2cb40c08a96806315ac3ee40298c0615ac36f86c10dae0b7c2ac8edd168a0aec575400f860a0fd430186df0e8a1dfc78a8ea901c90036132800b88fa002a003c005000244ac2ce800720dd00260068f3100120004002800d216600a402180310546003c44681f3070a00fc8d08393016a0104157823f21de1b7c39e86c10de201140de908f00c6423c01a8c2f069a03d2026caf1211e320a022cae7211e31e2021cd3122c90106157823f21de28744cc89e313e6281c51080410c22108c7c8403f870a43bc4468369009204c4087811d050e37f40b840399d1608fc087828f08ca3fa41ac40318002003489580391e6200c201cc64d04d500c6018800900020014151800d001e42cc014804505420e9c745808703e61dec10b83ff19f604e40eb83930e3e388c05a86bf041a06a2018c00900020014151800d001e42cc01482a1074e3a2c043803d03aa00c4067803f0a9e07da018c4bf06ba00c4025402980020a8c006800f2166002400285a30d3e44ac79881f30cf2010c07e8029174607740b740298546347c7218e8b0402021a007c2c105e90036004888d000200140078029001a1314016823f00722dac029807f009a012a029c3e3061a0f040299095033e0dfa029c05318e5013e002804e809b0a34068403980020024002800f001a00b401482a30c9e44ac7598f89063e44dc01c805b172500e6002816b07b20f8c446818b047e04cc1bf80cf03263c0c83d81e2805b000401482a3027a074417d831921460042006c001001e00a40048005111a0a8c8af90ef001a08fc01c802d00a2085c13f819b0712013402dcafd03fa2702026c04d047e457c186837f033e014e2b08a0e809f012417c8561050d01161368b888073))) (q (q (ReplayFast.packedGroup 6 0x66000800b003a00540118019000d008e000800b003a463c00a401d8ca201ca00ac009002a008400e80231e6200140128d5f047e0f040c583211d160b8409887590ea606f437a86bf211e0f32012cd5f064211c40124023800a357c11f83c103163a2c064803521d900760048015000a00846af818b1d16001c000800b01be069408084b90d3e09fc10b8e9f003a007c21b86d300462e4c5488dc904c2028a011c41500da39bc13480c2803f09fc5108471130a26ac68e8092803b09fc0028d5f03163a2c06f801f003a07840428179032600140c5832107b2181c1ea82ed00b100860008f170015007606f8e3503e6089409387ea802b0054000800709720374129906e802b009c2ce8001000e12e400580df034a040474f800f225e14ec14f82a91ffe0c247f1400f8b92171c050400b800e00040058013003a002c009800f0002001c25c80210006031c004810f00460c846af80a9004a194400a80ff1efe172c018802b0ac20e8c014402b990e31fc57983a5189900a62b088bb18d22ff41fb8de72056106c6e581b7017e081403b8e991c0900964cc89e3142e27f44f98a2105e20c72011c00b00260012010c0090002001c0058013001e12e4054804e803312e40454015801e000400384b90116002a009c001000e12e42d090a71dda0a8c028801301aa18fc14f400fa31e002e00380010016003c27280d90039003e00580070002003c00a80270d2e043c00c82a3000a0da4143811d051e012417881d71cf238a43bd8cce803312e400186510c7a02ac02f85af0e1216f42138110802b094c005400f800e002c007869700ea0052007c00b000a171404a400b8002001c004800f00060084005802500320c8400e80231abe043c1ac8041039a02c40148c79069a311c1618c2e8053153c0f38521047e30a4621834308423782012c00b0042003c00080070006002450789991356278c50e8a170c22189c2548019003a072c011c0eb060e03da00cc0c10017008400786510002001c25c863d015600240058f1d0b3a357c00e80fb021e0b7401182430032009464188bf190a311c0798a8b041a098c6e582151b8d00962aa81e7118a038c0a082591b89008e4cc89ab13e6261450e89fd14420ac4210805480430004003802103f60012010d06f0002003c00386510972105a00ed11709ca0e42007c0090002001c25c82a305ea003c6af801520de193480388b70642012401c82e0802b000415182f5000e12e434f815b0021003e00082a3000e12e400280dd20de00362ce81d1071a1602004c697000f0004003865100e6002405e80070ca2000c000800d216613145bb8ec11d3a2a34007801500462dac11f80211bfa0454012909b0086147c00e8561118a31cc579802b1899009645d8c6915ce31645438c430562353c7d6402180be00841649044804319442248078803b2614158820d1f7208b200ac05f004a3b242708020801f00040038651001a42cc5bb906e801b00a47988001000e003400a8009003a463c00780bd0ca20454018803f008601144f185611811011684d84231cd60bc41be804500c21f3c6fd86f30e521b8c1528dec808b0bc42b08a0f10aa11d4373873a808728842b08c86807f00c445d8c6918b22ff463e8c7f066a0fdc211837d1f7e3402018c9f31852158461a402b8c26020a014c001000e00548c7800320de16ec2088403008d0076003865100ce00548c780c0802b00240068e6b000e00040148031003a00544c28a6714e629e45478859150e108c1be82f1085a15842a786ed15222a2c7858512802b00740188001000e0034014800900563cc474580bd010e04c40208043002a300c2a78bfc802b08fc1be803f15ce31e461485210c220052021d09d18b101062158c7c807f122c09c402b8ca200ac08a803f190e018463f805d03ae01a201fc2b1047e158462c8bfd185231f42118fbf1d79007600480310002001c00680290006002c21b8e8b010e007400cc01915e500767458087003a102c548401d817a00fc6438c35190a30245a6801d18c500fe2aa8263168e31746418c03185e018c158820d0c0e378c75b82e91f2d00c670080070ca200c4033906e8063001c0018e9505ee08441c7402b9cd602f44d589e313e6283c42a8a07130a285c23a8423056237b2014c0eb0986012c014808f02921c4a014d0331d9900360038003000200a4006805f1d920a0c1b984e109a9003600380012216168415081bb001900a6003800109f6000c7c484bf0376002401284c900522a7c55f8acd15b628cc56a80a5056200ac578820d06fa348c465870d019e1b440b98135055900ae0008007221616742cd802a805300040038003004a138426f8029083e0b2c6ed40298002002400381bb097e000c7c484fb004a13240148191221602f401885af1fbe0dac21b8dfd21de02c401f8041008601142908f9506fa15546044045988e1bec45f404391861bec625404198c6155462e403f982e30d46178be110c630ca018c001000e442c2ce802b827641ba014c9f310aa281c37d89fc804b06ec32884d50506103c20683270bee191c2e482808013001c32880010012131474e8004804700040038fc9000500860a482fe8013001c004865100ce0012007c60b000500260048e01000900260048c76801b026c0ba82370bed0026004810b0009) (ReplayFast.packedGroup 4 0x694001800b202a040400d81db002e0a240d6812c8007037c00181b3035a41ec00b400b80160004003800d001242cc0028013042e005401780f9003e08fc00283d9006a06ba00ac001000e003406f81a50012335c1a24013800200248598007001a00448d6835701be06b400b807d00ae00ea006c011000200248598007097200340ac801305460014028802d035a0d5a006c00d021a00040038011001a000c00481ad00be00f41458003002e0b4483d807d06060dc40db83c907020282008c001001242cc83783330011003e0008009216646b4837400d8016000400490b3000e001478e86970021002e0048001000e01bc328800b0546037c1c3400b80de2ec4032800d007a078c1188037079d002600080070012445c272800b01b2081a005c009000e000488b8207000e000400484e50016445c06f81a509720e3400a83df0fc606c40078648802b001c000800909ca002c45b864d222e3e2406f84b91c6a005c1d5845500ae3db40bc803307620de2004c0010016007400384b9002a02a4010802300320014004808120de0af4000800b003a001c25c8015015200840118019001241bc002808101be247c3a4832b065a005c03d837704763d341cb40198002001c005801d002a037c25c85a1003205f42e2838b232a0a7c107807b06ed)) (q (ReplayFast.packedGroup 2 0x1c00184e50012445c1c184e3216612e47c488b70c6e0014006839d074241ec03e81b107a2330c20e400d81be38d400b907b02421152002c0070012000c08d80050002445c1c190b3097207cc00781d512020e7414481db04fe341c172400b800e000400184e507d5000e00080092166001c008800d01be) (ReplayFast.packedGroup 0 0x42e4003800309ca4114000800b01be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27164 : (runProg 6 (evenMask 217) (s27164,get4 s27164 0) p27164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h52 h64 h69 h84 h89 h90 h94 h95 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s27164 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z980 52),(R Z5167 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2061,Z5744,Z2061,Z2061⟩,⟨(R u57 (R Z2948 u25 25) 57),Z7398,(R u57 (R Z2948 u25 25) 57),(R u57 (R Z2948 u25 25) 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4841,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1231 u84 84),Z5298,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2261,Z5863,Z2261,Z2261⟩,⟨Z3388,(R Z7769 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R (R Z545 u73 73) u91 91),(R Z4962 u91 91),(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨Z1750,(R Z5522 u93 93),Z1750,Z1750⟩,⟨(R Z2480 u64 64),Z6799,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3732⟩,⟨⟨(R u7 Z720 7),(R Z5068 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1899,Z5635,Z1899,Z1899⟩,⟨(R (R Z2770 u113 113) u125 125),Z7042,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1080,(R Z5188 u84 84),Z1080,Z1080⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7497 u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4869,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1439,(R Z5439 u91 91),Z1439,Z1439⟩,⟨(R u62 Z2354 62),(R Z6309 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3451⟩,⟨⟨Z578,Z4988,Z578,Z578⟩,⟨Z1770,(R Z5545 u93 93),Z1770,Z1770⟩,⟨(R u57 Z2518 57),(R Z6845 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩,⟨⟨Z779,(R (R Z5107 u84 84) u93 93),Z779,Z779⟩,⟨Z1936,Z5661,Z1936,Z1936⟩,⟨(R u126 Z2807 126),(R Z7154 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4751 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5232 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5804,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7591 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4898,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1564,(R Z5464 u91 91),Z1564,Z1564⟩,⟨(R u126 Z2391 126),Z6720,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3574⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u93 93),Z5014,(R (R (R Z646 u69 69) u73 73) u93 93),(R (R (R Z646 u69 69) u73 73) u93 93)⟩,⟨Z1818,(R Z5575 u93 93),Z1818,Z1818⟩,⟨(R (R (R Z2661 u113 113) u116 116) u123 123),Z6902,(R (R (R Z2661 u113 113) u116 116) u123 123),(R (R (R Z2661 u113 113) u116 116) u123 123)⟩,Z3854⟩,⟨⟨Z803,(R Z5125 u84 84),Z803,Z803⟩,⟨Z1966,Z5690,Z1966,Z1966⟩,⟨(R u127 Z2859 127),(R Z7217 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4803 u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1193,Z5263,Z1193,Z1193⟩,⟨Z2245,Z5833,Z2245,Z2245⟩,⟨Z3326,(R Z7692 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z479,(R Z4923 u93 93),Z479,Z479⟩,⟨(R u65 Z1689 65),(R Z5494 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2437 127),(R Z6754 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3642⟩,⟨⟨Z678,Z5044,Z678,Z678⟩,⟨(R u52 Z1834 52),Z5603,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2679 52),(R Z6982 u28 28),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3881⟩,⟨⟨(R u90 Z910 90),(R Z5145 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2012 71),Z5715,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,(R Z7274 u108 108),Z2914,Z2914⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z989 52),(R Z5172 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2069,Z5750,Z2069,Z2069⟩,⟨(R u57 Z3020 57),(R Z7413 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4847,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u90 (R u89 Z1316 89) 90),Z5304,(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,⟨Z2310,Z5971,Z2310,Z2310⟩,⟨Z3417,Z7797,Z3417,Z3417⟩⟩,⟨⟨Z550,(R Z4967 u93 93),Z550,Z550⟩,⟨Z1754,(R Z5526 u93 93),Z1754,Z1754⟩,⟨Z2489,Z6811,Z2489,Z2489⟩,Z3738⟩,⟨⟨(R u71 Z736 71),(R (R Z5090 u84 84) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1908,Z5641,Z1908,Z1908⟩,⟨(R u62 Z2777 62),(R Z7072 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4681,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1100,(R Z5210 u91 91),Z1100,Z1100⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨(R u62 Z3181 62),(R (R Z7527 u28 28) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4874,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1469 u25 25),(R Z5446 u91 91),(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨(R u62 Z2362 62),Z6407,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3458⟩,⟨⟨Z593,Z4994,Z593,Z593⟩,⟨Z1793,(R Z5556 u93 93),Z1793,Z1793⟩,⟨(R u52 Z2572 52),Z6858,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3801⟩,⟨⟨Z788,(R (R Z5112 u84 84) u93 93),Z788,Z788⟩,⟨Z1950,Z5668,Z1950,Z1950⟩,⟨(R u126 Z2815 126),Z7176,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4759 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z5242,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z5811,Z2198,Z2198⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z7608 u108 108),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4906 u84 84) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1630 u64 64),(R Z5469 u91 91),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2401,Z6732,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u93 93),Z5019,(R (R (R Z651 u69 69) u73 73) u93 93),(R (R (R Z651 u69 69) u73 73) u93 93)⟩,⟨Z1822,(R Z5581 u93 93),Z1822,Z1822⟩,⟨(R u52 Z2667 52),(R Z6923 u95 95),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3861⟩,⟨⟨Z807,(R Z5130 u84 84),Z807,Z807⟩,⟨Z1972,Z5696,Z1972,Z1972⟩,⟨(R u127 Z2866 127),(R Z7238 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4809 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1200,Z5268,Z1200,Z1200⟩,⟨Z2249,Z5841,Z2249,Z2249⟩,⟨Z3341,(R Z7708 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u90 Z483 90),Z4927,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1712,(R Z5499 u91 91),Z1712,Z1712⟩,⟨(R u127 Z2441 127),(R Z6769 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3677⟩,⟨⟨Z689,Z5051,Z689,Z689⟩,⟨(R u52 Z1838 52),Z5609,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2683 52),(R Z6993 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,(R Z3978 u84 84)⟩,⟨⟨Z928,(R Z5150 u84 84),Z928,Z928⟩,⟨(R u71 Z2019 71),Z5727,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2926 u116 116),(R Z7287 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4590,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),(R Z5178 u84 84),(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨Z2075,Z5758,Z2075,Z2075⟩,⟨(R u57 Z3033 57),(R Z7446 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4857,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5310,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2320,Z6043,Z2320,Z2320⟩,⟨Z3427,(R Z7804 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z557,(R Z4973 u93 93),Z557,Z557⟩,⟨Z1758,(R Z5530 u93 93),Z1758,Z1758⟩,⟨(R Z2501 u108 108),(R Z6829 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3757⟩,⟨⟨(R u71 Z749 71),(R (R Z5096 u84 84) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u69 69),Z5648,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 Z2786 62),(R Z7103 u108 108),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4702,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5219 u91 91),Z1108,Z1108⟩,⟨Z2160,Z5783,Z2160,Z2160⟩,⟨(R u62 Z3191 62),(R Z7557 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1509 62),(R Z5451 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2368 62),Z6513,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3503⟩,⟨⟨(R Z597 u108 108),Z5000,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1803,(R Z5563 u93 93),Z1803,Z1803⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),(R Z6865 u108 108),(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,Z3827⟩,⟨⟨Z795,(R Z5117 u84 84),Z795,Z795⟩,⟨Z1954,Z5673,Z1954,Z1954⟩,⟨Z2825,(R Z7192 u28 28),Z2825,Z2825⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z4764 u84 84),Z162,Z162⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,Z5821,Z2214,Z2214⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7623 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z447,(R Z4911 u84 84),Z447,Z447⟩,⟨Z1650,(R Z5477 u91 91),Z1650,Z1650⟩,⟨Z2406,(R Z6738 u28 28),Z2406,Z2406⟩,Z3596⟩,⟨⟨Z655,Z5033,Z655,Z655⟩,⟨(R u52 Z1826 52),Z5588,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2671 52),(R Z6955 u108 108),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3868⟩,⟨⟨(R u1 Z814 1),(R Z5134 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1976,Z5702,Z1976,Z1976⟩,⟨Z2878,(R Z7252 u28 28),Z2878,Z2878⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨Z267,(R Z4824 u93 93),Z267,Z267⟩,⟨Z1212,Z5274,Z1212,Z1212⟩,⟨Z2253,Z5848,Z2253,Z2253⟩,⟨Z3355,(R (R Z7734 u28 28) u95 95),Z3355,Z3355⟩⟩,⟨⟨Z493,Z4934,Z493,Z493⟩,⟨Z1729,(R Z5504 u91 91),Z1729,Z1729⟩,⟨Z2449,Z6780,Z2449,Z2449⟩,Z3710⟩,⟨⟨(R Z699 u94 94),(R (R Z5059 u84 84) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1866 u108 108),Z5614,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2735,(R Z7012 u108 108),Z2735,Z2735⟩,Z4006⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R Z5154 u84 84),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨Z2030,Z5733,Z2030,Z2030⟩,⟨(R Z2930 u116 116),(R Z7322 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4630,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R Z5183 u84 84),(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨Z2079,Z5768,Z2079,Z2079⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123),(R Z7470 u108 108),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z329 71),Z4863,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R (R Z5425 u91 91) u93 93),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R (R Z2346 u105 105) u125 125),Z6209,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3437,(R Z7827 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z570 u28 28),Z4980,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1762,(R Z5537 u93 93),Z1762,Z1762⟩,⟨(R Z2505 u108 108),(R Z6840 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3762⟩,⟨⟨Z771,(R (R Z5100 u84 84) u91 91),Z771,Z771⟩,⟨Z1924,Z5656,Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R (R Z7133 u28 28) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4745,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R Z5227 u93 93),Z1121,Z1121⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),Z5796,(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,⟨(R u126 Z3202 126),Z7582,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4891,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1520 62),(R Z5459 u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2384 126),Z6716,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3534⟩,⟨⟨Z620,Z5007,Z620,Z620⟩,⟨Z1814,(R Z5570 u93 93),Z1814,Z1814⟩,⟨Z2613,Z6875,Z2613,Z2613⟩,Z3835⟩,⟨⟨Z799,(R Z5121 u84 84),Z799,Z799⟩,⟨Z1961,Z5684,Z1961,Z1961⟩,⟨Z2854,(R Z7205 u28 28),Z2854,Z2854⟩,Z4242⟩⟩,⟨⟨⟨Z185,Z4774,Z185,Z185⟩,⟨(R u71 Z1167 71),Z5255,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5826,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u126 Z3304 126),(R Z7639 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z462,(R Z4916 u84 84),Z462,Z462⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5484 u91 91),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u127 Z2430 127),(R Z6744 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3616⟩,⟨⟨Z664,Z5039,Z664,Z664⟩,⟨(R u52 Z1830 52),Z5595,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2675 52),Z6965,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3876⟩,⟨⟨(R Z885 u26 26),(R Z5141 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1993 7),Z5710,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2907,(R (R Z7261 u95 95) u108 108),Z2907,Z2907⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨Z288,Z4836,Z288,Z288⟩,⟨Z1224,Z5290,Z1224,Z1224⟩,⟨Z2257,Z5855,Z2257,Z2257⟩,⟨Z3373,(R (R Z7744 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z518,(R Z4955 u91 91),Z518,Z518⟩,⟨Z1743,(R Z5516 u93 93),Z1743,Z1743⟩,⟨Z2472,(R Z6789 u108 108),Z2472,Z2472⟩,Z3716⟩,⟨⟨(R Z704 u94 94),(R Z5063 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5622,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2744,Z7021,Z2744,Z2744⟩,Z4022⟩,⟨⟨Z973,(R Z5160 u84 84),Z973,Z973⟩,⟨Z2047,Z5739,Z2047,Z2047⟩,⟨(R u57 Z2939 57),(R Z7357 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4554,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R Z5168 u84 84),Z982,Z982⟩,⟨Z2062,Z5745,Z2062,Z2062⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7400,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z295 u69 69),Z4842,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1232,Z5299,Z1232,Z1232⟩,⟨Z2262,Z5864,Z2262,Z2262⟩,⟨Z3412,(R (R Z7772 u95 95) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z546,(R Z4963 u91 91),Z546,Z546⟩,⟨Z1751,(R Z5523 u93 93),Z1751,Z1751⟩,⟨Z2482,(R Z6802 u108 108),Z2482,Z2482⟩,Z3733⟩,⟨⟨(R u7 Z722 7),(R Z5070 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,Z5636,Z1902,Z1902⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7043 u28 28),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4662,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5190 u84 84),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7502 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4870,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5441 u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u62 Z2356 62),(R Z6311 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3452⟩,⟨⟨Z583,Z4989,Z583,Z583⟩,⟨Z1773,(R Z5546 u93 93),Z1773,Z1773⟩,⟨Z2560,(R Z6849 u95 95),Z2560,Z2560⟩,Z3780⟩,⟨⟨Z780,(R (R Z5109 u84 84) u93 93),Z780,Z780⟩,⟨Z1945,Z5663,Z1945,Z1945⟩,⟨(R u126 Z2809 126),Z7157,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4755 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5233 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R (R Z7593 u28 28) u108 108),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4899,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1606,(R Z5466 u91 91),Z1606,Z1606⟩,⟨(R u126 Z2393 126),(R Z6721 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3575⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5015,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1819,(R Z5577 u93 93),Z1819,Z1819⟩,⟨(R (R (R Z2663 u113 113) u116 116) u123 123),Z6910,(R (R (R Z2663 u113 113) u116 116) u123 123),(R (R (R Z2663 u113 113) u116 116) u123 123)⟩,Z3858⟩,⟨⟨Z804,(R Z5127 u84 84),Z804,Z804⟩,⟨Z1968,Z5691,Z1968,Z1968⟩,⟨(R u127 Z2860 127),Z7220,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4804 u91 91),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1195,Z5264,Z1195,Z1195⟩,⟨Z2246,Z5835,Z2246,Z2246⟩,⟨Z3335,(R (R Z7693 u28 28) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u90 Z480 90),Z4924,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u65 Z1692 65),(R Z5495 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z6757,Z2438,Z2438⟩,Z3645⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨(R u52 Z1835 52),Z5605,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2680 52),Z6985,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3895⟩,⟨⟨(R (R Z913 u81 81) u84 84),(R Z5146 u84 84),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨(R u71 Z2013 71),Z5723,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2920,Z7275,Z2920,Z2920⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5173 u84 84),Z1023,Z1023⟩,⟨Z2070,Z5754,Z2070,Z2070⟩,⟨(R u57 Z3021 57),(R Z7419 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4852,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 (R u89 Z1317 89) 90),Z5305,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,⟨Z2316,Z5987,Z2316,Z2316⟩,⟨Z3422,Z7798,Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z4968 u93 93),Z551,Z551⟩,⟨Z1755,(R Z5527 u93 93),Z1755,Z1755⟩,⟨Z2490,(R Z6814 u108 108),Z2490,Z2490⟩,Z3739⟩,⟨⟨(R u71 Z740 71),(R (R Z5091 u84 84) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1911,Z5644,Z1911,Z1911⟩,⟨(R u62 Z2780 62),(R Z7078 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4682,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z5211 u91 91),Z1101,Z1101⟩,⟨Z2151,Z5779,Z2151,Z2151⟩,⟨(R u62 Z3182 62),(R Z7542 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4881,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1470 u25 25),(R Z5447 u91 91),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u62 Z2364 62),Z6469,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3471⟩,⟨⟨(R Z594 u108 108),Z4995,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1794,(R Z5557 u93 93),Z1794,Z1794⟩,⟨Z2585,(R Z6859 u108 108),Z2585,Z2585⟩,Z3805⟩,⟨⟨Z790,(R (R Z5113 u84 84) u93 93),Z790,Z790⟩,⟨Z1951,Z5669,Z1951,Z1951⟩,⟨(R u126 Z2816 126),(R Z7178 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4761 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z5244,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5812,Z2207,Z2207⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7612,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4908 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5470 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2402,Z6733,Z2402,Z2402⟩,Z3593⟩,⟨⟨Z652,Z5027,Z652,Z652⟩,⟨Z1823,(R Z5582 u93 93),Z1823,Z1823⟩,⟨(R u52 Z2668 52),(R Z6928 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3863⟩,⟨⟨Z808,(R Z5131 u84 84),Z808,Z808⟩,⟨Z1973,Z5698,Z1973,Z1973⟩,⟨(R u127 Z2868 127),(R Z7244 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4810 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,Z5270,Z1203,Z1203⟩,⟨Z2250,Z5844,Z2250,Z2250⟩,⟨Z3351,Z7713,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z485 90),Z4929,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1723,(R Z5500 u91 91),Z1723,Z1723⟩,⟨(R u127 Z2443 127),Z6772,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3689⟩,⟨⟨Z691,Z5052,Z691,Z691⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨(R u52 Z2684 52),(R Z6996 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩,(R Z3990 u91 91)⟩,⟨⟨Z935,(R Z5151 u84 84),Z935,Z935⟩,⟨(R u71 Z2021 71),Z5729,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2927 u116 116),(R Z7297 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z5179 u84 84),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2076,Z5759,Z2076,Z2076⟩,⟨(R u57 Z3034 57),(R Z7447 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4859,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R (R Z5418 u91 91) u93 93),Z1358,Z1358⟩,⟨Z2323,(R Z6087 u108 108),Z2323,Z2323⟩,⟨Z3428,(R Z7808 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z561,(R Z4976 u93 93),Z561,Z561⟩,⟨Z1759,(R Z5534 u93 93),Z1759,Z1759⟩,⟨(R Z2502 u108 108),Z6832,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3758⟩,⟨⟨Z758,(R (R Z5097 u84 84) u91 91),Z758,Z758⟩,⟨(R Z1921 u69 69),Z5650,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 Z2787 62),Z7121,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z5220 u91 91),Z1114,Z1114⟩,⟨Z2161,Z5784,Z2161,Z2161⟩,⟨(R u62 Z3193 62),Z7572,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4887,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1510 62),(R Z5452 u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2377 126),Z6611,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3505⟩,⟨⟨(R Z598 u108 108),Z5002,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1805,(R Z5564 u93 93),Z1805,Z1805⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),Z6866,(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,Z3829⟩,⟨⟨Z796,(R Z5118 u84 84),Z796,Z796⟩,⟨Z1955,Z5675,Z1955,Z1955⟩,⟨Z2826,(R Z7198 u108 108),Z2826,Z2826⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨Z163,(R Z4765 u84 84),Z163,Z163⟩,⟨(R u71 Z1158 71),Z5251,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2236 u105 105) u108 108) u123 123),Z5823,(R (R (R Z2236 u105 105) u108 108) u123 123),(R (R (R Z2236 u105 105) u108 108) u123 123)⟩,⟨(R u126 Z3301 126),(R Z7627 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z453,(R Z4913 u84 84),Z453,Z453⟩,⟨Z1651,(R Z5478 u91 91),Z1651,Z1651⟩,⟨Z2408,Z6740,Z2408,Z2408⟩,Z3613⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨Z1827,Z5589,Z1827,Z1827⟩,⟨(R u52 Z2672 52),Z6959,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3873⟩,⟨⟨(R u1 Z823 1),(R Z5135 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z5703,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2890 52),(R (R Z7253 u28 28) u108 108),(R u52 Z2890 52),(R u52 Z2890 52)⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨Z268,Z4828,Z268,Z268⟩,⟨Z1217,Z5275,Z1217,Z1217⟩,⟨Z2254,Z5850,Z2254,Z2254⟩,⟨Z3357,(R (R (R Z7737 u28 28) u95 95) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z503,Z4935,Z503,Z503⟩,⟨Z1739,(R Z5506 u91 91),Z1739,Z1739⟩,⟨Z2454,Z6782,Z2454,Z2454⟩,Z3712⟩,⟨⟨(R Z701 u94 94),(R Z5060 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1867 u116 116),Z5615,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2740,Z7016,Z2740,Z2740⟩,Z4010⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R Z5155 u84 84),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨Z2041,Z5735,Z2041,Z2041⟩,⟨(R u57 Z2935 57),Z7326,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4638,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5184 u84 84),Z1076,Z1076⟩,⟨Z2080,Z5769,Z2080,Z2080⟩,⟨(R (R (R Z3119 u116 116) u122 122) u123 123),(R Z7479 u108 108),(R (R (R Z3119 u116 116) u122 122) u123 123),(R (R (R Z3119 u116 116) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z330 71),Z4865,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1432 90),(R (R Z5427 u91 91) u93 93),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6217 u108 108),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3439⟩,⟨⟨(R Z571 u28 28),Z4983,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1763,(R Z5539 u93 93),Z1763,Z1763⟩,⟨(R Z2506 u108 108),(R Z6841 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3763⟩,⟨⟨Z772,(R (R Z5103 u84 84) u93 93),Z772,Z772⟩,⟨Z1925,Z5658,Z1925,Z1925⟩,⟨(R u126 Z2800 126),Z7145,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨Z87,Z4746,Z87,Z87⟩,⟨(R Z1123 u94 94),(R Z5228 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),Z5799,(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩,⟨(R u126 Z3207 126),(R Z7584 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4892,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1554,(R Z5460 u91 91),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z6717,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨Z621,Z5009,Z621,Z621⟩,⟨Z1815,(R Z5572 u93 93),Z1815,Z1815⟩,⟨(R u52 Z2620 52),(R Z6878 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3837⟩,⟨⟨Z800,(R Z5122 u84 84),Z800,Z800⟩,⟨Z1962,Z5685,Z1962,Z1962⟩,⟨Z2855,(R Z7211 u108 108),Z2855,Z2855⟩,Z4246⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4775,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1171 71),Z5256,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2241 u105 105) u123 123),Z5828,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨(R u126 Z3305 126),(R (R Z7648 u28 28) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4917 u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5486 u91 91),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2431,Z6750,Z2431,Z2431⟩,Z3618⟩,⟨⟨Z675,Z5040,Z675,Z675⟩,⟨Z1831,Z5596,Z1831,Z1831⟩,⟨(R u52 Z2676 52),(R Z6967 u108 108),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3877⟩,⟨⟨(R u90 Z907 90),(R Z5142 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1995 7),Z5711,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,Z7265,Z2908,Z2908⟩,Z4430⟩⟩,⟨⟨⟨Z290,Z4838,Z290,Z290⟩,⟨Z1228,Z5292,Z1228,Z1228⟩,⟨Z2258,Z5857,Z2258,Z2258⟩,⟨Z3375,(R Z7749 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z540 u73 73) u91 91),(R Z4958 u91 91),(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,⟨Z1744,(R Z5518 u93 93),Z1744,Z1744⟩,⟨(R Z2475 u64 64),Z6793,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3718⟩,⟨⟨(R u7 Z710 7),(R Z5064 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨Z2761,(R Z7027 u108 108),Z2761,Z2761⟩,Z4026⟩,⟨⟨(R u52 Z974 52),(R Z5162 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2053,Z5740,Z2053,Z2053⟩,⟨(R u57 Z2940 57),Z7370,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4558,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 Z983 52),(R Z5169 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2067,Z5747,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7407 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z296 u69 69),Z4844,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1233 u84 84),Z5300,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2267,Z5866,Z2267,Z2267⟩,⟨Z3413,(R Z7777 u95 95),Z3413,Z3413⟩⟩,⟨⟨Z547,(R Z4964 u91 91),Z547,Z547⟩,⟨Z1752,(R Z5524 u93 93),Z1752,Z1752⟩,⟨Z2484,Z6807,Z2484,Z2484⟩,Z3735⟩,⟨⟨(R u7 Z723 7),(R Z5071 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1903,Z5638,Z1903,Z1903⟩,⟨Z2772,(R Z7049 u108 108),Z2772,Z2772⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R (R Z5208 u91 91) u93 93),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z5775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7508 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4871,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1455,(R Z5443 u91 91),Z1455,Z1455⟩,⟨(R u62 Z2358 62),(R Z6335 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3454⟩,⟨⟨Z584,Z4991,Z584,Z584⟩,⟨Z1788,(R Z5548 u93 93),Z1788,Z1788⟩,⟨(R u52 Z2561 52),(R (R Z6852 u95 95) u108 108),(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3782⟩,⟨⟨Z785,(R (R Z5110 u84 84) u93 93),Z785,Z785⟩,⟨Z1948,Z5665,Z1948,Z1948⟩,⟨(R u126 Z2812 126),(R Z7163 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4756 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),Z5235,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5808,Z2194,Z2194⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z7605,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4901,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5467 u91 91),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6724,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3579⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5016,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1820,(R Z5578 u93 93),Z1820,Z1820⟩,⟨(R (R Z2664 u116 116) u123 123),Z6919,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3859⟩,⟨⟨Z805,(R Z5128 u84 84),Z805,Z805⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R u127 Z2862 127),(R Z7223 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4807 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,Z5265,Z1197,Z1197⟩,⟨Z2247,Z5838,Z2247,Z2247⟩,⟨Z3337,(R (R Z7701 u95 95) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z481,Z4925,Z481,Z481⟩,⟨(R u65 Z1698 65),(R Z5496 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2439 127),(R Z6760 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3649⟩,⟨⟨Z680,Z5048,Z680,Z680⟩,⟨Z1836,Z5606,Z1836,Z1836⟩,⟨(R u52 Z2681 52),(R Z6988 u108 108),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3947⟩,⟨⟨Z922,(R Z5148 u84 84),Z922,Z922⟩,⟨(R u71 Z2016 71),Z5725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2924,(R Z7279 u108 108),Z2924,Z2924⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4578,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z5175 u84 84),Z1032,Z1032⟩,⟨Z2073,Z5755,Z2073,Z2073⟩,⟨(R u57 Z3022 57),(R Z7424 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4853,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u89 Z1322 89) 90),Z5307,(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,⟨Z2318,(R Z6015 u108 108),Z2318,Z2318⟩,⟨Z3424,(R Z7799 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z553,(R Z4971 u93 93),Z553,Z553⟩,⟨Z1756,(R Z5528 u93 93),Z1756,Z1756⟩,⟨Z2495,Z6818,Z2495,Z2495⟩,Z3741⟩,⟨⟨(R u71 Z742 71),(R (R Z5092 u84 84) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1914,Z5645,Z1914,Z1914⟩,⟨(R u62 Z2781 62),Z7096,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R Z5216 u91 91),Z1102,Z1102⟩,⟨Z2157,Z5780,Z2157,Z2157⟩,⟨(R u62 Z3183 62),Z7547,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4883,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1472 u25 25),(R Z5449 u91 91),(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨(R u62 Z2365 62),(R Z6493 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3489⟩,⟨⟨(R Z595 u108 108),Z4997,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1797,(R Z5561 u93 93),Z1797,Z1797⟩,⟨Z2605,Z6863,Z2605,Z2605⟩,Z3806⟩,⟨⟨Z791,(R Z5115 u84 84),Z791,Z791⟩,⟨Z1952,Z5670,Z1952,Z1952⟩,⟨(R u126 Z2818 126),Z7182,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4762 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),Z5245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7613,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4909 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5471 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2403,Z6735,Z2403,Z2403⟩,Z3594⟩,⟨⟨Z653,Z5029,Z653,Z653⟩,⟨(R u52 Z1824 52),(R Z5584 u93 93),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2669 52),(R Z6936 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3864⟩,⟨⟨Z809,(R Z5132 u84 84),Z809,Z809⟩,⟨Z1974,Z5699,Z1974,Z1974⟩,⟨(R u127 Z2869 127),(R (R Z7248 u28 28) u95 95),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4811 u91 91),Z247,Z247⟩,⟨Z1205,Z5271,Z1205,Z1205⟩,⟨Z2251,Z5845,Z2251,Z2251⟩,⟨Z3352,(R Z7714 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z486 90),Z4931,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1724,(R Z5501 u91 91),Z1724,Z1724⟩,⟨(R u127 Z2444 127),(R Z6775 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3707⟩,⟨⟨Z693,Z5054,Z693,Z693⟩,⟨Z1857,Z5611,Z1857,Z1857⟩,⟨(R u52 Z2685 52),(R (R Z6997 u28 28) u108 108),(R u52 Z2685 52),(R u52 Z2685 52)⟩,(R Z3994 u93 93)⟩,⟨⟨Z938,(R Z5152 u84 84),Z938,Z938⟩,⟨(R u71 Z2022 71),Z5730,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2928,(R Z7303 u108 108),Z2928,Z2928⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1073 u69 69) u93 93),(R Z5180 u84 84),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨Z2077,Z5761,Z2077,Z2077⟩,⟨Z3071,(R Z7448 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),Z4861,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R Z5419 u91 91) u93 93),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R (R Z2342 u105 105) u125 125),Z6111,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3430,(R Z7819 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z564,(R Z4977 u93 93),Z564,Z564⟩,⟨Z1760,(R Z5535 u93 93),Z1760,Z1760⟩,⟨(R Z2503 u108 108),(R Z6835 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3759⟩,⟨⟨Z765,(R (R Z5098 u84 84) u91 91),Z765,Z765⟩,⟨(R Z1922 u69 69),Z5653,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u62 Z2789 62),(R Z7124 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4733 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,(R Z5222 u93 93),Z1115,Z1115⟩,⟨Z2162,Z5786,Z2162,Z2162⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7578 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4889,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1515 62),(R Z5456 u91 91),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2380 126),Z6713,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3527⟩,⟨⟨Z599,Z5005,Z599,Z599⟩,⟨Z1808,(R Z5566 u93 93),Z1808,Z1808⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z6870 u108 108),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3830⟩,⟨⟨Z797,(R Z5119 u84 84),Z797,Z797⟩,⟨Z1956,Z5677,Z1956,Z1956⟩,⟨Z2852,Z7202,Z2852,Z2852⟩,Z4206⟩⟩,⟨⟨⟨Z166,(R Z4766 u84 84),Z166,Z166⟩,⟨(R u71 Z1161 71),Z5253,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2238 u105 105) u108 108) u123 123),Z5824,(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R (R Z2238 u105 105) u108 108) u123 123)⟩,⟨(R u126 Z3302 126),(R Z7633 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z458,(R Z4914 u84 84),Z458,Z458⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5479 u91 91),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2423,Z6741,Z2423,Z2423⟩,Z3614⟩,⟨⟨Z658,Z5036,Z658,Z658⟩,⟨(R u52 Z1828 52),Z5591,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2673 52),Z6960,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3874⟩,⟨⟨Z864,(R Z5136 u84 84),Z864,Z864⟩,⟨(R u7 Z1986 7),Z5705,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2897 52),(R Z7254 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4386 u93 93)⟩⟩,⟨⟨⟨Z269,Z4829,Z269,Z269⟩,⟨Z1222,Z5282,Z1222,Z1222⟩,⟨Z2255,Z5853,Z2255,Z2255⟩,⟨Z3359,(R (R Z7738 u28 28) u95 95),Z3359,Z3359⟩⟩,⟨⟨Z514,(R Z4953 u91 91),Z514,Z514⟩,⟨Z1740,(R Z5509 u93 93),Z1740,Z1740⟩,⟨Z2461,(R Z6783 u28 28),Z2461,Z2461⟩,Z3713⟩,⟨⟨(R Z702 u94 94),(R Z5061 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5617,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2741,(R Z7018 u108 108),Z2741,Z2741⟩,Z4014⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5158 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2042,Z5736,Z2042,Z2042⟩,⟨(R u57 Z2936 57),Z7332,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z5185 u84 84),Z1077,Z1077⟩,⟨Z2081,Z5770,Z2081,Z2081⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),Z7490,(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z331 71),Z4866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1433 90),(R (R Z5428 u91 91) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,Z6241,Z2348,Z2348⟩,Z3443⟩,⟨⟨(R Z572 u28 28),Z4985,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1764,(R Z5540 u93 93),Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R Z6843 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3764⟩,⟨⟨Z774,(R (R Z5105 u84 84) u93 93),Z774,Z774⟩,⟨Z1927,Z5659,Z1927,Z1927⟩,⟨(R u126 Z2803 126),(R Z7148 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨⟨Z88,Z4748,Z88,Z88⟩,⟨(R Z1124 u94 94),(R Z5229 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z5800,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7588 u28 28) u95 95),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4895,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1558,(R Z5461 u91 91),Z1558,Z1558⟩,⟨(R u126 Z2388 126),Z6718,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3546⟩,⟨⟨Z625,Z5010,Z625,Z625⟩,⟨Z1816,(R Z5573 u93 93),Z1816,Z1816⟩,⟨(R u52 Z2623 52),(R Z6897 u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3840⟩,⟨⟨Z801,(R Z5123 u84 84),Z801,Z801⟩,⟨Z1963,Z5688,Z1963,Z1963⟩,⟨(R u127 Z2856 127),Z7215,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨Z189,Z4777,Z189,Z189⟩,⟨(R u71 Z1174 71),Z5260,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z5830,Z2243,Z2243⟩,⟨(R u126 Z3306 126),(R Z7678 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4918 u84 84),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1658 u94 94),(R Z5491 u91 91),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u127 Z2433 127),Z6751,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3619⟩,⟨⟨Z676,Z5042,Z676,Z676⟩,⟨(R u52 Z1832 52),Z5600,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2677 52),Z6976,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3878⟩,⟨⟨(R u90 Z908 90),(R Z5143 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u71 Z2007 71),Z5712,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2912,(R Z7268 u108 108),Z2912,Z2912⟩,Z4434⟩⟩,⟨⟨⟨Z291,Z4839,Z291,Z291⟩,⟨(R Z1229 u84 84),Z5295,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,Z5858,Z2259,Z2259⟩,⟨Z3382,(R (R Z7750 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z541 u73 73),(R Z4959 u91 91),(R Z541 u73 73),(R Z541 u73 73)⟩,⟨Z1746,(R Z5519 u93 93),Z1746,Z1746⟩,⟨(R Z2477 u64 64),Z6794,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3719⟩,⟨⟨(R u7 Z714 7),(R Z5066 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,Z5630,Z1879,Z1879⟩,⟨(R (R Z2766 u113 113) u125 125),Z7038,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,Z4030⟩,⟨⟨Z976,(R Z5163 u84 84),Z976,Z976⟩,⟨Z2057,Z5741,Z2057,Z2057⟩,⟨(R u57 Z2943 57),Z7378,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4562,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 Z986 52),(R Z5170 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2068,Z5748,Z2068,Z2068⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7412,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z297 u69 69),Z4846,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1234 u84 84),Z5301,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2295,Z5869,Z2295,Z2295⟩,⟨Z3415,(R (R Z7778 u95 95) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z548,(R Z4966 u93 93),Z548,Z548⟩,⟨Z1753,(R Z5525 u93 93),Z1753,Z1753⟩,⟨Z2488,(R Z6808 u28 28),Z2488,Z2488⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5088 u84 84) u91 91) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1905,Z5640,Z1905,Z1905⟩,⟨(R u62 Z2774 62),(R Z7064 u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,(R Z5209 u91 91),Z1098,Z1098⟩,⟨(R u57 Z2099 57),Z5776,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7518 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4873,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R Z5444 u91 91),Z1461,Z1461⟩,⟨(R u62 Z2360 62),Z6345,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3456⟩,⟨⟨Z589,Z4992,Z589,Z589⟩,⟨Z1791,(R Z5549 u93 93),Z1791,Z1791⟩,⟨(R u52 Z2563 52),Z6856,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3783⟩,⟨⟨Z787,(R (R Z5111 u84 84) u93 93),Z787,Z787⟩,⟨Z1949,Z5667,Z1949,Z1949⟩,⟨(R u126 Z2813 126),Z7173,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4758 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5241,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z5809,Z2196,Z2196⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),Z7606,(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨Z386,(R Z4904 u84 84),Z386,Z386⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5468 u91 91),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2396,(R Z6727 u108 108),Z2396,Z2396⟩,Z3589⟩,⟨⟨(R (R (R Z650 u69 69) u73 73) u93 93),Z5018,(R (R (R Z650 u69 69) u73 73) u93 93),(R (R (R Z650 u69 69) u73 73) u93 93)⟩,⟨(R u52 Z1821 52),(R Z5579 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2665 u113 113) u123 123),Z6920,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3860⟩,⟨⟨Z806,(R Z5129 u84 84),Z806,Z806⟩,⟨Z1971,Z5695,Z1971,Z1971⟩,⟨(R u127 Z2865 127),(R Z7234 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4808 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,Z5266,Z1199,Z1199⟩,⟨Z2248,Z5840,Z2248,Z2248⟩,⟨Z3339,Z7705,Z3339,Z3339⟩⟩,⟨⟨(R u90 Z482 90),Z4926,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5497 u91 91),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2440,Z6764,Z2440,Z2440⟩,Z3675⟩,⟨⟨Z687,Z5049,Z687,Z687⟩,⟨(R u52 Z1837 52),Z5608,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2682 52),(R (R Z6992 u28 28) u95 95),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3974⟩,⟨⟨Z926,(R Z5149 u84 84),Z926,Z926⟩,⟨(R u71 Z2018 71),Z5726,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2925 u116 116),(R Z7283 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1053,(R Z5176 u84 84),Z1053,Z1053⟩,⟨Z2074,Z5756,Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R Z7434 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4856,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1328 90),Z5308,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2319,Z6041,Z2319,Z2319⟩,⟨Z3425,Z7802,Z3425,Z3425⟩⟩,⟨⟨Z555,(R Z4972 u93 93),Z555,Z555⟩,⟨Z1757,(R Z5529 u93 93),Z1757,Z1757⟩,⟨Z2500,(R Z6825 u108 108),Z2500,Z2500⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R (R Z5093 u84 84) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1919 u69 69),Z5647,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 Z2783 62),Z7100,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4090⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z5218 u91 91),Z1103,Z1103⟩,⟨Z2159,Z5781,Z2159,Z2159⟩,⟨(R u62 Z3190 62),(R Z7548 u108 108),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4884,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1504 62),(R Z5450 u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2367 62),(R Z6497 u95 95),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3500⟩,⟨⟨(R Z596 u108 108),Z4999,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1799,(R Z5562 u93 93),Z1799,Z1799⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),Z6864,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,Z3823⟩,⟨⟨Z794,(R Z5116 u84 84),Z794,Z794⟩,⟨Z1953,Z5672,Z1953,Z1953⟩,⟨Z2821,Z7191,Z2821,Z2821⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4763 u84 84),Z161,Z161⟩,⟨(R u7 Z1146 7),Z5247,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,Z5818,Z2213,Z2213⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7614 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z440,(R Z4910 u84 84),Z440,Z440⟩,⟨Z1649,(R Z5476 u91 91),Z1649,Z1649⟩,⟨Z2405,Z6737,Z2405,Z2405⟩,Z3595⟩,⟨⟨Z654,Z5030,Z654,Z654⟩,⟨Z1825,Z5587,Z1825,Z1825⟩,⟨(R u52 Z2670 52),(R Z6942 u108 108),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3866⟩,⟨⟨Z810,(R Z5133 u84 84),Z810,Z810⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨Z2874,(R Z7250 u28 28),Z2874,Z2874⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨Z263,(R Z4814 u93 93),Z263,Z263⟩,⟨Z1210,Z5272,Z1210,Z1210⟩,⟨Z2252,Z5847,Z2252,Z2252⟩,⟨Z3353,(R Z7723 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z488 u73 73),Z4933,(R Z488 u73 73),(R Z488 u73 73)⟩,⟨Z1726,(R Z5503 u91 91),Z1726,Z1726⟩,⟨(R u127 Z2446 127),Z6779,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3708⟩,⟨⟨Z696,(R (R Z5058 u84 84) u91 91),Z696,Z696⟩,⟨(R (R Z1865 u108 108) u116 116),Z5612,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u52 Z2686 52),Z7009,(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z4002⟩,⟨⟨Z940,(R Z5153 u84 84),Z940,Z940⟩,⟨(R u71 Z2023 71),Z5732,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2929 u116 116),Z7320,(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4614,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),(R Z5181 u84 84),(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨Z2078,Z5766,Z2078,Z2078⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7449 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4862,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R Z5423 u91 91) u93 93),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z6193 u28 28),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3434,(R Z7823 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R Z569 u28 28),Z4979,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1761,(R Z5536 u93 93),Z1761,Z1761⟩,⟨Z2504,(R (R Z6839 u28 28) u95 95),Z2504,Z2504⟩,Z3760⟩,⟨⟨Z770,(R (R Z5099 u84 84) u91 91),Z770,Z770⟩,⟨(R Z1923 u69 69),Z5655,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u62 Z2790 62),(R Z7132 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4736 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R Z5223 u93 93),Z1118,Z1118⟩,⟨Z2180,Z5794,Z2180,Z2180⟩,⟨(R u126 Z3201 126),Z7581,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4890,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1516 62),(R Z5458 u91 91),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2382 126),Z6715,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨Z609,Z5006,Z609,Z609⟩,⟨Z1813,(R Z5569 u93 93),Z1813,Z1813⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6874 u108 108),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3833⟩,⟨⟨Z798,(R Z5120 u84 84),Z798,Z798⟩,⟨Z1957,Z5678,Z1957,Z1957⟩,⟨(R u127 Z2853 127),Z7204,(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4214⟩⟩,⟨⟨⟨Z182,Z4772,Z182,Z182⟩,⟨(R u71 Z1165 71),Z5254,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2239 u105 105) u108 108) u123 123),Z5825,(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R (R Z2239 u105 105) u108 108) u123 123)⟩,⟨(R u126 Z3303 126),Z7638,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4915 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5483 u91 91),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2428,Z6743,Z2428,Z2428⟩,Z3615⟩,⟨⟨Z663,Z5037,Z663,Z663⟩,⟨Z1829,Z5593,Z1829,Z1829⟩,⟨(R u52 Z2674 52),Z6964,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3875⟩,⟨⟨Z877,(R Z5138 u84 84),Z877,Z877⟩,⟨(R u7 Z1992 7),Z5709,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2902 u64 64),(R Z7258 u95 95),(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R Z4410 u93 93)⟩⟩,⟨⟨⟨Z287,Z4832,Z287,Z287⟩,⟨Z1223,Z5283,Z1223,Z1223⟩,⟨Z2256,Z5854,Z2256,Z2256⟩,⟨Z3372,(R Z7741 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z515,(R Z4954 u91 91),Z515,Z515⟩,⟨Z1741,(R Z5515 u93 93),Z1741,Z1741⟩,⟨Z2463,Z6786,Z2463,Z2463⟩,Z3715⟩,⟨⟨(R Z703 u94 94),(R Z5062 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5618,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2743,Z7019,Z2743,Z2743⟩,Z4018⟩,⟨⟨Z971,(R Z5159 u84 84),Z971,Z971⟩,⟨Z2044,Z5738,Z2044,Z2044⟩,⟨(R u57 Z2938 57),Z7337,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4650,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5187 u84 84),Z1079,Z1079⟩,⟨Z2082,Z5771,Z2082,Z2082⟩,⟨(R (R (R (R Z3121 u108 108) u116 116) u122 122) u123 123),Z7495,(R (R (R (R Z3121 u108 108) u116 116) u122 122) u123 123),(R (R (R (R Z3121 u108 108) u116 116) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4868,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1436 90),(R (R Z5429 u91 91) u93 93),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u62 Z2351 62),Z6295,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3445⟩,⟨⟨Z575,Z4986,Z575,Z575⟩,⟨Z1765,(R Z5544 u93 93),Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨Z777,(R (R Z5106 u84 84) u93 93),Z777,Z777⟩,⟨Z1928,Z5660,Z1928,Z1928⟩,⟨(R u126 Z2806 126),Z7153,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4749,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5230 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2187 u105 105) u122 122),Z5802,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨(R u127 Z3245 127),(R Z7590 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4896,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1559,(R Z5462 u91 91),Z1559,Z1559⟩,⟨(R u126 Z2390 126),Z6719,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3572⟩,⟨⟨Z629,Z5013,Z629,Z629⟩,⟨Z1817,(R Z5574 u93 93),Z1817,Z1817⟩,⟨(R (R (R Z2660 u113 113) u116 116) u123 123),Z6901,(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R (R Z2660 u113 113) u116 116) u123 123)⟩,Z3841⟩,⟨⟨Z802,(R Z5124 u84 84),Z802,Z802⟩,⟨Z1965,Z5689,Z1965,Z1965⟩,⟨Z2857,Z7216,Z2857,Z2857⟩,(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4782,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,Z5262,Z1182,Z1182⟩,⟨Z2244,Z5832,Z2244,Z2244⟩,⟨Z3321,(R Z7690 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u90 Z478 90),(R Z4919 u84 84),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u1 Z1672 1),(R Z5492 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2435 127),Z6753,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3620⟩,⟨⟨Z677,Z5043,Z677,Z677⟩,⟨Z1833,Z5602,Z1833,Z1833⟩,⟨(R u52 Z2678 52),(R Z6978 u108 108),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3879⟩,⟨⟨Z909,(R Z5144 u84 84),Z909,Z909⟩,⟨(R u71 Z2010 71),Z5714,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2913,Z7273,Z2913,Z2913⟩,Z4450⟩⟩,⟨⟨⟨Z293,Z4840,Z293,Z293⟩,⟨(R Z1230 u84 84),Z5296,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2260,Z5860,Z2260,Z2260⟩,⟨Z3385,(R (R Z7759 u28 28) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z543 u73 73) u91 91),(R Z4960 u91 91),(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,⟨Z1749,(R Z5521 u93 93),Z1749,Z1749⟩,⟨(R Z2478 u64 64),Z6795,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3722⟩,⟨⟨(R u7 Z716 7),(R Z5067 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1898,Z5632,Z1898,Z1898⟩,⟨(R (R Z2767 u113 113) u125 125),Z7040,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,Z4038⟩,⟨⟨(R u52 Z977 52),(R Z5166 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2059,Z5743,Z2059,Z2059⟩,⟨(R u57 Z2945 57),(R Z7379 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27164 ok27164)
