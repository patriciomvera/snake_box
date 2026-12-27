import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s40170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8121147447) (lf 6051198663690790535176) (lf 90117)) (node (lf 18143888187405) (lf 94567328596012) (lf 8191210137324945391642) (lf 18143888187405)) (node (lf 1499289) (lf 9371765730346996776988) (lf 1499289) (lf 1499289)) (node (lf 1108007568218308758) (lf 1035944469373550650) (lf 1108007568218308758) (lf 1108007568218308758))) (node (node (lf 9740205143287027277830) (lf 3244303) (lf 6494019600652427411464) (lf 9740205143287027277830)) (node (lf 123708011454609) (lf 125351036928011) (lf 7969876249829001691198) (lf 123708011454609)) (node (lf 12953460897) (lf 8412526040109193527340) (lf 12953460897) (lf 12953460897)) (node (lf 140202833862863) (lf 1080976068271767624) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 2214731785) (lf 3227975) (lf 6272613637970259607564) (lf 2214731785)) (node (lf 15637733541) (lf 1117015861950873696) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745221) (lf 9371765743541136310324) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 9150621013826612281444) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 30238650343447) (lf 3187075) (lf 7305793440084505690132) (lf 30238650343447)) (node (lf 16040452263) (lf 1143997876692008984) (lf 16040452263) (lf 16040452263)) (node (lf 6510190609) (lf 954863182198292534) (lf 6510190609) (lf 6510190609)) (node (lf 15906676941) (lf 1103473179177041956) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1204359) (lf 206716307161176) (lf 6493929528659879837704) (lf 1204359)) (node (lf 990879889489035404) (lf 98965375107124) (lf 7305766425083811184672) (lf 990879889489035404)) (node (lf 34638576050203) (lf 8412580074508629049372) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272217) (lf 1117018059967332410) (lf 15101272217) (lf 15101272217))) (node (node (lf 80999653353768227677749252) (lf 3244315) (lf 8191210127429340741640) (lf 80999653353768227677749252)) (node (lf 15235063971) (lf 1035933474257109003) (lf 8781623064364780814404) (lf 15235063971)) (node (lf 15235375299) (lf 1026915279751823404) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 1026943867054456904) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 3422724115) (lf 3342673) (lf 7969849200743446724620) (lf 3422724115)) (node (lf 1908873) (lf 1117024658043895920) (lf 1908873) (lf 1908873)) (node (lf 120410282221763) (lf 8265006135112823734324) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805189808295) (lf 1103486371437723656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 48929945346069) (lf 702645114081869848) (lf 6125039690877872898070) (lf 48929945346069)) (node (lf 12953460909) (lf 7822338305145354944536) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 9371810780636921724982) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058063) (lf 1103512761730449446) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 2483134469) (lf 140203773386943) (lf 7453178234893030866952) (lf 2483134469)) (node (lf 10671579287) (lf 1035926877187244043) (lf 8560145024297365651492) (lf 10671579287)) (node (lf 69823350956091) (lf 8265060165114212745244) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 7822338327135587500096) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7527046286980976582794) (lf 3260711) (lf 8560199052099731406856) (lf 7527046286980976582794)) (node (lf 15369281699) (lf 126452897726536) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182341) (lf 981879282807144492) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 9150539935839179931724) (lf 15369789603) (lf 15369789603))) (node (node (lf 29138736029715) (lf 3440993) (lf 8559964871516177481748) (lf 29138736029715)) (node (lf 26941055082509) (lf 6641602569237720039448) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 8043699249423435006004) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500738633) (lf 1103490769752735756) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14563877015) (lf 1008889888475185176) (lf 7969759134248457289750) (lf 14563877015)) (node (lf 12282388643) (lf 8486529178191163850776) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 9371954895824997842998) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662138928) (lf 1103509465208782916) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7231862342004387381256) (lf 1105927)) (node (lf 87046201075363972919787536) (lf 1026920779927552054) (lf 8560081977201117233194) (lf 87046201075363972919787536)) (node (lf 140200551833759) (lf 8855464061865049227292) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832803997) (lf 9371954901322555981888) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695889) (lf 3424567) (lf 8191020978444014092300) (lf 1695889)) (node (lf 56628540137507) (lf 1008922873824018516) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503777987) (lf 8412697176895033917484) (lf 15503777987) (lf 15503777987)) (node (lf 128108474179749) (lf 8855464092651374805076) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 99516339658901) (lf 3285391) (lf 7010483405318030360596) (lf 99516339658901)) (node (lf 4228259887) (lf 8855247886883911794712) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 8412724202890844700724) (lf 7449731147) (lf 7449731147)) (node (lf 16040878283) (lf 1103478675795738646) (lf 16040878283) (lf 16040878283))) (node (node (lf 85232590957989897477251082) (lf 918820094950866972) (lf 7010483408616565243930) (lf 85232590957989897477251082)) (node (lf 12819292339) (lf 810733698726395932) (lf 12819292339) (lf 12819292339)) (node (lf 16577716441) (lf 112155286896698) (lf 16577716441) (lf 16577716441)) (node (lf 2007251) (lf 5903588682303826657288) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 155659) (lf 17114800375) (lf 7231790284410349322248) (lf 155659)) (node (lf 88521223397517) (lf 918828891043889196) (lf 8560172040397571784730) (lf 88521223397517)) (node (lf 16711688373) (lf 954848888547131420) (lf 16711688373) (lf 16711688373)) (node (lf 53332287332377) (lf 1008926169741606970) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1138699) (lf 3178773) (lf 7453250292487068925960) (lf 1138699)) (node (lf 8265006124671624773776) (lf 131948912001035) (lf 7969885257028256448574) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 9371756731943835041836) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 1008922871206674504) (lf 14967070879) (lf 14967070879))) (node (node (lf 270353) (lf 3408201) (lf 7453205258689818394636) (lf 270353)) (node (lf 1368201) (lf 1035953267949748324) (lf 1368201) (lf 1368201)) (node (lf 5973286921) (lf 954862082686664756) (lf 5973286921) (lf 5973286921)) (node (lf 128108608643239) (lf 9372063007504822370404) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10256632912558071889926) (lf 3383707) (lf 7453376399873705295892) (lf 10256632912558071889926)) (node (lf 62126769446957) (lf 8265006119719660945432) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096273) (lf 1035927976698921014) (lf 7584096273) (lf 7584096273)) (node (lf 69826572574823) (lf 1103489671851704356) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 1335435) (lf 1121531563521933528) (lf 7453160220494521352200) (lf 1335435)) (node (lf 4228128799) (lf 98960878764043) (lf 7969876233336327274528) (lf 4228128799)) (node (lf 483381) (lf 9371810766343270563868) (lf 483381) (lf 483381)) (node (lf 1117015867454554264) (lf 1117024657037197370) (lf 1117015867454554264) (lf 1117015867454554264))) (node (node (lf 86321394720901) (lf 3178785) (lf 7453367386077380771848) (lf 86321394720901)) (node (lf 12013887651) (lf 1080969471201902603) (lf 8560262136579375169606) (lf 12013887651)) (node (lf 46734412161093) (lf 1144008871808286764) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 1144037459110920264) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 5570256915) (lf 3490133) (lf 7969885229540465754124) (lf 5570256915)) (node (lf 10994466657705893576714) (lf 6346382606463792283672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 9150449850652492824628) (lf 14698537163) (lf 14698537163)) (node (lf 9076843046387410583718) (lf 1103500665089097736) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 18143619751945) (lf 810731505138958360) (lf 8191075027137100775446) (lf 18143619751945)) (node (lf 132504104607917) (lf 8265096191712208519192) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 1008906378532159542) (lf 14698569923) (lf 14698569923)) (node (lf 16040911055) (lf 1103489672657010736) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 4630814725) (lf 140203706269886) (lf 6051252706886319079432) (lf 4630814725)) (node (lf 14966579351) (lf 1080962875944468532) (lf 8560262117887677497380) (lf 14966579351)) (node (lf 69823350956079) (lf 8265096193911231774748) (lf 69823350956079) (lf 69823350956079)) (node (lf 999920078253867162) (lf 8855355995265201438784) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 647185) (lf 3195179) (lf 5534689831825006821388) (lf 647185)) (node (lf 12148121765) (lf 136348502523976) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276495052932) (lf 1080958476085690412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859779) (lf 9150611993433217990732) (lf 1859779) (lf 1859779))) (node (node (lf 29138736029701) (lf 3391845) (lf 6272586620770541846548) (lf 29138736029701)) (node (lf 130303739125925) (lf 7822194189957278826520) (lf 130303739125925) (lf 130303739125925)) (node (lf 990904631520952460) (lf 9150503893848021368884) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136904835916005) (lf 1103469879568367636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 119307280490633) (lf 1080947482513244184) (lf 7969849206241004863510) (lf 119307280490633)) (node (lf 3557072917) (lf 8855473066865280729112) (lf 3557072917) (lf 3557072917)) (node (lf 121510599237781) (lf 9371981917422762115126) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085498367919587504) (lf 1103503967784779846) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 581639) (lf 3211529) (lf 8191093033839028895752) (lf 581639)) (node (lf 123705863954589) (lf 1144014369970962486) (lf 7969885246033140170794) (lf 123705863954589)) (node (lf 1144019871287591070) (lf 9371981903129110954012) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701903) (lf 9371972915721065496640) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1302663) (lf 3277117) (lf 6124994649384040972300) (lf 1302663)) (node (lf 10847144912192639614982) (lf 1117009264881107028) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 9371972904725949218860) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003056068993060733092) (lf 9150621005030519259220) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 99516339626117) (lf 3482023) (lf 7969714097152671875092) (lf 99516339626117)) (node (lf 7449468971) (lf 7084369463003828371480) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 9371954894725486215220) (lf 13893198023) (lf 13893198023)) (node (lf 130857723248842) (lf 1103509462121775126) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 120407060603027) (lf 1008892087766876188) (lf 8560009910810986151962) (lf 120407060603027)) (node (lf 12819292311) (lf 7822230220953321111580) (lf 12819292311) (lf 12819292311)) (node (lf 16577667223) (lf 125351037042746) (lf 16577667223) (lf 16577667223)) (node (lf 2023603) (lf 6493884492663606050824) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 548883) (lf 2089207) (lf 8191020976244990836744) (lf 548883)) (node (lf 88521223348365) (lf 1035922479140667403) (lf 8560262112390119358490) (lf 88521223348365)) (node (lf 2040001) (lf 1080949679992553500) (lf 2040001) (lf 2040001)) (node (lf 66526963769417) (lf 1144034160575987770) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 614411) (lf 3211543) (lf 7305703361494888349704) (lf 614411)) (node (lf 2617548835) (lf 139646432919563) (lf 8560289153779092930622) (lf 2617548835)) (node (lf 13356277955) (lf 9150404810258172526636) (lf 13356277955) (lf 13356277955)) (node (lf 17114587295) (lf 1117009263874179144) (lf 17114587295) (lf 17114587295))) (node (node (lf 11879456909) (lf 3293515) (lf 7231862344203410636812) (lf 11879456909)) (node (lf 11879620745) (lf 1117018061242564708) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 1035926877187293236) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 1103463281693196296) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12282175639) (lf 83571943604235) (lf 8560262109091584475156) (lf 12282175639)) (node (lf 11216124835161333678096) (lf 9371810764144247308312) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716473472877395984) (lf 7527136373262611120182) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 13503584177088541343790) (lf 1103509463061299236) (lf 13503584177088541343790) (lf 13503584177088541343790)))) (node (node (node (lf 1597603) (lf 16376496348) (lf 8781325793804024987656) (lf 1597603)) (node (lf 6375596059) (lf 954862086109429812) (lf 8560262115688654241824) (lf 6375596059)) (node (lf 532525) (lf 1008892084880998428) (lf 532525) (lf 532525)) (node (lf 1558297154224275530) (lf 954868679756546112) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 112711552868493) (lf 3178789) (lf 8781532959386884407304) (lf 112711552868493)) (node (lf 29140078338083) (lf 112159514787912) (lf 8560289168072744091736) (lf 29140078338083)) (node (lf 55530505150469) (lf 8265006130714777223212) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709823844512) (lf 1144039658134208584) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 14161191059) (lf 3162463) (lf 6124994653782087483412) (lf 14161191059)) (node (lf 11745452195) (lf 702645109585575960) (lf 11745452195) (lf 11745452195)) (node (lf 5167996997) (lf 981883680853655604) (lf 5167996997) (lf 5167996997)) (node (lf 62129454243941) (lf 1103463281961631756) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10330573011789929414664) (lf 864774700399067160) (lf 6494001593950499291158) (lf 10330573011789929414664)) (node (lf 132504104607889) (lf 9150539907251877609496) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 1144014369366540342) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773452495) (lf 1103509463866605616) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 7231844327605877866504) (lf 13221568645)) (node (lf 53328528793625) (lf 100059450884107) (lf 8560145025396877279270) (lf 53328528793625)) (node (lf 69823216672799) (lf 9150539909450900865052) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305051) (lf 9150539929242110165056) (lf 15101305051) (lf 15101305051))) (node (node (lf 385055) (lf 3211569) (lf 6124985642184786214924) (lf 385055)) (node (lf 15369412773) (lf 1008918475777507404) (lf 15369412773) (lf 15369412773)) (node (lf 56629748359235) (lf 8265060173910305767468) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731139018789) (lf 9150666036628746534988) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 83417800140907063963435012) (lf 3359079) (lf 7305604288900155785236) (lf 83417800140907063963435012)) (node (lf 792728653582860428) (lf 810731499703140376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062970472097415308) (lf 8486457135990288580660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905372803301) (lf 1103478675661520916) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14563942553) (lf 810733703893778460) (lf 8560172038198548529174) (lf 14563942553)) (node (lf 12148056213) (lf 7084324429206577840156) (lf 12148056213) (lf 12148056213)) (node (lf 9003002018649834406036) (lf 954868679756480570) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974947) (lf 1103509465611436106) (lf 974947) (lf 974947)))) (node (node (node (lf 1630343) (lf 3326217) (lf 7010510420318724866056) (lf 1630343)) (node (lf 88521223381137) (lf 9060286522) (lf 8560145030894435418160) (lf 88521223381137)) (node (lf 4362592305) (lf 6715425585324827770924) (lf 4362592305) (lf 4362592305)) (node (lf 12913288357932668928030) (lf 9150666030031676768320) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 1695903) (lf 3350935) (lf 6125012663782550487052) (lf 1695903)) (node (lf 15503515811) (lf 1035947767908483083) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 819754092120686644) (lf 7047028807) (lf 7047028807)) (node (lf 61029942616135) (lf 9150612001129799385178) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 7305658332095684329492) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 83567716024344) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 9371972909123995729972) (lf 16040714439) (lf 16040714439)) (node (lf 130857051963562) (lf 1103472079396962336) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 981871590655615114) (lf 1080949681536499740) (lf 7969741122048971030554) (lf 981871590655615114)) (node (lf 105015642841255) (lf 8486313007608072929308) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966907031) (lf 139646433034298) (lf 14966907031) (lf 14966907031)) (node (lf 1108019663920054450) (lf 7453115184498247565320) (lf 1108019663920054450) (lf 1108019663920054450))))) (node (node (node (node (lf 1138821) (lf 2023607) (lf 5903633718300100444168) (lf 1138821)) (node (lf 720662262378037388) (lf 1080958477897957420) (lf 7010555469509138186272) (lf 720662262378037388)) (node (lf 4228341787) (lf 7527136358968959959068) (lf 4228341787) (lf 4228341787)) (node (lf 15101272277) (lf 1117015860944044090) (lf 15101272277) (lf 15101272277))) (node (node (lf 1663115) (lf 3326231) (lf 7231979435594699227144) (lf 1663115)) (node (lf 6644097059) (lf 1008911876090232839) (lf 8560181070686570725444) (lf 6644097059)) (node (lf 13624729795) (lf 918828887084318764) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 1035947767908483144) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 792721505079361672) (lf 3490125) (lf 8560054939110678544396) (lf 792721505079361672)) (node (lf 15637717129) (lf 1117019159478976523) (lf 15637717129) (lf 15637717129)) (node (lf 12175256455500821782538) (lf 864790089333997620) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 127008828350631) (lf 1103472077786349576) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6715326495144419672198) (lf 123154362793995) (lf 6493947550754970746902) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 1026904284635660312) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 8412580088802280210486) (lf 5704933395) (lf 5704933395)) (node (lf 17114734831) (lf 1103490771497566246) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1409359877) (lf 1720444884563640382) (lf 6493947543058389352456) (lf 1409359877)) (node (lf 10805829787) (lf 1008905281637974068) (lf 7010555471708161441828) (lf 10805829787)) (node (lf 368669) (lf 1116978477548503068) (lf 368669) (lf 368669)) (node (lf 122610379350219) (lf 1035933474257174592) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 112711552966797) (lf 3309861) (lf 8560181037701221892104) (lf 112711552966797)) (node (lf 10773348923200854310916) (lf 119856096297032) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 9150449846254446313516) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 1117024657037197384) (lf 6913024067) (lf 6913024067))) (node (node (lf 12013756563) (lf 3318163) (lf 7231799298206673846292) (lf 12013756563)) (node (lf 3288703019) (lf 8486204919017992585240) (lf 3288703019) (lf 3288703019)) (node (lf 1495237412451287052) (lf 1080962874132201524) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454243913) (lf 1103472078054785036) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 88520954929289) (lf 918817895927611416) (lf 8560036930209727168534) (lf 88520954929289)) (node (lf 3959873587) (lf 8486511163792654336024) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 9371900852629469298742) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7584211049) (lf 1103509464806129726) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8191075019440519381000) (lf 11074183301)) (node (lf 53328528744465) (lf 954863185621057590) (lf 7969885243834116915238) (lf 53328528744465)) (node (lf 140200686117047) (lf 8855446047466539712540) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 8412724209487914467392) (lf 15101305045) (lf 15101305045))) (node (node (lf 1187979) (lf 3391797) (lf 7231790286609372577804) (lf 1187979)) (node (lf 125905692565637) (lf 1080976069815566412) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736542807803314182) (lf 8412670155297269645356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307766132963) (lf 8855446078252865290324) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 117108257235091) (lf 3162479) (lf 8781343814799604269076) (lf 117108257235091)) (node (lf 1062946280693858444) (lf 7822230218754297856024) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 778319) (lf 8265123228703135580212) (lf 778319) (lf 778319)) (node (lf 1117024664621465828) (lf 1103500665894404116) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 50031738724379) (lf 85765799510027) (lf 8560181045397803286550) (lf 50031738724379)) (node (lf 34638307581975) (lf 8412490002516081475612) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054547) (lf 1035933474257109050) (lf 14967054547) (lf 14967054547)) (node (lf 679987) (lf 1103512766159634536) (lf 679987) (lf 679987)))) (node (node (node (lf 9739988966106397196292) (lf 3293453) (lf 7969741112153366380552) (lf 9739988966106397196292)) (node (lf 123705863938193) (lf 116557561364538) (lf 8191246178216592326704) (lf 123705863938193)) (node (lf 1441187619047604256) (lf 7527082324569524437036) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862875) (lf 981896874993221704) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1140957193) (lf 3195205) (lf 7231817308207136849932) (lf 1140957193)) (node (lf 8486322024707295297670) (lf 1026943869403299936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 7822239241346715402292) (lf 57729259986953) (lf 57729259986953)) (node (lf 56631493189671) (lf 9371981940512506298464) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7231979442191768993812) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 1008889885857628184) (lf 11745452199) (lf 11745452199)) (node (lf 7583948873) (lf 9150666023434607001652) (lf 7583948873) (lf 7583948873)) (node (lf 1941677) (lf 1103492970118201376) (lf 1941677) (lf 1941677))) (node (node (lf 18143888236565) (lf 810742494416699403) (lf 7231916395095520575514) (lf 18143888236565)) (node (lf 12953510069) (lf 819740897981153308) (lf 12953510069) (lf 12953510069)) (node (lf 999917878626533526) (lf 1080976068271767610) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2007221) (lf 8781280757807751200776) (lf 2007221) (lf 2007221)))))) (node (node (node (node (node (lf 155653) (lf 8523800679) (lf 6124985639985762959368) (lf 155653)) (node (lf 2214830101) (lf 864785695783780396) (lf 8560145018799807512602) (lf 2214830101)) (node (lf 2039991) (lf 864776894657544220) (lf 2039991) (lf 2039991)) (node (lf 1777753) (lf 1080980466318344250) (lf 1777753) (lf 1777753))) (node (node (lf 10268778629) (lf 3260687) (lf 7010528434717234380808) (lf 10268778629)) (node (lf 7084274890716363292816) (lf 125353654517818) (lf 8191237178713918963774) (lf 7084274890716363292816)) (node (lf 106115624206496) (lf 8486313016404165951532) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202833862815) (lf 1117004865827602504) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 3288473609) (lf 3260743) (lf 7010483400919983849484) (lf 3288473609)) (node (lf 1450151) (lf 1117015862219309152) (lf 1450151) (lf 1450151)) (node (lf 48933166948361) (lf 864790088797077556) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798886) (lf 9371981942711529554020) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 30238650327059) (lf 3219847) (lf 7453367392674450538516) (lf 30238650327059)) (node (lf 16040583343) (lf 864774696171208728) (lf 16040583343) (lf 16040583343)) (node (lf 7584096329) (lf 981884780365168694) (lf 7584096329) (lf 7584096329)) (node (lf 15906676909) (lf 1103475378200330276) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1335431) (lf 206716307046488) (lf 7010438362724686807048) (lf 1335431)) (node (lf 1302559) (lf 864790088797028363) (lf 7969849211738563002400) (lf 1302559)) (node (lf 32439015923739) (lf 8486367050803601473564) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711884953) (lf 1144039658134208570) (lf 16711884953) (lf 16711884953))) (node (node (lf 81000833945388945089052676) (lf 3277083) (lf 8560145008904202862600) (lf 81000833945388945089052676)) (node (lf 11476983971) (lf 1035933476740448320) (lf 8560289157077627813956) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1035922479140782124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212065) (lf 1035951066443415624) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1812127763) (lf 3391829) (lf 8560145011103226118156) (lf 1812127763)) (node (lf 1044931881714614408) (lf 1117024658312331376) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980291) (lf 8412580087702768582708) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 1103489669972656136) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 18143619768329) (lf 774702707851493400) (lf 7231844335302459260950) (lf 18143619768329)) (node (lf 11879686289) (lf 8265060162915189489688) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 918834384642572342) (lf 1794259) (lf 1794259)) (node (lf 140203907735759) (lf 1103478677137915946) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 4630618117) (lf 140204243271902) (lf 7969687068957837836296) (lf 4630618117)) (node (lf 12819095707) (lf 1035926879670681652) (lf 7305793448880598712356) (lf 12819095707)) (node (lf 35738356211759) (lf 8412634117704157593628) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 8043699256020504772672) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7527046286980775231620) (lf 3309863) (lf 8191327221019652587528) (lf 7527046286980775231620)) (node (lf 99517413499043) (lf 126450682888203) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839618) (lf 1008900880974020652) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892579) (lf 9371927886321861476428) (lf 1892579) (lf 1892579))) (node (node (lf 29139004465171) (lf 3490145) (lf 8781325800401094754324) (lf 29139004465171)) (node (lf 97318390292645) (lf 774702702684110872) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 8265060178308352278580) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642313) (lf 1103500665357533196) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 88520954912905) (lf 1026904286984699928) (lf 7305703369191469744150) (lf 88520954912905)) (node (lf 12282388627) (lf 8855464059666025971736) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 8486529194683838267446) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107241) (lf 1103512763743715396) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 73735) (lf 3547567) (lf 7305649318299359805448) (lf 73735)) (node (lf 87046201075363972785569808) (lf 1035927979182309430) (lf 7305793452179133595690) (lf 87046201075363972785569808)) (node (lf 864796144030826654) (lf 9150611967044938924060) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832738461) (lf 8486529200181396406336) (lf 14832738461) (lf 14832738461))) (node (node (lf 1302667) (lf 3522871) (lf 8559955859918876213260) (lf 1302667)) (node (lf 56628540203047) (lf 1026937272333533268) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503843527) (lf 8855446056262632734764) (lf 15503843527) (lf 15503843527)) (node (lf 130307497435301) (lf 9150611997831264501844) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 117108525703317) (lf 3309935) (lf 7231844334202947633172) (lf 117108525703317)) (node (lf 7449485359) (lf 9150395792063801491480) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8486511179185817124916) (lf 6375989319) (lf 6375989319)) (node (lf 16040878251) (lf 1103489670912180246) (lf 16040878251) (lf 16040878251))) (node (node (lf 85232590957989897410068490) (lf 954848891969896476) (lf 7231844337501482516506) (lf 85232590957989897410068490)) (node (lf 12282388647) (lf 7084360458003596869660) (lf 12282388647) (lf 12282388647)) (node (lf 14967054487) (lf 116553870278714) (lf 14967054487) (lf 14967054487)) (node (lf 2007219) (lf 6051162634893771505672) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 286731) (lf 16712130791) (lf 7305577260705321746440) (lf 286731)) (node (lf 121506840682651) (lf 1008900883591462956) (lf 7453376403172240179226) (lf 121506840682651)) (node (lf 1482905) (lf 981870486714007580) (lf 1482905) (lf 1482905)) (node (lf 66526426865737) (lf 1026940568519524410) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 106507) (lf 3195157) (lf 8191120055436793167880) (lf 106507)) (node (lf 8265006124671624741008) (lf 131950724382778) (lf 8560181067388035842110) (lf 8265006124671624741008)) (node (lf 5033746499) (lf 819749694074175532) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 1026937269984591944) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 401425) (lf 3195211) (lf 7969714092754625363980) (lf 401425)) (node (lf 1908903) (lf 1080989262411497483) (lf 1908903) (lf 1908903)) (node (lf 7047028745) (lf 981883680853540916) (lf 7047028745) (lf 7047028745)) (node (lf 135805726957799) (lf 9150666050922397696102) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10256632915856673923078) (lf 3408255) (lf 7969885233938512265236) (lf 10256632915856673923078)) (node (lf 11215908654132681342992) (lf 8412580072309605793816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644405983100600336) (lf 1080963973643714614) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 69826572574799) (lf 1103490771363348516) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 1597579) (lf 2007277) (lf 7969669054559328321544) (lf 1597579)) (node (lf 6375612447) (lf 98965375221812) (lf 7969885240535582031904) (lf 6375612447)) (node (lf 483373) (lf 918820090991411228) (lf 483373) (lf 483373)) (node (lf 1794139) (lf 1144046255204073530) (lf 1794139) (lf 1794139))) (node (node (lf 95117487743109) (lf 3211553) (lf 7969876220142187741192) (lf 95117487743109)) (node (lf 15235113123) (lf 1080969473014235200) (lf 8781623065464292442182) (lf 15235113123)) (node (lf 55530505183301) (lf 864785691287486508) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714764448) (lf 1035953265466703944) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10134659219) (lf 3359067) (lf 8560262104693537964044) (lf 10134659219)) (node (lf 10994520702000933650442) (lf 6641530511643681980440) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 9371810779537410097204) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266164902) (lf 1103503963624030216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 48930482233365) (lf 819738704125280280) (lf 8560009908611962896406) (lf 48930482233365)) (node (lf 12953460881) (lf 8412670144302153367576) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1026920777310076982) (lf 14698569875) (lf 14698569875)) (node (lf 16040911023) (lf 1103490772168654896) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9463472261) (lf 1148553160883421374) (lf 6125039683181291503624) (lf 9463472261)) (node (lf 14966841503) (lf 1116991671687872523) (lf 7305703377987562766374) (lf 14966841503)) (node (lf 69823350956063) (lf 8412670146501176623132) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253801626) (lf 9150503900445091135552) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 253963) (lf 3244331) (lf 5682263784414951669772) (lf 253963)) (node (lf 11611185285) (lf 136348770959432) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1116987273641525292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859747) (lf 9371972922318135263308) (lf 1859747) (lf 1859747))) (node (node (lf 46730922074117) (lf 3424613) (lf 6493947549655459119124) (lf 46730922074117)) (node (lf 130303739125901) (lf 8264916047727113371672) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 9371864822732938641460) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15638257893) (lf 1103472078591655956) (lf 15638257893) (lf 15638257893))) (node (node (lf 14563877013) (lf 1116976279532273688) (lf 8191210135125922136086) (lf 14563877013)) (node (lf 1387137825643986964) (lf 9150666008041444212760) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307415701) (lf 9372062982216054931510) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990128) (lf 1103509465343000646) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 1122439) (lf 3227913) (lf 8560027915313891016712) (lf 1122439)) (node (lf 106113677910169) (lf 105557411708935) (lf 7231979457584931782704) (lf 106113677910169)) (node (lf 9371810785588483047582) (lf 9150666010240467468316) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701855) (lf 8855473088855513284672) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1433735) (lf 3244351) (lf 6272568601973985820684) (lf 1433735)) (node (lf 10847144912193109417990) (lf 1117009265149542484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 9150620983040286703660) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074083391570215076) (lf 9371981933915436531796) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117108525670533) (lf 3359091) (lf 8191075026037589147668) (lf 117108525670533)) (node (lf 4228243495) (lf 8264961083723387158552) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 8486529193584326639668) (lf 14966972619) (lf 14966972619)) (node (lf 130857723248810) (lf 1103469879971020826) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 120407194820755) (lf 1026906483658555403) (lf 6494001596149522546714) (lf 120407194820755)) (node (lf 12282290327) (lf 8043591149838238384156) (lf 12282290327) (lf 12282290327)) (node (lf 14967005383) (lf 126450682888250) (lf 14967005383) (lf 14967005383)) (node (lf 1859795) (lf 7010393326728413020168) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 548899) (lf 17114783927) (lf 8559955857719852957704) (lf 548899)) (node (lf 121506840682645) (lf 1035922481624170540) (lf 7305649331493499338784) (lf 121506840682645)) (node (lf 16711688345) (lf 1116978477548388380) (lf 16711688345) (lf 16711688345)) (node (lf 53332287234073) (lf 1026943867054456890) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1155211) (lf 3227927) (lf 7453277314084833198088) (lf 1155211)) (node (lf 2885984291) (lf 139647305891898) (lf 8781695118660283990078) (lf 2885984291)) (node (lf 13624713411) (lf 9371765739143089799212) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 1144030862041055304) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 10805715081) (lf 3342667) (lf 8560027917512914272268) (lf 10805715081)) (node (lf 15637815461) (lf 1144039658134208523) (lf 15637815461) (lf 15637815461)) (node (lf 50033081294923) (lf 1080962874132086836) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608413863) (lf 1103464381204840456) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671546515) (lf 100064618266635) (lf 5903651740395191353366) (lf 10671546515)) (node (lf 11216124835161333661712) (lf 918817891968155672) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728595) (lf 7822284278442500816950) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332299202606) (lf 1103512761596231716) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 7158066364012550996100) (lf 2089087) (lf 5903651732698609958920) (lf 7158066364012550996100)) (node (lf 4228112407) (lf 954862082686615563) (lf 7305658340891777351716) (lf 4228112407)) (node (lf 532509) (lf 1026906483658915868) (lf 532509) (lf 532509)) (node (lf 1558297154224275482) (lf 981890277923422272) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 95118293049477) (lf 3195173) (lf 7453376393276635529224) (lf 95118293049477)) (node (lf 29140078338053) (lf 116557292929096) (lf 8781695132953935151192) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 8412580083304722071596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1080990361923141704) (lf 1859683) (lf 1859683))) (node (node (lf 10403111059) (lf 3211615) (lf 6272568606372032331796) (lf 10403111059)) (node (lf 783720904639398026) (lf 7822122132363240767512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996941) (lf 1008905279020531764) (lf 5167996941) (lf 5167996941)) (node (lf 66527500755045) (lf 1103464381473275916) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10330573015638421454856) (lf 864774700667502616) (lf 7231871356900223533078) (lf 10330573015638421454856)) (node (lf 8855301943827497320592) (lf 9371900836136794882072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972254741) (lf 8265096208204882935862) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452463) (lf 1103512762401538096) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 7305631303900850290696) (lf 10000375941)) (node (lf 35736342732825) (lf 100064886734902) (lf 7305793449980110340134) (lf 35736342732825)) (node (lf 96111964126363120197550110) (lf 9371900838335818137628) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 9371900858127027437632) (lf 14832853205) (lf 14832853205))) (node (node (lf 647199) (lf 3244337) (lf 6272559594774731063308) (lf 647199)) (node (lf 15369281669) (lf 1026932874287022156) (lf 15369281669) (lf 15369281669)) (node (lf 56630151028807) (lf 8855355984270085161004) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603338648727339076) (lf 9372026965513663807564) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 83418980732527781374738436) (lf 3457383) (lf 7453178241490100633620) (lf 83418980732527781374738436)) (node (lf 1062946280693907620) (lf 7084360455804573614104) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 8855392017465150701620) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 1103486372243030036) (lf 16175145189) (lf 16175145189))) (node (node (lf 14563877001) (lf 810733698323546123) (lf 7453376400973216923670) (lf 14563877001)) (node (lf 1098977826827436180) (lf 774704902646890524) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 981890277923356730) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974931) (lf 1103503968992739416) (lf 974931) (lf 974931)))) (node (node (node (lf 1122313) (lf 3178765) (lf 7231871349203642138632) (lf 1122313)) (node (lf 106113677893785) (lf 9328721978) (lf 7305793455477668479024) (lf 106113677893785)) (node (lf 4362592289) (lf 810742494819418156) (lf 4362592289) (lf 4362592289)) (node (lf 12913288357382577569822) (lf 9372026958916594040896) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1695919) (lf 3522881) (lf 6272586616372495335436) (lf 1695919)) (node (lf 15503581351) (lf 1080983766396960858) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 7084369478396991160372) (lf 4899528713) (lf 4899528713)) (node (lf 61029942616103) (lf 8855473103149164445786) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7305676346494193844244) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 918817891968040984) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8855473082258443518004) (lf 16040845519) (lf 16040845519)) (node (lf 1974509) (lf 1103473178908606496) (lf 1974509) (lf 1974509))) (node (node (lf 981870491076804746) (lf 1080949681804935196) (lf 6494019610548032061466) (lf 981870491076804746)) (node (lf 105015642742935) (lf 8855247889082935050268) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716375) (lf 954875276826345530) (lf 16577716375) (lf 16577716375)) (node (lf 2040053) (lf 7969624018563054534664) (lf 2040053) (lf 2040053))))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 6051207670890045292552) (lf 1204357)) (node (lf 990879889489084564) (lf 1116987274916986924) (lf 7305703374689027883040) (lf 990879889489084564)) (node (lf 3959840795) (lf 7822284264148849655836) (lf 3959840795) (lf 3959840795)) (node (lf 16711885013) (lf 1144037459110920250) (lf 16711885013) (lf 16711885013))) (node (node (lf 1155085) (lf 3490073) (lf 7305766411889671651336) (lf 1155085)) (node (lf 11208532131) (lf 1008911878707740736) (lf 7969903274725300846660) (lf 11208532131)) (node (lf 14161600707) (lf 954857684640153644) (lf 14161600707) (lf 14161600707)) (node (lf 6510338081) (lf 1080983764853276744) (lf 6510338081) (lf 6510338081))) (node (node (lf 1204243) (lf 3178833) (lf 7010555458514021908492) (lf 1204243)) (node (lf 1450121) (lf 1117019160754192486) (lf 1450121) (lf 1450121)) (node (lf 12175256455500754599946) (lf 7527136372163099492404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805726941383) (lf 1103473177297993736) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1253401) (lf 126452897726475) (lf 7010456384819777716246) (lf 1253401)) (node (lf 12953460911) (lf 1080947480969412632) (lf 12953460911) (lf 12953460911)) (node (lf 1745107) (lf 8486367065097252634678) (lf 1745107) (lf 1745107)) (node (lf 16175194319) (lf 1103492970520854566) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 2483101701) (lf 1720444884563509310) (lf 7010456377123196321800) (lf 2483101701)) (node (lf 10805829783) (lf 1008905279020367883) (lf 8560081973902582349860) (lf 10805829783)) (node (lf 11658630516849915559964) (lf 1144000075715379228) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 122610379350171) (lf 1080969471201968192) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 6346382602072256233604) (lf 3162407) (lf 8781541966586139164680) (lf 6346382602072256233604)) (node (lf 10773348927598900822020) (lf 123154362794056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 9371810775139363586092) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 1144046255204073544) (lf 15504023779) (lf 15504023779))) (node (node (lf 14161240211) (lf 3342687) (lf 7305586274501646270484) (lf 14161240211)) (node (lf 26941055131661) (lf 8855139800492854706200) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1116991671688036404) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500755017) (lf 1103473177566429196) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805780631) (lf 954846692946640920) (lf 6494019608349008805910) (lf 10805780631)) (node (lf 12282405043) (lf 8855446045267516456984) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 8855419040162426601526) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 62129856913457) (lf 1103490773510832196) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 8560009900915381501960) (lf 13221666949)) (node (lf 53330676293657) (lf 981884783385329718) (lf 8191246172719034187814) (lf 53330676293657)) (node (lf 140200686117039) (lf 9150593952646429409308) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305037) (lf 8486511185782886891584) (lf 15101305037) (lf 15101305037))) (node (node (lf 1187975) (lf 3522869) (lf 7305577262904345001996) (lf 1187975)) (node (lf 125906229436549) (lf 1080976070084001868) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106405347334) (lf 8486457131592242069548) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425541) (lf 9150593983432754987092) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 99516339626131) (lf 3211631) (lf 6125039689778361270292) (lf 99516339626131)) (node (lf 1433647) (lf 8264952076524132401176) (lf 1433647) (lf 1433647)) (node (lf 909391) (lf 8412697181293080428596) (lf 909391) (lf 909391)) (node (lf 16040960203) (lf 1103509461987557396) (lf 16040960203) (lf 16040960203))) (node (node (lf 50031738740763) (lf 85771235573788) (lf 8560289131788860375062) (lf 50031738740763)) (node (lf 65424633159703) (lf 8855211860285916020764) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564352199) (lf 1080969471201902650) (lf 14564352199) (lf 14564352199)) (node (lf 1666396739890462770) (lf 5460866824533992112136) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 79791760533807327459983364) (lf 3326221) (lf 8191102041038283653128) (lf 79791760533807327459983364)) (node (lf 123708011454621) (lf 119852807700491) (lf 8560181059691454447664) (lf 123708011454621)) (node (lf 12953575601) (lf 7822230229749414133804) (lf 12953575601) (lf 12953575601)) (node (lf 15101321423) (lf 1008918473160097864) (lf 15101321423) (lf 15101321423))) (node (node (lf 2214731789) (lf 3227973) (lf 7305604284502109274124) (lf 2214731789)) (node (lf 11879637157) (lf 1035951068658057312) (lf 11879637157) (lf 11879637157)) (node (lf 5973286981) (lf 8264961099116549947444) (lf 5973286981) (lf 5973286981)) (node (lf 65428391780423) (lf 9150666047623862812768) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7822230220957885309060) (lf 3473785) (lf 7305766418486741418004) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 1026904284635545624) (lf 12819226795) (lf 12819226795)) (node (lf 6510190665) (lf 864791188308705334) (lf 6510190665) (lf 6510190665)) (node (lf 16175177957) (lf 1103500666699710496) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143888236557) (lf 810742500255236140) (lf 7305703371390492999706) (lf 18143888236557)) (node (lf 1499317) (lf 7084369465202851627036) (lf 1499317) (lf 1499317)) (node (lf 1108007568621060246) (lf 1117004865827602490) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2023543) (lf 5534689829625983565832) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 286725) (lf 8523800631) (lf 6493920521460625080328) (lf 286725)) (node (lf 10477894764999764770828) (lf 94562832187403) (lf 7305793443383040573466) (lf 10477894764999764770828)) (node (lf 1581237) (lf 85766739279900) (lf 1581237) (lf 1581237)) (node (lf 53332287332425) (lf 1117009263874179130) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 10268844169) (lf 3293455) (lf 7231889363602151653384) (lf 10268844169)) (node (lf 8264866511433774596240) (lf 126450682773515) (lf 8560172060188781084734) (lf 8264866511433774596240)) (node (lf 1597507) (lf 8855247897879028072492) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 1144026463994478664) (lf 14967070927) (lf 14967070927))) (node (node (lf 139273) (lf 3293511) (lf 7231844329804901122060) (lf 139273)) (node (lf 11879637129) (lf 1144037459715145824) (lf 11879637129) (lf 11879637129)) (node (lf 57729259970569) (lf 98960878813236) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777123) (lf 9150666049822886068324) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 84022336846697872777953286) (lf 3416479) (lf 7969876226739257507860) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 7822284261949826400280) (lf 1450033) (lf 1450033)) (node (lf 6510157841) (lf 1008906378532044854) (lf 6510157841) (lf 6510157841)) (node (lf 15906480301) (lf 1103478676735262756) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597575) (lf 16712130793) (lf 7231799291609604079624) (lf 1597575)) (node (lf 2214846491) (lf 864790093830291508) (lf 8560145022098342395936) (lf 2214846491)) (node (lf 11584834533905444192282) (lf 8855301932278463594524) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136904298930389) (lf 1117019159478976570) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 81000834017446539126980612) (lf 3293467) (lf 8781505937789120135176) (lf 81000834017446539126980612)) (node (lf 12013854883) (lf 1080969471201902599) (lf 8781695121958818873412) (lf 12013854883)) (node (lf 1613893) (lf 1080958476085575724) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1080987063388209224) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3422740499) (lf 3424597) (lf 7305793435686459179020) (lf 3422740499)) (node (lf 1400875) (lf 1144046255808168048) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 8486367063997741006900) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 1103490769484300296) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 48930482233367) (lf 774702708119928856) (lf 7305631311597431685142) (lf 48930482233367)) (node (lf 16174686381) (lf 8412634115505134338072) (lf 16174686381) (lf 16174686381)) (node (lf 1728707) (lf 954863182198407222) (lf 1728707) (lf 1728707)) (node (lf 140203907735727) (lf 1103500667370799146) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 2483200005) (lf 140204243271870) (lf 8191047997842755108872) (lf 2483200005)) (node (lf 14966579355) (lf 1080962875676033076) (lf 7969876235535350530084) (lf 14966579355)) (node (lf 35738356211743) (lf 8855355975473992138780) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 8265060184905422045248) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 253969) (lf 3326247) (lf 8560262102494514708488) (lf 253969)) (node (lf 125905692565667) (lf 126453166161992) (lf 125905692565667) (lf 125905692565667)) (node (lf 954875284410613892) (lf 1026915279751938092) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 9150593979034708475980) (lf 15504007363) (lf 15504007363))) (node (node (lf 29139004497941) (lf 3514795) (lf 5903651739295679725588) (lf 29139004497941)) (node (lf 97318390292621) (lf 7084324427007554584600) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 8412634130898297126964) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 1103509461450686476) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10805780629) (lf 1035911486239457304) (lf 7231979443291280621590) (lf 10805780629)) (node (lf 819754100241744018) (lf 9150611964845915668504) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 117112149942421) (lf 9150611981338590085174) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 1103492972668338246) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 188423) (lf 3383707) (lf 7453223270889304653832) (lf 188423)) (node (lf 88521357631641) (lf 1080963975187660854) (lf 7969876238833885413418) (lf 88521357631641)) (node (lf 1144019871287656622) (lf 9371972895929856196636) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1826911) (lf 8855464081656258527296) (lf 1826911) (lf 1826911))) (node (node (lf 1433739) (lf 3391803) (lf 8781316788803793485836) (lf 1433739)) (node (lf 10846928735012479320070) (lf 1035944469373550603) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 9150593961442522431532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074085041039229124) (lf 9371972926716181774420) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 117108257235077) (lf 3342703) (lf 7305631310497920057364) (lf 117108257235077)) (node (lf 3154468903) (lf 9371756720948718764056) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 8855446060660679245876) (lf 7449731143) (lf 7449731143)) (node (lf 16040681643) (lf 1103490770423824406) (lf 16040681643) (lf 16040681643))) (node (node (lf 87421711769747) (lf 954848892238331932) (lf 7305631313796454940698) (lf 87421711769747)) (node (lf 12282388631) (lf 810733699665920028) (lf 12282388631) (lf 12282388631)) (node (lf 16577667271) (lf 119852807815226) (lf 16577667271) (lf 16577667271)) (node (lf 2023651) (lf 6124949611188743929864) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 548875) (lf 2040055) (lf 7453151213295266594824) (lf 548875)) (node (lf 86322065875085) (lf 1026915279751708683) (lf 7969885237237047148570) (lf 86322065875085)) (node (lf 2039989) (lf 1008892084880883740) (lf 2039989) (lf 2039989)) (node (lf 48933972287513) (lf 1080983764853276730) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 221195) (lf 3277077) (lf 7010555456314998652936) (lf 221195)) (node (lf 8265006124671490523280) (lf 136347495383051) (lf 8560262132181328658494) (lf 8265006124671490523280)) (node (lf 5570617411) (lf 7084369473998944649260) (lf 5570617411) (lf 5570617411)) (node (lf 140202699612319) (lf 1035944469373550664) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9731940489) (lf 3244363) (lf 8560009903114404757516) (lf 9731940489)) (node (lf 15637733513) (lf 1080989264223535204) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745161) (lf 1008905279020417076) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407277777095) (lf 9372026979807314968678) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10256632915856606773254) (lf 3441023) (lf 8191246162823429537812) (lf 10256632915856606773254)) (node (lf 11216124835161333678124) (lf 8855301930079440338968) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12396716463577138528272) (lf 1116992771199549494) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 69826572574767) (lf 1103500666968145956) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1335443) (lf 2007261) (lf 8191029983444245594120) (lf 1335443)) (node (lf 2080595991) (lf 918833289090400308) (lf 8191246169420499304480) (lf 2080595991)) (node (lf 483357) (lf 954848888547246108) (lf 483357) (lf 483357)) (node (lf 52232909905947) (lf 1144050653250650170) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 95118293082253) (lf 3244321) (lf 8191237149027105013768) (lf 95118293082253)) (node (lf 8338730055520019054755) (lf 1116998270033264704) (lf 8560289158177139441734) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 7527136367765052981292) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709958095008) (lf 1080989262411497544) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10403094675) (lf 3391835) (lf 5682272796012252938260) (lf 10403094675)) (node (lf 11745468587) (lf 702645108646051864) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 918833285130944564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 1103509461182251016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 48929945329673) (lf 83571943882776) (lf 6125057705276382412822) (lf 48929945329673)) (node (lf 16174817457) (lf 8486457120597125791768) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 1080963973643829302) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 1103492971191943216) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 6493974564656153624584) (lf 10000343173)) (node (lf 8191210140627843104918) (lf 1116991672963498036) (lf 7305766428382346068006) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 8486457122796149047324) (lf 69823216705591) (lf 69823216705591)) (node (lf 990912328639266970) (lf 9371864829330008408128) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 385035) (lf 3309867) (lf 5903624713299868942348) (lf 385035)) (node (lf 15369347237) (lf 139647037456456) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839556) (lf 1144008871808401452) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 8855473095452583051340) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3457381) (lf 7010456383720266088468) (lf 46732801155093)) (node (lf 130304007577741) (lf 9150359763266782461976) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464460) (lf 8265096207105371308084) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145191) (lf 1103473178103300116) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805780617) (lf 1143997877296545816) (lf 8560145016600784257046) (lf 10805780617)) (node (lf 12148170917) (lf 6641602571436743295004) (lf 12148170917) (lf 12148170917)) (node (lf 121510330671253) (lf 105557948629050) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124957360) (lf 1103512763877933126) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 1237127) (lf 3260681) (lf 6272640657369000624136) (lf 1237127)) (node (lf 123705863954585) (lf 105557411708939) (lf 7305766433879904206896) (lf 123705863954585)) (node (lf 1144019320927797406) (lf 9372026939125384740892) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12913153249393756454942) (lf 9150620994035402981440) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1695879) (lf 3277119) (lf 6493929530858903093260) (lf 1695879)) (node (lf 88859811120685952352403462) (lf 1144030862645379156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 9371981911925203976236) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 9150666041026793046100) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136348821) (lf 3391859) (lf 8560009907512451268628) (lf 117110136348821)) (node (lf 7449468967) (lf 9371765728147973521432) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8855464075059188760628) (lf 16040714443) (lf 16040714443)) (node (lf 130857723052202) (lf 1103489671180615706) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 711654513434574986) (lf 1026906486276390940) (lf 7231871359099246788634) (lf 711654513434574986)) (node (lf 16577388711) (lf 8264952078723155656732) (lf 16577388711) (lf 16577388711)) (node (lf 14967005335) (lf 131948912115770) (lf 14967005335) (lf 14967005335)) (node (lf 1859763) (lf 7231754255613330292744) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023655) (lf 8781316786604770230280) (lf 77978150488493595035746308)) (node (lf 121506840682637) (lf 1080958477629521964) (lf 7305658338692754096160) (lf 121506840682637)) (node (lf 2039961) (lf 1144000075715264540) (lf 2039961) (lf 2039961)) (node (lf 66526963769369) (lf 1035951066443415610) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1269899) (lf 3277079) (lf 7969786148149640167432) (lf 1269899)) (node (lf 2886000675) (lf 105562176553024) (lf 7969885260326791331908) (lf 2886000675)) (node (lf 14161584323) (lf 864785690750566444) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1008926169741606984) (lf 1843297) (lf 1843297))) (node (node (lf 11879456905) (lf 3391821) (lf 7305658327697637818380) (lf 11879456905)) (node (lf 1351817) (lf 1080990361923141643) (lf 1351817) (lf 1351817)) (node (lf 99739700883462732043010058) (lf 1116991671687921716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 1103466580228128776) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12282159251) (lf 9060286475) (lf 6125012669280108625942) (lf 12282159251)) (node (lf 11879702701) (lf 954846689523990552) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 8043645207327418089526) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538181550126) (lf 1103478676869480486) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 1089541) (lf 69826438225983) (lf 6125012661583527231496) (lf 1089541)) (node (lf 6375596055) (lf 954862086377865268) (lf 7305676355290286866468) (lf 6375596055)) (node (lf 434221) (lf 1035913683047874588) (lf 434221) (lf 434221)) (node (lf 1558297154224209946) (lf 1008911876090298432) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112710479093893) (lf 3227941) (lf 7969885227341442498568) (lf 112710479093893)) (node (lf 55528894341157) (lf 116557561364552) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 8486367059599694495788) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1117019159478976584) (lf 6913040483) (lf 6913040483))) (node (node (lf 12013723795) (lf 3244383) (lf 6493929535256949604372) (lf 12013723795)) (node (lf 1417261) (lf 8264843990133075312664) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1026919677798449204) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 1103466580496564236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10330573015638421438472) (lf 83571943997464) (lf 7305658333195195957270) (lf 10330573015638421438472)) (node (lf 1466419) (lf 9371927857734559154200) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 8855392018564662329398) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 9372026984762097385646) (lf 1103490773108179006) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 7453205256490795139080) (lf 11074117765)) (node (lf 53328528777241) (lf 864791193073483830) (lf 7969876236634862157862) (lf 53328528777241)) (node (lf 96114251527134608588390430) (lf 9150566931048665137180) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853197) (lf 8265123235300205346880) (lf 14832853197) (lf 14832853197))) (node (node (lf 647215) (lf 3309873) (lf 6493920523659648335884) (lf 647215)) (node (lf 99517413499013) (lf 1026932874555457612) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027628456416746422278) (lf 9371864818334892130348) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1603338648727339044) (lf 8412724220483030745172) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 83418980840616371454885892) (lf 3309929) (lf 7969687075554907602964) (lf 83418980840616371454885892)) (node (lf 1062946280693907596) (lf 810731500642664472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 647243) (lf 9150539922645040398388) (lf 647243) (lf 647243)) (node (lf 16712016101) (lf 1103489670777962516) (lf 16712016101) (lf 16712016101))) (node (node (lf 7969714099905612644488) (lf 810733704162213916) (lf 7969885235038023893014) (lf 7969714099905612644488)) (node (lf 1499191) (lf 7527046286976412385308) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1008911876090232890) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 1103509466550960216) (lf 811091) (lf 811091)))) (node (node (node (lf 40133852209157) (lf 3195149) (lf 7305658325498614562824) (lf 40133852209157)) (node (lf 123705863938201) (lf 112155286781963) (lf 7969876242132420296752) (lf 123705863938201)) (node (lf 35738356162593) (lf 7084360466799689891884) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 9372062987713613070400) (lf 15101321435) (lf 15101321435))) (node (node (lf 7600842271574581133446) (lf 3547567) (lf 6493947545257412608012) (lf 7600842271574581133446)) (node (lf 15503646887) (lf 1117012563684425818) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745223) (lf 819754093060210740) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273252903) (lf 9150612004428334268512) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 7305703368091958116372) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 954846689523875864) (lf 12819243183) (lf 12819243183)) (node (lf 5302231113) (lf 9150620987438333214772) (lf 5302231113) (lf 5302231113)) (node (lf 1941733) (lf 1103478676466827296) (lf 1941733) (lf 1941733))) (node (node (lf 981871590588432522) (lf 1116978478823964700) (lf 7231889373497756303386) (lf 981871590588432522)) (node (lf 135802505322663) (lf 9150395794262824747036) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577519767) (lf 981896874993221690) (lf 16577519767) (lf 16577519767)) (node (lf 2007269) (lf 8190984947447971807240) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1335429) (lf 1693419988264484952) (lf 6124994647185017716744) (lf 1335429)) (node (lf 990879889489084556) (lf 819754091852234763) (lf 8781442900588476366880) (lf 990879889489084556)) (node (lf 3959775259) (lf 8043645193033766928412) (lf 3959775259) (lf 3959775259)) (node (lf 14564368537) (lf 1035953265466703930) (lf 14564368537) (lf 14564368537))) (node (node (lf 24740957921293) (lf 3522841) (lf 7453340364479616499720) (lf 24740957921293)) (node (lf 11476967587) (lf 1008911876090232843) (lf 8560199085085080240196) (lf 11476967587)) (node (lf 15235342531) (lf 981879282807029804) (lf 15235342531) (lf 15235342531)) (node (lf 6510288929) (lf 1117012562409111624) (lf 6510288929) (lf 6510288929))) (node (node (lf 1543675923) (lf 3211601) (lf 8560081960708442816524) (lf 1543675923)) (node (lf 1908913) (lf 1144040757645852683) (lf 1908913) (lf 1908913)) (node (lf 120410416455883) (lf 7822284277342989189172) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941351) (lf 1103475376321282056) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 18143619768341) (lf 131950455947275) (lf 7305604289999667413014) (lf 18143619768341)) (node (lf 16174686383) (lf 1116976278525247512) (lf 16174686383) (lf 16174686383)) (node (lf 14698586323) (lf 8855301946572114755638) (lf 14698586323) (lf 14698586323)) (node (lf 16175194287) (lf 1103500667102363686) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630585349) (lf 140204310388959) (lf 7231817306008113594376) (lf 4630585349)) (node (lf 12819112095) (lf 1026919677798285323) (lf 7305766427282834440228) (lf 12819112095)) (node (lf 1564735) (lf 7822338307344378200092) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1116998268757803072) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 7526974222789667537028) (lf 3211559) (lf 7969903241739952013320) (lf 7526974222789667537028)) (node (lf 88255274414894044026257412) (lf 125353386082376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 918828887084433452) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876195) (lf 1144050653250650184) (lf 1876195) (lf 1876195))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 7969669061156398088212) (lf 7748434236364146507923)) (node (lf 24741897609229) (lf 9150287705672744402968) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1144013269854912564) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642341) (lf 1103475376589717516) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268893321) (lf 954846693215076376) (lf 7231889371298733047830) (lf 10268893321)) (node (lf 12148170915) (lf 9150593950447406153752) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 8855446061760190873654) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7584210993) (lf 1103500669115629636) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 6272631650169745866760) (lf 13221798021)) (node (lf 87045020344130017658339344) (lf 1008906381149601846) (lf 8560181054193896308774) (lf 87045020344130017658339344)) (node (lf 140200686117023) (lf 9371954881531346681884) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101304989) (lf 8855446067257749012544) (lf 15101304989) (lf 15101304989))) (node (node (lf 1302673) (lf 3359031) (lf 7453151215494289850380) (lf 1302673)) (node (lf 8412526040113556504708) (lf 1117004866834595916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 9150539918246993887276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 9371954912317672259668) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117108525670547) (lf 3244399) (lf 6272613642368306118676) (lf 117108525670547)) (node (lf 3288719403) (lf 8412526029114077249560) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8855419039062914973748) (lf 5302214727) (lf 5302214727)) (node (lf 16040960171) (lf 1103472078725873686) (lf 16040960171) (lf 16040960171))) (node (node (lf 85231410240267290920763402) (lf 864776899690758172) (lf 6125039693076896153626) (lf 85231410240267290920763402)) (node (lf 11437512784544503578662) (lf 9150359765465805717532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352151) (lf 1116998268757737530) (lf 14564352151) (lf 14564352151)) (node (lf 2023669) (lf 5534653800828964536328) (lf 2023669) (lf 2023669)))) (node (node (node (lf 9740205138888510980100) (lf 3162383) (lf 8560036922513145774088) (lf 9740205138888510980100)) (node (lf 123705863905425) (lf 119856096297018) (lf 8560262124484747264048) (lf 123705863905425)) (node (lf 12953575585) (lf 8043591158634331406380) (lf 12953575585) (lf 12953575585)) (node (lf 17114603743) (lf 1026932871938015304) (lf 17114603743) (lf 17114603743))) (node (node (lf 3288473613) (lf 3162439) (lf 7969687071156861091852) (lf 3288473613)) (node (lf 1368229) (lf 1035951066443415563) (lf 1368229) (lf 1368229)) (node (lf 7047028805) (lf 8412535051706494795828) (lf 7047028805) (lf 7047028805)) (node (lf 61029808136231) (lf 9372063005305799114848) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1237015) (lf 3506553) (lf 7969849205141493235732) (lf 1237015)) (node (lf 16040452267) (lf 1080947480969297944) (lf 16040452267) (lf 16040452267)) (node (lf 7583932489) (lf 100060390441014) (lf 7583932489) (lf 7583932489)) (node (lf 16175177933) (lf 1103503965234642976) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214830107) (lf 94561892663303) (lf 7453277323980437848090) (lf 2214830107)) (node (lf 1581239) (lf 819740898920677404) (lf 1581239) (lf 1581239)) (node (lf 1108004269683425430) (lf 1144026463994478650) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8523817079) (lf 5682263782215928414216) (lf 8523817079) (lf 8523817079)))))) (node (node (node (node (node (lf 548869) (lf 7986798647) (lf 7010429355525432049672) (lf 548869)) (node (lf 88521223397525) (lf 94567328710700) (lf 7969876230037792391194) (lf 88521223397525)) (node (lf 12953493657) (lf 918820090991296540) (lf 12953493657) (lf 12953493657)) (node (lf 66526963769429) (lf 1144030862041055290) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 684626317392527492) (lf 3326223) (lf 7305676339897124077576) (lf 684626317392527492)) (node (lf 8265006124671624773784) (lf 126453166161978) (lf 8781532989073698357310) (lf 8265006124671624773784)) (node (lf 4765294659) (lf 9150395803058917769260) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 981901273039798344) (lf 17114587355) (lf 17114587355))) (node (node (lf 3288604689) (lf 3342663) (lf 7305631306099873546252) (lf 3288604689)) (node (lf 15637815463) (lf 1035953265466703883) (lf 15637815463) (lf 15637815463)) (node (lf 7047159881) (lf 918833285130829876) (lf 7047159881) (lf 7047159881)) (node (lf 128108608643271) (lf 9372026978707803340900) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10256524826167014998022) (lf 3359103) (lf 8560172037099036901396) (lf 10256524826167014998022)) (node (lf 62126769446959) (lf 8043645190834743672856) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583899665) (lf 1026920777309962294) (lf 7583899665) (lf 7583899665)) (node (lf 1957999) (lf 1103486373316771876) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1204363) (lf 16712016089) (lf 7305586267904576503816) (lf 1204363)) (node (lf 2214846487) (lf 98965106786356) (lf 7305793446681575456800) (lf 2214846487)) (node (lf 532539) (lf 9150449837458353291292) (lf 532539) (lf 532539)) (node (lf 123709622493337) (lf 1144040757645852730) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 81000834017453136398098442) (lf 3391773) (lf 7305793433487435923464) (lf 81000834017453136398098442)) (node (lf 15235080355) (lf 1080969472745799744) (lf 8191327255104513048646) (lf 15235080355)) (node (lf 46734143692867) (lf 1116987273641410604) (lf 46734143692867) (lf 46734143692867)) (node (lf 123709890961569) (lf 1117015860944044104) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5570224147) (lf 3473749) (lf 7969876222341210996748) (lf 5570224147)) (node (lf 90067113590792198824411146) (lf 1144050654123114616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 8855301945472603127860) (lf 13893198019) (lf 13893198019)) (node (lf 8781695141208057757862) (lf 1103492968507588616) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 48929945346057) (lf 810731504870522904) (lf 7969714098252183502870) (lf 48929945346057)) (node (lf 106114751766673) (lf 8855355973274968883224) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 981884780365283382) (lf 1728659) (lf 1728659)) (node (lf 17114718439) (lf 1103509463463952426) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630683653) (lf 140204243140798) (lf 8559982879317617229832) (lf 4630683653)) (node (lf 12819095703) (lf 1080962874132037643) (lf 7969885242734605287460) (lf 12819095703)) (node (lf 69823350956087) (lf 9150503880653881835548) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867210) (lf 8486421113790339317824) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 385041) (lf 3162411) (lf 8560289124092278980616) (lf 385041)) (node (lf 125906229436579) (lf 131950724382792) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 1035922479140896812) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007331) (lf 8855464088253328293964) (lf 15504007331) (lf 15504007331))) (node (node (lf 46731190542357) (lf 3375461) (lf 6125012668180596998164) (lf 46731190542357)) (node (lf 95119232770189) (lf 774702703623634968) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 8855355988668131672116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132506789404901) (lf 1103512759985618956) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10268876937) (lf 1035911484024225803) (lf 7305766419586253045782) (lf 10268876937)) (node (lf 1482805) (lf 9371972893730832941080) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 9371972910223507357750) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507124990184) (lf 1103500669249847366) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 319495) (lf 3178761) (lf 7969732104954111623176) (lf 319495)) (node (lf 106113677910173) (lf 1116992772475125814) (lf 8560172049193664806954) (lf 106113677910173)) (node (lf 1144019871287656606) (lf 8855473069064303984668) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825498701915) (lf 9150611986836148224064) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1695883) (lf 3178813) (lf 5682272791614206427148) (lf 1695883)) (node (lf 10847144907794593103878) (lf 1080980467862077524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 9150611975841031946284) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 8855473099850629562452) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117110136316053) (lf 3457393) (lf 7453205263087864905748) (lf 117110136316053)) (node (lf 4228243499) (lf 819738698957897752) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 9150593965840568942644) (lf 7449862223) (lf 7449862223)) (node (lf 15235375275) (lf 1103500666028621846) (lf 15235375275) (lf 15235375275))) (node (node (lf 120407194837147) (lf 1008892087498440732) (lf 7969714100451206758426) (lf 120407194837147)) (node (lf 12819292327) (lf 7527082315773431414812) (lf 12819292327) (lf 12819292327)) (node (lf 14564253847) (lf 123151745351738) (lf 14564253847) (lf 14564253847)) (node (lf 2023635) (lf 6272523563778688778248) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 286739) (lf 17114783975) (lf 7969660047360073564168) (lf 286739)) (node (lf 121506572230797) (lf 1026915282369413164) (lf 8560181047596826542106) (lf 121506572230797)) (node (lf 1581209) (lf 1026906483658801180) (lf 1581209) (lf 1581209)) (node (lf 66526426865689) (lf 1117012562409111610) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 352267) (lf 3162391) (lf 7231916385199915925512) (lf 352267)) (node (lf 1335331) (lf 136348770959418) (lf 8781623061066245931070) (lf 1335331)) (node (lf 6644359235) (lf 819749695013699628) (lf 6644359235) (lf 6644359235)) (node (lf 17114587343) (lf 1080980466318344264) (lf 17114587343) (lf 17114587343))) (node (node (lf 10805715085) (lf 3260747) (lf 7010501415318493364236) (lf 10805715085)) (node (lf 1450149) (lf 1117018060974129252) (lf 1450149) (lf 1450149)) (node (lf 99135754527523827993837576) (lf 1026919677798334516) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407277777063) (lf 1103458883646619656) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10671562903) (lf 3506559) (lf 8560181044298291658772) (lf 10671562903)) (node (lf 11216124826914795126800) (lf 9150449835259330035736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473472877428752) (lf 864791188845625398) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 13503521126143398363182) (lf 1103503965503078436) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 1597587) (lf 1941725) (lf 8559964864919107715080) (lf 1597587)) (node (lf 4228112411) (lf 918833285130780683) (lf 8560181050895361425440) (lf 4228112411)) (node (lf 532533) (lf 981870486714122268) (lf 532533) (lf 532533)) (node (lf 52232909840411) (lf 918839882200711232) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112710479126669) (lf 3277089) (lf 8560172030501967134728) (lf 112710479126669)) (node (lf 1351717) (lf 112159246352456) (lf 8560262138778398425162) (lf 1351717)) (node (lf 55531042086981) (lf 7822284272944942678060) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062240) (lf 1117018059967332424) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 12013707411) (lf 3440987) (lf 6051207677487115059220) (lf 12013707411)) (node (lf 11611234467) (lf 7084252369413516525592) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 954862082686779444) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1103512759717183496) (lf 1908841) (lf 1908841))) (node (node (lf 48930482233353) (lf 83572212318232) (lf 7305649325995941199894) (lf 48930482233353)) (node (lf 16174686353) (lf 8855392002071987912728) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 1116992771199664182) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718383) (lf 1103500667773452336) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 7010483398720960593928) (lf 11074084997)) (node (lf 1318945) (lf 1144013269854748683) (lf 7969849215037097885734) (lf 1318945)) (node (lf 69823216672815) (lf 8855392004271011168284) (lf 69823216672815) (lf 69823216672815)) (node (lf 999919527894007962) (lf 8265096213702441074752) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 647179) (lf 3178801) (lf 6051198665889813790732) (lf 647179)) (node (lf 12148056197) (lf 954875280248963148) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 7822338316140471222316) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 9371981929517390020684) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46732801187861) (lf 3506533) (lf 7231817312605183361044) (lf 46732801187861)) (node (lf 130303739076749) (lf 9371720692151699734552) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 8412670159695316156468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016103) (lf 1103475377126588436) (lf 16712016103) (lf 16712016103))) (node (node (lf 119307817394313) (lf 774704907143184412) (lf 7305793441184017317910) (lf 119307817394313)) (node (lf 12148170901) (lf 774704901707366428) (lf 12148170901) (lf 12148170901)) (node (lf 9003002018649834406084) (lf 918839882200645690) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506990739632) (lf 1103503968053215306) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 1368199) (lf 3293449) (lf 6494001586253917896712) (lf 1368199)) (node (lf 123708011454623) (lf 105562444922938) (lf 7969849220534656024624) (lf 123708011454623)) (node (lf 1581121) (lf 9372062967922403770396) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 9371981922920320254016) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1433759) (lf 3309887) (lf 7305586270103599759372) (lf 1433759)) (node (lf 12282290339) (lf 1026940571136852058) (lf 12282290339) (lf 12282290339)) (node (lf 5973286983) (lf 9150666019036560490540) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 9372062998708729348180) (lf 1892455) (lf 1892455))) (node (node (lf 117110136283269) (lf 3424627) (lf 7305649324896429572116) (lf 117110136283269)) (node (lf 7449600047) (lf 864774695634288664) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 9150611980239078457396) (lf 14966972615) (lf 14966972615)) (node (lf 129757540335786) (lf 1103509462390210586) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 8043492070650799079562) (lf 1035913683047514123) (lf 7305658335394219212826) (lf 8043492070650799079562)) (node (lf 16577388695) (lf 8412526031313100505116) (lf 16577388695) (lf 16577388695)) (node (lf 16577716423) (lf 136347495497786) (lf 16577716423) (lf 16577716423)) (node (lf 1728691) (lf 7305541231908302716936) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1106053) (lf 16577781943) (lf 5682272789415183171592) (lf 1106053)) (node (lf 121506572181645) (lf 1080958476085461003) (lf 7305676353091263610912) (lf 121506572181645)) (node (lf 1116998272919437464) (lf 864776895194464284) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 66526426767385) (lf 1080987063388209210) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 1400971) (lf 3293463) (lf 8560081958509419560968) (lf 1400971)) (node (lf 3422871587) (lf 105562444988480) (lf 8191246189211708604484) (lf 3422871587)) (node (lf 15235326147) (lf 94562832302124) (lf 15235326147) (lf 15235326147)) (node (lf 6510338137) (lf 1026940568519524424) (lf 6510338137) (lf 6510338137))) (node (node (lf 11879587985) (lf 3440973) (lf 7969741114352389636108) (lf 11879587985)) (node (lf 1908901) (lf 1080990363735162982) (lf 1908901) (lf 1908901)) (node (lf 12175202411205714526218) (lf 1144013269854797876) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143526567) (lf 1103469878763061256) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12282224791) (lf 112159246352395) (lf 6272586621870053474326) (lf 12282224791)) (node (lf 106114751783085) (lf 1008889885857742872) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933443) (lf 8265006136212335362102) (lf 5704933443) (lf 5704933443)) (node (lf 16175194343) (lf 1103489671985922086) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 872488965) (lf 1720444884563640414) (lf 6272586614173472079880) (lf 872488965)) (node (lf 6375858207) (lf 981883680853491723) (lf 8560054952304818077732) (lf 6375858207)) (node (lf 434205) (lf 1080949679992668188) (lf 434205) (lf 434205)) (node (lf 1558295504352788506) (lf 1026926274868215872) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 112711552835717) (lf 3260709) (lf 8191246156226359771144) (lf 112711552835717)) (node (lf 10773132750418740527108) (lf 119855827861576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311491) (lf 8855301941074556616748) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806339) (lf 1144040757645852744) (lf 6778806339) (lf 6778806339))) (node (node (lf 14161207443) (lf 3277151) (lf 7010438369321756573716) (lf 14161207443)) (node (lf 26941055131685) (lf 8412417942723020161048) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 1035926877187407924) (lf 5167947789) (lf 5167947789)) (node (lf 66528037642343) (lf 1103469879031496716) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268893333) (lf 83572212432920) (lf 7969741119849947774998) (lf 10268893333)) (node (lf 3691421747) (lf 8412724187497681911832) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 9150539923744552026166) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1974385) (lf 1103500668712976446) (lf 1974385) (lf 1974385)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 7969714090555602108424) (lf 13221601413)) (node (lf 53330676293661) (lf 100064618414134) (lf 7453376409769309945894) (lf 53330676293661)) (node (lf 96114251522628260181950494) (lf 8412724189696705167388) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853149) (lf 9371927879724791709760) (lf 14832853149) (lf 14832853149))) (node (node (lf 81605370723245044590002182) (lf 3326257) (lf 7010429357724455305228) (lf 81605370723245044590002182)) (node (lf 125906229502117) (lf 1035940071326973963) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 8265096202707324796972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727093284) (lf 8486511196778003169364) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 86321931657363) (lf 3342697) (lf 8559982885914686996500) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 7527082313574408159256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 647239) (lf 9371900851529957670964) (lf 647239) (lf 647239)) (node (lf 16712081641) (lf 1103490770289606676) (lf 16712081641) (lf 16712081641))) (node (node (lf 1269787) (lf 85765799510023) (lf 8191246163922941165590) (lf 1269787)) (node (lf 30239992635415) (lf 7822194192156302082076) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 1026926274868150330) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811059) (lf 1103509466953613406) (lf 811059) (lf 811059)))) (node (node (node (lf 40133852274697) (lf 3244301) (lf 7453232278088559411208) (lf 40133852274697)) (node (lf 106113677893777) (lf 116553870163979) (lf 7969885249331675054128) (lf 106113677893777)) (node (lf 4362477601) (lf 810742495758942252) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195727) (lf 954875276826345544) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1187857) (lf 3178821) (lf 7010456379322219577356) (lf 1187857)) (node (lf 127005875298467) (lf 1144034161180262490) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 7527091336166825705524) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808365607) (lf 8855473106447699329120) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7453277320681902964756) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 981868287690752024) (lf 16040468655) (lf 16040468655)) (node (lf 6510207049) (lf 9371981916323250487348) (lf 6510207049) (lf 6510207049)) (node (lf 1941709) (lf 1103490771094913056) (lf 1941709) (lf 1941709))) (node (node (lf 1286173) (lf 810742494416699399) (lf 7969759136447480545306) (lf 1286173)) (node (lf 9076653868811560468630) (lf 9371756723147742019612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621060294) (lf 1008918473160097850) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007253) (lf 8559919828922833928200) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1597573) (lf 206716307161192) (lf 6272568599774962565128) (lf 1597573)) (node (lf 990878240020267148) (lf 98959939239947) (lf 7231979448788838760480) (lf 990878240020267148)) (node (lf 34638576115739) (lf 8265006121918684200988) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711950553) (lf 1080989262411497530) (lf 16711950553) (lf 16711950553))) (node (node (lf 42334217805837) (lf 3195163) (lf 7969849198544423469064) (lf 42334217805837)) (node (lf 12013838499) (lf 1026926277485690944) (lf 8560262135479863541828) (lf 12013838499)) (node (lf 14161633475) (lf 1008900880973905964) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315872) (lf 1144034160575987784) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1812111379) (lf 3244369) (lf 8781442889593360089100) (lf 1812111379)) (node (lf 15637815433) (lf 1117024657037197319) (lf 15637815433) (lf 15637815433)) (node (lf 13893214411) (lf 8043645206227906461748) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 1103478674856214536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13745439023113) (lf 702645113813434392) (lf 8191048005539336503318) (lf 13745439023113)) (node (lf 132504104607919) (lf 1143997876692123672) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 9150449851752004452406) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735783) (lf 1103509463195516966) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1409392645) (lf 140204310388927) (lf 7305604282303086018568) (lf 1409392645)) (node (lf 14966595743) (lf 1026919680415924276) (lf 7969849213937586257956) (lf 14966595743)) (node (lf 35738356244535) (lf 8043699236229295472668) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 1144019866924679232) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7527046280383705464964) (lf 3227943) (lf 8191264170624869285896) (lf 7527046280383705464964)) (node (lf 12148056227) (lf 125353654517832) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 954857684640268332) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 8855392030659290234956) (lf 15369789635) (lf 15369789635))) (node (node (lf 1220629) (lf 3408225) (lf 8191029990041315360788) (lf 1220629)) (node (lf 3288703013) (lf 9371648634557661675544) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 7822338320538517733428) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 1103478675124649996) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 119307280507017) (lf 981868290710913048) (lf 7305676347593705472022) (lf 119307280507017)) (node (lf 12148170899) (lf 9371954879332323426328) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 9150593966940080570422) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584161841) (lf 1103503967650562116) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7010501413119470108680) (lf 7231862348606289805445)) (node (lf 87046200935750735069642768) (lf 1026920777309929483) (lf 8560262118987189125158) (lf 87046200935750735069642768)) (node (lf 140200551833775) (lf 8486529180390187106332) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832804045) (lf 9150593972437638709312) (lf 14832804045) (lf 14832804045))) (node (node (lf 1433745) (lf 3408183) (lf 7969660049559096819724) (lf 1433745)) (node (lf 1368103) (lf 1117004867103031372) (lf 1368103) (lf 1368103)) (node (lf 13893165251) (lf 9371900847131911159852) (lf 13893165251) (lf 13893165251)) (node (lf 130307766132933) (lf 8486529211176512684116) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 117110136283283) (lf 3260783) (lf 6493974571253223391252) (lf 117110136283283)) (node (lf 3288719399) (lf 8486313005409049673752) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 9150566944242804670516) (lf 6375989323) (lf 6375989323)) (node (lf 15906463915) (lf 1103473178237517846) (lf 15906463915) (lf 15906463915))) (node (node (lf 85232590831888008332066826) (lf 85771235688476) (lf 6272613645666841002010) (lf 85232590831888008332066826)) (node (lf 11437512784544503578646) (lf 6715425576528734748700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054535) (lf 1144019866924613690) (lf 14967054535) (lf 14967054535)) (node (lf 2007267) (lf 5682227753418909384712) (lf 2007267) (lf 2007267)))) (node (node (node (lf 9740205143286557491204) (lf 3211535) (lf 8781397851398063046664) (lf 9740205143286557491204)) (node (lf 123708011454617) (lf 123154631229498) (lf 7305793463174249873470) (lf 123708011454617)) (node (lf 106115691323553) (lf 8264952087519248678956) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321375) (lf 1035940071326974024) (lf 15101321375) (lf 15101321375))) (node (node (lf 139277) (lf 3211591) (lf 8559982881516640485388) (lf 139277)) (node (lf 11208532105) (lf 1080987064931844192) (lf 11208532105) (lf 11208532105)) (node (lf 4899512329) (lf 9150404814656219037748) (lf 4899512329) (lf 4899512329)) (node (lf 65427854647335) (lf 8855473108646722584676) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 30238247673875) (lf 3539321) (lf 8560145015501272629268) (lf 30238247673875)) (node (lf 12819226791) (lf 1116976278525132824) (lf 12819226791) (lf 12819226791)) (node (lf 7584096333) (lf 918834384642457654) (lf 7584096333) (lf 7584096333)) (node (lf 16175177901) (lf 1103509462792863776) (lf 16175177901) (lf 16175177901))) (node (node (lf 15944730714125) (lf 94561892663307) (lf 7969786158045244817434) (lf 15944730714125)) (node (lf 12953510041) (lf 9150404801462079504412) (lf 12953510041) (lf 12953510041)) (node (lf 1108007568620961942) (lf 1008922871206674490) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 8121147495) (lf 5903624711100845686792) (lf 8121147495) (lf 8121147495)))))))
set_option maxRecDepth 524288 in
private def p40170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a441c88301ad4e9e2aa93a6a83b019c1ec9380a7374e6c052541b97f2111c6015419873a03d2a0bc481051522364b0888ca82b1ef42c654138d4a17f2a08c8fd10cd503e44f88fea81b0c74394540ba78209829c0d38101ad50261b2934ca80f23fc485c9831215501604b837101e9240603180d710fa2604433807d000a4d3a440c0d710fa22044c0897110ce240403d800709a9500606b887d110226044b888671202500426a540380de0dcc07a408181024eac13053f9845e02349fc5401800e01f29ffc2b7085e0e2a9fec0d7110225c448086fd09b94fee1ec935ea7f3048c1ec889288e311c41c853f787aa11b29fac03701494fce081855d27c54fbe2aa806309164fba9f8c06327df13cc26b53ed92361632443c88701ad4fae41a8672a7d3035c43e898110ce01f29f3c0630346061a9f2c69b25c54f8e27c939780c64e5a9f0c3d511254f7e43e80d6a68f4d1c1c853dd875a120a9a7d34f05cd25b64c2896d0fb54f5e03193d6a7b721ac46953d980c602029ebc03b00f14f560d1810106be4d7a9e9c06326e94f4623a8390a79f1a6c2c8535f80c64e3449c88c305ca003c002935ea71b018c437889727194e069c082ea91db258447653cda70a22829b3c01501ae4d9c42848cd9272233247dc97111f54f2e14e8354a79304ac9da490791e2241a9cdd39b01ad21fe43f80d6a6d3108406b936903b94b8e06b859125c621f29e3c3770f8d09769d5825ca78b21ac43b432788420c9a9e1c08f064d23964c288e4a7834e14456485990b2248242bc93910ad4ce62ca860f267121864308928a77f250434f530d8ffa207a496c985125925de4bc8976910b221406b4923930a248a463c8c7261a0e2a9dec27b09054eee121846ca7731ccc9675379821e4de24c3c989130e4cc2445c88b130621a29dbc5730d2522ee08688baa68703740719342a76b01b412383e903314ece0e6847d02260a0a9d8c0d726ce23229d7c981118d4eb64b888bea75722b4435c97110d54e8603393a0a753068c12e489380ca224a9d3c10b01ad4e96078846c9127035c440885390a6224c0c653a391924e1c1c753a1807201e243ac98310e94d269a4838ea6af1f6c9ab8946a723023c033829527220ca445e939f930623229c0d381117d4e760339390a73721f44c08872a6fb03f41a0838e9177024c02580ba90bb012c026821e90b3035c42e8886909f22ec461884f10b2219c482937ca733220406b539781ae21f4440884f10a6219c480937da6fa01f29cac97112014e4e461893912094e4614a82e6a71f122c26e41c3809a070a9c6c079000606129c5c0a107164e2643a9387930623429c1d38301ad4dfe9bf80d6a70b25c4449538391264e064b88880a6ff220c981818491ab216446a537d800e135a9bdc3e708d94de604982112685223e4c0888ea6c701949b1537780ca00ec08081a326eb01e49a2c0d7268a219a451c96111454d6e9ad88baa6e708b40c25371930222ea9b7c47b08d1227e4c1889e91fb260447e536d81ae2204429890109a94dae06b9369913e4d9e4c1887ea6cb213c454825e83e302540f8536382464d8606b888110a6224c0c34895912a2584460535f830a01e49aec88f26b7260443353599306222a9abc98912d54d561f4846ca6a70ff4236535190b2230a9a7c8c301ae216444241f5812a07d29a6c29505c907d609981f4a6970e2c9a4c0d7268f233c9a2c98110f94d0e02980baa683037406f846c92cf172c0bb485f90be259a99fc10d010d4afe3fe8839257e207299ec09503e94cee2fd85fd0ade4b6a961c7fd2585119e4c5883888cb119c077846491c70eb43e748638f3e2112153c86311c50a9615282a70fe14ce62db933792522084430c86112f94cd6993886590ca261a999c2550d3d4cc63fe883a91b3261446c486590ca25cc410532f9966109c650532d8ffa2082995c2a100654ca649285b6a64f201441d48dd93122372992c7f70b36187433081630ba125be4b787da924b25e4492532390122112990c13b263f04e43f8489b90c2226a495c98912554c7613d86b0a63718cc3ed892f12f225ba1cfc48307620e7c07a53198fbe4b4a98bc37b06654c563bb86550a4a151a4a0c97712f22502989c01b005e1312988c5f10bd604f296fc49925bd4c3e98484f121694c364c088cea61703840788284a613141c27790b8a5ff4bfc2fe530780e2205427241c380d6044c0e18086a60b240c981c96111294c0627287070e221fc297fc23f10221a4a97ec0e701da00ca150c29f05421fc22fcc8150bf201c42b484e4a5f7203441452f9904e074431452f7822608ec0dc8282a5eb1f1c3e7837725e715cc07a52f18cb61532977c7e50fd617ea976c5550b1d4bae089806b039e021a498c98112614ba632d8550851b036c0748288850f0a3406e8286a5cf1e1441852e5822e0eca971c98112354b861bb87b4a5bf02642b4852c8bff17fc3f385f8a5bb1fe416886eca5b701c424884e4a5b3200430a8820a5af1e1496ac7e125a7198c41852d185460cca967c81f0daa4b364ba8949930a2522965c7852593196c41852c78e3e4ad2962c7fd0e521cb439787872587207c960c839257f25cc95ec989130d4aee4008820a5734ae4213843318214ae6612842d1bb54ade2cf85a100654ad6151837905f13b162be85831d89) (ReplayFast.packedGroup 6 0x23c1b39368a68f023c1b38421268d4d6e9ad82e6a9bf511426254dd842a20c2a6dc67d0d5125564aa892f0c6153663d18842a9af0a449eb935b05c9535643385591289534e036824701e95346408867d108d533e1248198a99b06ec14154cb8eee1dbaa64c7ad1085531e1ea94c588f6118aa61c6bd0dc953063b994bf8f321db2a40c365052a023c0339399275a52029d8c06d276152f607c803700f152ee1258462a9731df441854b7884208bc0ee54b58efe0d5a979c24b25e552ce08a8086a9631ed4a57c6c30edd52b624384d4a9571e6c07a54a980ba1312a53c6ef09c922ae12f80a310ea22aaa52d4450991528e173801309ad526e2b9949aa5e70e0c97954a18d7a1dbaa4fc6c30e51527644a82eaa7574eac12f549b90825222a4cc5370145525e32f85d090ab061c9818854a92b00f403c5451a8a2219aa49c4910989524601884c6a91f14249ec4339a742219c9d78338a91b001c26a548b8fe620c234cc69904be4f069e08186a7db25149f6548987061ed2a43c02d05b951d62d98152a79b061c9e681de911351d4444546ba8d6118a19cc339065152160a9888d10a9520e3b786bd0d960b72a40c2e507aa118aa3fc84108d951f615082dca8f721ac03e54798ae24b6a9fcc1030a124fe20a8c03902a151de4339475911e061aa39c7f90fe6105aa38c04f010d51be4208468a8db1194231881128d70e0c42154699022210aa33c12b033151961168123030d518e2b880f4a8c31de41a953a386ba4e8c194545fa606061aa2ec7771061516e420838308d5516637084c8a8af11bc231545590d601e2a29c491098d5146447896aa89f1b84a26c4910991512e9c28186a893023c19b8293118d511e9ae8078a88b125c24a87f0a84f01541a78545017d4dce03c935d26e54fe63de855b0b194fd611e828b27e7118c232838327e320449f5c67d10854f9e0bb866104394f7e1af93d581fa01041a09380a5ef03f41af804105220d0417288bd26e221d446780a1071607dc23792f6a7a32304981818ca79f068c9b9415188520542965c05304224b2a9cdc81907ed4e469d682e4a71f4e4c26b538b8246063243ec10b10f902060318080918f0d74463538181164e2a9bbc08b27354d3e033934ea61f019c9c0530180e24c02984c09127e5213e034884ea5f7089c9bb45f98bf217ea22bc06708ad0c9e0478326931315649e7498586c24f424c1c56727d526061b593f892f3157c9c749718fe64bea4b7c72f261d25ae11393e692d3089c9ea49658aae4fc24b1c08b27e925861b2939092b31424984407d80c601f203cc06300f101fe031807e80f7018c03d41dd811a0772172c06705c9029604580a48653023c19441df811a077a0f1c08d03c5136603484d889af01a426b40a18116028228bc0910a2d135603484d489bb01a426e44db80d2136a0f0c08d03c10ba603382e885db019c17642eb80ce0baa0c6c0650319061e0328186831301940c4418b80ca062a0c2c0650309145604885148a33024428c40a38116028a053c08b014d0cae047832a8a37024428d49578376509a4aac97912dd23864bc88e0929725e44a54915930a2452453c985114d22d64b888b4928b26049ef484d9302213247ac98112b123ce47a88f291b723d446d489d91ea22724a1c945128524a64a289289233251448c495392d2254a4a6c96912991f6e4c487da92a326244a848f191e2259249dc8f112ad24e6478893a924323c449049379272258a47cc93912a922e649c88b890b7258442d48e992c224da457c961115d21464c1885091cf260c47c48b3930622ca3edc96b0fb510ee473843a90b723a421d401590b6005242ac855002921464288014909b213400a425d8202018c12e544380c6089408181a9007207e412e540980ce50229b9c12300ca4dcaa20c3d100b207140b853b3847a4eca98bc097262d14b604c852c8187024c06140bf812602fa373c7f50dcd0f4e3fc83d2a58f01bc96342f980de0be2199c09706654b4604b92d090531fcc41445d18fee1742272c07109c906660368198817b024c05e40bb812602ea060c09301811b963fa86e48ddb1fd437646e98fea1ba2375c7f50dd5175e3fb85d68ba71fdc2e945cf8fee173a2eac7f70ba907be04a81ee83db02540f641f3812a07ca9e4c1b7279150fe02892eaa56b01bc95a48c7918e0ca2a1ec781106150ee036823b2875097612e8078a87706ec0cc40818d3a142404054398d9200ca9d0c103274150de3b987cea86b20c43c0840505b9507e41887df0edd4b2e0878093017a02ec9658284837301b411d81b90331442688481fb03f24372884d10903fe459a9c3c361020e11d41c548c9a70e2322429c08d045e1084091806706d60a541ec8852a67f012c035933e90fb507c2ac869b10fa2604454891b04c20e242c75433804200bc27254318d4e20c2a17c23f0d4a0a12429c32b10a6232aa16c5a30c9d50ae34993a78b4619329a6c77906a923be3cc884891d74e3445fc93911dd115e1b5822f08424d3422b88bf12e223aa489c8f11225230e04580fd068201040504857802a215c4615365820e02449d3869d26ca21f2a14c02f00361322a13c06f04760fac0cc53b1847603d29a3d3b10655035e06b87bd268d50969c982e780ce0b9aa11c42b18055086089808780d6021aa0fc10b0ab2)) (q (ReplayFast.packedGroup 6 0x560e11e958188fa118aabfd3a100f614248db557d88fa08f41ea957b81be118aabcd0d321ca432c047835d045a048cabbc55b26c155ae01c8078a6c301949b05565845a512c45081dcaac7017401953c385260cf49e153eb88c611941c193ea91930d741c588c9278554d61ae8293066e0ca2a95c5650de2135aa93c7bd072128462b48a10a27f44f489f85df22754e0e113938303154cd6121837b08c54ca630c84c4963b0d3408880be9633113499a4afd8cc602e41104af18ae64b82572d2bd106d2b5e2178d169587345c21a8ca8954309fc32c86b0948330242198dd0931f1a7c4a1898e93df196441849c78cb2173a204c7fd267105ee2d1864882eb05ec00d8174840b54d44f7956315e2081458c84090c362b92204c603040a2c645208aa12652188c4e3814d081129061028b191482187c57e4a41aa562c7430182051632023404886672ad224b449f869f04b6188c4e34a11893213924f7cac313de2bf4a938ad715ca197cab24409881229024f7cac32ad655dc5088439086227bc98e8aa0aaef2b0cab58205163255d63f9955eaad7196456b8ae4899b1dec3e744c38986007c26655398a7e1332a9bc0570a7e54c624984c4962b1fb43754b078ee620c256bcb0715fa54e432d86510cba24bc56b8af113de249425485952a6216ea583c08d01222c1ca8f8b14aa6310cc0a781471542290420389c6960f2c1c58acaf10caa5592583c92f124a18144178205163216542da84a5095a160c5838b150ea21b943f28828aa5b199c34f4a858ca616742e849198a4a53f2102c20512ea2a12102c2050ee624b404680912a5a2bf4a9c88310fee2464a9b552d840a1dcca98892d2a562c7404680912a590816496952b163a023404882052a722bf4a96d52d2ad5081658a820515fa160c5615315aa7a129498a553d9246252436987d50b69081658a82052a7a2b5aaa7c4af0a71081649682052aea2b94aa786190ba155d6496808d0122547c5788525012224b4046951f29fa2bc2ab9c59d0ba955c63fa8830aadb0b5c1e9556781721542a91c6550ffa1af429286472a461da2ab2c57b15ad552e25d85d4950b2b0ca958b1d0ffa2a1457e86111041550e0c8953f90321802a97c3ad0f9154962cd85d2aa471e1c3328836a9f70edc22383de950b54ac58e87fd1586208410286030c162b9432c899b8b361742322c4bb0dd50816a9a952f040a2bc409f816d02c22b944e3860f2651081610286452a4908161028afd12332a1432884291482229e3fc88308c8b191448c809101161ddc3ba877915ae2c1c5088539087210d425789ef148205b45724645aa562c743fe897d0eea2c1c39e881e8c6b1af43b445218caa550a102d56715ca081430a89c7264a059caa589ee840b559c572952b163a1ff4290881d12ea25f44a182052a4618d2102d56715ca229c09f808d01161a6c102863593de05b4a974521aace2b9404595650c6a2bc4a9f86650d361484329859d0c92191c2e5864529f6442a322c12d00b6083429f80bd01ba07b2290c72f133602240468091011655b432285c10c92191c0968ac30b0615ec3a08b1515ae2c1c3be85510a421b94029956f8d8200caa9fc72f2a562c743fe882112e64af441b87870f722c543b987c6aa474ccc21b953e8c6b54ac58e87fd011a024433395230c69191694d9127240e173c096820d0c8a07caab6c08d01161724329865f0cc2449c9038053017a04b406e81eeaad72bc4ab4c6670c69553e04680910b261674aa75567827e181c9948af12ac654d2ab2c4fd15854ca604680912a3e1654994892eaac7195ca9355618ff2557e3bc8830aabb1deca61555b86f611a2aacc6550fea50f2aabc2c907a5555636086bf0065554e30385b5094a1542aa8c59d0c8d54aea958afd2a4e1974a9a554f8c6e2bc2aa6c7a501e9552e21b8a40aa9309e413480f4aa8f05b41e955459022211aaa1c5250c8d55063f0945caa7f271c0b38a40aa7b15f4561553b8c321aa2a9cc08d0122194432c953795e2547c572552d8caa54b2a9ac9ef085a2a12a99c1cb043554aea959527aa4e54c641887f92a5f29042148a84aa5754ac4f786632a5b2b5c2bd8ac2aa5754ac2198aa0aa572a14a93842b085a28444f7866315ae15fc58a87992a530ea43e55525962a1dfca9255278ef25496508842b1509548e4978977104154860b685d0aa3f165431b53bb86f64eeaa8ec067120a4e549a8939900160b9aa8dc0910ac22512900c093021e03d28e5c6550c99467e02b80bca337466c11691caa337467c8cd82352401467e119822f046e467a8e5c231045e472aa8cc48b09f2545e26b9411a82201f2811d517204608dc8165517846608d4850445386c211d42295515807a040c282807caa271b0c3b455118cba0882a87d41100f55436328865b03de006c05e404b809602f2a85c13303711a1634285a30c8d5426120813303d9541e3c2854eaa0b04e40f65503836e0662a80c23307b20612a7fc36506730a5419c54fd8b46194433a8646a9f704b411c820703d952863ba94a0a9f307b40f8813b0c8d4e8e19b8293274553de42b82e6a9eb08f414554f38ae2128aa78c03b00f950e63659438a9df11eca3754ed8e2a1c6c3f854eb8cbe53a63fb8830a9cf198441854e59026210a1f7c3e507de538e24e849b0fe1538648384d4a6d3) (q (ReplayFast.packedGroup 6 0x51d620294fea3bf167432651dd8126025c04a835106ae1204878c82f0439439e87883d9225a464c10090e6a28f038c0138199081e51d2382c7050fe143c6049809523ba451c10090f0a2931dfc1aa50f38126025c04a90f323be08048a455198aba5462ac3c82f2aff025c049957eab0b026404a95838b461a1c32754bf8132025ca5f557f87420d52abec2c906ad55e6049809521ef440c87b5455900255e28f0c27f2ac9440ea2a916103fe440a87bd0f723c10a9e15383deaaf30f7c41082a7854e25faab2c67d0d5551d6ab29475085a109c4ee53a7813202549d35565804e038cab28198aaef024c04a865d04ea0872ab2c093012a06ec0db8218aa43109c55654ff88522932a3ac02701c606640db802728ea276c049809528760862a4ac7990f9551d6a3a9485886e2882a3ac02701c6102c0cc50f7a29a080487b545583f207ec86b510b83fe442a9f5d35d030947fe02b80bea3fb0aa415587f0a3f3023c1ae8884a3ef157424584dd280e146a426c067052221328fac6fd09b547ce048855f128947c61b58237273147b614882b6834f069c0c551eb8d2e19c28e0c24303d920e64018838a37b045c11e80f4a377045c11f80f486870dc41a191b7853a0cca8d9c23d06ea11fe23f8462a363120423e926ca35b1d0439e8eb2a3331cdc39d87331d59261e4c38972a32f38f42188ccaa32b1cf436b92cd103d45de2d285ef093a1fc288bc06d222d456632e861922a7166ca904ad3a56a0c8a55ec80110392abe55e8aaf095a2b4a55ec4af09522af28a5c5330a6243628a1c7c110be25ea89ac975124616da898d50f09a944be86f81a72191447e3b887770a59445e03885fea1eb15c442150eb8aae13cc85ed41109b51bde2ef849d10861c54272412988fa0f543f481290ded42063de93a2a06301640bb488b8e3e0be237bc23d08c64fac06f828a83bb08b409181dc82a3280c21789fa825308f4abe847d0fde07443f481bb0bf60f542fe90e90252071404d815100e215bca2d8ff90fda43d43b84541a8aa21da0c1d3c50141054611e8540825308f43f487ef03a206ec2fe85fb0ade01c4abe8ff907aa11f487481c5039a066c0948183011a08b4091888b24020d6c8408151020a15549b04151a1021fb43f487ef03a206ec2fe83d5047a11f42fd945b0ade01c4abe8ff9030604a411681230336061c448889f0dee18ac87a81c5039a43a444590eb0ba248041ba930310da4d643f193eb051207dcab28831206205448bb918302065252840c3d5047a11f43f781d10fd206ec2fd945b0bfa15bc038957d1ff21fb40c18129045a048c0cd81871122227c37b862b21ea07140e690e9111643ac2e89359273e4e14840900d217a08f487587e90fc64fac14481f7106240c488b90a88def08f40ef81f70ded4206038823d0ade48041ba837f06b608b404680651ff2073488f906f21020a54194842b0655447e038823d0ade48041ad855502164e6288bc04728e93fe604b837b01e9222e0cd8123045a023411e945b08c60d6c1bf837511163fe287ad2df21db1ddc3b54ff99fd2447c08295769117061c981886d11163fe4085957691170414abc8039274201ec2849116830704a423e87ef03a21fa40dd85fb2afa17f40e281cd0305150633a82890cae087a0c1c06507aa08f4874945b03361fa43f1846308ca4fac1ad837f06ea0dec343828903ee4c9487690eb106240c42a090f5030647cc8f5914b23fe47e48fe808f052a047401c888aa1eb01947fe9041206e410c81a903d023a024414a8047111716cc24494848a83150496f418382060194445914f22aa45648a49153228e00f42818489011e0a5403d88672a36060c426488b8206047401c888b274221a49ac90f523ea054c2d991f6a1eb040c08e94ff111700e48f891ed0a0616cc445807aa1db43cc87a90cb1fbe53fc87850e982724cf434384648673047409190ca82530f5411e847d0fde07443f481bb0bf617f4038856f038a04a419c90e921da0dd423150e98fd21fbc0e881bb0bfa01c42fd856f039a08f4900837520420414874488b9116054a874c1bb0fd21fbc0e885fd00e208f42fd856f24020dd41bf91b1039a408423e957d00720dec8dd835b033644bc8748289023e08248cc512f8fd208f41ea847d27d543ae3518215051143a6047829500ce01e44339371109a4e7424294a6867308f489a90c906ea4802094c3d5047a11f43f781d10fd206ec2fd957d0bfa07140e6819b2b060d6c1bf837b067244c486491331ff6040c09486f7a7d60a22094c3d5047a11f4a2d91430ade1f8c1da843d0412085489681290dee20c2094c079025221a237bc03b007a44bca1391388253023c14a806700f2219c9b8939d0dde201c37b83df11be25b40948851090a139219cc3d503761fbc0e887e90bf655f4ac1837b06fe0d6c11e847d28b607340cd846527d620cc3438289264a0ce44adc13926790ce619c810b12b50ce67ee90eb067243a24adc1f70fd21fbc2fe87e3042a20c44ad91c1203e465c01c91ad023e21a49ac81530b6646f4818c49100ae151405f87830995256e4ad8039067246548db811f235a40c443451ad807255fa818d39f26b254d40a991ad0b66509c8d9495ba062407414a87bd0ab61fa43f187ef0f22256c9cf83292a6a0cd480d82a100aa0f3405f878105b9) (ReplayFast.packedGroup 6 0x2aee27384f30aee15ec2c28583029603b4074806b00422aec85693632c2e1a4cb09883300d601b4812806f20e60184046822d1302426442090b106da1bf4ac7561780d63c8c3298b06a6c701ac273806d09e6409427790ab0c524be40cd81cb20a258f4113811d030e224448593630c564f3481e8643215258562458514a6c701ac0369025044e01bc83980ed01d2008434993632c274cf481e5363811a26049b1909906da210485851a1845a4d8a566c0e900424b4c0f74abb804a005c55d875309912aee55d84ef159a430c8d491a0a7a3210418e87caa3532044b0f51a18fee03b4074869321d7194c418504f80c20f641b5899327052b3655d85c729d12b065608fe103fe40ca560c20103f23f7a55dc025002e1df436f84c6956f58b4553c19d0d3d29569b0861d1321052eb0e8827029524feb1b8a5c927b2a6c2c18aa682971044b0e860301d2036c038806f00da58540cd828b101a186c2018a552c422aecb098ab30d3e24fc49e8923257a2b040828acd23521a1c55b91df033e052c8d591a523421bd48754acd959a585c9934ac18336584c55d8a9501d2036c145807100de01b403593d120b6412c82990190dea0f648278ac0ac4303a406d819b0516008400b96492c8e592c0ce961b14af01c4035962094ab03a406d819b0516295c52a96492c8d588680984f12015545e00980052a2d413eb10904eac9701c4036806b205e13c4813564980e201b428584f323b2068c917564780e201ac82d84f120a5585620a9614ac8b1ad4369564389fe473ab20c655114d58fe4e0962d0af61df44dc563d80e258f427984ff230158f6038806b2c77402c2739008ac73289c2148a70ac6f160c5325367830205fc9b3563590ce23f426a5633804a005c36f84c8ac6301c40359631255a142c85b563189e613c4863562b829a16f2b0ec4152c3a58ac2089630a18701c403590c309e64a9ab18c0e901b60a2c038806b004a005c40688290eae1d54b16962f216a139c8559627099158be038806d09e647540d1922aac5b27042c189c8ac571054b0e80e901b601b40358021002e26d4208840d0516584c8d39057033e20348b4961f02ed58a69eb886705c62512b0ec415101a5872b13c80d2c3d5896038806f00d613bc2849074ac474f6c1c7561dac46587cb0e5623938226d4b0f860513755886a2d872aac3f01c4036859b0bf95876b0e860d0c122aeab0ecae10c262aca9e8c0e901b601ac0cd825b051641628edd3d105d946a6208819b0042005c8d4961b2c3946a6038806d23b6475c8d484f92c2558760cf81a322d5586e2068176ac332b9449e5617959a111c54a5615881a10444d34a5594ba096c52a5613957626d412d8a94934f26c421789a693c720c43308663098927464e889e2ac23195c418444388860f72b07c07100de1aec394560d90da240c27984d5000e01eab05c7650ece1c8a229c22908a558261af934e909f213c17356078fd61fbc15656058522580e1b682e6ac03162ca3dd47b123d57fe97e84e4abfb15c427255fb8d861dc2afcc7a92bef1b0c39155f58a7e57ce249852cabe3204c42246418c824cf2af7c6872679078e31781e2a71708b49c555ed80ca08d444255eb821e082405d55e98b4a12843f855e78c864b7aaf2c36505d9578e02d84c6abc308cc0c655df8caa147434253cd845a048c0fc819d27995776478878eabb71fe497355d985021ab2aebc21d2a2204b499e55d58cfa54eaae9d5492b8928c651895d3166e053462555d3828a053c5d54a3196ba2fbc0a38d4e93c7267c4dd814f134d274651889d1029a278a518c147028a28c2ae8c97512921b4a98dc3b903b24c6aae7c79f2b9b203c42155cb8ffe2072ae4c59b2b8f20643f847d78fae0f2aae2c65d0d59570e4098459108d57062d1864714221802adfc4ab0e821b4aadec23d1ff156ee3fe881cab73181439f95b7895a54f2adac21d0436014c05f55b38a4a153aa98c6e70dca0174a9855b1903217daad7c3bf02be0f4aad6c6670c6156ae3c280b906a956a63138a84a95f026404b94aeab4f024c04b878305ae0d5aad2c093012e0e841648350ab471d0c539535ba6b601f2431c80f10c55686526814f13e9567e3f58600ab3b026404a86570c9552162159484ab17196cac555958132025ca508093005600643bb9594a97f1dcca5f559b925216d2accc77b1061565e331854cab271dbc3b887730f6944063289100a90b10b44e748dbab26236ca428405085227eaac5c77d2b155656264854ea90b0e84a3a50e7a1e655e421090e6a8eb024c04b934c94ff0b341a848dbab262804208947514a6236c53f89daa3bb024c04b83a9229129fe202948491b756248ee8a7f055e565409f83d114420edc1e588db12fe4b6420789aeab2b024c04b80950432087c240882f06a9564e2159592ab13024c04a9588ab27101421a8a20ab23196430c899aab1f1e4c49b8884ab1b113496150e7812602548739578a2370cf419b911aa21f443c19d9238ab170264049854ca203026404a86790c9543ce04b90f3220207ec0ff915ca20343cc049809721a607e488055898cba09ec10e51df8c1228d62ca85b693cb026404a865323bd26f64f28a351352053c4de4a35828e051451a49e5934227540a689e4a8eb51d454754ff8856286a9f3c093004e006404a93e70431)))) (q (q (ReplayFast.packedGroup 6 0x473c3fdc1a3244d084e0a580e901b601c4037806d004a005c142828b040e084c23e8a450ff61fdc4188777098e473c9298ab7a4fe26049024a458fea20c43c0877b15b116fe146819b127a13fc285850904a2052c07480db00e201b455b8aa7050a2b340cf8f6523aa47648e786290b7e2912566c251127a0a340368509156e2a9c074819b01b60a14285814b00e258f48c6918f1eae462c2ec8629148b29143308abb8dbe20c255bc1a9034644fa553c07100da46940cf9164948b1fdc07480db004a005c14286610baa26764188777098d1fee0388025002e18a42649294851b24f427f850904a215dc2bd85850b0601c40368025002e1fec4ce8a65051a13245224a6581da01c4036806b0c3a166c86181d5150a4bfa146c28d09fe1424038806d148b4a54b1e91cf03a200e408e8a65244d0a36285850900e201b414691d92552463c0e88039023a2994917428d8d9a01c4037806d0dc20a340e88a45236a48548b88039023a2996a23896a948b074437086db0fea1b34038806d0042008c4f8913f234a475c8d780390bc2176414893d70fe221a443788b311aa0aec1e38a45238e0f841e24a4580e201b44c2831d238527c63fa86cd00e227c4522833514ca01c44338869111e22cc0c38003001e047415c916e948b01c4522886714cb4f5cab5916e948b01c40308023111e061c0c58009023a0f644a2917b06ca4c5c8b949f183a203a4038802100460344119822d044e488490991e5245a17842ec94d70fe20f54874840707890a36038806f00da01ac00b91d524b2462c0ea92470072047414893d710ce21a444788751166061ca8082b9045a4a2419a920d08fa57ac146912903ee028a4cec4ff0a16142412885770af616142c1814b00e2272c4dc882312ea25cc4be8949257a250c34f89f11386291452a8629133a4a5252ac59b0cbe552a522d2a9253212ec3144a2d8e8e2054b0749f1939259144e289f10f0e1e7c4e68a158ffa20da4f8c07100de205439686b30da5265e29287688ff724f427f850b0a1209442bb85850b06052c4cb89cb139258fc411897512e625f449192bd12861a7c4c8813f00e201bc03680610b7a26ec3fd85cb252e473c94c925313c249fc99893d1139927861ec836b27051fee038806f00da475492c91a92c3e27343fd8819209e20ea4cbc071004a005c0e581c525524a54915899d132e13224cec06d00e24754113806f24b2008c36686e1248e00ec9eb829110ce21a444788b312d6062c15c800907b20cd497d928906ca4c5c934499780e201bc92c806d23aa03ac07491a92c3e2064827840f08d64a2249ec2510af6052c038806b127a180c30886050c261a7456e8ae91396414c32f81c5133524f62c1857b04a201ac03890b7132e15dc2c290b5127a066c0e581d12016414c035807100da409c113811d00de41d407580e926c20db41b5835f2176426ca779090932f01ac0388f25012202344cb899d216640fc3be8643159924f6038825100d601bc83a806d204e15dc2c280e901b624f48298285051611f484d823307b20dac4c0903f0412081c7f7900b01160474449493d829601c4128806b216a18a403690270af624f485c84fd214e563c805819d139626e43a084bb138524f6035825100e201b48138227029642d4314806f20ea15dc2bd8585127a2784805811d033a29541b6835f21761f1484849e180e201ac85a8f250b9227c44dc825513c205b451688310efe10d450449f180d601c479294b8927b052c038825100d642d4314806d204e15ec2c18ad92c5a197c0ce8255201627c42e5816d148a110c21a8a1488871e14ab342518aee16142c1814b09de13c427984e715762c84411897512e625f449192bd11ba250c1288ae70b7a16d434f87d30fb216642cb859515e624f40ce8443139124f64ce806f00da01ac030902d203a1a1c592883b106e08a41b593fc8887066c4ce822726c2061c44c890709ba103c200893d14ca0b8c22142518b062aec128840f081624f42178a4484a32adc0a5858315762c8427884ef104625f444d857b15b2267427384f30aee161407480db00de01acb168251154e41e485584bb0eb20c7418b86ef212a419c1af8291269e08cc113909f20ae4f3623e828a954f052c4ce8b21104625f444d8aa704a301bc036806b203a40940d984bb04a21d6418e83170dde4084b0a901a954f052c590882312fa250c99989f10cbe1fdc44d899d00de01ac55381b5049e089c9e69073287a585e3ac831d062e1bbc84790612c2b0a44b0453cd80d6563c57e8a15063a0c5c802833f20012ade0a5858315762c8427884ef104625f44a189751246139c279806b218a592c857958f20264f3455b806b09e213cc277861d21894f3603584f109de13cc86284e70aee15ec2c1814b0c522b9c0cd85b5279a16545794abb89ce13cc27884ef0aee15ec2c2814b01da03a4037806b004a005c55d96311e5a4314b25907d215e584cb0a84c50c52066c9e686930f8e2b3442090471302428ab0ac06b09e213bc27990c509ce42bc2e396131e5a20c2b09c025002e1df43bd84c6a79b13c4279806b029613bc86284e7215e563c809964b1e5a58c407480db279a591c0e882850c5258fca73558f8396172c31453cd844e18ac08e93cd030e411c448864312165854860540783a20a2a9b1d4070a29) (q (ReplayFast.packedGroup 6 0x1312516c071004a005c94b89698b96132426281cb11db1e0442847fba7564f5a0d8c0250042005c0cd81b10b961324262817305331fd43c092d2836301c403684f3252e473c35287fa82cf059c27990c302ce25a457d814b16021cec14c825100d606c4ac786fe8363430c0a58b0112d22bec39d82990c061ffc40e897d1136059c128958f039627040d881b509ce089c0a58b0115f61cec3ff881d12e64af4269899900d6018459290ad0dfa0424858831d211e0d7c44188ed145a20dc5824a2d86be089c419884121320f6423a845492d30a640a582512b1e430c1288167053225a439784f30c06052c580899900da01ac0e589c1145a2c9481285570e9a2bfc2c3882312fa226c0da82270e96585a516c4e702cd25a6279814b160201acac78a2d0dff139c857429982ce13cc14c90c302962c0403586ff15e62bec39d8a3921891bfe14c8167218601bc035872f147241e437f8af315f51bfe0a58b010dfe1bf440e91a912e62b94582429982ce430c0a58b0100d62b843058969053243ee27390aa8533430c0a58b0115c2182c035896900e212944b7829892d3430c0a58b0115c2182c0b384ed09f22b8414cca5d1045059e861814b16020944038806b12d2059c570860b05322b464e690b48533052c0e5862882cf44fc285913f04a243ec2e487f712d2430c0b3829915f2566457f80db138203a4038806d09fe15f48e78ad103461e04913855104220a1214cc9c100ee180c0a58b01133203a406d807100de01b48c68aff104625d44a484ff0af24a6492991cf0da60c740d186b5053249cc9139609051608cc23e927ea31b01c48c684ff253146360a5860316021d3457d87ff0d6a20744ba89492b7e52e4568513f84a243ec2e486030fee25a4861814b160201c403590a703962704516910715f212ac56894b900e201ac85c806f20ea01b48138b0113322bfc3ac85870af21bbc18b831d1046418c848897d0522582444d82270369441e038806b160228b485c86030ea62bfc2be882315a225ec3c08953062e0c743a586eb21222bec35987bd0ffe1c02516c73b0e821d0c57d8af9145a2bfa87dc07100d643ec51c90b4a1f725a40388a39139b13fc94a4969a186052c580899904a203a4038806d00d6273487d85cb09762a6c57c874114724aa485a92a723aa0c5c08289f1063a49dc1af9107245658bc113896925f627049fd83d50ab6103c944945b2555441e07480db00e20714142828b03ee084423793df225143ee0a58b01139a2664038806d00d6009400b8ae10992182c3c0958f153642d48ea82b1062e27c43a9831d15fe49dc2bc835f25f648ac0e288509473430c0a58b0104a2185c4e0816782c6059c4f3843714712736012801715a2131c87d8025002e13142e584c715a201c403590b5139a0ac287dc07100d627344ac4a9b80e201bcb12925893e3142492342b18a12142c9544251a18601c40358025002e0ac4805963d0a16463c12889f114cb2b4426389cd8afa27324f8c251056201c4035900b0a16463c284918b104e58f47ab806d227601bc8b890c301d2036c4f886291382171c0d19165062e0c74142828b22de45d40fb846f27be20c42a290da93e3430c158807100d6402c284825114ca066c038806b2016142c8c7850923160414b1e806d227601bc8b88025002e2b3426486db13e215e44e6c75315fd0946158807100d6402c285918f0a12462c27f963d1eae4634350825100d601c4805806d227646348c586a522ca068c8c78827139656444dd867d139a4c3452ec975124616f2268c07100d6402c285918f0a12462cb1e8025002e13142638627137215f43a989c8891b197c1ebc59b0ba90ac627982b084a3189c12842b3a8a24f5a158c06b0562052c30f91068563295c861806b20220ac41598b011332066c037900300da3fec07580e900c21cbc8b9855709de299480792f91ffe089c08489e127060f5c80383d528fe4052159c06d00d644fc31081d4856313bc0358f11201e17642f082b12b221a8487d42b180d601bc801806d1ff603a4030899913822c0452b855709e245cc8f2920d07ae221480a88d526a2123437f84d1103a25f444d81b5063a401418b900105620a4454d82e508ea0f54a2d900685632664030846f07fa10141c58a5d14720ac41599366891b26642468afaa41b03a406d806b0212042c7ff941720094796036806b1ff603a406d8233044e401c9e68ffe891b01ac8b9806f200601b47fd8f1100c20f5c2469015076a1c128b9c06b00de400c1af848f863a401214bc299052e1f6a246d399272a1374008848f091a224c1ed917287af1bf41b69399272a1374008848f091a224c1ed83d722e720743ed8972a27f1a94883c4ef201d43eeb1e825114ad430e34a8212a0cf240c9ca9303273200240c3504f8d761b9a592c06f00d641e4ac7907290ff1fac3f285fc90a3008400b817702e61be63fc92d2824b0d7c030887f110a582442893510dfe1be4092812705ca1f6c9b38973103a272a590c36b27f52bce40a961e8e574d8c26e47278e561f943934ae78cbe266a56ec0e901b6501a56cc03726e92b36012801728b116fe00684dc8b0b1514418428d851a47940ff9106851b08040fc90fa84a358cc4184213927a13fc28482510aee15ec2c28583029601c4036828d033616fc109962f2b1e) (ReplayFast.packedGroup 6 0x12042378603104e0c5c5168563202a3fb451c84e716493fb62738feca02b139c8474a39811601841af80fd14724d2a516c07100de01ac83a90911fde4f7c8314043840e0f6c82e816701d201c4036806b00c21a5480a9171224a45bc51690a720a6409c80581d1106208d4965855909fa3fbc85c808b008603fc29b831d21220d7c42c93770f7a0cec85d875d210d28b68b7912501d201b403584e72012409482881cb046a20c427892cb0c3e42bc7f680ff145945c60b38665049e41741ed86ad22df008400b86590cba58f40e58172a27f01b403584e7204944960358021002e1fe43fb8f11039605da80ac20707b601c4037806b20ea400e2739072840f13fc1035001834627269d58078938b008400b85c902e61974314459986820292103c4f307b641740b380db00e201bc03691811f76473c92981cb046a04142ac850b2532081c2cc92270d4e20c44e4831d24e60d7c4e282e507aa0f6493f8ab788fa4fd24e4c07100de494c148831724852716038806f24a60d7c03093ad26a24e648fc808b24c644941a593788b3301c42ac9181039601b48e781a30b31081e0388559020a072c03691cf040e2b9434d81a31381081e038806f24a601b48e780e901b60a2c142847d040e2ada4e1c72f0e761d0c3a089c51392270c3bd8a578d761b924ced1390346458a2ccc2350c061a5430f8619139626ec4118975124616e42cc85950cdb061c268c66d127222621edd05d09a20f6c4ce84f3004a005c26285cb14ad267600b802507b6131c36f905d098a123e2e3913e87b741741ed848e92d301b4035822b046a40622c3c06f00d60424825448f82ce13442b1905d00d613cc278901312d212ec24786950d364be47ff448f80d6400c370900122e601b47fd82350a5e01842c388590216123a42cc8590b1d161e2c3899ca007022c0488fdb0a7e40324cec06b00de400c148917300da3fec11a8061110e24e4338934f10661edc07680eb00d61bbc3c487b5202925a682e8025002e13242e3887d8eee53a2268c6a120ba059c038806b004a005c4b4900b0a16463c26886950d36160c2bd916525f2171c522899c89a301c4035900b0a16463c906882700da44ec11a8559020a01bc8b88061004a005c26891e52732221c43588b5275a248443e84c70a5e163c3db87590dde0c5c173829122dd21f636686e122de00ec14893d705764bec172819b078e45941ea83d9082e11f48bd44d180e201ac805850b231e48342ac806d2276009400b922d22ca068c43e84c709a21b844cc92fb22dd21f6038806d227601ac80581a3241a08d4082866500c214bc32a887d21b614fc8c4864723e616744338acd27ae45ba43ec07100da44ec035900b0346483411a8559020a0184045803726ee21f48ba522d8c5601c4035900b0a16463c906806d227608d42ac810500c248b444389390cd948ce14882e4a45b036c03880170116024404690db23124544104853f01794836037807122e20d7c8bac31d22e9479607680710116024486d95f5231125a682e8025002e25a28d4c7890e012186430882287b7072c1ed513f8d4220c288bc7ef222b1fa430050c390c216d282ec1670cca445a587c10306be2bde4a2936110ce000c03c48ed80d63ca441841c589e613bc0e2425189fe3eea0e2c07100d625bc8624167838a13cc0b341b1852a4d3a0b3c25102ce06c40e2850900e20ac47e384ff11da4a52579c36527391506081807100de48cc88a803b068215044b14aed84664fea0e2c1b102ce0944038806b12de2bcc85a90b909f6429c035807115da3c940e24af380e201ac4b784ef1e52431427390ab11db2bb40e246d9930e4c320e2c6b1038a23b441896130dbe1b62476c025002e23b2576c025002e1734571c65b0989234645988d0959f1dfc41844d386be0a441a09377014a134c43b93ad05cd2abe231909a94d301049bb4a5b901220a251cc0eb00d6008c19a833314723f8c19b8fe694730cec1a0905c8ff71e9c42246d995e6589c3ac46a1804a005c3fb87f509910f6e2e587fa836306c4128806b004a005c1ed86a109ce072c51c90ac8d4309440b381b107b613c435286a109ce072c36c4851a31a20c236cc6d900de01ac0128017147241ca3fdc7fb10a11b66036806b0db21fec857902520a2089c0848827145b155c0358a2d210a023c52cc7730eea585a516c06b0ee61dd43af9617012242a23fdc5cb23191b664538021002e53a40bb45e1955e2b3c2558ae287b706c4128807100d6009400b81cb07b613f451c90a687b701ac0d88071216e17640d8806b00e242e44138167216e1a8412881cb1e4a008400b83db0c3217840bb8ae910620f3c8c687f1214e1b642568b0e87b71fec0d8806b00e2059c85b825100de41d403690270c0628b41ed83d9103a25d44b98923257a4cc430186190cfa2bb451a8af6945b01ac03881cb01d603a40108017145a426c33e861902ee0fec202846a945b10f433e81cb00de01b401080170c3217840bb83cf07ee26ac52c8a690812296a3fdc1b100d601c40b38675216d06c627f8251039609440b390c3145a1a9489f86a103621864080807100da008400b817702e61fe41e881f71062463427991cf2486089c3fd518d804a005c2648781098944fe0388025002e25a4572c4f3244d28b62798a2c9473172c476c4c911da))) (q (ReplayFast.packedGroup 6 0xd7c14882e7132201c4036806107b2111438086b90d6a213415c82bb023e0d040a1919d21de08244cf4445aa4e156c2228944936301c403691af247a0474a8049ab81d603a4ac049a793560ff41fd89a6935b074413189ad033e26444d8847d15ba1a94285819f00e201bc030925d24f64ab41af8105274208d4a6a49b1935a01c4037850b24ba49ec945835f020a2bb24d6c07100da142c8ec49a3829601c457c81210296010c09f80e901b601c44e481d113464be414283d78cc20f5a4d1c14b00e204844e482510d4e20c40a58071008604844e481d1139a067c4d1827b133e10b44d649a38242052c0388043139207444e6819f134626c2574c417062e0f4a4d1c7790862268a4e6c07100da590a131cae9139a0c741314ae9890201c418e8ae915f313fc285929895d303ac06d8025002e584c1d987850f06131a571c07105612736038831d139a0ac2553c30f0dcd273624088aa939314244e648aba8622b72131c0710d423f2c2828fba8243052c038812104c6486c285831d245d22461198b2084c7010c0388121029603a4010826303ee22440f6828c9123010c0a5812100e2098c0fb813f154e01bc90a93a110de23541af810301b6005c05d833508660e2a131c07100da469408e813f154e01bc90a93a110ce223ca80922110d222cc9ac803902a616b40378071242a009400b802309fe142c572922f159a132490986cd05220ae419a8337262e485a090c043029600e4038806f00da04040d488ab1122272406880d3044e08a48da91c309fe142428582132742473c8ea91d910ce21a44368871104e4dc49ac88b3115e24841318ae30b5a054c007812105ca5154580862713952b8e036807100de46d40128017159a131426491af0a5e1b34148858f07120ae24e4c14b008606a4080803904262722570c5ad02a52246109814b0a1622ac02181010072224457042138d2a084a570c07100da0c748ec4a2d844e0972455c02103ee03a4021814b09fe142c0f688aa93cf171c26249c58caa1532455c1f903ee06a4080807101b601bc0368061002e0a348f7919d240a483c05e82270a7e482c18e80910aaa47ec9d0835f2689224611390009113084c4f34413844e0404800414b80e201ac021814b20a6104c34a806b00e201b48138227023a06740c39385115a3c9407480db002e042412f81f7040207e47f7903f017a02eca8692e6882701ac038806d204e010c0a59053044e04740ce8187270a22b4084821304be07dc10084131fdd084e34d821288270424035807100da409c113811d033a061c44b88d5260601bc83a80db00c2005c05d8889210e104c1a285830af242444cc835f11052226084806b00e201b48138227023a06740c39385115a01bc83a80e90042023c1b293610aee097c0f681f9207d104e06d801701760cd4037807100d641d41a2909106be041c1c743db807e03ec051414b80e201ac0a590b500da409c08e83db15ba11bc035807100da409c23e909b046601bc83a848121220d7c1ec818d112e22fc22a88330826042c44488931302022c81f82091fdd222603580711e4a03b407485590aee15542bc90b721662bfc3498639160d0f6e038806b029642d40e8806d204e1a9485b82350ab20474209827b0cba01bc83a80db0c32222481f808d11220f6c592831d2122042c4c0889321360f549fa489180d601c403790751e4a0d7c848831d11552226035807103ee01bc83a8f2500c208247f78831011600fc07f918d214e2c94a4c831d10e642441af894488270744037807100d641d4036902701d2036c010942f050642dc240847d2122426c0858559130207b481f414b80d601c407480db004a005c0a585ad0c0a16cc30590a7098a222444883db0cb60a24142841316012246035807100da409c0d08603027e03a401081d5138a270481f85ff0cea07ba1edd18d07b522260a585ad004a005c038806b0b66429c262918d0cc60f6e035807107b5052e035807100da409c0d08603027e03a4010814b11123fbc448903f03de083c10481d5133626ea448c06b00e201b481381a1027e052c4448fef1e4a036c00b8891017a02ec3c2883100e201ac2a184fb214d2716035807100da409c0d08603027e414c0ea81f9133d2246035807100da409c0d0811d045a061c448935911123fbc301813f03ee054c0238045214e418c4e281d5137619844cd49c581b6509c03580711e4a5372444c06b00e201b4813811d145a40fc1168889138928b607480212679052e301807100da2a142ff86650cea052c570861115d1271601f81ff02a525a601280170cb22b8a455c8511649170632d94b8891b080445543db9e4a20c2103c6f506be041ca8e84dd001a004cb044167891a18a2021c3db040e2c94b1e804320ba059c332807100de01b40358061224a072c4138a2d0c5227144b485c1211e180440a881122de45c485d90a720ea159c1b681090d36266457d8b05220e1e2457c84ab10b145c61ed82072c7a2c9482e91250396209c4e281670cca01c403680430c5217043008815102245bc516908f00de01ac273869b20e642c437e8afaa2df03b40758b070f69423e038806b204741442739052964b01c40358a39214e13f485c4a3989e21bfa516c1670cca01b4103806b07b658f482e81cb01d2010c06d828b08fa408c142821103ee) (q (ReplayFast.packedGroup 6 0x1bc82580610eb21bbc18b89e72091008e03b8015038a010c09f803f04c6123cac885c701fe155c27986a101d2036c037806b00c2009400b802311da2b74142848103ee20c4b09963f0dc6131c2978785014650d443b93950a82209c3ac86ef07fa137449f848b030241dc84984d320c9150607f84f109e601bc035806120fa425c2a0906a8dc703fc27884f300de01ac03086df0dc641f4860909720d614cc2a048ed8b8e13cc01280172c8e23b426386df136123b603584f320aa14ccb23809b0a9a584c18e904d09e6591c035806f209603fc030962d0a822722247c8ed038a01dc00a848f04c526c600b8025098e026c03596470dc20c748248359209a0d04505857b141123b601280170a7a161e3ba84c68a830a441af859909a621dc0c0939084c71a84279918d004a026c13180170a821312131d18d004a005c26280e901b6098c97886630c520a14413964684c7009400b84c5231a153200ac07700860714476826309e2155c0e8806f00d600542c3904b20ee41f4109809113620c7483749b180d601bc0e8904b044e066c08e8021030e4d849c28361115a41c412f81f703f2470481a44778212089c08e93c108ee098200ac0770086071447689b104c607440cd811d0c3a005411381090426061c9c288ad13e100560128017098a14bc2ab811d00d6018482a96470122122c5669049008a0a4400a89130a2d27c6130843304bd279e14894f693c704744f1426393620714012801704c618742624999863a2a9a131c9b10a5e14fc1318999008600fc47681c503a2066c07f831d2c8e089c109848c933323b403b806b09e20c747fb4263936214fc0e288ed03a201ac131808b1fc2084c310899884c726c429f853b0a5e071447681d100ee010c09f80e900d60084131904d1fc2155cb23810b13ce08d411690592066190c11081ee93cf00fc035806f20960d7c030937706822722131c9b10a7e14bc476819b0086047403b806f00d6098c7f28fe90aae278e1af885087b7190c0f74263844e066c021811d0402098c1ed49cd8fc21f7430049c9862e4122428c22710a126c603588ed136201dc80a81c503a2423c08382270336010c074802109ce084c4e4825f03ee07e40f6903c9393089c08e93c093730f5499a49b191da0c7459249ad80de01ac80149ab9f8220c24d3c8230b2a430a4c9c20103f243f20e2c1c511db13cc03b41c580ee13bc4d381c500d6010c09f806d03aa415c03b84e7042642ac4e089690d6121460839360838b01ac03b84e7215623b403b81c5135a010c08e89a700d6155c4c980e901b60a244d589b126c203a40358043023a269c03b855709ce42ac4c980db05120a2c794822d2086082c9928850935b01bc035907906be26b24d8c06b021626b618e90949357022c0468ff30412410a4c9c06f00d641e4030848108fa425484f835f02160f64119937f13220ffc4c949a780d601dc87d806b0086067482b819b1e5201bc83c813f01d2036c012801711da0a14145847d213e0f644f1806f00da20bc8c696130ba224fc3f387ef07ed23b64b48043027e23b44cd918c93472aec26346b9ab2246322a0c53b1061098ea258876829725a44184143804a005c2a189e68243089c076c11d030d029611a818680ef04840a5807104c601dc052850924ed029603b89a30242010c0a5803900e2009400b810301da067c08e80a515c62a6c1af93a110ce21a4437937126b222cc46a831713e20a4417386ef028613243668153867e0ae20a1c14301d2036c00b85ad0976054c0fb80bb066a0e2c1c7846f0f6e0a0c20a87588287036c0128017017a13140fb8ae0814b01c415880ed033e040c01c807115364e844338869111e21d4459831713e202942849128814b0a440128017014a0d0429782b90d9a131a052c071004602942cc8335067626c498b923481db01c4036850923a901de4d186a10086052c0908263007201c403681d1135a209c18b8143033e01dc8e191af0a82471c35c90ef0aea03b4104811f23391ae6036807100de067c8da81d10072036c030808b068202840fb8145285e47b48eb88b50ab247c2050c34105220d7c9ea80a108de21dc45a93ad23da0b941e3857987aa105a076c06d00e201bc8da835f0d42074406d8061002e15d410480ed233a2294451808d045e235444185790aaa0e3c8e983350a7e02fa2bac0e901b6005c14280bd0d4e1612076c06d00e201bc8da835f01da03ac030802303ee08248ce808d045e52dc0ef91bf0c5657d419991d3066a0d2c2aa934b08de22aa2a0c06d00e201bc8da8317235e0a441af81d10d4203a406d8025002e11f44d5828307aa07dc17288bd10ea028487788ab0dbe11162a284c681430d0405041438296010c090826300e2268c4d6882703a2180c01c806d020a01e4433888f088a050c8e1811d2a0246c49368add13561a941ea9279046a0612222c071135a0c5c131803900de01b48da924b023a01b4038806f236a04140e8899100c201e4433888f088a49341b08233128a15d42aa89b90a8214fc92b444580da01c403791b508fa26ac56e83d50d4a061411a925a828704144e589910e5e00e4038806d06be4e84433886910de223c9b888b311aa0c5c4d383d5100220744bd8953135626c414882e70286471c08e884d0d721c04a9387bd057710c41c74143a6e2) (ReplayFast.packedGroup 6 0x23c46340258e660092560c80323512aee082960c954f446c8874a9b8216549a532c06723e129662ac91ea94ab092c8744599808216620f1c23103c5290632a95b294771fdcae44a39807647b250bc56523e9283639991ac94170dd48de4a098c424782193c367064d26260848988930b041c4c24983846e260a4bcc06912f10f6e12283da8887198c2214a058cb65652445c3811115279e125945a92c703e44b146358eea18d2259c245096527461bc92d093971d3427249c98dfa213a4e1c57313830df407a49bf885e10a453649bb8ef21dd450649b1886a28124d6c27b2b89268e21a8a16922f245c3b98a46929710ac50f49178ef21dd44fc8a3d0862288c48b873d0822292a48bc777145e1dd451e8917095628a248bc77913f2022c21c89d30862288c3bb8a2f0eea28f441780910a72245c4bb894b0da61f442bf8a3b134609ec52586b10c0620724d1c4110862288a4cfc4592be122064408001001a44c24c9c81110892646095801b005e13244b7cae7098d25a64a2800d09a925663f68728927f1af43ba86e6927b447c3b548ed844e22de0d18b20915b040c42748aba6ba01ea454c48709b1223619b9386909f545c42748898ae6092c420869290cb0a54af2484d8d0e05ea371c429084e2d4a36fca41084e10b460d46c7886e10e464346b9829e2d543058b628d432ccc598860b167919b64c9910b23cd190632c85d08bc31cfc39c87431e0116b62798af885630ac44b745858562256486245759a6a3a2c0a78c32856313cc15845418e6214f639f873d1d69134e75791991d55060e01b8182896704ec320448f912a062a086c29106d60b92025c10d009512365ea8bd9095e2f5a23bc59d0c9111163638032870f1c34afe418381f2060c03c434f84860fa410981332776070499e85a32bde20442fb4263809213f436884b284bf11a4a728462842704cc9da42038eee1b24291876882ab1974567414382560f94a8140a385360be203bc36102161efc971404380a2021a012c7ff0d6a574440f40178dfa580a00ac077002a005c279806d00d613bc815401780da01ac00a807701d2036c0378025002e028c02184f31e26407480c81d115ba0a140aa846f090207dcb25902125f20c5c2e3901b10624f7c36f84451fb9010e03b84f3049e028c00a8077008604fc036806b004a005c0a18fdd0402080c0aa84c51112171c110420380860054036806b02863f74100824f014604fc44481c58cc608820a1c015014601dc0aa82130286592c012801714c9050e035801500da3c4c03b815502861612051c01500ee010c09f81550d72005403b80a302ab13cc89f401580ee13cc00a40238cbe175200ac04300ee071400a802302aa067412f807100da423c35289cd00d601dc01181c5008600540aa819d04be423c352820309ce42b2101c04300ee071400a802302aa098c0ce825f211e1a9c41880770ac608d40218155033a008c4d68b25038a005412f813f2b22080c035831d202a0d3c7f6808b01fa1dd42f08a58869f2c9406d806b002e02fc3c1834b0efe0d3c2f08759210a4184377810b011e5852131c19d04be423c353945c84bf04fc07480db040618a42cd85d50cc20a148474155804600540e280770086055412f82030c51097e09f80e901b601ac01080170b361754330865f0ca60a144cf81ef017a2b02101c06b104e28e20aac015038a055430f89ca82ab005401189c3038a180c021811d00ee04fcac889bb104625d449184e70aae049434a806b137e19d485682350cd9052e3c087f5259104962ca85b480c3219441b4023802a07140218025002e008c0ce821313824ca40218023033a084c084822700ee13c4279806b0a5e04940308ff70a7e43040aa909702960114187906a82ab067423b414b80ee122c03584f309e201bc83e8043033a089c0848213002a264408e9097061e41ac42688a90406097a092c03f0919018629780150086008c0ce89910426042411380770aae13cc08e813f01d201ac03084bb0dc2061c9b08899270a2484456858f04be09840fb81f9070e0c744e890392a0a0f4a030c0430046067400a8213138204fc01280172b221322011c07709e2155c2798015038a010c08e813f00d6008c0a582632c8e3f84413831d0c5241342d6810b02aa14bc29f8a5520aa024424589c900ee13cc035806f20960d7c08581c52c8e209c2788557002a180c021811d008a0a444268061024a246c3db8235127a163a0aac06b00de412c1af80db004a005c26380bf017a1b34370833503ee41240228291057222c445b88b526e2223446982e502aa0e2c1ea83c708de105a131c6a101d2036c0358025002e2b741428263098a131c2e388310dbe1e0c05f8ff684c711f424086a100de01ac33188312c26151429e87811fca3fdc7f48feb1fe2209c3ac810b06be08cc1ec80910dde4c3a0a5c02300ee13c427986a1002a0714035896902961a94131848f1fee15d42a2827b1155123e2ab86a100de01ac41383171062584c2a2853d0dbe0c743ac8fe51fea3f8c7f48ff10dde08d4148810b06be02449a74263838a25a403b84f109e61a8400a806b004a005c263848f04c63fda247c0db002e15d405f827b0f0622aa131c025002e131c3508aba829725a427986a1004a005cb2389a300d613cc7f0854501471a840a5406180d6))))) (q (q (q (ReplayFast.packedGroup 6 0x33bc15a8d78abdf12b474155eb895e12b473c55cb8cc2174266cd5cb19b1579639f8d3aabaf20543f884458d8a111282ac4b50ba90b3e3fe9054857f0afc1678032aba319ac334959aa6f34de46ab46318cca144431855cb886a353aae4cce70862399aae2c79f0f8d56fe3478842ab670b3c1e9559b82161ef41b19348ab3312bc2568e80ab2b180c4948124aadf12bc2568e7aa78f02d40e24d21a78e3482670c1d70435263e6708d5a9077263c41d548780b2521aab5c2af07a5509e2179426a8c7518c6935567ac321a7aa31c435196d49ce0389462a4d349cc2179268a4e749cc69152cf885e4b3aaa9c5fb0bfa15bc349529b89524a6c2999126aa97086c10e805302ed4b069608820aa67184c748511f8b2a0f4c375813f223d54a61be8992aa4f169490255238b4a1fc2a8bc16905b60f4aa86c92f124a0492a81d4d529ef015c10f54ef83a254ca9e0c1d72781477e0a691dea9d31dec376533790024cdc09254e589520492a6ac21b043e043c05f54b9803a00c426254b78ea60b4c3765499896e1baa9acd49928a14d1e303860b0c1e2e5a92ed359268d3476923925d1a395266304860d1d4d3b7676e86111d2536fe6df86051b5d516e43085b8a8b351647274b19963234ec6b386051aa92c66a2d8b190c2234baa2dcd330c163532a2cc6111c6136ce6d9860b1b5151465de944b973a18145d84a27944e10bc54a54478ffa20043ff8dc8a87b18445aa54358afe160c69654318c2e34ca967d2cf18f150be2188c70a79b19849e65427990a10c46935419861e120aa0bc23d0435501e06c80e305164f9a9fec0950126087a9fac28b04394fb610d821f021e0a2a9efc75514b548863bd92208d831b0435d95fea7a3450c98653cd8b36186c2e753c7886a10bc658463783ae18da9e0c24f043546762cd919ca77f066430053b992fe4aea72dc42f1cb5467630d919ca68f4d1c69453ab80a6044405d53a1a77e20829cec6c717e94b36966881ca7231b0416086e6a70720543f8538180ba01642ea44a18ef612829bcc43519bd4dde3bf9528a4bb10c463d525bab36253a921d243085e10dc92e4bd9886e2f62921d24324b54da649b8904a6b310bc9ac5345892643a2690d3451a414d9e257953c99c310d46705359886a32e29a3c431190d4d162188c7ea66310bc21a8cbaa65310bc72f52ff828e2d92973c7dd0fbe1c8a971c65b0d512fa663d843917d14b4647c8904a45b48b44a752cf8862346a965c43917dd4ab64a88972a5571ad43ff93b8a54f0ebc3e74d638c0e358a94bc6ed0dce12fcab7527ba78e1f3a93cc7530f9d188e3118970a4ef168cad85273886a32ca934c4311901498e1d79418a4bb10d45e8525b979a10c45f152178ffe485a92cc7870f95495e21a8bdca4a709fc355524d916a0ada921c4332485492e21a8bd6a48f10bc21a8cae97b310d45ec5243887231d291ec4c50dd548d639995caa45b24a42de52279aaa10dc62844a18942124c910c7530dc9486e5f384331a35485e399881ea42b12bc0125213874a1f3a907c2cd06a54836519842914ed482e905843708522762905c9d3085a287a902c8110fe147ee12b8253176d47d640a872ca3e310b45f251718e7a1d0469c513fa2e244fa8f7c73d0e8230da5c5cb8b184147b68f58ea10c2e2eda8f5c6110c2a2e624a0c69f12822072580cb01085e10a46e64ac9802a2b2254ac0151529479e13d8aeca11f10a484751e5805e007c0bb51e1884e342a8d6c607235a208a8ecc4271a21475e686906b884e3482830d061085241aa8eac42f085237528e9c42f238f10a46e951c3805a4cf28dfc607103a25d48d689490faa1b54157904ca37b053499c51b5874a0d628d8c26501e946be0eb821ea35b198c4ba89232aa546a62528442a34b196ca454beb885a2faa8cec80d0bed46662dd8929129d4636407872ca21f1cdc887897792ee26328c4c7372b9546063f587e50bed45ee3a1881ca2eb1e2439b92bea2e7090409981ee8fb31f642db5171886e10bc613516f8e7a1f0289fcbf5086634a2894c975103d44964ba8822a23f12942dd511b8b4e04ac3004a578e92295a887c8030f1220da885c31b06b1441e0a7814d167d43f62ca95ac8b0b169c3f842b18562161287dc5a7032a54fa877d53d12e943a602e84c886330c643e750c382164fb284bc56d0f95425699b85bca11f10bc6ee507d8c0e16f2837c3a706b141ae2178dd0a0c334242138d1ca0bb03bc1455055930e2082826c3a106b1412e95e8838a0931d2c3735043897e0b6616c86ea92ef25dc98650398ffa0f2496748398f1220e2819c23901e940863a986e6a03701949c150198c0a181c7575015895a4652780c97510392c167808b04971709545c54ab3802a2aca801cd13085a2fca800c809108d3fde12b8e709fe710a45964fed87460d627f2cfe5086e3fa62148c0c9fcb34342168bec9fc73f4c7f0c429086e3022592cb251efb1a5c34e8f7c9fa72fa42168d089e0310bc21b84291805306e3fe88011a012c165828b318866109c5f04b259ef61a6c7e94a27802a289a58cc6050c0e34ea582cbe3085a340a580cd19084e341257fcbe5085a341257dc1052c012bb632e95d68def179437b4ae3900a2c62570c7772a451a66115869895bb08bc9b44acf845e4d1a040c10501012b3607e9380918f) (q (ReplayFast.packedGroup 6 0x4c0c4b58011000644c2a8bc08d2341013e027932a872f0e9c1cb80f4948b194452253f580b64c4c0b952dd8c3e20a287dc74f105141be1408ab2a0431dec81047a38f465532564c37723752ace22e845b01e9291633c86ac944f1964aea4987930e56ea4dac667264d1afe056906e8943015c02d8218810b1fd43bd8753010a4b7416886e708160fec3f587ed0fca1afcb0f951707a6563c0ad86c12c25055e04a809327e902163bd84a1010a02e416691b4810b1284331852f0ea61edcaae8a450ef61d4c2508663010a562c3e783af24f61f1c4718157272212dc0198a27136a19ec2b890fb082d289e3bd87530f9e0ebc31086a90d6209a497a49b5aa92594407a40858942055c331877b0ea64e44471808509765ad437287eb0baa05740c98a270065064e04980990a9d021604284a111c6055c3148193004201ac03680db01d205dc1458ab3159200549a389b48e8f025404c864c83271dec0c987532985079650885468327021425088e302ae1dec3a99391096e064c35d87e50fd65aec3148417032a17f4b3c85fa832702140c984a10ef61d4c9c8815711c612dcb5d80270fea56c420b419383ca1dec3a986e7010a1d1c0c99674aaa7593cb30419389421dec3a9939102ae238c25b96bb0c52198c2d395530256064c9f6555394225af42fe41e58ef61d4c9c884a102ae238c04284b72d7604ec09981e50c52554cb5ec819082d5aee0198e752c6f025404980d901c658daa5bc4210c5e29f2042c4a10ea61dec35e808509761b920abc77b097e52da042c4a111c61dec3a993910d7a1b9437384bf2cea54dc28f96bb144e0264b42815701ea46c41d78084ad770e74b5cc79d0f99238e3a9877b11c55ade057854c89431dec3a9921309415ad635f84b90dc95a9e32b96a6ad671bb437386bf09895ac62178aac89431dec3a984a10f9d48f6551873b152d12861ce83af075a48f43a9877b0d7a1b9437384b9098247fc16084a12cea14a451389e50cc23bf4b4280f50b96571c0f4823f04315abe44f8868a47b1d4c91e471d8e3a1fc2b56c27b2a215aae2ca85ba96cf11045b356a98fea587a93cc77b24f148f63bd86bd2a6248f2b53d63d0c9a1a1412280f4ad4b1dec3a986bd0dcd02160428118ad472c646dbc42f28b136ce6d98db6aa671304a9954078cc24ff40b19406a0bb037c82e56a184724cf2b4fc221043a04b48184e7580b605da6e5cdcb1ce95a7611e8218ad371794a7155238b4a128aa86c8192a4535666a681251ab143f6a8690fcad331e743b55697884e31cab4ac67502f556a60b195a8acfb12e42cf85d4a8871e5c3b544a1acea510c250829d2cf9161640a85848e8f1af43bd87470f2e1dacb49c9d12c2d48f6b3a923ca387470c19953f581b2038c9fa568581325a12b48c16104e20882b47c4470882322aad8d64f2b6158be2138ca29a0310fc68055c783d258baad8c5a32b8d36fe6df95b0ad1b0dc41bb876aad1710f49615689884e32a2b43c2410266066289ec243267926d689e89b4ad0b124c01956838926425c2965667acce379c3058dfeaccf181cb33523da47a18d2b40c4350852327ab3fc42b0852322291ec77b0d7a597c00e8031247959f60798332a27b40ac8b4900f034644f2b3dc18700122512a21c6bd0ef61dac3b7879b09431284296522987520d628d3c60716e940ae914902b0352469a914c19d033e415a903d229215649d48c29443240d127e24f852c9b6736cc3089670acf315bc2724dcb9c5a10fc6e556778c0617fab3ac6bd0ef618d43b7829d2cbd36566ca86671b2d59ce0f38648ace336946d486071b5d0a9e3fe82a7265959be21584311bbd592e40b964f0fe1367eb258d9eacdb11046be566b892257fab34c4912cb1599e3088de2accb39442208e04acc7037c06e8468acc320642c2565f8ede1e74199565d82b600cab2dccc30c0e32fab2cc3bd077e00caa99c4b92a65593e1e0964eacaf332c672860519b9595607884e48bbb17a42ee87f0aca7168cb1e56518cfe1ab2b27c3c300655936b268b950c2a3a22b26c60f0c0e2e5a960c7fd258101863fe8060961f019c587563f8fa616d2a99c16d04c95146b1f93ec9b3f37742268d9ea6b34d64a2895331db5565e6ef84291a550996ad783d3077a00ca0abc1e502ae099410c539b9032169c1e187f09dfb198495b803302ba174276ec66512ed3aa677e8ea91db92226444869304924e6aaa1c0b92b2d36feaa186289b6f36fc6db5459a8b238f472886051cbd5166a2c860b0c0e38d277ecebd1dde181477e4ea98c16181c7544e11884e38425c0c43f1701220603488809b2737442268d92ac97111c2208d8cac93381c2138e52931b065ca9f48e191c22632b23c12f02621fc2b21c0e101e20a2a8d8c271236158fe11f821aaa0f198ca83563d8cae191ab1bc28b043158ce09a85fc959f0a545675631aa9203d40568aecac5f16ac324562d99e6113468156279a8e15ec69c5625859a0d5a4bbc977142958863bc961f8cba20c25dacbb50c1a3a7ab0ecb592c33185c6974b47ac32182c3078b46ac3332fc30b8b48ac1b009cb065617902a1c928e7d02509e6473ab09c5fd299e17da6b9c7330e7a35cab07c0df01ba11aaaf2d5e51af13c2e39a8f0aa8c7511c40e5427a84e518aaf7c4af2bdd583600c817727f9580e3ab8828ac03) (ReplayFast.packedGroup 6 0x1f8497a80f50ae217da55cc6111da909c628395a104e2180c39787f7157216cc55a974095735d14397882d10561aa493d86b12e8219ec33f8675240209d404a802b1572277cba18f6d03b229caad0c38904e2180c39787f72e925684b269741ae8a20b441586a924f61ac43e7867b237556863fa87f70c165d6a1c4c2710e5e141c1c451b180a25132776c7f50fee51321c4d5a1027e1fcc3fb87f91d2234ec0a7814d18722e741c4882b254d0e2630197450fba20ac3f083890aea17dc2b887c68aeb03c441592f48713180cba2882b071249ec8d843898c065d143ee882b0fc217ec0c7927b01e909c630197450e5e04fc3fa87f30ff25d5c2ba95a11dda16ccbac8eb91a763abc2a0814f18725d7475382710d2e5d7a138c82d0fea1fcc3fb80df01ba03841389741081e0884a2c80ad015e595c26183891f515d7e301882d0fea1f743fb87e12ebe17dc2fd8fbf09c2132402b81bb04415d7e30197450fbe1f74baf91b109c615cc39151b1a36203d4122949eaebf1f7c17987ab2c2d5d76416975caeb315d477697570c0620b43fa87f30ff21814bac8d6f1dea053cbae8c62aeb33bb441687f30ff21cfc6bc8efb029e5d746354eed8fea1fcc3fb8eec8aeb1fd43fb85752eb21d043a18ee08aeb5d5c301882d0fea1fdc3fc860b0c0e5d7c750975d0ae95d7e41687f922e21cf40a78c371d4a5d7613a86b0aeaf1fd4bab975d0c16183c5cd873d17315d763fa87f72eb25d6e30b874117555d663fa87f71d161cf474757578fea1fcc3fb97572eb23bb67718eed0e7e3a42bacc14d2ea95d5e3fa87f3178a2f2c39f8b9caeab1fcc3fc8b630c1a34eaba9c7dd0fc208fc11d85faaea31cdc5e14ed79dae18545d6574f8fe61fdc3fc8d5517620514628574d8c0e183c5dc574b98a205345fa5749827e20b43fb87f927fa26f2ba3c6070c1e2eea774cee31dda1cc47744e019c0210a46a855a1827e20b43f987f70ff24ff4ad08aeaae8b1f743f0806d00e217f2ba1c82d0fea1fdc4158019013215342655741905a46c407a8111044109f613e86b081af042c06b573f902e0fdab9ed5fd0c015cee3bc86c30ed55ce63b987990f8d5cc6b9c8b89080a5cc2a5dc37b2975539e3fb94e6ae73109c5bc5737aa7a3c02b9ac7a70e45524600e9490ae67040c9eb573196b65cbe2148b78ae5b1e9c4cf572b859a1e0c3735553aaa600cab94c77b0f8d2b262b98ac8ae4f20443488846ae4b203c3d38724ae47168c24f5721997632d441c8cb6a7ab11d41b093d4a7b74f6c9eb571f8b3620640c885fca1d71fdc8754a158cce2852b8ed5910cb21864b8dc05b0b9d510e3619442ae330d0407e8013000e4ffe45e93ad1166234c9ff46ed8f021bb2b8bc6610ba95bd63cb9512a93f20b410d42eb86d60baa9c7c6f52de9366e7378dd9089a366a4e4c5651391478e07c807ca20b2acc4234f6b89561b4a79bc62510513cd679b8f6b04023cd279bc1ff03f23cda87cd0f903fe07e488250f9a1f208048f15151a2a2436a8b4d49f0f69455686f915503f645a28a7d14f03f6458a8a8d16503f645428f4c2950aca4e3a8abd16d21c607ec8ab4a1b840207fc8f448b99622286c15a8a4c90f322e443c5715807601eab89c7f713dd5c4601584c6ae1f2f342148bcea3fb47f419950b7a16e18bc859570d8ad657cab85d1fd262d4f6e9ed838aae130dac4a257078916157426b570380365c0a2c3c02f00361ddc2c3570588523292896d12d03463ff2b71c05d006612e4b7140d786c6035a464c293066e2322a24d0d5219e51248695703805e131a429d0d72192432c868885321a55c06018802f078a5112a05c22728160612b7fc6ef2dfb0a441734c67986a1cfc63356fb8d761d2437353eda7da08ec10d56f9809a05dab7bc113051524ee3799605118a24ec3a256f5aa3a135cb79c00d18bb004c9a74b3f967e39845c8825518512cfe59f8c5d04a62efa59fc25b04ae2cfab78c6f109ba4da43c756bf8eea5afa824c6bb20915bbe3bf8352906f14948e5478b8f1619a441b56ed8ca62132b75c43718f1588e081962300f95ba613d8416adcf15542c656e588523262b71c05d05b91b1636284e10e515b8640888430d0e5b7e2b5852c96975b7c5a586071691339666e8ce50c122d32b6fc6150c1e335ab6ec7890e6e5632b6dc2f508d95b663618724a12f425c3cd87689fd314ac3234bed983e10147f48becadaf1e1c9bb56d5821615649a556d38752120ab68c05d2d095b3e3439652915b0d7c45643c99292248c36b83c90b755b3611c81eca82b042ca0a53e980c64fa2b65c71325b55b262988262ad8f08d407656c5812e0de407a56c38aba122c26a411f823e08940ef42ab86660aac3b443db82660f6ab60c23503195afe35e876aad7b1e643b544778ca611dab5dc2dd06455ad6081807cad2b14443b45675867e4d2a9d0c607274158a62d186870c0157560cf819d20b544d689a881cab8f1dfc1d487c8ab630a4442b810c95370d8c54d4121833a048296ec80d25b9510e3b99442aa0f02e4a8350438f0a410a322c7810c89166607e859894831ddc520555d8ca25a52aa6c6572b8d028607c80a0a6ff019cb1449e180ce2782833c06526fd1ae60a386b88a97019483345498a9620bc2a4538f8dfa4e3c00b5131918221b403c800505cd2aee0d18abb09e6))) (q (ReplayFast.packedGroup 6 0x298c94b90b325ee2bbc39a8411082a10342018199204e26dc4b390530516562c2634967804e00640ce81a52016259c85a4aef812a40fc07280e30132009c0148411082a100c0cc82f914c2409c83a83d90de6426c85d846b2b0a279c85b8aeea5ef4bdc55f8731158d4bde39a8739161942ce04c80931fde42cc85385350a922b5439a8ab0a52f2c4439a8acaa2532c4407380e3013200ac00c8095225250ac349865513ca2b7c2658aeb095e429a894c095207e026485b942d15e940e632590b715e9298e58d80e501c6009c014840305f2298c83a8411082a066481383d9155d3ece3c09296984700c401783c48dcb1e043724677984a30a441c8c228a3b147433b86469ddf1e0cab84edb812e0264a5042d98f06130416c4d7386ae278e08880bc92c70b241a948698d0e51a21edc3db1e591ae69e289628cf7044ca38404789e613fc02345b389e63e2a2d7c51f0ed115e63968758808f011c7e543db89e63f2a138cd731ad61cdc6b6414188fa279a03fd4030e4900fe3fa803f00fe05042bc814d0cf6182c5cc8141007e01fc2bc814d0cf6182c13886030fee59341ed8b9e84e30504138803f00fe16cc2d78579029a19ec3fe83c9225119ee3f987f728961fcc3018bbd0af21fcc41686b104f610bc5c74579aeaa1fe40a4c60b0c1e2d520a0c03f0fe61fdc3fc814116b258646aa4141828200fc3f987f702922ec43088b9482931fcc0a087f70c261854748414182821fdc01f87f31db62ea430b964c828301fc01f8603027e0f6c0a087f7086a2d240a496ad035710bc5c241498fee2e543fa8bab267e02e45d084c309561424791414180fe00fc138813f0fe61fdc0d081ab035a05040a488691dde15e499f8f130cf60ff41f496651e4115e63f987f92d5a15e435c4869829205040d681a100fe00fc138813f0fee185c74987fd261a25cc46e88692d5a1ae4a7d8e3090d31fdc3fa8e8b086a32fc99f80b91e5a130c18b8f231e321b3c81c46b9905a088410f86b91e5a3c4c787830b062e0c74109808b1e363c6478f8f2100ce0dacad8971902191ae618d831506420c247b486ab9f623e447a292f71f3d19ee3f987f92dd23c5a1edc82d29b5020e13d86aa80ff00fc3fb87f300fe020c1ed814f0d4113669ab86d287b7020c3fc87f30d722caa041c7f30ff2183c0a6814717e901fe01f87f70ff25d3c03f84372c3901feba787f71666185c616403f881e00fa023cfc100ba3bb201fc271007e020c0238eed0fee1fd4264849300fd09f69c984dc80ff066c190831b039a0c240de8fcb1fa23ec47bf8f9f1ed202442ae89e2808f00fc1388047064213ec7e04047807e09c402383211f81011e3fb87f90cf500fe13887f70ff2011c1ed850910d2066c023827d007e0f6c284807f10ce4dc447e87f50fe61fdc3fc875906160c5c18e86ef09b219ec3778fbb1f2e3e2438696fd1efb0db41af8fb29e8f0a44454c35f05cd136645484db09b23e5c06a8db780260b9a434cfc10cf716cc99443db8fee1fd4261852f033621a42848f4707b654dc6db867a87b720b441583db0a993d1e30187dd0fc206ec2fe43db8c0604fc41687dd0fe61fdc3fc87e103aa1ac41108b192eae3d1c2fb860707b63cd461648698fee1fd4261852f0c065d1413e803f027e20b43f9882b0ff23bb400e801900ae01742a68a1110d2075435882210be22c647be85091e8f3a240a78c3090d310040cd82710c061f743f081bb0bf6142403f886710d221c4447937110ea24847a38f5d1f2203b4386831d01a63e4ca0a8f849e8f4fe4181871311163d1c7d853f98fbe1f749fc832315921c929fcc6ef0e1a0c747a38f952c0a3eca7a3c59927f23d1a994cd2f085e38c2023d329008e3c8c2d98f1904fa1fd43f982711e5a1d64377830b063a3c6c78f835f05220b9c4628907284a13ec3fa87f31e5a1d643868f2f1e3e1fdc3de8e8ea84b3c8c79297431151011e9948f1904fa1fd43f982711e5a1d6437787f7098614bc185831d1e363c7c1af829105ce22f44628875120e16647878057008e5134792532984e20c4e18b8f2c808f13bc3fa87f7115213647918485099100fe13887f50fe61fdc01a8005007200fc02380451e5a3c8c7878f190eb25134a9b830106261bbc7928f271e363c7c2ae835f09de509426d4f79a652359a6dbc0391b6e1a742aa8afa9b6f3f1434e855715f519ee02b87f50fee3ddc78b803900fe219c47e96c30cf63de429f84ca93971fd43f987f91ade053c631467b890a155c26a439d853a5b4213ec40f1b6e09c413e86032e825d144e5867b2eb60e7407a575b905a09b4b4cc67f0d5519ee416867b0d51272e30187f50fee025404b80190056272c2648fc11ede3e9c7dc85b3084229e21cec39d0fbe20acb4c439d873a20ac1be87caaeb320ac3e557578fe61fdc3fc8e911a76053c61c57418802180c6db97572eb25d14ba0575981ca118ababc82d04da092c35557419b6e09f4ba05743ae863eec27b83211e455d0e274850306423c92ba0c4650f464fc2ad0c68f29b1272e3ee87e10056039c4e585fd0322451a13ec6031b6e20b413e52f58ff21fcc3fb8b190fea595c15a90199dc6406477a4ab98c162ae26dbc7f90fe61fdc58c840f1b6d0e2675090191d1509c613883890ff21fcc3fb8b1924f710a4b334f6d90561f1c93d97450fba) (q (ReplayFast.packedGroup 6 0x1cc311819f0352464a4d2c9b3144a038c06c8027003202540b8828313ba0514311d12d228906b63978623035a25e69f3872f0822038c06c92dd0515256639784f915f106b620880e301b20a0c00c802702e2038c4ac89bd035a100c0cc41ad8c3601cc4bc81ad205525e6049809512bb268414684f9136d256600c802702e20264049809512b20a34884895d086e26a24aec41109f22a5c07280930052094c86680f9006e100ca8c86ef0dea0be48ad495993aa104421789dc926b24d42108958926b025c879915d126a44ca4acc0932206458489b893583462682499c253028a457a488c7830126025cb12428d851a4542044cedb0111243e35d880b0e520bf482741ff8856280a0f0c093012e29fa044c08903c207fa44fc0e501c6243a0ffc1ff113d243e46d8462913f236c0ee47478fd22562395c093012a086453089ed21ce2a0a2aec0d90032021a29ac33721a90c9e86786d121b109f656a8adb0e7e2ac20ffc0d90032105404341e1880607841fe8aac83c3100c2138a8e83bb5484547408983ba02240f08403252d07862018b1a83bb02243a381dd03c21bd446d8aa3084e2a1a0f0c0e500520be40718097012a41b481a846d20e2236c2108a6f14a6111c54941dd81ca00a417c8099012e20cc0ee81e120da41dc83f855d09161bc41b4879516122574a609395162e1cfc26b41e18e5e1bd458d8a5b0dea2c2404c802b0032025c30d8ac5099213ac39f9085215242c41b2855d09165bc20eec1dd0dea2c6c37a8411081a2a8c2178a4283bb039401482f90e5e077458d8a5b0056006430d8ac5099213ac83941dd81ca00a417c81dd228e40720eec0e500520be441981dd20f6210404b906d012a40d4838842100560064539873509ea13ac588907920e6186c26441dd812a40d4116809920ee122c2ae802b003218bc339893512664e5448584d50a2a13ac29784c720e5027607380e50132025cac9408981ca038c81c8089013a205c236409d83ba078404e817d2b3e1cbc39480892072039407196da83bb022481c80e501c6026404a872f03fe077432741ffa07202240ff80e701c6026404a89a5285507fe07280e30132025439786510c9a07763f387eb2db61ca204ec6ef0e8e0264049802b003202740ee8fdd2052078431589e503fe132481241ff89161574275853526c6135a0f0d0390e8e1cbc0ff84f11595077681c80e701c600ac00c872f102a17b42f181dd0d2607fc58889a504fa078426385ce84fb562c53141e195d62c443a3802b0032132c56f84af159613d485541dd8132024c0158019012a2794aae91cb099620a45758b0315be2b2c302929a813b027481c808901ca038c9aa409d8dde1d1c04c8095202e40b4814862f0ac6122c39580992052024c7ee802b00320782044d0390e8e01a404c8093011200ac00c8097012a09f4201914714ce227c8cd81dd202e3f7480f902d205218bc2b1848b013a14540f0c52f0a6a131c812409d86ce18bc2108911121e244c46688a3110e078c0f0809d001e0c9a44fc72f14ce07fc4f2889f155e025c04c908901263f9c0158019099225e48424aaf8e5e07fc4f28099012600ac00c809508423f7c82084c9207a25e62a484f1164d227e2788a7283ff039c07192dd0d25077653382330dde01a404c80930112009c04b809512f242fc7fa9045211615742108367155e23fc9ca939f113e4e649e181dd01f641a40fb81ff20b251048084aaf813242fc553c48b0aba13724bcc2330dde02640158019012e02542b18979208242242108367154e137424390a9233a1322553c099012e42240498ff10ac601a404488ff272a4e7c9cc93c301fa4194187909292f31bbc049809512f223fc44f8aaf154e3f7c210812303c52abe4bc890311d24c0c2b18233012e025481b81230c5e4e2c557844d0ce52a9e3778979272a158c119806901120d9c07f939894cf1bbc04c8095213a40ec5538a6721412a9e04c909d01263fac405802b00321cbc5538f37099213c484c8549164f14d45584aa7813242740498feb01ce038c04a942b0d26195427885331561299e31791f684fb40e437787470132025c5938a67151e0bd45918aad0882427484190710aba122c13e8af294cf40e459386ef0e8e299c5918aad088e2a9c2178a4c954f026484e848b0aba025c84180931fd60f1c26e88ff120a22cc9a88af320e20bf4181905f154e010414982b6a0731cbc4b34fefad622c8e1fe88da95eb2a0c545873f14e52bbe51f8a490e7e28aa557c097012a40dc8458979281e078a531cb230e7e2b2a4b3c80f0d865cd23a3c72f14c6259c3a389a5905e52ba3a3caaf0e8e203cafb884113491d1e5578fef0e8e2bd404a903f012e421c8948a8f15de108484d4fef81ca038c3f387eb2bee1ca44d2884126f52bbe07280e3151e11a40ec958913e92abe04a903f013240e24d2c095207e025c843909b08422a3a4b3c097210e024c2088415081a100c557830305fa259c848835120c60cdc4d24aaf8dde025481f8097210e03940718019005241d414a8af3117a4e7c577906305ba0cd45574aef812e421c14a8095207e024c7f780e501c60cf4557c327155d259e0718027080610540cc9027081a025c84380d901261cbc18182fd21220d448318337141e1b4485392dd12ce0a2c8294a6381c6036401580270032) (ReplayFast.packedGroup 6 0x389c21f8dc89517371c734843f1c452a1e6cf8a7f004a2a0e5418d99089a375a541c4470882361a53fcd9b088e11046c44a7d8bca176c3f84a7994de323464a844d197529beb478c93087e32a2521c5eb0bde0a92512c91117022e42488c91116d928866cf8dca9433365c2268dd4942704049d44a0f884e326a503cb4b19c9280e3958bb2940317d43f849fb93f628045eb814d179928060a2814718f527ee5a48b29029e2d024f9c6572ce527b62178435085232524f4c6e316de10bc5a849df8a6e14c486e49dd820a51ec4db49db829a35124e7cf8d007e3d2a4dec0570fea1fdca9c49b78a625b9a4d9c36d120126be07d8356935326a437986f51f9926a67d086f11f31269602b8eec93430da43c849718f2e5b62008d3610a96004426a426d84da1aba499cb39189a05345f8491196ce2da2395d10725fe2fda37fc2ab0ed918e622084471b09188e223966c85bb36e4703843f1ca5048e406812284fb10cc2138c0483ff10c42198bd283bb38e42138dea835b13cc37f41518a7618e4b86408983ba09f40d681ff0112188c503408981121cec0a881dd04fa06b40ff872f0e560b742188a128e571e7cb94415182a2102c13e81dd0112206c04281ff035a490a234c59b27050b7691e808883ff236c0ee91dd07f207fa13ec08904fa1d0416e8a07086a1cac044827d0e822a5c2348a2a8e570b742138431140107860b681e085bb26a40ee427d84fa28fc16e842f153d0b7613e8a3f03ba477421a8a0e84fb2a0c0ee89330856283a0eec1dd05ba244413e8a1885bb2444044874305ba10ac539462388622a5a16ec0890e86281a0f0c66127f905860b093fc83bb077404487410e862c320eec089158e1cf455f41ad874a07820a8c1510c460224ad18a8a82a3054431181ad05b905460a88093012a1cac10c81dd2b4e5212395c1dd0c4606b43958a492b4e10ac50c472b885a07740d681510112024c0138019012a1cbc3a187370e5605cc0bb90f12b4e25c4827842b142525c616881dc8e5728ac0b689de8d831e0436041dd8c46022457a89710e7a077421689f283bb188c3958af502a2024c04a81dc92e3188c3958af502a2024c04a897113da0776878866d085607724b8c623085a2bd249ac595028e16da395c623035a2bba311cedb0c461cac49a8933084e2802395c623080a10c43954935926624d2395c09728861caa49ac405140524ce04980970efe55f2395c089153e1ccc551466d8126025cabe46239db606b40448097147e1ccca218a42881319b48aa41ad886e06b40a88093012a102410c862288130f1c0a8802700321022311c42f086a27748ee89ce835b02240d687430c4610dc4ef46c18cbe12ec0c94623878e05449f34409a7ce05c20d6c151078e10dc9f389f282a3022439781ad02a20b742048623158e1cec58b86bb2e5610d450c462382a210240448b0d0e822b1a204c1ad02a20b74044872f0e7a1d0c39b8abf158a1aecb958435140d0b760448a490e8628aa0ffc1ff13f610ac51041ff885210d45004151964606b40ff8edb01f605440498097296903ee00c802901f507fe76d81ad003200a40ff897905b907fe59181ad0126025c1a8815182a210d42188a24835b06b407180d908d20a0c145865d27fa05b40ff813f0812188c21589a9140507fe0d6846901c6036414582830cba4ff409f816d081207fc2138089153e1cf455541ff835a038c06c846905060a2c32e93fd02da569c09f840903fe188e0d6846901c6036414582830cba4ff409f816d084e10260448a6f14f226bc53e840915264ce43ff8a8727e210c43cf8a012b4e2bd2204ca79135e102453e446987f2236a13ec42b151507760448a190e7a283a0d6c0e301b206b404a955d050906b632b93a68113022454781ad011226ca07dc3a505b902260448019005600a401395ff03ba036407d801901c6104439784150516024c04a8219004e25c430d961a81f71054405872f01f6048e30d882881f7100c00c80d9010e104404481dd0e5e03ec091840d003200a426687cf0f9a1dfc38f96ba8247038c06c8289081a0064013817301b2021c4de81230a162a5c5158ac7136e277c3df89328247024c04a8ffd1ffe3f6c80281fb0f7e27ca07dc019004e05cc06c80870822039c015808901ca038c04c8093012e1cbc20689bd01f611ac52d86f7061e177cae783b306ae5cac3c284c904fa048c285914b2019048e54b843313bd03ee0ee84110032009c0b9872f10160364043840d137a26840718199051200ac04487f30132024c0148095078a0c0c18789710bb6177c3f890010c9e03ec23486c102461324193872a88d3026404a916122d64514a5b916682470394071846901b20a2404a8b3f024645344d28623088226ba091c93513b503ee04c8093012a40347fe8fff1fb63fec80890070abe03ec0fd806502462b724d0c0e301b20a2404b90f322ba26844ee825b13d1276e0fd89da83bb1cbc96e81dc94cf0e943e44a638ef252ba530c78525a507760ee958913ea10b454749d581ca038c2314089811210344ea4a538132025cafd49e58fd21fb439149d581122a3c0d6c1ad2b4a54820d6d4ff151d022604481ad13673fbc52649a9874a25e6049809722912576a58876c835b10440d68403082a25e40718027033203640498019012a05c4141895d0c47)))) (q (q (ReplayFast.packedGroup 6 0x4149f44327807636e2182c57f13e10ba608b93b0857315542448516839f0c1418690d50576438a03bc30900930c84871811321a219ec02490df039e50fc03b90db1ffe4baca3890d3003e00d48678327052a14d203bc04921be1d14870943f21b219ec868832121c6022408986f509d6121c2b184d7120a4e549a8891f15e6434c1be807721924ec42b690dd0636435408587bf136d01de868832121c61bd402490df287e436427584870e8a43842b184d7120a4d4457990d312064c0c33d807707b2435c18a831b047a433c7fe90d480ef0ba400796c0809324ec33d90d10642438c044811300d601dc86d85711ffe434c02480f5276208f411c8852809319ec868832121c60ddc86a810b0f7e0c5414a836521b2433c1938049066e2ce446882b88a6b57f43778af3117a22cc15c831b0a6919ee33d893b839a0144a10467b8642438c86890e521b2405c33d90df0a020c5449d467ba1ca405c86c832121c6434433d84fd127519ee0e7867aa02f0c8487187bb175124ee867832712754046a4e818aa01b1414802c4e5092243627ffc571022601ac04b95bd06fa435c07a93b106d608e486490cb07b24e2c44b93512466366a7fec37d012e044c035804301e9257e87287bd0ab6042c377835b01e6257c864806504663fec868837921a647e449b878e9ff708cc03283d912c24e6444993ad001e0bb24b0c0090016476a4afc4e112bd069e3de90c281d74324377829521be069c86b837521aa20542fe84e101d5069e1ad80df04660f6417688c12606062c0d3819b010e3f6a075c6ef064a03ac0728f310f561b0cb9d89612d7e1fc4867965928f93fd637790df06b6014402e8fdb219e44bc08285092e2a219c9b88ff521a60de4b7e90d09feb433c3778ff505e643421f9d0c907e6435a7fac29306ca0b9a7f8c5571fdf156457c90da9fd73cc42ab855921b6290c87049e788f6279a7f3c19b03463f7e0cc90c89fbb0d7419b945727b53cde11a82310456432486590cd2a162d9c7ed4eed86fe3cc401681391dda1fc4b30881505f13bb6016837f0e2e0f9c17c4ed591fa0f9c96392b521b61bbc38784db09f2438a713c55927c9372e0d793d89b3f01c4125856f1ff203dc1bd8d9f21aa04541a18fdb219e068c6e590d1298e535a6e5c3a313a136e617e90ce9b3f12cc1258f311b3e437432185ef267a1d9c98f4d9f9b3e12cc2b7824b1ff23cc46dc8dc98bbe437a6dcc0f700ca15540488883115e025c0d2869d26ca09840fb846f23824cd400d802f0d86592a6cfc065142259e42ef90dd005e437c8e081a503ee4d926cdc315219d366648f891b270a59ea6c4c06b022a03d2681d4452ac533961f590c88e8b50fc86c81cf0bbe436c0899471219e1d145eb4cb98bc6437a626c4f117af0c84871404385220d7c2ab8069021603842b9856d21c243740488bd7219a08ac9cc93952d86139c27790d921be074c0214bf1837e437a5ebc0910aae01a45b496c3120a4e549a8939905ca08d411883d52192542c8654b6796d24354085803b00fa219c47e8ad721ca15b4b6190dc966b044c7ed8b6911f300ec5b648e7801e0b9218fc31f21a91d162438b690aae13543688049090e23fc47396c921ba241c438890511f22da45b68fdb166a0c6c2b690d50f7e2d9c3a24b6d820a01f25b3c6f121ca1bd4868838100de241c43893950112155c034810b2a2a2d9c7ed811301ea088c11e939906c2435a59ac07721be50fc86c848721ca0aec3dc90d506222cd203bc08902262da4035855700d22f5c006848b21ba2fc45b6856d189a1bd4868838101ea088c11f823d21c2435c34b8077175131365b4855709b52f5e5eb8bf1a1ca0aec5d44bd796d2155c26a8b6d8112044c5b4806b0aae24149ca9351123e2f5c18d90d516da2e025ebd395123e2da42ab857321c21a5c5c08ba9863643525c0c10b0f7e16425b6c69721c208fc07a835b06fa0e0486990d1052a1bd41734b6989e613bc2738fdb21be50fc86c4b678122437404790d305762d263b290e496730cdc1c74b358de2436419384eb2a564b443a24b33847243320d8c08f03612ca6869933521952c2658b8b08964f1bf42b29395275a135c58dc013002d2c5e085836d09e627224b0c33712c12c463dd86f306be2c3400582e72bba2312586c35f00ce4d3c9a4828f052a0cd498b90d293671bcc57a89b296130c547ed4b03a1922be62f890e095eb0004005935a95df02442aa890095b7432489793fa95373cc441842bb95b62a6c56d83630f7a042c15d4adb8de213c42ab88d3272a136a56bd0d506c6042c27989c921a20bf486a84f306c61ef408590cf007601f443788d5071e10c41c84ad5837a07047ed84f721bd0d3e111834f219a50ec0dd8133219608bc86b847d2af62ada1a7c223044a08ac11490cb21c2435cb43834f21a20dfc2078462869f17c41a790d321b65a1c0de8fdb0382437c27b819b15aa43941c1947e95ab47a450b80072a1d2b2e00b90da92bf0dbc2ad84e50be2179c37790e121be20d411b879314b223a44af470ba8261802382c70b0e092b1e0568220958b139c27990aa95634d64b2693470c2e18445d44aaf96662cd43038b3c955b565c2138ad69557183c30a8ed4954732e42138ca6953f1dfc1d28962952f27b421584311a052a1e5438a8b152600946e54a939b36) (q (ReplayFast.packedGroup 6 0x124866874521ae092c870869b05660b8c06680a521a2088c06e9471010e433c028829121b24d3c1b690e51b6e2d22812c0cd05660294868822301ba066ca38831b219e585486a474585660b8c22a8fdb019a0124866866f21b60294868806704460dac44188af1156432412490e10d362ccc13085e70e892cce23a8ba89157029486882b3019a088c1b5941c819b0acc05290d1011a03348658241048643247fd90d688ab012486682b3014a434422a808d0002002486582410486432486b81a31156540222ac2b305c60294868822316662402024c2b305c602948688223009208e411e8fdb2196435c046836b12010ace082810905650b8e37782e308aa3f6a6dbc0a521a20d943b290d2969343744ef84890b1624744f0c90b0a2d115603b90cd0cde436c05290d101e203742728a11003e124424d90dd0a92021c048914b0336063c86489e121ae090c12590cb0c9e43843178e7885c71bbc33790db044603c417184e51422124486e90d901224092171c0a521a20dac17190d7169236dc22a5025807a4fa2337c0a521a24094864824721ae0dac11d90cd021240ac7ed84f30aae213c37e90e5204a432411d90cd0212155c12090cb011a088c05290d100ce091c86b836b128a246c12490e10d3640ac7ed84f30b1614bc71387b7110623a407880ef0dde1ed4419866f0c5618bc86e93e92be600f486c502b814a43440339025219208ec86681090aae0904865808d0446091c86b836b27324e5406e902b037e021c02890d9205b139ca56502ba04a432411d90cd0492438434d90df0d5e40ac277818f172d40ae81290c9048e435c2ab8744a04b409486681090aae0294868806704462aec7ed902b21ae090c865808d205a40d49cc9395189a136a81ac0a521a20d7c86a9025219a155c0848abb203d40b681290cd0aae042455d8fdb014a40a4868502ba04a43342ab810915763f6c05290d106d63fec814c6f517ad40962ab80a521a2012411c823d1fb6432c86b81051301407e18d8fdaa03b43743778a109fff158c7ff90daa02f0c847ed4fff8ace157c7fed0e521ba12641c34b3386d6435c5a48b331b6f4d749ec4b49847a091c86681a3219124ee1a190d2916f1b0c3b2872490a7029486882230492092c11f90c910a6435a446c76521b9214e45b90cc864f284486e40a5844602948668077047208fc11e8fdb2196438486b808d06160c0c17e90e321aa433c08183610076142c49d40a5814a2342074c82f0f9d02960528223034603a408090c9048e0904124830b05fa0c0c86b90cb21c2438c86790d506c2023401d85e721b613e42b193e8814b23ac08580a48567433403b8fda814b0c9c111830906160bf47ed90e3219e018c159885310de438446a8db721ae0d848f990dd014a432411d90cd08ea223418384539692434a052c3091b6e0c2c871885321c20c9c4478453219a08e419c80a49b6f0c9c4478b338446091c12190c90672061a193c86705662342183c363064d0ace15990e3060e0c0486a9733219d0ace4758b3301de040c9ec93d70a1a13e486790df21b6028c38f90e50bce0acc8644b3385fa433c47583091fb600ec1ea810300f2219c447845506160fac87190c926e6114c59990ca88ab08f41238243219a115486449f187ce435a4d9c50b020a24ee2ac93e8863f0c7c87148538492092c11f90c908a643323a2d0df01d23f6c1118077219a0694864824106120c6c18a90cb21a24354867808d00ce0dac23a81072ce9031e06380e9a1be44bc0d7823b2199031e07480c721c61d14866823b047208f486490cb21ae0acc868831d13e226023a2c0e9018e438c3a2830b21a11d1607481a32192179c86d81010446018c12390d706de0904865808d27324eb49ca87451b6e13723a2c6fd10a503a62b38b3921c2092489740c78446031c868836d0de603a486481a3219a08e411e90cb21ae02341ec8105261d03a61b682230476433408081af136624ec86f40c780c601cc11182b3018e03a486490d7048208ec86590cd011a04044a288cf0e892ce62b2856721b62bbe2ef90e0927713e4429c5e721b50ace159823d219a214c0d188d186123f6a159c3091fb60acc04690cb047243340d188d085673f6c86b836f04460acc0d190cd06060c2c17e823f21aa438c86790e1020600ec2b3850b27d10ace7ed90d706de23448668239047e432c8708567127600ec86782fb056627c608190d4927708fc870856706de01941119375020623ae18190d491a3114c45fc30b21c5214e184824b21c2159c12190cb1fb60404063951688a70c0c2294455a79e432a229c8d121ca3f6c08090d7044603c407790d506c211d447583d508aa4e3441988bf11aa114c9c38391066a1edc4e887b521a61c7c21090db2892432c429824521c123ae7ed90d708ea0d8408082fd219e00ec9ed833721a64b1c95a90db0dde1d94a8c90dc91a33f6c08090d7060643543dd898511a60bf443593d7219d1156080847511d61152429c101044613e42b1888106c20bec86a47458606435423a83278f760e42159c08d04460c9c9e940e9847a091c12190cd2192432c08081a32a2d031e07880dd01d23f6c063836906de0d8c86990d721aa56f41238243219a432419c81a305f60acc867467b86da154c2b785690f26438486e850b020a2bbc33585908a6b) (ReplayFast.packedGroup 6 0x156c07b85e921ae0dbc8688133219602343378b0c8a33135c87285770266432c112866f09ae439401380210092122407a80f706de4344033808d0672221449b85190f2919be2fa90db091200bca5345198266432c11284890bea436c0178833294e0dbc86881332196023419c80270042012424480f501ee17a428c90d68beb135c87280270042012424480f501ee0dbc86881332196023419c86fd0aca17d486682252a3a19ba339c01309b917d607b85f380ee2da44e48fda89af01242f490d709ae06542364519a7ee4c3a26bc0270042012424480f501ee17a486b836f21a2019c09990cb011a04dc09a83391e6220cc41f88410fe24384118876121ba157c317888311d219ca244c2b30bd2435c24483e9069d12262a9836f21a2019c09990cb011a0ce400d88852732221c9a89395122617cc87284890ad2436c37e8b1b0aa6038426b896509de3f6c5f88086891304cc865808d0672154c1b790d100ce221c48985f321ba43942a9808d0672019c443891327324e5444289370c6a122431790e10ade436c37e848b0f1e135c2be85168913154c017801b0a361464244852f098e43622f9c5530ae215cc2b690db21c24374317848b0a3517a62f485f5056604cc865836f21a204d409b870900ce3cc42f987f10ec61c5a2fac5e9056604cc865808d067208bc1b790d100ce04d409b8709110e244c33d88a302363cc4870871921ba18bc0f1842121a61d8c3f8851b091617d486d4719a196019c3b28717959e434a384cf310e1243842b1855f21b64374387c761140119ee2f482b30266432c117836f21a2019c0468137026a0ce401788830cf64384384c5570d3317c486d467b9e62158c86d94ed2bf917a615990e50266432c117836f21a2019c04683390aee220c9cc88e9272a17a486d86fd0cdf317426e45e98266432c11785f10bce438486f883514b115de09a81330ace1594870931121b50dbe1f58137026a00b479882f906de436c2a5c7190e421fc21b7c137026a00b417c813321960ce4159830906de3f6a22ad0e30602433a1b7cf31074e43942b286ef011a20543f8870921c613e41a79396867300b4798835b06721154872854b05f20dbc8648135026e0e9a1b7c02706b60084024845521ca00b419c854b05f21ea407a870f21c61bbc1b790db01aa034408d857706123f6c27c81870346136c866890705fa21c459a90ce8aef0d6c22a90e5005a0ce42a582f90e1e438c377836f21b6035444c890709e2136a2a5c339060643541b089f086df0ce4798836f21ba123c22a90e4891f00b444587612735115622a833886df0ce424789f107863cc41b7836721ca434c3b19660891f144419c835b005a0be444586c32a261dc43bc833288ab0d8c475418d831a4c14b61445389e631347ed43a78e2e1c7219cd0d106be4354024802706b60ce41b590d7004203d41b290d306da43940168f31262e1d8c1d3939b08c50ce6868835f21aa0dac86b835b00924dbc1b687ad21c90bae41f87630fe1084e1ad855900923cc410983e9276a432c09a85a70bce17a486d87f109e60bac86e862f2d86240c4748673106611b2175c2eb21aa1d84872836d063f0c0c86842eb86c60d7422942e3846e0d3c1f490d684c71bcc1b682e7118a2484478867a84c30bec86741fd8ab60dbc9cc410786be01dc86681070ae2089c03380e90dde139450885df090a124486e90e121b247cc8a5832111ee098c87140e986be041c113829105ce4d442ef90e10ab257b40d880cd8122223486940c78a961352052cbd7014a126486e849121b212142a489df0aaa13f45c981d309fa0acc3978077219a437c34e8e7b0b16247c47d8263219e0c4486a87bf1d0203a435840a58ade01dc86696790bbe17c486f90c9014a434438f871321ca438c04480cd0ab6031a066c04906b60d8c06640c7844e0194159869d0f72141c6cc8590814b59e403b90cd018e07f4871870d21ca0db405241fd818e15bc03b90cd00920224052835b06be03366c490d4814b59e437785f12192089c05290d7056606c4a8b90d31b3e432a063c077219a17c486482272cf21bbc02480d50ab6439405290d710820e0c9fb9010814b0f6424782ea8093088c05290d1056601240638fdb00ee433406690e10492092c12290c921ae432c19c836b07b2023413090670aee07f2130c0cd21c2092486480c71fb601dc866866f21b606946e440cd818e3f6c02482b30cde436c05290d1044603c406e855904c2066ca388087219e007c02884e521b21bbc27e80cd2c2a0c7a130c0c71fb601dc866869b0ab20acc05290d100ce088c17190c9048e090486b90cb06d6023444188af16660982171c559018e3f6c03b90cd056619bc86d80a521a20b8c12190d706d60f6445586ef14224374048901a85c7031c7ed80a521a20b8c1af8ba885c7432c2ac82b32a2d031e02482b30cde436c05290d101e2142427f850b21be436487192db0bbe1bbc38685e721c243948648fff018e0db47fd951721ae090c8654049856601242ac90e105c6214c7ed42e380921564870866f21b6372405290d100921564870824b21ae092486483d9047e4334122833905661a740d281fd9666502a024c2b305c6012486684551fb61d1486b82470486092c86490cb067243848128b4921be07f434c4b4988aa3f6c0e984551fb6))) (q (ReplayFast.packedGroup 6 0x118c23e869b2199062609990c9018a43440c283d921ae0f5486a8187002e439405290db0092158ca3f90e0830b029486d855721aa042c0c241878216005c87280c521a204cc86480a521b60e0c86b83d90aae061200bc2b3014a436c2b280c521a21bf409990c9045a02340328339110a221c9a88907002d031615981d7018a061c09990c9045a023405290db06720624872830b0612438c7ed86f127c506260468133219208b419c81d7018a061c08d802d07024f8417c4187814a436c099802d0aca43941c082f9078617a2062c0c5117d061609990c9011a08b408d83391125031605290db0aae0acc3778133219208b404680a521b60ce418493e31fb5029609990c900ca0ce4798818503121bbc05280c521a21c7c38990e521c6061c865808d045a0acc44288d5126e135c86b830321aa1eec18384470f25135e09990c900ca02947988189018a43440c390cb045a0ce4046871321c61c7c87282f30e421bbc0c283d50042009c02487b908da20cc42187930ade23c407a80f7110d061e09c813b0a9503160c38fdb03121bbc0c283d5026643240178f3107b215dc86b80c5046a089c116818121c24334865856f08fa04e409d933521a62bcc9b8886727b24c042ef84d721c515de09990c9030a0f6486b833903121bbc052857707aa01242c694c521a917a62d3813c8b1b04cc864818507b2435c0c38fdb03121bbc19c811b0216163423e90cd0346517c898458d83120ce405286ef026643240c283d921ae15dc1ea804908c515de1ba837b21aa434c08581b0830f061409990c90aee03240c480a50266432403b90cd044e0acc3778f3106360c5419090d5219e438cb0a8b11011a4394865871b0e2a4c82052c187014915de86b83d901930c2486840a581923f6c052855f8ab243820c3c0c91fb601dc86681890dde04cc86481a521be0c6c18483151672435486890cf01d24392064c18507aa04cc864802d0092032489781a316724334872888b21a20f6486b83832b0103262af80c901a60624377813321920ce408d93d9030e4c0c89890d10e3e1c4c87290e31672135a2afc11b01a604cca3b90c8831300bc0c484e4891f1edc3de949b21c9122601e82b313ba163486e852f2bcd0bb619c92b521a6023c9f44189830a0f5409990c90672046c00d802d01e603842a9856f0ad20be487090dd21a208d404882b307b2435c9b0819b010e2adc7ed81a32199061609990c90672046c0c285530ade15a487090dd046a02441598892830b00bc27286ef0266432419c82b3091243842ef90df0a323f6c2478189225e142486a8897260606149a8886d21a201ec00282ec8a3301dc05281a52199123e24490e10bbe437c0998189260644bc284886d08a91226159802f09ca1bbc2d3813321920ce408d8f31046a1564449808d12c2432c86881390a95115608593d8844b5b2c87141859e6206142ad822485d30ba403e42ffad6a0ba600282e4831304cc864811b0bbe44bc0c4422f95ea4c3a0c2c1332192046c017818506e60dd41b890d121ae434c27286ef2bc2225443241858266432419c811b005e008401380491e6203d46c480f7022e3f6c86681a3044e06148339303011a000443690cb00f604e409d850b2602438a112c55521ca123c86e41e385f20f549c5413787b20b92099c33902363cc40998135026e432c04682e9044a08bc872837707060df41c090d521ae434c868810b0842019c17f90db0be2438438790dd03c6157c9b542ff85d208bc872837721aa0e04868813321960e0c86b837d21a6108414a810b06720bfc17386f521c60c847ed845503362b549ec8867275e0caa22ac2e9045e43941c090d105fe0df486982950672037c1bb90d505ce1bd4871838321ae50241ea8133219610840858049062e433c1a88337119229bc237847529a20a2c86642ff85d208bc872838121a204cc865838321ae0df48698421052a0ce417f88bc845f0ba411790d506e20dcc86990d108aa22f424486ef15e5122622a88bd05d208bc86a837321a20dc4869829515960ba4079943288ab04cc86582e9045e43541ba90d706e2434c210837321a20a5419c82ffa73e0caa117c2ff21b608bc86882e901e600bc17984e485ff08bc86882ff1fb6018c09990cb05d20dfc86b837921a61084085822501be023419c811b009215944428add11aa07dc22a846f08ea5334866445582162324183845485ff04cc86582e9045e43441bf90d706f2434c21090d700ee433423a810b11920bfc867422f8216089417480f30266432c046802f045e43842b384891fb615dc86d94a7021614622bbc10b0dfa1466b0a8d9a8913089403381332196023419c9399272a22149a8848921b61bf400bc673002d122611281332196023419c82e901e604dc09a802f1e62122498090e30bce135e28690de891324049f486ef06df00f4802422f845e159434c422f80ce042c11282e90266432c0468339110a23549a8822f21ae0dbc7ed8077219a1ef44c2436f844a019c09990cb011a0ce49cc85f121b60dbc593422f86f6434c14a80170d31089617480df0266432c19c8021004e03141188225045e438486690d725e601dc1bf90e51fb643442f890db13920dbe27b8cb885d304cc86585f521b60ba41188af885d3009c0108049091203d428c90cd09ae439417490d50f7a) (q (ReplayFast.packedGroup 6 0x42f203bc06b21ca00447ed804906da0324a0290d305662bcc9b88867019e436c2b28076819f00447ed900d00223f6c1b7807c81930db40088fdb0aa60acc03b90db0f72098c14a90d306860a44867407789f2213a035c08900223f6c024837701ea0acc2b8856d21b643749f7890526a2546401d90cf05f64344579893a809f124424c90d921ba13f44db40119752032419090e30f7e01dc86680112192062402790db00d6235c49085e721be141c4c48af880d701dc8668017130a435c0de93b4809f0d7c2ab84f10dea2e0448f9395275a528a008c35f02160c848718077219a089c00890db0aae13c49c74011802201dc866822706be019c19090e30f7e042c027806b21be033c44288d5130a435c588831521ca041c86740cf8ab22bba035c04f00ee4334113835f00ce0c8487187bf0216141c713851921c1013e03b90cd044e0d7c033810b0642438c067804f21be141c0d28d991701013e04890dd0ad2126404690cb011e434c0678077219a089c1af810b0642438c044806b002e3cc42ef8a11260e176c377804f12c23fec86783d521ae03a40c3401180ee4334113832121c61a6c34e90e121be004406785df040e436a008c077219a089c18a8077219a1a7486f869b21c2042c19090e3219e0a4400880c78bbe436a008c5570dea5822006c557044e069427780c7001a0042063c1a509de031a0c4c077219a1a6c34e8cb921c1031e11380c68087436c86882e9219e010c8728b1705760622174c35f00d20acc2a98b0921ca15b42b990dd21c20244245845326da005c024822b046a433486480771fb65b0c482890726a221c49ec82e90336115a021c35f070a15b486e857321c2114c04882b30aa6010c7ed803b16ce4fa411590cc83fb0e14872856d21ba15cc87084530916024403482b30aa60a6c15190cf21a60d749b681e31e6d069e86a87bf0216069c14d82a3219e4e8c86941a78ad243742b790e10ae24394085801705f2078c468850b034d078e11a823707e5069e031809106c6154c0d393e9229600d424892fc81470c0c2ef90df0a1215bc037806300923cc486a85f114864324897845510ce21ac44781fd03c6432c04a80a301e907f6159837f06f20e0486b90d321ca08cc04781fc89bb068c67240a389ba180c00b804921aa028c0cd912f07d60662051c0170a76435c2b090c907d6255c051822921991586433853b21ae223c11980a303170f540c540a381ee037c0518feb05f114ee06f82fd219e03dc02483e7256a3f7486944dd9b72135e01d80f700f9121e301801703364ed4897447f86be042c00b804910d64eb49ec82ff033644bc22bc3d50331112e248810b1702164487187bd070e43921d3d0e30e1a4392193d0d9007a142424789dd064d0dce864823315b50d9e508876886731af4375430781224372176c70d25b60e1c3ac849d0eea1baa0c2c08d03ee4704865413389220e1a08dc31d21c5031600b8049033217c41ea90e1106a260c22b862b0189028e03192b50146434c867808f06ce00ec9ba40cd8ef20d62062d33d21950296024806f2d8a434c43788d510ce23d4031808901ea500c1c0837f21aa439486b810b0f761584a8d830708962682010cb2121a1005e05290db0aae0acc08d90d1014a436c09990c90672005c8668227157603148148fda802f0bb487280cd030a4384159811b21a2029486d81332192019419c8021004e01dc5648b691fb64354a008017120a241c9a8887105fe06049ec4017814a436c08d90d116d2009c01082ed21ca06148708ac921aa01dc7ed88ad0dea438c377813321920ce403282b3019a500411990d729361f0c2b98017219600bcb6184d521ba121c321852d21b214ec54d42ed814a436c08d90d10dfa0acc09990c90672031411385f32199062680b90e2823706241bc90d3011e0ce41b990d5021604cc864806506fe435c1199399270a046c17690cd12d62342176c0771fb606241b9838121ca02940e7cad721b5062600b90cb027604e409990c90672046c0168f310566062487283a7019a0be41ea889304663bb486b418983123f6c05290db06062b5a0c4c0a5039e436a0c3d5cd277506160c480a521b6046c09990c92d822264483818521a208d419c8303030e435426a810b001a224a0c4c18521a204cc8648235014a436c19c83d506064354085830905fa061c7ed90cf007601f443882ed27d2241c37785be830f0c2c18490e309f23f6a0c2c2b3014a436c0c290e50dfa04cc8648235067203120c2c18521aa04cc86482350672046c024837705660334449818707aa0f64866847f21ad061e0c290d5056604cc86482350672046c9b081a3203d061609990c9046a029486d81851fb601dc866820717ad06160858133219208d405290db0672031437e86f521ca438c0c280cd811e03320c2c13321920ce411a8017219604e408d93611126066c0d1912f07aa0f64866882721ae11f457440c5aa3a5bcc26e4017818a005c87281332192023405290db06720084013804906ee0acc0c280f51b12045c7ed90cd0346155c8d04185802e439409990c9045a023405290db00ca0ce42a9856d110e4374483848b08a61352062d0d5021604cc864822d067202340328189110e24e406290d1030a0f6486b83d5030e005c872804928fe43842368133219208b402488330ce2) (ReplayFast.packedGroup 6 0x31c0c390d8818f001c864823300223f6c031804301ee251443380e101b6036400b8f31060604641f183ed00d6433c01d8b3527d2020686d850b044901ae14d8d028027001c86490d70466010c07b80111fb62c840088fdb0086001c864912f05be435c11980f7002e012440c89811ff60fdc86586ef0fde07b499e86570026177cae0401380223f6c021800701ee436ca9f84f301d2190c1834007808603dc0088fdb00c6005c0248007022e433400988fd1fe201ac7f381af09ba437c86883e90bce435c86d822906d613cc4b4406b8086001c1d5808121a2004c9b8806b07aa502486989310086001c08b90cd01ee00447ed8343219e535c0868ff101a20db486b90e52cc6210441990e10d3619c2040c3eb00d7001c18f8049002e066400989310086001c08b90cd01ee037c0088fdb00d6436c2f385f121be43841158a591066103c187846b0102433c86b8449088e535a035c01311fa010c07b80111fb613cc2ab8a172d86439486e876521a60d941a788808027001c18f88670086001c08b90cd01ee00447ed801321be179c2f190db21c213cc2ab822b27b202940cd836b0426435a009c5091b95001e00390db0bce437c0088fdb0a12001c86d85f121c2179c86f80111fb6435403590d1008603dc23f891f0ab21a5c2c5859108962e048a587bd1ffa438a003c00710ce23f422990d500d643441af801100864dc400b81190aae135400982e507aa50ea003c0111fb6010c07b80170092001c0cc819b15aa4f62003c0111fb6435403590d1008603dc06d80d9002e3cc41ea8819000e43842f685e321be13dc26b807d27b2433c01e80cf0542340c86c400786be00447ed8563014a08ac8668b6900ee0bfc00394e11189029602180f700223f6c03184f32802000403b406b8086004400b89570231010e035810b0086436c0c480a50ade032487040a58086436c03880111fb601ac05290d10216012408390d71ff2434c06386ef15e64dc443380eb0bce437c243948e81d700447ed80a521a2012402190db00e2041c86b8ff921a6031c3778af326e2219c0c390d90312432411682352196438404a85eb0bbe03d47fa80ea818f041c86b81890086436c0088fdb00d6031c864823521c2177c86f92db064d031e063804321b60294868806b021600447ed85e70be2437c87085090d2e284423f90dd123e162c225914a820f0624021810721b50626063804321b601ac05290d106be00447ed810b0312436401e84ff27d22bd4048901c8313010c86d84910312434c04b804321b601c40358049031a13947fc80f521ae0df44af418d80223f6c031806b02160294868835f0086436c2b490dd0ade43848f988cf0ae243943de839108de06248698049031a435c0d288332ab5069603580a521a20d7c08580111fb6018c063804321b615a486e8091110e23c42b890e50f7a1e420c6c06b014a43441af810b00223f6c03180c70086436c2b490dd0122221c49c856f21c247cc467857121ca1ef41c8846f106a261452c8671219a437c34a81d12c850626063804321b601ac05290d106be00447ed810b00c601240478295036247e49cc86ef119a24dc435818721b21244afe84e521ca03cc3de80d706561e4423784412902435a0c3c03d09fe2db208dc2272199041e11982371605033e00b804903360f940cc40c78ab2438403580a521a20d7c08580111fb6033c063837321ae010c86d80710ab6155487290dd01324bca063c55f0086031a067c0431fdd01b61ea80170092066c0c08fde8087133c03580a521a20d7c0088fdb0216012458b804309e6155c872884f0dde1bd487180cf21a6025c1be80f500da4324083899501d1041e119811b21ad033e05290d100223f6c035835f0aae042c279884f0dea438c3778b1721ca133c0218295019e435c1c1810702364324a6980950132432c86e8231091643842f1847f1196243419581db0a35046e00b80491e6208b411a822721964384866949b0f8620c4105863b03dd041e05290d1011e155c0088fdb09e601ac1af810b01d3018ca0040cf814a434414a808f0aae00447ed84f300d60d7c08580632802155c0088fdb09e601ac05290d106be033c17288c526e2219cb5a800729c1033e11990c900d6042c1ea834e814b01ac1c280111fb6033c1c090e5039e0c2c067806b06f2434c08580111fb6438c28580e905e6433c50880a481d300ec03e8867275e54d2052c29b00d600447ed80cf06f20e041ad80f301ca01bc00b90dd014a545486c805d0066125c3b840cf80de01ac1c280111fb6012418590e30112142c07a80cf034e436c15d90e503fa15cc2b682f921c243741ea81e319ca0634b618003120e21c403b40cfa1c6033c27190da819f01ac15d87a921c9032617182352191031601e84ff13b901ae03590d480ef13cc5b6406b82360c7c035808900921bcc37a90e521b60ddc939406b80223f6c035806f00e20acc86890db09f20c3c8678291007601f443388fd26e20b9c06a84da80d701ac87280890e5e00447ed804900ee033c868872706da0324a0280f521a60acc1ba808f15e6435c46093ad26e223a443380e927b2066c06290c9225e08cc1ec8b39045d03a60088fdb0a1a437c2ef8b3914ca4382067c07701120124a0184e321b60acc067826080ef01dc18f40cf80223f6c27c803b0aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x992040c3bf02b655b203dc7830dd501b601d935a80d71f74418404f88563432024c5252995010e16a816f07a500f601992b7096a5c5a010c7852a85005e3c182cd2091004e2ac8237128900464888a25088e11345b7400f823a0f64ad8400b8016498419e923a80170d0419d92368013090cb4e400789a628342a08eb8800b1ed42b6876e80071ddca8940018002434418180110006002a000c00106d6435c1b690e500860d7c86a8007219200447ed8003219a068c06a80d101ee0014867803b27ae21b443888af12420c74871850b0012279c870869b13120c1457d40098002001c86480111fb6000c86681a3008603dc00290cf27ae219c44780d103150016000835f061e4352001c0010086045c86a836121ae0d74869836321ca0d7c86880d500223f6c0018ed510cd000e021811721aa000c86d800106be434459a8db8800700041b090d706ba434c1b190e506be43441f392c68003001c02180f700223f6c000855721b6001400485590ab6000c87090e521a2177c1b9814121ad00260088009001704640214009800a000406980072192010c07b80111fb6045c2ad90cd21ca156400181a321c243444f38b2121ad001600083d5000643442ac90e10aae436c06980072192010c07b80111fb64d7c2ef912e8007155c86d80111fb615642ad90e121ca1c7c05140018002434400480072192010c06f80111fb6012400181a3219a0f9cac04003800e4324001811b0006031c43388fd275e002400090d1000a003c86a800b07e20fd400990db002e433ca9a90d30546033498b40178086036c06c80111fb6005c798806b21b213fca564013800e432411a90e100223f6c79880a30bd6152a005c0430006001c864822d2196002400090d1000a003c86a80f701be00447ed80170092002c8698fdd1b71002e8e082772669000e004800121a2001400790d5000e432402180f700223f6c0319375006a000c01e803b20ce436486783d50101001600b80491e62023c048808d21a6437486582a3262e4cf43bc863d106100060048007219200447ed80170002433c002886d115e002c237847d219a089c509818525f5002e0088fdb009200048678291008603dc06f8009000a219c9b882e507aa002c00990d51fba434c17380072192008499a937f045a432a005c007219200048678291000a219c9b882e50012010c07b80111fb6018c0d1806d219a251423e800a800b0004867829100223f6c01d8009000e432402180f701c23cc403c807d225e068c8668117030e01dc28590d521b2436c87180c909224b6c2ed86ef2602582409489608003010c06d80111fb6005c000807b10ce061c86c8005118a4d44483804f011e0244869839d21b9013e0088fdb0086001c864912f01ee57b487085df21b613cca468076800b010c00390c900223f6c00081a3219a01ec433818721b20174002891b022e435400480f705ce0b94377806d062e029487190db16221efc02795fd21c900160088fdb030e436402180db01b2005c1478005006601dc24890da80f700240088fdb000e432400081a3219a11f402180f700c6005c798937100162514036822d05ca5024865828f21a6470498b820b069220c2005c08f011a002c86990cb13720b92000c009000e432402180f700223f6c00990d5019611bc000886d10de11f445788d5219a0e2c11384391425000602180f700223f6c03c80c7000201ea065c01321aa002400390c90086037c0088fdb0092008403d823521c2031c43889210196436c58b946f21c9032e0218007219208d4870822d2196002406d80d900223f6c00b8f310bd6032406590d909121efc3de83a7091d032e02e8491006617bc15040c9800e432411a90e100223f6c2848dc8818f010c00390c9044e433411a90e101ee00447ed93d916d214246e490da80f7004c86a8007219200445878fda8043001c864804301ee00447ed808f011a032c86990cb13724d7a009c009000e432402180f700223f6c08b90cd044e4d7c1ea847b001e023c0468b28801f001c8648043022e433411380f700223f6c0318af68013001c864804301ee00447ed90d70466002486a8117219a068c01088eb0013010c07b80111fb6018c00390c921ae08cc0049399275a4e1400990d107b204dc00795e08027004c00390c921ae08cc0088fdb00c6010c07b8009128a219c06490d900f600d401d90cf01030a6c02180df01b603640088fdb002e0be437780332d0a124486e830121b64c24871407b8026001c86490d7046600447ed8063008603dc004894510ce032486c801700924dd47f390cd05fa02048674009a1ae001c864804301b6005c04780910016434c86e8009219e0a74b6890d90192219c9b8813705fa4342004c009000e432486b807b21a20f6408688c12606578203dc04321ae00447ed800101ee0c2c87187bf0a1601f443788d508e1004e86b801321a2031c03d90d9002e023c86982a30122437402180db2da2433c004800107aa001c8648011060604640408867111e5782040c0111fb6010c07b80e100fa2cd4040407b818e002400083d5000e4324119804301ee00447ed80cf21aa045c86684ff03464fac03d40cf818e023c869804301ee032443788d50616438c3df838f066a2742064c011030e3f6a063c007219208cc02180f700223f6c031894510ce) (ReplayFast.packedGroup 6 0x280e21c8c04940319842eb42b385662acc4c949f18c4209b24f3c82b0f8d2776714873f1bdd272604a9032938f20b435440d78ab6035a4e1c429193527062b497229373210c23649b7a53e139c954463f8c7e15ac24f49a1889a376a4cfd50d2aa5265e3f885a98b5616a401949958d6208fc35448c98d7a23241ce418d900606324c4c543233d219690d842f10c9247e35e891e930b10b42148bf48b1b0f649c383610b1a234a08fc11f2d5e24ea4c1c7790d960cbc3b54981a56a1daa07cc19f01f122fe04b89c2912b22fc44a8c1490ff21fc977496b8c16181c661496980ca019c8dc49658d9214ac3b84961905e1dba4afc0a51676053c5b0494599d633bc3988ce6927700e408081a900f10afe3f7859f0b420afcaa34933895e48b406949318fd21fb4392491f859a01ea488c7350d6a3daa486c32f05592416292800283e307cc0f89173027600bc078890389ca1802480c24503e123f63a7812291f716649c4937c91f3188c6f848f78c0e28d2478c74d2b8923ae3d3951291d308f4b9348e7943644340fc90fe91af0064b8848d18ada14b2467c3a524f12336408867d108e559411e82128e5755e44fa41458e56280c62981451aad04f60ca813c90ff59e443f48c98f56544a460c05d289d22fea0d8895912a22fc614454b854a152c17a83c4917f11345fd41fb83f6060a440c8bf11022d4245fc145028e3422457c59b138d22b6456974b028e05146aa48ad97622cf40a78b629157111c2208cf09147340468b4897a2e2579244ac441087e3002449d16d2baa46aa1b9c5a306e522361f285fc91131af43aa972a910b096c1298c0c91032204604814d165922060a7814516e90dce1b98646909b168c343884d102254242fd48719cca109c70f4865886e306209bc35f052203f409b48539df63fdc63543738b460dcc0bd484f8b461a1c4268811108e48141219504907f1f0cae047d7aaba19d4b6686ac8f87178ca84817a8f772a0c54547b98f3221a23cecdd70866303a3c9d003085210dc60847918e7a1d0c6f48745885a30ca38ec68f21e919363d3893c851f0a3c326471b827207ca38cc7e9108505962148d5e82b305640b2803287db1b0c1f647178eae299a09bc36b026d0036084800c835b13c40d644698fee11a238ac773212d1c3e0f09406857314c415c47098a1623e2378c55720591bae3c296408dab0cd454b46c58cbe415228ec6510a391a7636197248d331884bad469787525bba33dc03723c519ce30e971e8ce3205436241a183425b1a08fc1f9023d19be3b996bc80df01bcb62463d8efe48a231dc65b2bb1189e3299550836308440d846258eea530a2fac8112b4117ce3b996f48483166cb8e41f5848207d22f6c7732cbd17a62b988888bc3156cacd44d18c4e2a8222dc45b2a51126e248849b0ba903b626880ec8b9f1da43b78571138116fe087919e8b230164995458da70a4eb447395008a7f015c249853f098d15de06e80df227a470c0968ac68acb15942b7c4ef1589159656884fb0a12429a2b1c6590c4a1aa22b0d56b0dad157e25786072e6d150687788228a771dfca734519889a45d2286c68b29b113763a095b72249136e8a1881e89af197498e44d58b2a28d4319813f19c1020e32e808289a7493443b44cf8c165392247c6592a75122612181f0890f18348c24129858204a223fc75725b911c635a87350e01115e3c183a1241d115626184c900ae4bc207cc08b00c603e456c40fd85220d0407e804127fd114e1158229130d112ea7c864a88930fd407a868d22090fd634594c887e75a9c29480f507e31a244f943ed8f4e544c3b8877913a10f8e09a83c4874f1d4cb95439d8ede1da41c7c37d0f690e2e32f85ce86ff172c144437988020fec0ba4373aa1217e21b7c6bb27050d9608b828a86b710a463b434f9846538a1a4c5fd0256584a19cc05b0b964c4c0bb432b86fe0be2193c42d17a5092682589468287166c4cd85cf00b6131c0178497092217dc2fe8249036e06640a18a3a863f10a465343078eea0ce2182c3b912d90bfe34382e98b4614820d9c06500c606ca172ce8b0c1e2e62171d5991d1e12ac75f42df9af210a471442bb834628b2159cab32e4e1e8a151c80f0d020a6e3d88842852b0a545e88427179d0a56218942280e301c4b34428f83da07cc12286468513016c8f284c884c70074016817284c300b401894b91f661322118c05b294908be1e89030845b24cc1168147029e2d7a116cbad028a3542060c10f018108963cc899e842751ac4234207887e113471f407780ee155cb1a41fd80b2015410f41efa8225b0a0f1c0d901c60a220edc77f21d5073eaaa82d700f506c608781af80a602f20d3c2d7011f20bc0478b1507a506963fc96590fe10636333956683171dbc1ab856d2be906163b987790765001e00385e1030a1d0439d8efe830b17840c28f0483131ddc4cb41858d9a1784785414180620ccc1be820282535554374411b929223643eb86d4821b1dfc16591b4820f1e6442240eb8ee65bd4a2192df2c1503a63bf83a90f9d036e3ce94aa81ab59641e940d3895e1b4a011c4bd004503460b483d2819f1e141ac40cb9ba610b460e40c99bca109c71940c7805e007c0b840a5814a051c0a68bf2814b313c0a28d5281475d3476b400b8016447488983372231023e25c84c10b9a)) (q (ReplayFast.packedGroup 6 0x16543cc8773044a368c1dc830512ea106c332931b12aa30ac28887690fbe587c2078e7b25b22e4a20dc79928d110662138de087db06841f682b3802a1e643b994bf0bea0acc1d8c3b10f950fb61f68b33034210643a6841e883310640d08799083638f471c87ff0e66157c9f88e348837109c1f64419962e0fb60d08de91bc637946f784af07da378c3cc8225100e4cdc6be43ed9bc612bc6f28de30f32201c0928b0112521fe44be9235257637ac6be880f0d8617cc1dd8b270fe107d62138e3b03b310a42028d38834327940ec81a10f4e1b0c4078843108a092c259913d12b600bc3f896df10561da20d0c1a11cf23a0c6f08e811cee39f473f85950d6a1d1420e41a187da106c0ec83ed0eb2001c0fa81d7098620cc20c84af23a21d74359849f1d323ad40d080d30fa2157c751865d085a30d23aec4af1d363acc0d096448d6707d425791d1095e3f0424f842b10621de4663449f895e075c4198a2d129a25ec0d092171d3906864a78929128e24ac2ca81250c6616ec11a81a1113224e452c441987da1acc3ae8a1287db37a458d8de283b327940ec87eb0fce10643d3849f07da1cb42f58ad4893f1fac3f3849f25be18fc07980f1231a212c17a89b896434d9c8924807a7e2599a20fc9670d3a4b7c1f6441983b2164c20c8e831bc23a0473b8e7d1cfe1ad43a287e10856557c65e44198eb2001c0ec8b210832106e20d875e88330764003875916421fac2c984c3083220bc35984af24122c9c40387691d36107c58a884125092c9e3f3849f0c7e532220cc1d9000e1d6459087e10b26130c20c4a13aabe284a20cc759000e10ac59388310ef2284c66384af08324822593c4271c6e38f490a8e389643130c6f48de31bca37bc6f584af0ffe2ce42af8b151bce127c3d693f083b307644f2c41106d3103458041d986d220b441781d9101e1b0c3d388eb0fe24b7c4f2830b231907661b481d91cf23a0c6f08e811cee39f473f85950d6a1d163ff8427085210b47178d2d1856197473d8607231225d418283f91b4507661b481d91bc6106e747842d185a19742bf8e8883b31d6400384c316924b7c3a284af24122ca459a8595095e2c840ec8b270832106a5a4c759000e130c3a284af2412201c74d8b359bda3ae475981d90ffe30dc2af865d1d49201e4038b299bca3a7474c87ff0abe10b474a865d185d201e25792090b2a2c5459c81d9100e1064593cc350cba15fc75144198d6a591420c8946900f12bc20d84271c71106eb228427129a2c9c71e897b2311106620d84190fb64a143ff880708b236ba593d4590cba305a3a2cde90d671acc32e87448d673ab42bf8ea086d31acc1b449ab8cca26b21b4c3691bc210762158cbd0ef210a441887f91a590da61b492df083a1b0c3d3918d0616259a211cde91bde35f46f388010abd10761b492df0986001c3ac84231bca3a5c7438e9d1d3257ac3ff92090abe107474a92670eca4fc2211c4231bc61d7e2158b270ef232fa211c75f0eb2001c2618595135637b475c8eb31d5a0b8c3ff86b52412499c21184d893571d7c3ac8007098626ac257920924ce1074590c4af1bd62ce4516894f102256542fb49ab94261de44d5475f8ebe2c846f18b278852229c6974b218eb2001c2618b2713552c6e2578def004a37aa4d5cde910621d763fc86fb885234d21b4c3690d6755d420884218842144e21584271955108664b84311b990da63ae8b1b166a2c6c21084c306d226aa210c6c30f4e1dc21b4c0070eb2284c59488330b2a12bc9338b1524124a742898b390842108c94288410ee24a9435986c906d21364b3c92990df62c84b834b399bde37ac3ff855f0cfa379a58dc779283d2c465998de28ff72c5c6f4475d96221fec3f993230eba20c23fdcb1116361fec59acde1085632f23fdcb1116361fea4d5cde5085633023fdc9ab101e1fea4d5c4c3000e1d6450989ab1653378c2158cbe935712bc4d5875d13252c869b48794883f37b475c8eb3083e1ffc35a84d89427284c6f44b1b8ef223ac3ac800716422c6c6f04b218ef223ac3ac800709862c843bc8b291636378a599c4271c612ca63bc8b27895e26aa590c759000e37a458dc8311ede10647dc4b17884e38da588c37b162220ac3bc881123f92c56951929d0c5e4822588d48b098620c43ef876910821e9c00387591fa23dbc7eb8fc10c5e3a5caf58e86961b5a3408883b296133a44af78eae960700542d48fe900652bee3f88af9802a50e257bc67910852bd632a945c95e71d5cb9c4aef8d925b7a574c81102f65a1cae04add8caa14943bb85210c964b542d581ec95b71944301884c95b3298464b4ad78d0e17ea094c01502512b563d395cc95a35a8411044b5896a0e2a567c01502d25972565c2d706b129c63bb865b114d00565388015080a58e2564c66501052a5e54b83d2958f05b4aa387ef2e2d2b160b695470fde174255dc805089a20ea0c0c181046e515255bc66709a919061e987ef0c812a860b697169537194cab94a978fde175254ac6752b812a2e1649546950702e40674a71952a00542138a7094df1dfc4534a678cb21aa2521c1890fd61482516c6b50e621b4a512c05b29ed286e5ec92cb1901285e5ed843719090c9e2158326942710ac66245ad8ed21dbc1be91fc835b16b40d690b8941b28346f0857f1bd928362bd85831bf1) (q (ReplayFast.packedGroup 6 0x5c5c2c3950317a21d6eb67875b10d1175e3308a850ba2175c2d0859f098e289402b8ad0945728ac5394bd1a27a5c9c99e4a2b885228aa5d4c1a116d31984387c7f72abd126e0d08b690e1e126c5804a25944a131a4dcc9b9192d126e24d8b69034219840b684210592102c5d483d2893f127c6f74ba9a8a20914343895a8937126c58047b3848e180224dc3fb03422da45d4840b02da19843fb82bf0baa20444248bad0c02126c09995fd29da1c7c038805700ba01445128221064615c408b87b313912eb6b4393ec97530fec5d446318c6237ba5d4c1a10cc205b45ba946c97032bbc6f7434da67e0d34191436981de0da25bac243282d2da651381a0917f098c1e94015802a22fa4e4c0151391265e00a89968b5300542d4499f802a267a2c8c0150b210afe00a82be82b300540ac45cf802a173a1f9c01507e5112600a844896cf005493141a7802a069a06ac01501a9073e00a81ce84c300541304445802a11125afc0152bad023e00a808e834b00540d2439f802a0e7a06dc01501b52d2600a8d0296730054b68403d802a00f259ac0152aa915d600a8574966700548824b29802a5b8a1cbc015072d2ace00a8ab2964f005483747a3802a1e8a590c0152d092ba600a8efc94170054b2c4a09802a54ca132c01504c9279600a964e90c70054b18484b802a46ea41fc0151415201e00a92008fab0054aa4479f802a4bca07ac01501e900ce00a80328ebf005495b45138d92549a286c4af172507fe0ff8c17087232aa20dc41b182e10dc68c441b885e10cc5f243279c7a10cc61c41d9895e30aa0d0c1a10a26076420d832707631e649bb41a18a2607640d080150cae1e643b994bf160e1f74286810707622aca289c41b0a261c5e213842d182d1ace408883f1099144e0d0865703b22c04151c7f9160d07660ec841105450da600a80f12ba50a8e1b481d988360764151884a893f109c71e42a383b2106c0d082a3085610a466486eb1a710a8e0ec879f08360684151849f0d0e005432a85130c062ac442688112b0a577c88280af2d2210a458c4513ab8610ac21487170a26200464786eb19e9144e39e881d164e25541ad8975235254f2151c1a103b2195433c9101093e18ec15186790d65127e0d081d90836144c3758b0083b3106c0d081d9085a30b432b875e83b31f540ec84079d063ae42bf8ea683b31f5424f879f083606840ec8807156210a42038b18900f10ac214842d0fa632f46968c2b0ff2195caaf47d5893e106c3ea81d881a71f4440080d31b451f560d08679093e1e7c20d842d0faa26b461c47d58ca2279433c87d3135a30aa3e9c73d1641127e20d8b330f3e106c3e984271c5e38f4a2c849f0abe38d23e9c1a108361944289956116010a8e00a880f054644123cfc41b0df6106c21384051c6d108e3ea80d28837106c208836908370684211841b0efa5904682843515b2325a20dc1a11bd2108c20d8def1bc637843cf86790ca2573c359d5c30a3b2824574441b9bde147420d8de08a3b378c28e88130d661e7e6f396670abe1ccc6f5879f10d1157e257855f0fa21f4c92d86d28d671e6457b451d9bc612bc6be8801004a37ac3cf95cf10c6201c346846315da0dd439787cc884737bc6f481a10c621acc211851d15b635f228ec6551bc629cc4008b271a0a10d464b8785086e20c460280b90a3a46fc6f3451d802a1f743f086790a3a18ec8824b278ff22bd2211c6b31bde18c46f181a11bc2108c56dc6872b85108e6f78de9084635f433c880115da180c0418ada95db4d9c78046b3960237340d08aed0dd61aca576cde3034237841fd8aec9637183c5904aed9bd212bc6f78631084619e40128ad51bd524ae4958c049407103c558441dacce37ba0d0caed034210745018327034210745768a030efa1be41ad4a03992e280c3be86f913712c5e2078b7095e710b461c4aef885234ea576c1a115b210722f9c5110be518de05c9507043e144431b4ad98efa29663cc83a50f95284e2178d3493cb180ca6d475d885a30da1adc42b06b5107620e84110eb926e621a8d0492ab10a48f8492b886e34123aec41d0fe60684495875c92731ddc3b6492b884e144c2168a61182d1d763f98dcd04fa10c456c441d834210746f18717885610a42168cbf1a5e1c5c616441d834210743ae884b1bdd1d76318875d085610a4216873d1992225c38b91ee8c6337a439e8dec883b10740d089390c62212e2158429085a332c69d8717187118c60d0841d109624e42158429085a18c46608d310e2e30ba318c42d085210ac0d085950c6228ac63b8be50f0a02e453087dd125646b4699492b802a24aa318c3f90ff2165421687770df24b245fe8c311002181c40e8975125a0c1435a8c3511d618c456a49399bde00546f2859514e610146828435086e325c6028785017229848d687dd1bce24ae13d8aed01ba03c434191049133101c5b8484b834237a43aec42b085210b46628d3518661c5e3fc8a60883b068420e87168e8b1e1405c8356883b144c3c2841c8e2f068420dcdcd08361e14359c431192d12ce213849f9c761cf471e441d884e10b458086f9182d106e6e68b010df209f2155c37b05562c9cb8543ed8efe1c5a0d0c3ed15e6068220cd4c115de19ba1f6c1a107da39e46f08e77083238bc20d879f08564ddc65e441b9d0639fc3ff8e7d0d6a) (ReplayFast.packedGroup 6 0x5f457186650c5205ec41786570cc64bbc2ff92df0ed105ee22692c10f0e2b8c332932d12e64af4400817b097a3a547448b97237a0a8c69944bd889a26d421593771981107601e8275010603242108801097a4f7421e840f1bce4cb44b992bd059e26d420e44bd9bce378c996897d1286093c13993a12a5a1076332841d1bc903260418275007a06846d88d7d019210f42158c8f2da6093c1399671265a25f44a187fd1b5236949d0952d0cca369c20ec65702f705ec2d184d52ca503260d08db12ce236a416786650cce369c32b817b0b46594c20784d4810709d401e865d04f60324210841d0ac20b3c33286190105032613a803d0192108425e827b0cba14642b0c6030d6114664d58ae2897b10746f184bd0c1e2c5a25ec9ab059d10860d08df1080a10a469e40c984ea03246be441d887a0eb49de40c98852032215fc1e1057d09d601e8a7304ea108420e84bd084e2c04a2c8e3515c619943338e330cae05ec2d196530816135225ec4bd0079107601e81a1040e108425e841d1bce0b3c33286671bca195c2d1817b2ca613542058b0089ab18a4b4385ff0bf2138450844bd960212ce32e82a2884306846f884271c7d0ca63be86f884eb363c2138d7c807b00f4036cdef084e10a471e84051a7500f601e892b007a101413e403d807a0d6c5b4806c8237175c05c8718807b01b4330811b100205b413a8421007a109c21583290c062b1450085d70e320abc25280b9232a3322194c329080a38ea194c44d077207840b683c70e7a56ec95f898712ea25cc3c686651292239495e84b3097a167423b86272e2e075c24984a5084a1b5c2b082930652282c4658035249912f62028e32896726d48ac84051c6900f6036811b04ea10844008ded0c6212cc301803c896705b43308ac514020abc515403d83c205b4add89751292166c8ac97171bce12942b083bf077a283425e803c884305b43308ead1bd210ac4cd91590c063a8457186671d2e15fc5124275834237c421384051c7d046e6be84270852363c064c40519e901b60368b8100da0684580835b019225542148d3d1a5e34d469c8cf50ffa225c226827515da146495f811b1a5a34dc3c389051a6109d630184211631046e2ca87fd15da261c89a8d2d0cce04fc05c96ad1a650326036835b160206846f48de31afa34146f88631100a10dc1db930d180a25d44b980c91bca046c30182752ccd046e576953d1bc2129405c8a40819324b42ca87db07921b3c25284af023613546f0406d81922b44064875d03420324385863704fa01b4259842d085630b461985b10c06181c3078c310d42194433a92528b6320145768c2b0caa2892259c27d1bd2378c6f68c0511321f4c21c8de10dd6325a064c0c91bde109c2028e3c84eb19d404140c98192101425940c980da06843c8842711f2180c4b680c90b621134210840b15610326301945904ea03224b6c6031c7e135c75448f98856195c47c95bb12ea23944dc8abf156a36947478cbf0772113428c92bf130e25b47464abf8ffa2bb42158657144b1fe44538af50ef232f24dcd5bb12ea239432b8abf1d5a36ac66283b9089a146495f89871d5625b63c386652e76260caa68325160610940598169235d23e60d08eb11d763a4c66687d30dd63a123c8c1a11bd2378c3c886030c1e599c5b8827584ea19d435747919afa20046f895bb15da25d498a8de08ebb18c43c8875c9133378c30788988ff7196caed470b9be210b461d4637937235f22d8c60309ae36ca26ac13f01a5108656486d880db101403640d38cc618da036c27d096601b420580c996220324307849e819328945c1406d88420684103846500da4a3420586290cba0b2492087fb1622127c41180c912ea04fc4a4953d07a61b3c2d883b5077e25b410680b901a501b60d0820708ca135403640c9904625d44918a35019113563ac840b063a0c2c18b86290342081c21087fb150623e4588849f104625d44b98923125a237458e880109aa04fc99c95eb2a791356400865d102a0f4c9fe87ef076a1fb41df83df041a05f405980d509c21804962870b0cca3a4c26a8e9e963b36946d687d31b452bce3d487ab01e9188e26184c909261ddc97844b38c6212cc3fd42078c46081c6c744138076104a036c759063a0c2c19083170dde49bc927909f247e0d7c148810300d9081e31182071b9915a63d495f90ad2544a47ccb9517362bcc5cc462391f210fc3118db095e72e743e98b9285571e643b982ab020d2b465798dee937310b45fe435b86b626e2539c4210a7609f2512c42716e110664088687108d0aae15584189257255449541a1834210b421b8a251a0906860d08a2512aa3012512c405144928ae2529194944b068413e45a18baa2a5c2d0859f05aa0b0c01946b38d0e1aca38bc395074603d213ec27d0e2e373243ec08706451d6e34780f48e33198454285d10b4208320d8c459113e2aca0d0c1a1093606c2326c683108d126e330887c85372044347829a841b2b4410f41b18936068433087f710622ea4512815d02da05ac2cd81b10eb620445158bd115f20874902827704ce083442388450d1e1ebc07a420d95661a3c3d687188363166c408816b02da057433087f71062024c10681b1017e2c7457c96ed01be0384241920523fa11649e48c23127a1934420973c944b19843fb88310b36)))) (q (q (ReplayFast.packedGroup 6 0xd5a16bc2d70f0a0f4c67287ed2931339616b95a707a603543f69042909b195442649af8efe025c04989af06a9305e50786070fb7305c21387da99c3471c68f4cb18f062a5e3fa961084cb59f454b84c104c9073e06c80e50765069e0d395a705ae073cab6967d0982282a60bcc171961336e218842f16812e165c286071711303e0388c0e96b72d643038b5a99af50f45ad4cd18ca229ba664c6292c2532ee0b5815d166932662218b2100412f966a68aed1a852ebe65d8be519e5257e2c18cd0814b257c0528bae97b72f6c213843119312e6e40a859b0c322e6a3adc6910eb5331e2148dce998b206c20b4cbb885e50ba65cc7f92c3d32363a994e8984310cc2138bf897171294550c2bf15410b1e16882c6966f196453741cfab5e073c03d80438fda010a504cb3723f62e2c72c46f78e3a1bda2afc6070abd09860148260858f28240f082c68263171409849f18cfe27c238ec8110e3915d60708574921f068475846c58b3e1b1207ec35f01f9062e0c5876a801f019c00740a1806e0282176c57105d91d263a4890e87e7168c1f9407789e601da130c01d04c1011e285804692d725acb2b41a7ab4e069a0e7d5a7039d15d6073857497cb10d46464b3798422cdc12d8c5692d7596c4b5861119ad2e0e5f2860f0c162e0a5f2cb850c2e38c2507cbe50862283a657c5831c3d2fee3078b2f965e10cc2138b2c807b206c41189752b6e00f25b7cd7b085a2fea597cb2f085a2dba60fcc1f085a3752504c1e1141130666578dcf085a306265ac4271c8132be2198427180d32ae3bf9712994f1e140588fec99434a2c85184ed25091cb640a87ed0e5a282a62ec7ef079e317264bd2750f7a4a82265c05b099532563ea821a974312b42558ba0991f2cfc9124bb38c16185c5d94c81895a12ac6f94bdb97b632b216ec2dd1b26111c2138d808e5b13843964b5fa74e168c5af4c5d8d8a317263bc691267931761de86cf0046282a563c6110c2e5cc2500cd530852380a347c9930d1e2aca4e1c90518f610ac6844905886a270a069c4a501a51e763ce842714010b6e06e8904858f05b4563971705b60b1a4e4c21f2c862722569c04b15a5314e6de86071b6931362328287049931263998a249877091c4234c37a3b2349261ac429085e3762549c0b3021929fe16a80ab06b1289653f8a9283d716ac34681eb0c9d17fe2ff8a24985f028c399898698573b943078bc69557358c6a849879556261a60bc42b1ba92b0eb3f8ac297032e04215842918e1303e3f783bf2c253016b37968919753006133848297fb1e842eb4bf181be0374070827708da0e7a4f6c9ed0daa5a5c63a4be5995e10ac6e84bdb8856373a5ecc60f189122fe1de88be97af10dc9254bd3880a0a52247c675091d2f462148e1c858f0b1c3af4bcf822211b49de4bcd8c2e18445dd4ba9a67e0c8a4acc95909e213f48534b9d886a324a5cdd591048213841a44b97972e109c2188ca4972f32dc2158dda959305d4000463ba9a219f431d8ab2956b04946ae4a17942e2b2455a4b93972610ac216842917992e4e5c98c73086e2f3a5c9c439086a2f825c0ccf1086a322a58ec4a91d8d26ae997843113550b9658e82e496e3206c3a0827c9673206c01e4b1d8c2e182c5d547a1885210d465047278f42138c3934b1789722ba2588d6bf29421eb42964aefac8e05ca02ac05500b208823ecc0a30e6e29ca1f3c3e706451e9634386532b8107763ec81dc88bf117c3d295f08dcb12ec3724ae387fa27b2565c67d0d592b261e38435142d2b1621a8cda91b3236455fcc850856344a55ac43917e529ceba38ed90c2a2eba46cc4352e091f6640c87f501121cbc35e8775127e1894326972b27221f6459c84950b591f6616982c100650f2e4108975124623643ec83ca826304c473a4a2b8f062b2a326c7f50d7a4e6a2fcc79b2be5118640984610c9916c62fc85b0944b32d42158dd8940710b46ec4a01885a30824dcc437181d26ae2158dd6930f2edc3038baa83bb07744c3842f084e0fec687498787fa375c21483fb1a4517fe2138431194507762ff87410e660ff40ee49718ca220c24b7c01b017d25b62cd860092ab1cec781490584ce195c0f395b487e3168c1f848f9aca65424a1648cb81ba038434948af8fee1fc244cc45f01e90a5614a8433087210b464a489780a60d623edc431193d1b3e0b786ce8f2325bc2e9424184821e42318d71b0ba117fe31885fe8f23131c457468990561f3a318c72f05ea205c4b845e98cfe1a242f445ff87fa17fc39e8741103638ec21386308f1b10a4608470b8e161df6217875d884e344a38cc4291c2d1c2e6ed84291a4d1bee69a84291bd11bae33a92768d9f057c01946a1886e35c22b0c56117de10a460746378852388a2ffc3fb0bfe14646b645ff87f61d0c40d86fb0c6117e621784271a1d175e687842b190116c66eb84291a45158621684371a1d14662148e1e89ab315c21b8d60897b2a0c01093450885127e2d28b5e884330d421c8cc6883b1e1cb4542a38d8611a213ec03d1bde03242028aee819300f424f40838f2e54ba01ec03d010610b4064403d807a020c602840512a909d630c88ae819310dc2028d04810709f401ec03d0192020a0bdc66122a5032633087f7160d020e0418275140600f413a80830192108420e840f089a4b043c383b9054e) (q (ReplayFast.packedGroup 6 0x235e41887790529102615186c30b361fe454d85d5035a1c6c96f882f0bbe179c27094af0b5a313450585cf0156017a0fdcc97080a32820a1c4050816103464b80fd050e032423287f90d863a9c73d949111ae5c0c1588491006620542cd84690d9e015c0a18a85105e1c6c96f85ad066a10240fd8dcb0c2e288487b41fb88ca00445e181fa881311942048895213e142c9464ea78cbe517273dcd9f04f9325e07e840d080a102c3fc8ab10c5221e415b85ed956218a40648ea708ca0a1c65a8e87213e488c6c881a922f903f6377840d080a102c18e8317061617b464b8ab10c521fe41e380c901fa0ade331945c81fb11941438cb5249e49bc911923f213e0d7c148803b05ce22f49b880fd1166219c89082b712765ccc19a917d03464d0ca3391c8992f197c64b4ca18cbe576c14a4c978ff251722f6c31d0e5e1014206840b0bda2ac431484c304fa15943868d87172b208c4ba84651b920b743dd9367095a35fc64b8ed28bdb17b45b4840d080a2e540644c339b7a36925cad2b90afa30622f6c405081a17b2551ceab154517b60648b970b061f6a282c505194100c650886ff006217b20eccc2d03b230ca282c505213213e493f45058a0a13ac84d450d972a14345cc4e4f9cf60b743dd84ad1ab936460b98d629abb289451080110f765914a2386172599265602892a7010d13de4ca82830d6113a627b84e91c9d13de93f909909ee4a02369c465027e1b4c6c94503ad0e178c23b44e98a0613a484d4cb5912a0b746ae86d2990312ac64084ad19691d2e168874b127d35fe6bf844d088e373a6bfcd7f08823642756c62915624a326aec1470021127650886ff093a137c1ce4407880e3b146ae4e39a2ee29f435740bf877e083471c94d5017e037499e4eab885610c46ee4ea9972e1cf44d54ea788ca00445e1928c9d4b00ac6d542e385c62c72751d00709fe45e2750cc810856333a251c7ef0945364e6c984f109fa49fa6c9cd93251538a673884271c5114de89185372509390e49187bb05ba4d9c51a8e431bea11047614161a8c625d44d58a0f26ce2f6a0abc16102ad3a7e168830699334a24278928c892f00c401784971932360270ec6c91b83050470e443f9c36398421f8dc09d37037c07087b48bdb1b242f64ab986ee0eca453c217114d0e261c48ab92031243e75b8ebd0e66243a4dbc9b70a0e13ec2779298936f26dc27e84f12529297651082dd040e3a54a238a5d10393a6685184f325153a5e85284ff250d3a3e3f687ef0eca53cc3da4d738eb2001c94941fba406489485181fb22451f466b983528da71eec51082dd1d2a1d0425685bd124e24a44a6897d103a1f443694e8d9d1a3a3c77143738cea0dca74aca210c160b726c0c777299636043b44e8f895212b47644e8d895612b47604e8b9d8a101a395c3070eea2c842d641e383c61caa744c6a7114d094e12a82531cbd323e3988bca98930a1c95f8c8e977b1eec6248a2084af2ef412b8b8e9b27139c9424bc39786364a743d281213e14149464e858f76288495c86df1d031f4c60c4bc38e861d045e14e7f971e109c5bf4e7d9c3210b462d4dc99b92427a71cca0b028238e273dca250e6a1eea37fc4e52bfa284407986fe9cf31d34a2186c30f2e5a4a5dbcbc523d62eda5c3cb870cce2e222f6c7730bda1da273bc0ef01ba0eca727d09f09da4a2271ec8110f5a56fa71cc7ed1c3a282a719c3330009389e6fd842d188d388e637842d1c59387629194ca9bdf1b243b846858a521a123e0c7c11dc137aea23881e9bd31ddc0024b1d963a3b82667c4ab095a333a120c61904ea12441204cef99ce1cfc67749dd93ba38826f3d4af1b55366e6cd85fa9b9b06b46e682b09bb3235c0384dd1ab1e18a462ecc5d07a537362e593f49b97184c30b8c5a9b9313fc9404dbd8e0e29f26dcc62f218136de279922e9127224c6d8c1a9034645026d7ca7d035936b615894931b3f367c2838d7c9b4b36945d3c4ff174d369684c84f324fd363e6d28d8e9b571b0c2c24da9902a1b0c53e87289b4b3694811819d2c7521e626188788b0b161424f80329b4f57cc1ce4da5833e36946d349df93be452c8c14da7a2c613b48b24da58352068c89c84ed2275368e2e994530561367e6be84fb0a1242ba5a3cb4719ba18345a64d9b81e2519a132c547142206b2047c08f04c921e66be8d9a857b01041a088c310f20af23c0c7810df1366e59c84069afb35f427e84ff21893666aea902e97771fbc2cf86cf07a52e9e273909a97472e9c5dd857d1745363e8e784ff1b1d364e5e5873f1789363e2739026974f15ec2c18ba69b130c1c59094a09b0f3b14768857b1df50016002876a9b0b03841ce4d8186fa0cca6bed29f0a1642aa6b1c05b09912566261856482e700bc00f8172850b037c0778284806f00e401b8000835b25640d64d5d9df6184c5e54d39852203f445444a38fda128a699cc63085a388268cc57b1da131ae635842d1c51344e07993a49a0748b45164d01828e1cc435a8932966b2cd44f28a3a910b37d45b98dfd1b9e2214a968df699f74ab440f4cf990262bda67bc1a11a7933d672284af1c9d2e165c286150c1e393a610c38110892dbe6108b6e99e736046c28d870abe35fa56bccf919f6157c67b44238b46204456b43c988460f22675c60b15d9034e51a8125027e034a672c0970126) (ReplayFast.packedGroup 6 0x50e23283d30e5e19749fe81110e1a1cb402f80b50286180c2f381fb14423a3474b8ea3213247140c2819f179507ee411897503f61eecadb82dc83f7119474b8b97030b1ef493584ff2119050e232814314423a346e485092131050e23281431d2a2e520a1cdc9170610c45a34071879e101420681110d861fe403880ec82232ce48cb40718006056c0b483cf027e2a840208405081a1fe406484650e5e1b0c32e881516be1fc42c980711b4a28843dd82dd1d2a12b4a2d40718d8620543f885a50e1a36f427185eb14a624f4357858506621f52001c041000656441e782a280070ed4202840d081604441938cb508ca000c02081850fd20f3414a877914c6050c0fd80711d3234cc39f8c6a83f71de400f805708aa0d5c1ac8303116d050e2828d9f0286179c744889309fa010a0a1cbc302864a120c2c3b52aae2f4a088c041080e564408884c314e20102088c407080a103413e80030082102c3fc8cb5056e1fbc1de83bf079a0a2c2028465081a102c65a85051d0e179c27088150d860d2c181961706ee04441d9818514c63a2406a805f016e07ec2228b2e82230364088805f03490d2e2828e870bce13842718815080a1b0c205840d0646222c52981a500be10244e8834b1d1202dc0fd8bc3088b1d0c3a08b1d008507ee0fd8b2e88131dac49e882f0fad0ade23285050d8629f415b4407879e0a8c1dac7f9081a102c001827d0d860f3c6c880ec856f3a1c145c617165d03b66d78d9e8007000c14595910081010e8bc90990352487a001c405081a102c02083170616010c145831d00060f4c3f680c9196a1194301872f01da47d45d38787196a34cc36f8b6f2a7a388c402846681db1014206840b00820c5c021828b063a000c1e9870d09c20efc1de80c914a600cc07684c300ae1ddc42940ed94a6138c2f385df08ca32d434a8e971d46017c14a87792e760cb47448a7f016e544c07a8e8d25be088c9419099243e47143158567034603b2001c0c9196a11943fc800301fa130c6d2400387a61cbc38685df0bce138c2708a531416294c1da8603104625d44728465019232d400184c31d460a543bc973b065a3a2453f832501ea09340eb8425056e0dce36f8e810f390ade15b8c10800724643bb800306e657d4429437383c602dc14a42b79c06051c5be428b80860104202840d081618641e787f91b2211940648cb51865078e32d87770aa1010e18b831d00821014206840b008619040648465196a078c26184e90e1a032465a8465098613a414a87792a264b7c295865106e5078e1e980c9196a11943bb8a05052a0d6405b8a0b03c6080c38684e883c71fa4607404386160c5c020840b081a10141e7804317361b0c3bb94af02ce0ab4197829482cf2eec25a86ce80870f3c3fc88bf1b2211940648cb509d21c1c386871115de1fc400c84650192364465a84e9008627043b48771105e1de419980df09ed010e6c887770085050e5e284ad176103f632d945c80874ba402985848083102c206840501fa1d640038043267e0c6c18a830902860104314816d15421984a1f8220808307dc1e3817b15624924895927d24be010446183410522134a0a1c7590286059c0f187590286166c99f87f907a656bc3f487ed077a175402885c7010e2c8441880df1d361dc43bc91fc83c71fe42e488d682cf1d640a1933f0ff2059c1e995af0fde1fa43f683bd0ba61744028882f16420d642d6416788ca1d640a1933f000e1fe402680871d4e037474d946712d2059c51084072519059e06480070eb2511c0b384fb04fa001c3ac881f12ea25240b38617179a18445db8a2d1771059e1439249256644ac93e923101160d0459f84530bc1010e20680fd000e1d64202840b0ff2010c0b3816d154205ec252846501923a9c6ae840882cf1d645588629056e21e2021c40d01fa001c3ac840508160a1c0f1846501920a2c021860302ce102444a8a2100221eec512946311260094216897d0a0612ac4a1888488133a642f3840882cf032423280070eb2197c36281672bb61ddc25286ff1aba3a62021c0c90eb2266c417865f1cf60ac42e18a1128f212746d180430ed10a2e3ac87f9079e05bc0af828b0b9606b42f28a7d29c61b2caff425784ae2cf2145c16f0eb21fe413e8ea71b9a514c73d41e3880a102c20680fd0eb217b207ec40b081a101407e832106360c5418481e30516551c55081e10e8e0144038428b8192119499f8ab10c520a2c6c388711d5a492493e912b019a0d0453c428b8eee1be20f1c405081a102c07e832106360c5418481430192119499f87f92b5e0a2c1e987ef0fd20ef44988747088a180c33884691442078c01980510bab1754417885386b20a52234c78708ca21c43d58c49019a313453c44458fde17442e9865f00a23762145c1432b5e01341e7808701b211142344143850e03242328ab10c5232d4911928d141221c442940fd881a101420580fd192e050c55082bf102a19840b68bad03c203243fc8ea7054620c4b8183cd0ef2540c05f83f1051621c44ee842b19dd0a2e232840914f2004444982090516037c08b8c4da3fa002a449c8931b32404a438c7430e8221c2204d0a322fe47340cf8ba2817f02fc02b820c83f7428c6d892248287101464b80fd081a102c0a181fb0811214e39f88528813205406487f905460f3c1e684090b8e))) (q (ReplayFast.packedGroup 6 0x3345cb4081903e25cc46e92bd1c7639ac6ce8ddb154a2e34554958d089a4c9c1dc861703020f7437e80d724d901c6202840d00e2000c3a58e9f0eea0b4449f831d081602040f181a71545020635e87750212023c5518a2b01022a0ca9b80b3098a18d41ce849501e215cc0cc88a703c9023e3ba87f9154628aca9b86351d3626244184071880a000c3a58e9f0d7a1dd408482d1127e0c7439784a50816511c40f8975124601c404782c7180a28ac0408a832a6e02cc2628635073a592424a80f10ae60664b1e81a503cb4454ab641a5827e0f3c2de911f1769023e20280030eea3a7c04781e30455023e03881a5080a000c3a5944705a224fc397881f12ea248c18e8edb0d7a1dd474f8295145654dc02b8635073a592474d80f10ae6467c4c4844b096e282c88f8e1080e30694202840d00061d2ca2382d1127e1cbc40f8973257a0c7474f8071058e10c40478a2b150654dc31a8787040e4b0a047ca79107258ba038cedb0eea01c404781e38ff20792038c0710d7a1dd40f1829503f628aa0f1cedb097e12dc06a4071927e1cbc252813f14ba4b0c3c386352a6e01c20d2c40500061d2ca2382d1127e1cbc40f897512463a7c3ba84a508161fe40f18ddf1c7e2e4430b81a5058e394c09296111cad078e20280030e96511c168893f0e5e207c4b992bd1d3e1af43ba8109063a102c3fc81e303fe0b1c1e987ef0fd20ef41df8241145654dc31a839d01e215cc9df42418d7a1cac25f85ff1072081e103857d1afd07fe0ff822b834e0a520ffc6bd0eea0a5451582d703f754dc6c2919e83c7101420680030e96511c168893f0e5e207c4b992bd12ea248c18e8e9f094a102c09f805b03c60b1c0ad8b8303f652e454181ff0bfe20e416e8a350b72164c570842b1ba507fe53c972083f7129459086350f0e297496141e38eea24fc39787f903c607962e6883083c704fc2528a5d1072280c33b41ad9bbe06962168c28830b38ac2138e7282cf11042238d8a822320843ec881e81b312bc2ca91992c89030e1df80bf0a5a2582020c041084e10b461340a986e64ae2020cc1308663772006c4270866304a001c041001a19740fb840d0006001c3ac840b080a0f1c054933f06360c5418480cd018609f4a88821f07a609a413c846512b6021c0288aa11482393c920928524e2494489183410522333c15e40c3a67e03343ac87f9079e05b40b4815b03860444043862301b20384b078af91c9e364c71c84e481530104006865d0ff202a48ac945d098502a60068aa1080a1034001840b04fa001c3ac84651c9e0132006c40b080a003499f831b062a01c2006c405081a000c006827d000e1d6405484a501860b243bc83d308ca1fb40848a871d31042650894790ed1030e202840d0006003413e80a90082102c252827d000e1d642328d5d1d32564424e8777098502a60548093001a103400180070eb20104205840517a6119405d8cb5009902ee32c85a08153103413e800d081a000c3ac8405052a0b243bc805f07a619b41ac835701aa1fb41ca8e8f06ce06b2026d0a309fe4a12006c40d0006001c3ac8041081610143fc83d1079e02a499f831b009a070c04380d901ba0384b078e9b28ce032405d84a51b221714ad785cb15f21abc3f885ef1aba49c4912928b239a35cc64c8363001902ee3ac80bb04ea1b4a05dca1109ca152412081728153103400187590082102c20280a906064ad40848053028607fc05d80c31d36196c3bb82650a7e1db20a1c77912c5042695a8759269a07fc0848d910b960ac4508947912720902084c1e31b9a09d40b9826309ca03cc17c40a987a2103400187590082102c20283230152024c9d58053069a0d141ca89e31bd2196c06486c90d961b3c6c881e50da502a620680030eb20f4419183cf0082102c20280a90ef219b41ab80c9065e04246c885cb02ce050c36741098ef2032419a875903c6367c74482750eb203240d685df0c06119400381731d0a57f427285e72482489474b853724a2448c948855312d20424115836d14d102a63ac87f903fe02a46c8805b01da131c0a1c4911b9903b63bb94ea8153078c6cf8dcd01520384b4d84e48153284455c83b301e60dc46f784e480070104205800306420c5418480a90cba4cfc076822107a64ff4134827915e624c2076c65d0ff2070c1e78da90d6102a600183150636102c202933f00e3033414a400380e2000c020865d2ac101c6020800322b201c426180a90082000c32e86c31b8203b4ad984c8815302a403880030ff20f441e7816d02d2358c1308ea4815301c40208003062e02a41e991590cba130c076c3bf077a1fb49fe8d810a4a02fa054c7f9079e05b40b4815b1ac600ac24f407180060104206840500e20b2405480c901da1de432e93fd1b3e06b474484e12a2202cc06a40ed80e20b24054800307a6010432e93fd05920c74185877906b2258c0598a0b0e5a13843b284a2815301c400183cf081a10143fc86c3019203b4531877902d20f3c3fc831d12c60cbc6d540718006010432e840d080a044403893fd02861b0c20287f901da06b43f787e9077a0f3427081a500be02a40c28323157224c20c2c4e309c21b0c17989d111160fcc49e414380e2000c550804108161034202831d062e0c2c232865d27fa0444361814323ea36943d587a900221f5464a96871b1d) (q (ReplayFast.packedGroup 6 0x4fc4a68867d27e638f49da860101ba23a427282ed000e007c04380c88177004416483d30fda1fa420283fb000602ec083c799020e19bca5d88428193224c59740bb880a102c00883fb0ef219b40bf80bb050e0b241e983bf0186000c40d80c9000e1d6471e816f0e2e0c6cb9393b511262e8a0bfc01105920f4c3f683fb0ef2000c0bf8a6f0f320e9432996830ed105fe20280110592206c06183fb07a61de406487ed02121fe43ac816f06360ac42e3883082df00441fd877905920d645698142818700441648e9f127e030c18e8a2b0a863bba061c0c300220b2449f8e9f0ef219b4205831d1456050c197816f27ea085c77740c380220b2420283fb127e1af43bc8e9f0212000c40d87f90816069cab6831d26261fbc3f48143065a030c0bdd61f1991030e0d39313145655b43f487ef0d7a1de4084881b233e037423194d1199100461fd801101861e045e9416f89721b3a061c01105a23a7c0018bd3058e52e498980c302d205ba061ce9f05a20b1ca5c87750d7a3b6c1e987e901861dac98b884481871fe41e987e90fde16b424987650f5a58440614173907a5b7c3b4416f9b122c8419987af0c69059e06d876a82c30bec18087c8805700ac264819282bf2be46e08032828f5b7c296884901e2097a05fc5730739023e31094da807b1a1c40884231876084a012c59b0ff20f3c0af816f011d004601e83fb00061fe45e9866102da2a8415f81e1004a203c36180110fe256bc05f868715a9009601e8bd31542101425289ab004a17fa065c6530d65023e57c9204807b0fec00187f9007a023c3cc88110f72032a06bc80115d9032e1558842811f101401e8329052900f61fd8405000600f43fc8b97052a26ac50780fd0cba2f6c3e98603119900f61fd84051d5226ac5078c170079010e3a18b3880230c5c17e869c8007000c00882d12d4900460018405011e1dcc65c8295080a010c001808f081a28843b98cb9112a1eec205801119a22cdc3fd82dd019218340a387411c864492021c003011e1014232840b081a1fe406582c9074a1dfc1ac8b3719724cfc36f80c90f3a2cbc256860d0b82130c9408e890f9e010c3e58da50e9a05ccafe40cb880a000c2598294811f103420280030816058416483a5153e25e419680cd011e288400887bb02ce1854065897d1286035c23984270866225454180ad035a111ca9683f31b05035e202840b000610340b082c9074a03340478a210f76059c0088615019625d448a809b02f6377c21688951506393406b80250a7217cc512417b880a102c001840d02c20b241d28a9f011e059c1e3817b089a2dbc54181a51afd05ee5108167002218543dd80cb12fa250c0c083351af629b4535817b089e11440fb8a8310b610ec6bf888304b205fa0c0c55b0cd201820bfc69f0b02004a0bdcd7b08a2113c5358a6d14421ff43dd816700221854065897d12860a1c44a8255266654b433288352daa374c90e85a30f2e1d942908bbd0c4e35fc57682dc8197208c3a080c8811f1034202808f019638642138e5e8197023c0018161074a0b24066809b153e0c941968979080a102c0bd84270866384c70d80cb181a4cb454189751bee24540bf80250a7217cc70a417f894a12bc5508dfe82f7033404d8e591cc237546cb8a9d15322e2460f8a83015a39141f98e5502fe180c0bd8b8482ff0ee43fe82cf25824cb4153897512e605fc472891511ba10941ee862d0c5e0db418282970a721ad435b82e70962215a065c40b081a10145bc86170191023e0018161074a0b240668a9f065a25e420684050816023c73f80cb084e10cc12d8d8d1c5a304c40280ad030220ec301860902f638120c0c66707e6383a065cddd085a309c54181a51c95023e2068405011e1844064408f880a102c206816100060e9416480cd01962a7c196897908ca023c2138181035b37f40d2c57b019106062138335059e4b04996866b0cce25f44bf889b11e6060405681a504b606cc23c85e107e629ea0d2c3f316ed06062198427050e2cbc4ec89d704b6178490c408f880a102c0b08003074a0b2406680cb0136023c7348e4d1bbe368421692bb185225d448a80d7004a14e42f98e6e81af101425284af1542394a047c00302c20e9416480cd153e0cb44bc8405059e023c5b781811b29023e202840b02c2000c1d28979153e0cb416480cd059e0694996897311ba25d447286670cd619a433287fd258210340658325066a11943db83c7011e07dc05680d707720a9c21283dd02fe0db40ef88a1114a22d446a8937071a1e3c91c86f3147249c4190908c81af0fcc6e9408f850e1e7406b842d0772307421281d708ee023a06bcc0314da29ac12a80d7243106965978b87030302b41f940cb866a119405c8287165e2dbc30a92bb12e625f495e89430196109c219825b13b230544eb92190d3e574496040cb835a0b3c96089b50cca1e1c52180ca82cf10fc31c8a1882c310342028aa317a610140c0816717a6000c73c8405135617fc3998025171605820c2c6630a4a5adc1f941818c0605ec60b416780060ca45e9408f819218a42618c8125010206129808104b6316a040cb8f04a6309a038d02309fe2b92001c405081a01c47148071080a061420280030e96511c168893f0e5e01c42328e9f0d7a1dd4084831d081602040b392c30f0e18d495c82c72a6e) (ReplayFast.packedGroup 6 0x104055c00313d901063ba804b0fea0104b0894e70155010640d804b04060c1c35e8775052a412402094e7297107f64ba89231ab207f42bf820c852b012c3ba8a9685170b6458b427d8cba3bba13cc42b1a15098e2ce82db2e2e5ab48ff80df179d097e3ba96a9009509663fa87752c3d094e4ba892304a615fc6fa81251be5094e70481251bfd090670681251c0508c61968352845710a464e420d956a354a103cc790856341a101c77529ce080a027c04f18fd080e3ba87f5010a58443cc9377015507fe21b842917f107f669f81251a8107ee08a835883c71e64b5f409b8502036a025c1a70006077c3c1904d08ae005c1d0804b256a0c8c3a9809b0f061fd435e8307065e015c8cf85bf2a6e4c4c26280e10c6a0f1424a839d05d6120a04dc09b034e077c3c1904d00960e8400b8457256a0c8c3a9816f80061e4a04dc1a703be1e0c826804b0742005c22b92b506461d4c0f180930136000c0bf87f50d7a0c1c197810905b2129425c919f0ebe00cc07081e503f6180c0b79447073a207c2888975122a07f20fdc7f502fe000c0d381df0f06005c1d0904d0136012c22b92b506461d4c0f186bd060e0b64049832f0ebe12e4019919f01c207942528109104625d448a81fb073a14440fec437085214e460341fb9062171c0b741e5a86a3f920f1c7830fea27ba0f0cbd717d106ce0d98be683bf000c5c941b388725baa0d6c6b92979069e0018b04828f1e640a384930c6905be40896332409051e3cc81470c6902ae3ba83070d7a52e4989816f0f5e02ac1998d88834b2ecc749860f173d0606305812482ff1cbc49f416fad7e18d419980f32be505a676d811e82b72844afe876c82af1874a92414383fa535208fc7af0f5a03d2083c615234d03563b994948187183c5bc40b7955e18545ec40a99c2e37e470f855f1c0501be6f98e03007b15fc6ff400988b646da001c40d07f6102c00488150ff202a42d18003079e1b0c3f840038152000c20280b700de18a401e406f880a000c05480b72b0a2a1454d80d50592374403740b7a9a2557412193f2815302a406a80b70006002406181068153000c00487a727e101be00483fb0006203c3bc87a714c65cec0839513015222dc294852b00dd041e3bc80a9083d0026206800881fb168c9024009816e00243fc80fd01aa030e202866302ae0b242058ca70185032e4ca832281773a3458440419c6603cc6d340118b0615f4620400d8ede1da43d791b68013002408387790cda047c1fd840b001a195c1f886850e2e02ea006c011020e0b2408f893f081a0fec00180090f72102c20280cb007a180c0064009820e0fec00187f900120f3c2898181079e1de433682c902d2056c5678af9065e05fc1564009820e1de433682c9023e0fec001840b081a004420287f907a61fbc3f683bf02de0104b0f800901770b240a180bb019905be1fd8003020e0b241e983bf0fda1de4336881108161034008840500821984550816f041a04240c580ad12da0cb43ad4193a1f2453c000417b85f20cac6104025a99e0092006c00d18d5047e18e8317020e1de40668181114e041c18e83fb00061de4a4a840d0eb20c5c1e987ed030210341df811f0fde1fa40bd4181881a02de008840500810036699800d016d05ee1fd840b081a1fe474f8775021205ea08fc2c70eb1035620280d4820f101420680d580222a8a05bcc27171e39b47258d011ca102ae00f801d0f5e1eb4199852d0edd00969da8846802300441fd8003004a1e9c4c186c3101e1de433682c90ff202ac10181070d3a0c0c1ac80b701aa591c0194107815600441fd8003004a1e9c4c187790cda0b243fc831d06160d6405b872d1bcd02ae00883fb0ef2000c01288eb101e19b416480a90d3a259c2b4841f093201be0378303019901be3d389830d86203c3fc806f079e014c4cb406f8f4e5cec06a80ab00de1a34ae640a991d61b0c3d3830b231a1384b7040258152047c20581070049047e00883fb0ef2296400141078ff20044202877925920b24653866d018702e45418745072a0cbc0618169159e148c24b95068187198c4e481c4804b041c3fc8011080a0fec3bc800301524b2440d840b0592329c061866d050e204417f802503020c6c1ca875b023e0f3c40d827d156218a41188d7c823f0f4c3f783bf0e36001c5588629199248c4862919124224ac4508811f0c5e4aba0c0c01105920fec0548ca70ef20d640a180b7256a21f2012c02518b902ee95a8ba8815300441fd80030ef22964054801107f61de4336800305921fe405d83cf02d2056c2898af9159e4814197960702ff0c0c0a140bb881602a405d801107f6000c3fc87792c3e19b4164881b07a61fbc3f683bf02fe0e541d183f3001320443bc8009068a1dbc96f8cc8801338f438b80092e4d05fe00882c907f61de41ac8143015a02cc95a810710f905b634689f2820f030c0bf40c98a4e1eb43b440bb80220fec00187f9080a1de4b0f82c9151605b455095af0cc21fa43f68109175a25b43d28c7728a102a600883fb0ef2000c52c840b080a02ec0548bfb0dbd02a620280bb018602a205dc0bb00220fec3bc866d004a000a05dc40500220fec00182c907a61fa43f681070176004416483d3077e102c06183fb0006206c20280c9156202a20bfc81b0eb105be0cc93b52e4d03263f487ef1036))))) (q (q (q (ReplayFast.packedGroup 6 0x7fe3fe8be1181630248de8b2c80df07fc037432595ea1f843ef82fb831214843c38edc83cb1b340f242cf9df2157c77541e580060792153c4ad0301079616782a703c90b3e16782a7854e10bc59882a7854e10dc58282fb0e821ccc8b880831a6d0bee153843706e20a9c2168043055e0bec40f897512921b5c2558cf685f7200467842a7871a0ec4192873d0e661d0417d83b5054e1e321dacc69010631b2192c043055e0ec40ff880106490ec61c68bf707621cf41538bf287632f7c4008043055e0c96192881e871b2dc41b8c043055e4c34192c97512921b5c2558b3885f7068471f42eb88c2204c08f88432be21a0444c42dd895e16ea021c00300862c1215fc62b25bd059e3b980ef06f6059a153c72f2e7108b656381a080df33c42168bde8087010c03780031fca1e4c17d8429086e15fc603406f83be0e8406a806e83cb10a415f41d980061582037c06f000604242b0406f80de0794308810903b20ffc59c41d980de079430a82ed03b107960ec804308de10dc5f641d980de000c0ec861115fd076600180431fc901be037872f03ba1cf4399874102de1dcc04182a7084101be03782f900de000c052cbf7085a345a037c04308de0294214843717da01bc603857f02dd01be021846f014a10dc5f684352b7625cc95e806f075a07645ea877f03b60b6c61f40a5814a000c02181e502dd0296add8973257a01bc0018043075a07640d98d430efe02920ecc003008604241fe8fe5016f15ec59c40838ee61d3404140a583b60b72037c40f07fa04240ec80a500de05bc39e82ea80df029408482eb03b2029421b842906e2010c603881b016e1f4c03740a580860764001810918360c940528d611ada07862bf8d44814b1cf453980a51aa60e346a341d98006010c084822d03b21cbc3b9952f0f2e511c61782a7086e10d40f0848d13f642520ecc22d008611bc21b8bed103602dc0018109104625d449183b11462312c621907d095207621d8c81b008610dc05b846f17da042421b83b1187a15ec61643b1904625d42a095b703b108b600180430212306c192872f0ee654bc3cb8c2f054e078450d81b3095e1ccc1169094864b000c60d8003008604241928d611a8a15ec69a432580060c9204fc2b5013e44420a4c1492c390e8e5d28bab09522e62158cba10a19094ea7e8a1104a5010e1fe8042809f036c9bb404380060e8c027810905620bac0218d6c87470ac40848b70871b12bc84a4325864a3f4c57682ce86e72d946ab8b1b1a950dc621b8c4f16762c6c62240d7886a035a158c1df057a0ac42078003064a3f8430782ec864b0b443078fd28563077c15e800302121584001882312ea248c192843708523f841588c06864b3f4c49182b1059d0a9e1d0904d15a60d4a140c3ab0736236c07a404f875a0dc4140874d009e077a140c10903be1a5c31e83b1081e0eb49bb8787054e180c14084830d6210f432c92c303490a061be826f0502005440380bd0ae2006c1b942a7a6ee1e1ca23881d054e10f41c642a792ea252400192c3054e0be4192438da3ba5b4c04dc26f01350dcea1d967686e31cbca1b43679036243c3a08954809f1e5cae34029ad02013a00ec01d00510d2e3ba834a81931b2406443578b3e12d21a6c0030a950116001947c801f011400741518d2217a2094c151160500a60148128869703cc464432b83ee2202194c57709110c9e4a48329086a0c9a194cd4b1aee244467b432799da33344888cd4864b000c6bb80031a96244469e430589da3ef2180c6570ef21afc418957f0fba112217fc7e72c790bee2bf82ce85b30b646a342f9886e10a460a42f3885237da177c4291bfd09f64a4827c85db10dc7f942eb885226e215ec7f705790b766a082dba4b2285216ccd650abe354a168cb2b085a2d42167cbe7085a341a15ec77913dd0ac6257963f15d90a9e3508c6484fb12bc1e440d7969e324c66a8cdf0c1e035a106c4af0dad080e40d8b19086a25aa0fec2a70529078e61195e882a3025404c864a828f511c40e89751292248c0a396452a7a2b146a84147931e049466c41098082005c16740418082042440987f51db60c1c35e82cf028e130425c89e50fe20af43af414785620b3c13e8109060e206c0208147094a000c0bf82d11562208c65881fd085225d44918202828f1af43ba88130fea117c0f187990ed2210c0a8863f1dde47f2084c2b1028e206c13e818b05a20ac4042804100061dd418386bd02124c4c73a82cf1962369c0789643267a0864250820c85af206cb5142d18802010213ec2b104fa0b3e0c580aa8593109c68d42c78f0e5a52155cedb060e193415542bf886e301a15ec2ef12190ade35e87750ede17e4b5f42539032194412987c30dd50ac60c581a6855b1fac65d97168557130425c8b34854f44f414bc96f23cd0a5613d865d2b69097e2c280330fde138430042538ca22a52106d537098a18d424a93b71b7d062e1fe804080974c9466b4041809601040a3c77529cd0106106804b000605fc40d8775060e1af4252825f052a01040c5832d028e0a5c6d9882303fa10a412942979b6a314c4d38dba8483000c5c0420d80821e0c02594e7060e129402580410d7a1e0c12f8801000605fc40d829503160cb40a3881f12ea248c10684292cce080e1298240828f0c1c10181470109083658c81fc8083) (q (ReplayFast.packedGroup 6 0x148c6b14107815202aa05fc0bf0ed102be366800316e202bc0548cc4818730d461b40af80de1b3405786030186041c0b1811a820f02a416b40b18c0e475483580b0818701bc99280af015234843038d1c815f066c03781f701860cd405c8a61015e3f547a1832103063ca2061c0ed0d9a2ce4054882312ea56dc68e40af83a2072c57e40a9800600f2052c6572a9a04a2050c0b90eee413433181072d3d00f6052803d01da01bc01e80a101520444035c6630f0a4c6496b80b915fa0874096806b227a062442085208153030c03780af04e602a412780a102ce20444238665036220045c041b1928200a20b3c47d015d035e34587b12b9902be01e840f0eee01bc01e80a103fa227c98c845d01ae02bc0f281b081af198c0ff81c480d701ac4238245267a190c2a640a180de00f405080d70223198c139960d020f09dc13383a12b560cb407a851f0041035e037803d014202e43318785020d02a640d8a07086a2d6c30786151a99028640d80c3014200f4237806f01ae093c13981670d86511c088897d1286080c05481e7041210a46448c8318fe32144fc89f703d631c2104cc9f194a27f464589ff195207ac65142038fd61ddc2928837041227120b3c06f04ee09cc133824f1036030c01e81670152208c4be894304062b0c014952d045631f2101c82312fa250c0f3c4350856343468b952d1a15059e0c48049002a2b7206bcb230186028401e877700de198c0fe8d132682035c3f587df0fca1b0cb8594472912207c3b689750a4a080a06bc0d71a2601bc0b387770a4a06240f38af3073907f601e81fd00dd080e101822c82cf080c0378663104625d4491892d02ce208c4ba892d124601bc3318229085608c2114cd0d0452345a0f3c6630a4a079c325422d80de09741168c89190a31c463996dd19050976496892302cf10d40b3423198fe322463d8ab718f908b6496892300de10ac56180290453342455b8d0a815302a42158a06840f09e463e41ff843a04b473a8a41267907f6331846f03ee51742419419063a0c6c2078f7f1f223ee479682290076097415d81a91ed23d6cb43812b2a95028601e80c3014201ba0b3c429193a327c6548ab7193502863318b070f6e11bc0fb881b0d9a0eb42078083040618a47ea8faf062e0c2c1908f8d1f3a3ca401d80a106be040c7a18391016a234c43596b50eee387437f84c9060a3f1a061c03d018601bc4d686790d021a0c14093bd036202bc8f34107881e5a7c82640c380de00f43bb93190186035c331945d04f64ef418e810728323e42083c66328ba4ef418d831d1e5a09ec7bf869503ee135c2f184131ed1035e125846d06f60e0c87640c3935a01ba01ec0d7007a01bc207860309ae1b3411640a9820e030c6ff403d80de059c5b4806f01ae059c1d0840f03fe00f40fe882312ea01bc1318801124610a46fb8df316e6477c0a68df507960abc118403d82ce00f4027cb6900dd00f602780d703fe208c4ba9367040e02a4214803c84631de4118830081531b3421480a884c71b342148cf2840f07f4037416783fe059c02781ff040e10d4b8284290afe327a103c0d703fe289c411897526ce24120ffc06f03fe539c3bc8207009e098c55f82950afe31fa14ac04f04c62afc215857f1a19098e06b8a2703ff035c41986cd00de013c411897503fa2b5c4008be505b215fc69f95b919ed07f632e827b159507ae9868973257a1ff43c5910f0f1245d411b84db0b12113c9a540d781ae07ac3668583167107ae02781eb1a8e10a46fc41eb81ae02de36680b681af035c0fe82f3009e035c0fe81eb0e3107f606b804f1a8635940f5c6cd0afa2ce20b3c4352dc9035e06b806f0c32135a06bc06f01ae0e849de840f0d9a2ce421e806f135a199436c81a506e6208c4ba95b70852381a06bc06f01ae0eac1cd958907e6059c33f836882cf0a5414b933c81af01bcac4840f277a10f44d6866504961b6423680d701be0dec1c1829503fa190c131896503d21dc40b586cb0065035e06b8372809f0acc02787f700de19845834147862e03a2027c6cd00de051c4d781670106511c0378a93081e206c36684c3156218a440e897b12a62ce45f8804f010e4ddc2b7878708e20b3c767404f97e2013c21e96d72585013eb698267009d059e041840f0efe0ea432e827b277a05543f087dd0fbe1c540b386bf015a5a7a0b3c65d02ce03d4a698b750496479448141478d9a2ce4037840f10360eb4041944703fe07ac3148ab10d9a130c3b9803105a25844750814685a31dcc3e78fc7064215ba0f5d3bd083a07aa0ffc6cd064e069478041eb8ee61f2a0f2c777023e16ba058cd0d0c0e3422037c003160a01bc052c7410d9a2ce2037c003064a2e4c05280b1100201ba058c1ff03ca1b3440f8975124602c421b842905a20682058c9751292195429280b115ea12943f087df0dae0a3c290818900920abc0f58ca7002907fe0ff82f8814b0cac05286cd1fca3f4c3038541095a0682058c7850a4a2bd4520957f0fba1f7c058876f065a1122195c0a503fe1b3460d8d571ad2207c30389752b6e2ce2052c1e5140a07fc0528e3d0c750c9607681e483ff000c0ff42c7942a0b1cad641ff83ca1ddca7583250d9a2ce420781fe85a3302c1538c0883ff4c344ba81ff08523f4c0a495b683ff1ff40ff843706563f4c16893391a15) (ReplayFast.packedGroup 6 0xfce0a6893287e3343405483d287df10446ea83e3800610bc68643d3885e37521d5c7890e6e4f4206bc67915aa035a129c25318ce317a129c7350e72318206bca452202035c40983d30756094a1e9c0d719f215b4a7e427b83ba08a413d83d303610f5e5a68c87029a33721e9c14d071909ee0ee8ee881af534411e80d727e20e0c23140d781ae291413d81de879b1cdc39d81f481af19e4ae18651079a035c28e43cd8ca219e4880955f0fba211c5938a44858f0b1c64843b98c8a0422198c429000602d61dc8b5d016a0a641e640b5866202d45b043cf8eaa048a1e6cb2b087201ec5a040b5816a0ee45ae40b5816a233c5a043c9933213321dcc3bd07722d8a1dfc3fd01510ef61de80a913d10ef61fe89e887732d44213841116a50dbe20889e886632d542be8b56858b570c58242b7a0a6067481341ab83562d6214ec14b0539027e351809f0f950a7635e92210d7a408435e86e1053a19d424785a305890a7637086bd056e5cac14e43018fea0dba163c3011b890ab637284bb0d820ab2162c6510c8e1dec2909530851722b45644275a67e0c9a136c26904d900f613a803d02120b3455f42758f2600f41348abe83db0ff405741858b2a0b1a0afc15f1a8e06146b2857b03e90796a7381ec830b061401ecd6d007a0ff4385403d807a1c2a0c2c15f021229243c98185284e0b1413a86190dba0a2a0c2c295157d057e24d8792816b10ac5a8402183ca14943bb89c50042061405a8af902be0cc402440d38b2a034a138c7ff19f61c0a114c27104510ed652b96fb0e920174a4942ef80060bbc6a643b18cb6197402143ab8faa19e457b8383108d0dde347946880ff037c1bb807e873f10d45a3439b8006270a1c8c0030dc50e361c6975117890e363998c8e87030f5c31443738a5e010a199cf5b10610c66aa081e686231494010427f8006353a136c2cd021107960f485ab106d02ce3bc835928c202cc0f2407b8d7a0b343c187f500f609b413f41ad833e06b216ec333201d09fe418854306b109b61d081a704d31fd4530423b8ea618920d8ce25085206c20ddc8070c7906c60018d74830752bc579414f87024ad400240d98dc2130a060c5630d52196c4e386af14b6030432e900127664f7c4ac81a0813f000c0a787c501b21aa432e92e3013e010c35781830136106a0c1c82f012e006404c81b12905053e97186a90cba027c0c1804281b31aa4417865d25c6027c021814f14ce0364261805d0dc236b206cd2e30d5220bc32e809f0086053c18b8d9e813f027c06c87570d52060e417830f0f9d053e188831881b3060c53392e301b21b3405d809f055e1aa4328865d105e1abc0a781bb244e5aac21b8c548377249c4a686d70e5e1f3c89f83a904d1060e06c86a90ca2299c9718d5f1a92355469d81830b2a0b74493894d0f2e24446ba40d9813e1aa432e80d91ade2fd421c82cd190d060e53386a90cba053c35740d98d52197406c86a90cba299c91386a90cba060c21b8c3883074b8c35481830cba12a421b8c468307027c354865d14ce1abc89f922704d210dc13f80e9167a30e40ba88ad0dc2121a06cc43718c503061c3880d005e16942fd81bb04760fbc0cc409f8d5220bc04f875329d21b9c82494792301027e06c87c525ba1aa432e92e30d5e03641d280c10f8a299c26186510176027c2b892df06e62d9c1368175115a461c8c289df0a0e3a0a0a7c8ad04fe44fa06cd2e314ce1aa432e8651105e1f3c39787570e9a0364261814f064215920a7c6a9105e1f3c32e92e30d5e0e1c00f81830d5220bc1ac86a90cba09a206ccd3b1d5e3a0c61c8e911d3a3ad40a780d8813f26dc6468d3b1d5e3a0c61c8ccb0176027a1b9c019004e27d456f8a4d15d605e40a789de839307241b8c5cb1ce908a61148d6e86ab206c0ee80a9082d0a7e1aa829e86d30da427984ef20ad0da6829850924550d56278850b20a5098e1318c8686970e7c13b80f484d309a49ce404b9036012c58c41f583ea37b21a1c80507ba2384993429587420b3414a433389e6462a196cd3d085237c214fcdb720b501e614f83e2806f00dc03c432b86be48ca193c221043a04b4b7c4325905e442a18fc7970e9a39e41d287cc853b0a7419983432d710c16a50834b236d0c0615a800319fd0b1e4ba8973125a4af416342f9847a08fc80042f3977e2dac2238b88809b013428584fd21310b663af85d285a30b442bd857d19c50b464af8cd28083010425d86ec859f010c10442bb83ba4b0a159c5a52a4618042b58692852f064c273828c802330c40088c58852b2a0c08442498492423c68a428f8b522b8209ec3c3027909e632a8525051d09ce590854c84d31b1c92b426399ba053c5ee425d88860084252851121f906163bb81848493109c2148d2884630d7c5664077891601da116c249145908a66bc87311ae908264c28d15086e304a101c203190e10ac68a4203886a0c7a0ffc6c910fd07f6738842f1af107ae7458efb1a323ae20f3c7770a42149405f404b80961854a1841e5865e029209ec5a7027906c604b809306a9060e08780bc82cf12b42558e408057006401541118fde267a083c4c91ac64f1a057c06f0eee539c0378107015e1b345028167017204420b3c2690042147c3ea871702530cb4ad5411b8172198c57e821d025a39d422141118eee198c97885512a22))) (q (ReplayFast.packedGroup 6 0x23404880032e5a293a048c0031439023609e8801085229442148167027a1ffc10287fd2e5a2a42045c16712ea06440ab821f011a000c04581db02d604f405480e703c9022e0b5920d027a02a4112877303ba245490596110fc21f7c045809108522a4417d8a74812304f452782fb145d022e048808b2a9d02364ba8003032a1fdc4ba892d00060234048877329ce07ec112971302b229ec548956907a507ee09e80a9147a10dc4f54195925a0234048819504ae10a40fd4257925a29dc2148194843f04f440d8a89085210820abc15712e905664ba84290316245c496808d0122293cab48159146d055e001821f02ae000c4ff8435143d087e001920b0f06000c496808d0122539c6588195085229dc0fdd51f14f50656046809103f506464ba892d02ce04f4046809103e202a410f83351376000c0c8920b032a539c658842903f5087e10f800313f210a44ff421f886a000c4a541fb9466547c51b41f187fa059a0f2c9ff08520fe44fc41958fea09a4b0f8a750afe0f4a0c8c00302d504f609e8003137e288c0c6c427143d05ae54084291479059e53684290006288a09ec411151a1044214813c82b3584421689d282af10a421589f8827b000c525410da3ba017a05bc06f01d61fdc330955f01521f6c05b80e700de03ac33087f7015e043465e8b0705a104360378b6901d702bc07582ef2ade1b3459c8741081103ae3668b3901d6181c26e40eb81d602bc05b842f016503ae05780a910365164075810d1c8215ec718410d815e02a40868e2f0e82059c2a0410d8d9a2dc42af40eb8152206ca2c80af19ea0bbc71a87410a8102ce0018d3e814b000c83040558cae02cc02a80a481cf0efc00186d4813330041a54097abfa363a038c3e30315017e04b809901ca039c4ae405b8922578a02cd3cb06b1014e0548560805b12041b240238802014c01683c30ef2000c01194e702e1014e011877900b6014c02c865f0aa101662018003004601640b582ce80471de487580710ef200b43f6859b00be008c96f87690ae256445b4801f000620641c384e501d624ac7f285830f2501c602f82cb00e1031e3b588d10edd01c602f859b0006008c0168b6900860434104405f8ef2539c01683c107861de402f8ce5006601c4248810d0ce61b14ac8800300860ff41438ad10102031a086c8190b36186c44640c78ef2010c063829f06d2209c10440c7a67e07ec0434071805a0f041e1877900be339401986c5055656442cd8a9b05b25c5c0ab861b00e21de4021860307820f0c67280330fda031c24c84e10bce137c3b4810d0f3207aa086c7790ed21e1c02181b115a20e741d28359267e02f408783fd010239fc20f810d0956389a086cf091dea063477840c787ca445a038c04315a21f441e181f30782339401987ed1032177c2f195230eca031c465808700e1031e40c83e1108901c615988cb047e363c05e82971679017e01687ed07820f0c02f807100060ff458240718ef2166c3309717043e2c841a3876e80bf00b41e183c10fda20642cd87f7012a00cc02f8245032e263412f849100e1017e01683c30ef20792016c02d018e28ec15188190e1e198432981f1027a0b2c36486cb032200ca016c02d018e0a8c3bc88190b361fdc672805f15f604f4086859b00e32a6cb8b81f080bf00b430d815907fa031cac88a3b05461de42cd8023032a5c5c1c0805f267e442a02fc04315a202043bc86c900be095c0ad807084af010c3bc8763068a1f2c0f541958fee04362e3955e805b031cac88a3b0d921b2c3bc88190b361fdcae59525292e00b40ca825719ca010c0198057021a100c0f54257969206461879474805b00b451d41599476064430e802c818f20640018a3b0d961b2412b80c70ef2056421d8033061e339221dc16b1609056640c800314761b2c36482570742031e2cd87f728ea056457d816b018d095e51d8195005a1fdc2e4955e818f1de4a3a80c70b22225c0b840818102095a21cc68711f258a2212c003082f0a645824377882e204459983770f5e1d6a0ccc42508765c0ca488198886710e421944258b36584c21285fc819f130c2648057019d019e0339708884b04d42124199833259aa212c5a7005e006c21295248877166c99d95248873031c0ba84e52cf2166c6cd41998036007cb2a819888670d240ba4425915e1b6c3c844218006101a1c6c38d179214f45e043758f4603d442283750f950d262cd834885f30be4b7b441fa34641440cf9162883b1dfc3ab9212882f038407387ad06ed0dbe001836f05d90ef6001841685db2dfc00182ed077a2dea20dc1dd103d0bb65bf8003016a10d44f482ed052a2d0a209c42916f5103605a842916f9102e20587852349102e21784111689027e353809e8813182c2a041ff92a21c02016c6c303fd0076016801c880f00f46bc425f902a097a1a6c721069905ce3f2817287f709a425e41f1920207c2018c773006101ee166807b02110fc61f88e37080a1bea1f8c00314250fbe3a980e887c710a41e9418ba3ae00a41f78d6707e202a46b083e3059a062a1f1c3ef23ae359c1f880a907c635821f8c3fd23ad0fbe20891d687c701ec014435181e614b2194c6bf06a220bc19490f087030e0414343d387de38641e980031a1a10dc60683e31baa0a5401443d3800634341e983ef1c32000c70983fd07e1) (q (ReplayFast.packedGroup 6 0x15d47eb811f2a7e0fa47dc836b046e0f6c1674031875a027418187f3063a03ac06881b1027a03f4a3980311e3600ec086811d16ce047e2b889e6823b1f743f180f1032e0fdc7af883f03463dca086c7e30fc23e644d484f9020a07bc7cd856d16ce05444c64031875a027418187f3063a03ac06881b1027a03f4a3983af0dea1bcc018819707d22d9c2ba810d007604747da8fc906d608dc165411d8bce3db2086cf250ae23cba018c7f301d606c437986f5060602741d683af063a0344a3987dd0fc60fdc0188fcd0f3e2732018c3a5006103f63ee87e301f651cc1878f191f021bd43798f8b1f2615c45b381971eba0fdc0d1823d1ee103ee1878f9081d70eb404e947303ba0c744f380d39e5a03ac025409d875a0c7420083a50fe61fe406983af013a4972075c0fd07b502764f387870fea1f7c3f987f7013a036c4f880eb00960e2407d83db1e5a03f6a3c84ff1f8103ee02583670e764b046e184471cc5034e18e87f700b203441d785f50fee01644f3882b105a1fd43ee87f30fc20dd416b94790096099405d8f230a163f02068c3a50fea1fcc3fc808901f622e47c84099905633940e740958c120972047c2d501a101b60708429045d012e04784110006012c3bc835a8097023c04c804b0cba06940368eef077e0fc2047c0031601012e0018b01034a01b404c80fd034a047c08e8833021a023c0fa8003013201b4054827102ae025493d804a812b25d4496892300da1cf408f81a501320254214822b1bc6034c1888de4812b01b439e811f034a000c08e87fd0132062c6978d3715da1b0c6968185062234c2047c33500060474419809900da0fbc1f880a903ba055c04a8975011e10a40c58d2f0abe34b208fc1a516d2026208ec11d0d9a0684001832c823b000c495806d00060d6c07ec26d07e10386112818a8133000c49540958cc601b40ab81dd00061dcc98c92d501c202e404a83a90c7a0ffc38a969f08fa0262070cccd197e330c17d8185198102561cc8128811f08ac682406b862e0c1a02cc06b00b10156217805480d701ac136808f012a03ac00480df800616c2064c0030125025604a826d00d50256035808f0012000c06480948163182c16c4095a0c21c2c0588094819301ac047800900062b64056c0710b620774830855f012502560ee90610b621f4c2a084a50886024e162842f198d023e04980590cba002440d808f0779024e02c806b0006024c32e95772c19024e23080d701be0baa035c0090155016600481a680ab10c463c400980b201ec02c800300120a645c94009800600245c9400d823a0aaa004c05500b2042400488110fea000c03584590eea1af400681e3162101ae02c810910222114a0c826704ee05a202cc05908ba5c9a02cc3fd015203f404a805900aa1de40568093090601ac1cb87ad019221140b98848815b01641fe827711b6047c4c9409587fa016404a8277236651d41bb409580b2024c05680e100b20ddc049c0950126561c10e40ad80b201541cb8ab3015a046418a8328819f43a406741d9807a05b62c1818a80f302a40ec405980060ff402940558d0e000cae180a900f20cac17f816d17fa09dc06e959d0ef20e5c056805900a905b617f959d15662ccc42487e702da047a17fc52905fe0fd2195d5c3015201e40ec415b815203f60018bfc80f30cac3fa8adb10d2106422e80fd00f2195414c86b30d76213a03cc079021103f640896cf2b0610e4a8286f701f901e640887f50006078c3b087650eea1e9c07e815b00f258a2195c7f500062b6c43484230d0e23e419581090ec201e407e432b8532213217bc32b075a0bda195c75109990bde44480aa8577055c6f542718f121cc435a83d502ae09c488783ab25560aec4bd832b12a64eb456085570216097a16bc6910f665c9a164c77b29ce077a162c2c91a0d055e0ab82c5144e0774986800300462b0a162c15700460b14014c00300510b160ee88230c22055c01181a580060d6a0abc1dd1046055c1fe800305ad055e0d2867d00060774411860302ae0b1216cc61105dd06960ee8823261a10040d240838fbe1fd42bc40678106019a168c08310a9003e041800e8027020c00942cf810614d2165c08313650b0e04185e08567020cb0a42ab81062142151c083161d0a7e0418858852f020caf6425f8106299212bc083110d09160419348845f28341e9422b9bc209f46f14225a86a589a10fc9a11ce5081e12182452001030630f867d01824fc2102c00323c10596707800302c906560ca820683f7356c2148e0a83e3000c67040df81be038443141e5829a0f2a0cac4350455064616182f7065e581a0c6c18d067a0d047d1418d9f060cec7c2416baa9605d20b3c22f07a2521a09ac1c107d24ed4a3981350bb905660e0968682af1974a6d413d86620bb2048c33106dd02361668b92811715148788221025a0dc2041c08b00060634041408b885e020e046809102ce04f40f880a901062c4c3b9808b11e20812045c091027a059c0f880a901062c4c52f88010116207c39d81a08107059c046809103e204f4054808b261a020c102873b07e10236046813d02ce02441df8b0a8123000c0468091148e04f403d89a28123238c0b3408d827a022c046841b103e1d0c59c813d0116023440f87430e6e08140018a29002e26c2046c13d02ce20043fe87ff040a) (ReplayFast.packedGroup 6 0x12444d28d631ea200dc2f3819f1ec100ee01d82fd00ba0cd44e8830b01d601fe0028fb11f220cdc7d3405d86160bf4002805d020a00ec415807f08de0ff495a835301123ec47c88fa70526231a03fc30b05fa001402e810500761fd43f987f710561fe405f92b507ce10041f580d104520264044827b071a0d6406987bf00fe39c47a58f8708ea0de41088f7081a700143fb8f511ec20de410881a31ee901fe384886f11aa1efc03f40d1800a018c7d88fb91ed208cc16180d31fb102fe18582fd000a0174082803b10560d4c0448fb11f223e9c06990811fb102263fa87f30132251203fc42f0725009e3fa87f30ff2009c733405d85fa00ec1858f2d01321fcc3fa80051e3e1efc7828b1f0ff208a4085882b1e320224b0082b506b20d4c4de92b51e4e0f9c1f585551e423c4c1b08233048900ee05f805d00fe0344389871f1fb200ec17e8f9080771ef41b187f50fee00ec27f8fc10986269429788fb1e8900ee01d87bd06c60cfcb1140d180ba0c2c068407f80ba01fa068c3db009502fe02e80051f623c7c3898fab014f13cc025405d800a01740518f1e80bb0174051c50b009501763fa87f70f7e012c27e84f11e463c9426189a5289a1c7c2978f0f00ba3cbc78c836311f502663ef87f7105601640ee814f1301022678c86d11e450206002818d1e7e3ce419b8f3c80ff0c2c796404d800a3eac7da8f7727aa3d02018c04b0fee02c497a4027856a34a200cc04b105a1fd43fb882b1e5a139c7e084c3285209840288272800b00641fe8303000a1f7c3ee808100320a0400c840f0032009c018826f01460c7418d8019000a1f7c3ee8f2d0e523e7c7bf85e708f604047b488ed1f7100c63f987f71562029a013c31b0fe61fdc0258027156218a42858f28804f0064416826f2ca100663fc8019074a27b200cc31d004e00140e78e7700620ecc08a80f725ca006441687df0fba20ac025830328e61ca40cd804d1efe3cb407d850927ae3f5443385e70396223c7b481210665013602587f9284e1fd43f9873f0e865722018c7df0fba03cc03f402780321fcc1de8005004e00644ea80310496091c3ee87e10bf60c74121823d0d320134025882d0fea1fcc18d94ef0396142c78a8f171e563c4434d81f918b647bc62b404d833620b44158f7f1ede3da4a3293030636072c4368f2d12760cca018c3950e2e0a6c2354027872a006400287f50fbe1f743f987e1063a0c0c187831b28e619c4394809909c6012c38b97270d32063c01385fb03a20934018804d144202dc3dd40318fea1fdc3f084c32852041c13c81f2804f012c00284e30fea1fdc42585df1b3e358c0ea40198032065c07880e3000a20b43ee87e30fe61fdc3f082f508025cfc41f824b0bf61ab43144019800a1f7c3ee801901ca03cc18e807e803300c4002882d0fee20ac3fc874d05ea1c9c2008b670032009c04497492c1a05e41994031800a20b43ef87dd0fee1fe4018811705ea1004141960d01ea0206271940c80631fcc3fb8401009600c40ee80810162029e314831d1fa9020641686b10d5a001417a87df0fba0202018c00505ea100441687df0fba1fcc3fb80310c521ab4040c5df281900c641686b1009600143fa87f30fee2ac40f5831d06363dec3388081020e367a002c7f50fe600c43ac8004814720b4ba9969880ef1fd43fb898701ce2d2a002c0310fea1fcc3fc800500ee028c11483a1086a2512051c077000a20b43fa87f30fee20ac3fc847b09023ee47bf83a107fa03ec181831b081e0b1c7cf8f2d027a0f640d48f69066604acb43816a80ef00c4051810d01f60c6c796803b014e4b842b8856d1f9601dc7e840a78fbe20ac002810d06063e7c3f981b11fb203443b440a380621fd43f980a327e2001c18d80d281471fcc01880050ff207f43f980050ff23de404ec5830095001601880bf021a04743ef87f700b220b43f987f9057625d44918005080e3b9c13e8ecd00960c641538ef2800b00c405f810d0fee016415d897b10be25d43ef882b2d1a001408e809d1e8a028c34a83031f3e0e148b780fd014e1fe405f811d1a22109c1df8d24814f03fc2ad836d086a10dc13e80a710ee21cc43d93ad11ea24843ca858b0ffa581480a40fd8fee1fe470040a38fee1fe470080b702ae25d43f987f700b220b43ef882b0ff2028c2038f0d1dee09f40c28ecd06323bca051c0b702ae25ec42f87f706063e7c1c287f922de0db407e80a31556181c1ff8e5a81fb02dc0ab897507aa56dc07e411d817e1fd43fc8bd11ad5043601880eb8fea1fcc00340bf80620f343ef87f700b200c4415968d000a02fc3b280eb1fb103f607d831b24663cb49b8803b10ce2db205fc7f50fee016401880fd0ffe1f7c41583850fba1f8405f839d1fa21da42a987870ae227347e585f70916180c086881d11fe25d44bd890b1246217c28d82b9024a1f0207ec7df0fee0164018882b2d1a00143ee87e10e6603f47ec87b515e215c42b68553139a3f2c2fb8fd10916043447f890b0a2e14cc7a2809d868a0272086cfcb2d861bc41ed8fc100a206fca5940fd8fbe20ac3c387690e6603ae1818f9f01a31bf45088fca813b1f7c41583bf161900c618d83030fba1f8c3f9809d075a0c7407580d1036204f407e947300623e7c796803b021a03c40cb8f6907ee068c41f8f7e821b3cb43f08b670aa6)))) (q (q (ReplayFast.packedGroup 6 0x22f4459815280ff00147a28fb11f223e7c09b8f6880ef004c00287dd0fc60f540ee86ab07ed005600a8603138e180c00a8013009a0c540e680050fba20ac3f080772ea617dc1ac83530ae20df440340698fea1fdc3fc835505c90056009804d02261e1c00287f50fe620ac332823f002a25dc39787cf0306001a00ac0051056004c0268315022608fc00a8353039a1fdc02c87f50ff201a4615835501120c8403f408980b22d3c3078cde80d300144158013009a0c54089823f002a0d4c0e687f700b21fd43fc80691f5e3e347d28337064233a41aa8fd480d30134352806880c32d3c66f814d1911015e0028fb71f5e11d47bd404d80ae013433287f700b21e1c3fa804b007e022403087430e820d9c3cb8f068113015c01f804d0cca1fdc02c8787002625dc04481d306423f52044c013105a1fdc3fc82750289015e009882d1056012c02b81d3038e3d64305806306420cca031c7f50fee1d0c3a0873b1dc21e5c76f40578096004c002882d0fee20ac3fc933f062a09d41b9807d1ea200047a5832106120ccc7a6874306be23ea026c063009a1fdc009882d0fba1fe43f0806900ae09d203ec0130fee1fe40e3817480c701343fb80130fea1f743f0804b016201a40318fbd00a251342fb406980261fcc3fb81d30c51018e3fb87f50ff22c9417784ad09a9015e0de85fa809b20b4356403780261fd43fb91b0805f13ec025402b89de012a009c01300961424009804b006e001441586890f9613bc27d8f2502663c8a009c02b1e520134792804b0026139c79140138fea1fdc261802b1e5201347928069000a3c7c01b882b005e018c02b89bd0f96132403e831701323c9c2aa80051e3e1f7c415801302821dba009c013006e1edc002882b066a329c1a9824504460052031c02f00561fd43fb84c30a5e001478f80370f6e3c3c0318f2f06c623ec18b8f1880c73c3c3fa87f7098614bc0028f1f006e1edc416882b0a9a124c8748f1911f60d743b28f1c805f20ac00287cf006d00ae00980050fea1fdc0158047009a3ebc7de84c3134a12442f8852f1e86358c8748f671eb200bc7c6404d8bbe004a023c4ff009500ae025802b09fe012c3fa87f709860222015c04b005613fc044804a8057029c7e380051f56040c3fb87f5105620b40158013006e1fcc34487cb008e18a42f1819b1eca01342a68fc50aaa0c2c7cc889105463ed4113879f021e3dda026c7f7006e001441587cb0d12012c00987f5092626f46b190e91e824be47ab85b31eee04640264047806e001441587cb0fee1fd4416802b0096004c3528f77008e3f1424989bd1ac643a408c8f411eae16cc026c79f04020132023c695006e00144158fab02061fd43fb852f0f6e14442aa92ed08aa247424289e0805f0d040d64013802600bc78980471e52179c79280631e46019e273804a80c7011c0098f29005e3c4c0e08f2b0ab201f401b87b7105a1fd43f987f70c52130ca1486950d5a14bc9da858f12ae3c8448d8f1b046e019a009c02f008e00dc002882b0f961a243db87f50fba1fcc3fb87e100c6041405c80c5009613cc27f80bf098650a4099852f0bee3f247d58629276a156434a8fb50026163a062c04b000a00dc344882b0f9600bc05c80470fba1f8427f80bf026607042fb40bf9f7a179c04440b9939a012c09984ff1ec5004e48d8361002502267dd84f31e4500be01b80050d121d340be87b7139a284401780b9011208d479580c51f9d02e601b87b7000a3c7c0628fac81131fdc415882d000a00dc344874d02fa273450887cb0266151c3fa87f3005e02ec02c8387090a012c03287b709fe3cac793807d0a62022404cc35f06163c6a044c559048a095c14f89130a2a039c3338eca805f001401b882b0f961a240be89cd070e007c01781331e463ea47df8559046a0224151830b1f2d02263fb87f90336067c0bb8f54808f1f743f08603008e05f42fd407d800a04140858f1e808f20b430186a90fe61fdc01d8f13007e3c440db8ab0807714240254037809600dc01d80050fea1fcc0238f1b00fa3c8c04483231e321d6414886ef115234e44628f0f120e26944de8f25154e3c9a044c7f50fee011c03e8f2321d2124479284f1062501f602384fd1e5a0c5c02384e71e4a13f479687f50fe61d643868f2f0ab61bbc27d8f29006e042c01d8f1b0fee3c642f382b31e2608d41138f2b1e2e1a9497c4047806e00ec3fa87f709fe13cc28580471f3e3e5c7cc84c3134a2304099852f1e763e047d083630f7a23ea023c07d062e011a03ec03706be142427f803b000a1fd43f987f706461d6403e85b31f123e3424889a50266177c2f38d631e723e4c7c78f5d1e96156c11a80f880fb1bbc1af84f30a1213fc0828f47117a4eb49b8935110ea219c9eb807d04a23ef438685e71f86177c7b1855b052e3efa03ec19b0fea1fdc3fc84c328520a24297859900fa3d5c7a08fc7033e26f47b28fc50bc64ed42aa8fc904be3ed203ec19b0fee1fe43fa8289134a00047a185e7033e3cca01bc03b000a1fd43f987f71e3e3e54082803710ce4dc402584ff09e6142c7d48fab1f62230409987591f0a3df4b7f405d8fea1fcc3fb89cb1dc500de00287f50fee1fe40c38fa9006e53c433d807d27b23e1479f803903363d440b391e502ea02e42654037800a061c7d487f50fee14242798faf1f56) (q (ReplayFast.packedGroup 6 0x298202bc00129b9015600094de80a70004b23405180024812027c0010549013600082a080930004418404580021fc2020c63327821a7a01fc0010fd6044201bc0090036000c00c881b009600dc0a482cd073d00de004801b055e000c00c8037059a270c02c803f0ffa20045ce403f8852206c0f282ec806f006c00c82cd006e000400c87750006005c40d8407009615f4070961f036500de00c814b0006206c00b8407002b05b402540098032002400d80030119002699280190eea00dc00d8003103600fc0208009008a1b849c884b91db61984594815d028607a400a40458032006c18b86248083206c1de403f84da006201bc019055a0c5c00dc037000e00640848307094a1af41dc801b04d205fc001804b1386182c4308180806f006435e83b900b224fc084801b04d2005c29280491b020aa42d1800103121c140f3401b80960064001801b0212052c2c18fe4803705bc00bc0190d7a0e9c00c8753003224fc00d8019006e005c025829d0162000cb94878700b2511c31284a5053a5564410800712ea25cc49192bd00b204941778a1526f100de00c86bd002e1dec084803701b20f2201bc23b0031005e00c8753006e005c1668040806f0b2400c401b8eea1af43cb81612c2d0066001803f0032006c0258037000202dc0379621175e200405780551a3a1d04675403f803602bc00c8037007e4b3c027801a807f012c00d803700de02dc32e8001085e2c1c2be815e806f206c00d806f006e02dc01f95a900320ef201fc04b0036006405284ad0c1602dc01b80d7007e1d0440d80af09862bb472683bd01ae18842328d7f250100fe3fe88011b4100de025801b0e820064003803700b2029430582a7125225f4add8abd1b4100de00d806f0032206c01b8163077900de00d9591016d00d65b49268804f00049c080448037037c00cc40501522ff42028053003600d4054840f23da009c21483d3265a25cc95e804b003232ba01ac0012c4201e2018c0012c41009e00480a90c6d006e00080a9080a012c67e8801003635b4013917b12ea248c0ad877903b2103cb1082bd12e202d45f78d4f126a001a013c6170c22182c05a818b09a2353a00dc4050152175c025840501520eb467e805300362da41fd8d44803700043bf840f2c2202d40038617257625d44918b69099e353a00cc00107521dfc16d9611000f001c00c81f0800f10440034019885e0812003c019000e000c8f08d1e8033001c8e940158d7a1dd40638085236e0d4418240078006001c0fd83bf02c9001e0b28007052a000c0ca40138afa012a007c4ad009500363a1804a800f000c003842917d5001e60584371a1500160018d708003000400987df0fba0014007801a800b0004002882b0f96012c00687f50fe60054973800709de3f2a006c00100260014415803100260c840068001002601cc3fa87f3004e06fc99f85e725ce001c7e583150031009e00080130fea1f7c3ee87f3004d003600080130fea1f7c3ee87f3001a00d400780279faa009c003403580020014bac403186421f22006c031006a0004973800510561f24009882d0fea1fcc3fb87f90096001c7ec8f691f623f2c1b1855b09ce3f04a14943f03923dfc199819d001900d60188001000a20ac3e5801580020052018c5df00260c8400080130fbe1f744e6801b8036009e1848724803700dc0258001000a20ac3e5882d0fea1fcc3fb800714223f647d88fc10a8e1ef4171401580261f743f9830d0105003e19080128003004c416882b009600540e981c7064200047ac833309ea14047ab80371ea9000600a8013004e20ac0028001081e10041848353066a071c0de81d30336006c00787f30ff200fc7bd8faf1ece3e742c68fb7266a527c89f4027862a004a000c013002a071c0e9801b0096003c00287f50fe60c840008027007e3f543448cee804f20b47a58f590d6200c2000c01b002600540e3882d000222ec10d840f0802003c00280351e963d447a48027066e11d47a793351ea500d600d8013002a071c41680011176086c207840103a6003c4e78027007e00147d78057066e4cd47d24001802600540e381bd03a6006c007882d044200d40408001009a00fc7c6404d802600540e3801b105a0884007805d03a606f401a87f30ff20ad4200840f17ea34a479a9335007e015a000c0051e963d441a08000806b012c00987f50fba1fcc3fb87f90fc2339c66e8263095a3d54028944d0bf9005600d804b001e004c002882d0fea1fcc3fb882b0ff20c5499f827506b222b403e828b1e963d441a083210612005419980cb19dd006e025800f002601cc002882d0fea1f7c3f987f710561fe408981cd062a070c043855d267e01441908359002a0f5c456808110ba1d9411c85cf0a9e036c0c18e8d000e00647dd4015905600141ac882d0fea1fcc1998f4b1ea23d5400086d10682339a007c013000a20b43fb882b0ff20164026824f039a0c54007801503864cfc19083591e8a3ec47c883330682018200ac7f700b2004c03987f50ff207741aa80691dca2f1c6b88dc7029a06d444e93b8801f1e1c00a92c1087a004c0268315039a044c02581c3010e4cfc00d803500a20c84184807728e606e4054807f0e861cec031800f09fa3e22007c00501123ea47b08f511f2a129c007408986c202247cb8f3b095223ea044c2911152) (ReplayFast.packedGroup 6 0x64c146807f11ce455a023c00f1a0500de3aa8004803b098400e40318062028c042808f214d00c601890af00ce42e201ac035006e028c0428098806f028c04290ac806b025c0238b148063011c0539298804f1d3c0024017862a0c92002c023000601c401383c700de015c2148017000a00c401b401780ae10a401a8017078e103c0504057878e01c201bc3d30afe00da013c00300ad008e001802300e22da40378023882a008c091874f013d008e1e7880d0c36008c20a8349010e009c02d4087882a000c406861b00464f3447e8432804f166c30d865f0c620d5c1c58023101a10541a480032c060f3c20880ab0bf62644a33817101c603bc06e80f116d22ba41d9808725b6009c178874f064502ae30d83570046203420a834921f659e204fc61b15ce549409183cf101a0664011c0030806008c038409b80d6020202cc0590745025e8638db9208d024e051808f056d001600180048097143c025408f89e2012a042c4fd009501fe275804a80fb1834025407b8c0a012a03bc62b2679001e324800680eb193c003406b8cae001a034c5a3000d019606082f8800b001403d405f80ca0b4202cc6cd0561015e02b8005080d015e02f805900ae01ba02fc0af0029015e018857f031500fe3328667007d010e0018042809f013c055801b883a006a000c00109c9013e208801a80870184264403d8eae006a010c04f02f5007e00095fc8037000c00240198d0e001a002c077000a01c200bc00300ed001600280af000a0ea43bf80172da6027c0244017802e03741d4877f0f960e0c06a9352802f0ea43bf87cb07de0064261806b01d20014018840523ba026c06d8247081e0c8409e805f02ea2674804400580320ea41f7846f0efe103c09e8629156200140fb805d009201ac261801700ae085c107933f240d005e1d49275009611bc19a863d224e0c5417e90ab24aa01d41184005880a103c00c8ab10c52012c1d483ef0efe017c0ba8049000a46142618543019e124431e831505b90016202804b000a12b401e8437002d00660118cab081e006429d804b23ba0ea43bf813d08fa006c1bd81470c7a4cfc074874d0f9601a407687990f364d04a698989017a06bc00f80968037051c34b40198a765b4c00c840f050a5b4c2078147261606ea00cd6d304d604f411f824f0a76076c003804b004201f400c88ef0035006621680188037184c021842d0035010e3338aba8043101402184370041001600280b080fb001473e407b800a0b7a03bc005049101c6002820280df0014104406b800a02ea02fc005115901660028d488087001468a403d800a355201bc0051bf500d60028a8e80430014609401b800a31ba00cc00517fd005e0028c5080131cd40254005800a0022006d54d000d0016002826d00de02aa002c06f0032001400180348013077c002800900460016006807b00ee017c006807b000a10bc2148019081e375a006c017001a00142079246802f00841ea8036801b00f40108801000a0f5400d82af03ca10a4006881b00860bb4207842f086a000c6908cad002e15fca13404380422004410800507aa00340218059006e01ac207933080d700dc35e877512e64af400d82d30582000c0358007030a103c690406b9db60a3a010c00515c60902006c04304b2008414e8003001a285a010c04304b21dd4035839b000a4c344ba8437086a248c03f814b17aa0084003406b80b2000c5614043800a00643d04005800a010c00180190ac1010e03d800503bd010603586248043133c025400580420964002403d8c16012a010c0430006005401e400580b2000c021803d003209fc0028a3f00e2062c0f086630082008400340418c0e4cb44be894312ea24b4491804080ef006406f4071800600640188bfc8087010c037c40f00bf0ff401b40438006016400c805f0086343a02fc0030032109c691826d085631d2020c8f70cce165409f80408087206c042403f85d2001a00cc01901722da40378019004602e200cc03f0d9a006201fc1dd00fa00fc0218b1b08020dba021c043017e0322021c07d00ee02fc01f81dd02ae25d402c80711bf237f402182af0ffa4054025404382ae25d405f80b900860fe402f407181721de44a4855f041a0f4c15783b1009100fe03e815712ea25240ee80bf017200fc047855f041a0abc1fc8043006201c2047c07700fa000c0ab8975017e02e440d8429085a2f9c203805f806201c4adc804a807f00fc213805900fa077405f8e4d163610045c8403f80fa077401f8b1b08020e4201fc05900ee02e43bc805f017e109c05c8e4904e2391c60c8093102e1b0c1dd808f008a064401f407d80fa02fc6f98429016501f603b8003140202e403e80310afe0bba03ec0031fc501de00183fd014a02b40ee815712ea252403e82af07fa02fc05c820d00ee2192056c3fd017e02b203ec3fd02ae25d4491804b00fa001c15380a480fb02e405f807d008502b636680ac817f000c0f68b0500ba02e203cc66300f102e61df80aa816f12a402540b19c4210a4058407d8efe01f2058c0031add02be3c2865b009102a60e396f8813340f431790a8811b1594025408984a6012a041c57b00950006000834e81030004aaf407f800225c203ec0012c2101e6000945c80ef00040aa407380020d32034c001160d018e0008a7c80c30004b80405d8002))) (q (ReplayFast.packedGroup 6 0xf403f800b002e01f403d800d002a02f4002c07f000a5cba00ac01700fa1cbc008807f08260024401800f0d6a28b44a3802b03fd003603f840c80170054013800d004600640058833002a01fc0378011007a02d4042807d1a9e354c017822c803303dc005883300de021400a830b015a031c9278317247e0a4418e926f06be0c8484f802701b60cd451c88b126e20b9c004928f003e00ea005c00b03160014076400b802a00f4005401581ee006c0004011822a00dc000c07f0122000c0118011022e0002008c0e90021002e04e800a80230054005c75d01710006074800100160044001806f0109005e01180668023008c0cd806f00020044043800b0006062c06080170236027480140178016000c07040118016000c00880c100ba0382008c0230316066c0ba80bf22c2096c12a80ca801b476405d400b885e002c07480010132027404b400b81d20f1c07b8023085e019c1f18429078e03f407c809b012a0232000c07f000603f4011800101ca01bc06a800b00221284021800d0532008c03780d500863bbc001833929a9003601180e5002e178c2ef806f01aa000400580110942010c001882f0cc60ce4b598315059a00340524017804600040058011094201bc06a8043003a006400b866326260154a498025222d006600280030b4a169c09880ff0065005e06a80010016039400894690006086c0118e7523ca01c4afe911a8023008c00288e9005a0194003800101ca01bc00180d501de01842ec8021064643a408594a880170004008800b04160124089858700ed0046089806f01aa0064077400b81ca0004001800b0046044c000931300ed002e331808b009100060728003002e019499f80390002002c10c80fc8017008c00180d5015200d437b911a800300e400b8315267e0c6c032800121e20d64001800b000a00a2005c09d11b10006011800101ca00142ec80510bbe00e400b8315267e0c6c032800302ea015c02080110a92034c3b380cd001500e600080e5002e01bc00180d503ae056401c87eb0dee180401f812d008a247c07b40458046039400c8665267e01943018003008a1654319892f124a16dc2da80b7001e0714518404580460c5499f80650006270c7f18325064d00fe08e80188073044c06a8045016601dc034400181ca005c1848315267e0c6c06a87ef0fda1ba40008729019a00d401c803f0032012c4c98765001602cc08e400b862a4cfc18d80650006015c10c808900165c3a025c0e50fde1fb4000803f002e00d418d933f062a01bc00180cd00ca038c10c8b92807f0354aa2810f0c0100e60028017267e1524001806c806b008c00180d500a602a200bc0e50062176c2ef8017006a034c5084035806a01d200bc06f01aa044c077400181ca1c74037800301aa034c000401381060344009809e801b003404988928013005c00487890f0e01bc00180af01e22e02004c003002e00243c480b90ee61e1c01e87c6802f1e1c3c4800301ee03c43be4009878e1e2407c803d085e1e24419878700120134088400980121bf437982e1002e018c46f89091316200c1db83df02fa4c9c33282350046019c06c803f0b26016c09385970bf6253c3018929001e012cb1585bd0072017a01fc6b5100600fc26c406380121bcc00b894900b7591401fc023023100262178017076e1e2440188330f0e0024011806701d20134088809f07ba0d0c01f88df04fa033a026c3c701e203da00bc4350f121e1c2178017018a03c40554017822a03cc0504007804e001a006c00d011e028c805400da026029c8c7400781ba074400380df017d001e06e80df00f203740e8831f0d86039c086805b01ae008c26180d3000e1c8c8b483090061001e06e81d1063e1b0c086806f0006016c06b85db0bbe018c00b806b001a001c04083c500e608e407a804d01d60c8a00bc0230986000c15f80f70102082c10a80170069034e4b385df15a9029605a8cdb0149016e00180230eea016c08240a5886a0292046c57f01a500c604680ad006104760898076816f016400780b713b504660078066822f05340334083813a020c06740bd885e02f2043d341010d02ce09d8139008900ee08b803b0056426a042c085114602ca08bd09f014e4a22008c0110106027462240dd81ae037200ec03705820072060c00301ed0016060800480b7016c20b411585ee0012089c2070009044602d821e821f016c09a410d80b64172032c05b00ca0012085c05b0849030e02d80c28213102c002410788fe0012082c3b50009040e02d81aa8203016c17940ff80b658da07ec05b160903ee02d85b081f3016c38540f780b627b207ac05b25c903ce444800481e30fb400240ef80b6084a076c05b155903ae02d96f681d34b7400240e780b6590a072ca5b0009038e02d8a5481bf187c00240dd9052001206dc82500090366406800481af202c00240d590120012069c05b1b9d034602d8e44819f016c72440cb80b62f8a064c05b1849031e02d8464818b016c73240bf80b60a1a05ec05b172102ee02d8d248173016c69340b380b634aa058c05b1cd502be02d8d9c815b209c00240ab80b632ca052c05b1689028602d8cb6813f016c72e409980b639ca04bc05b1cc1021e02d94f4810b016c455962c80ff1054002407186e20dfc097830080df100c0024067814a016e208800480af) (q (ReplayFast.packedGroup 3 0x4c00d80f6800b00140278000800b001401e800b001210bc21a84370142017406440098016001401e80110a32008c0048005002a00f4397800b0d6a006403383f3019d0026002803d0019001600a8317063a0c8401e80ad0dde00144198009002e003c011801100fe130c02c927521564914950973310ce4ebca9a9265071e15c4018400f803e005c002801100160074419806f00fe003c21a822d02120274080401f8046005c03f8102802f005c00880150016053402380fa803b002c3d0805d0ac1001600a800b000a004407d4019885e002a002c02300ce003c516894f125258ac00c809d0009006603f80bc802b) (ReplayFast.packedGroup 1 0x1800b085e03f40028007000203dc011807f0235000600487b70002009c002c005018500260028009020e000401380b08013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40170 : (runProg 6 (evenMask 217) (s40170,get4 s40170 0) p40170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3022 57),Z6734,(R u1 Z4 1)⟩,⟨Z663,(R Z4200 u93 93),Z7367,Z663⟩,⟨(R u92 (R u84 Z1428 84) 92),Z4965,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u107 Z2241 107),(R Z5546 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z166 u20 20),Z3385,Z6818,(R Z166 u20 20)⟩,⟨Z804,(R Z4399 u93 93),Z7772,Z804⟩,⟨(R u92 Z1649 92),Z5202,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2435,(R Z5660 u100 100),Z2435,Z2435⟩⟩,⟨⟨(R u7 Z339 7),Z3645,Z6934,(R u7 Z339 7)⟩,⟨(R u84 Z1000 84),Z4666,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1832,Z5326,Z1832,Z1832⟩,⟨Z2634,Z5855,Z2634,Z2634⟩⟩,⟨⟨Z499,Z3866,Z7145,Z499⟩,⟨(R u71 Z1174 71),(R Z4825 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u40 Z2045 40),(R Z5421 u93 93),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u126 Z2815 126),Z6350,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3094 u28 28) u58 58) u64 64),Z6753,(R u65 Z25 65)⟩,⟨(R Z704 u94 94),(R Z4260 u93 93),Z7454,(R Z704 u94 94)⟩,⟨Z1461,Z4985,Z1461,Z1461⟩,⟨(R u107 Z2275 107),(R Z5575 u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z268,Z3445,Z6853,Z268⟩,⟨(R u65 Z847 65),Z4451,Z7814,(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5229 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,(R Z5687 u100 100),Z2481,Z2481⟩⟩,⟨⟨(R u1 Z395 1),Z3696,Z7005,(R u1 Z395 1)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4722,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1902,Z5345,Z1902,Z1902⟩,⟨Z2659,Z5994,Z2659,Z2659⟩⟩,⟨⟨Z550,Z3976,Z7189,Z550⟩,⟨(R u84 Z1219 84),Z4849,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2119 121),Z5442,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2857,Z6446,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3257,Z6773,(R u1 Z41 1)⟩,⟨(R u71 Z742 71),Z4295,Z7537,(R u71 Z742 71)⟩,⟨Z1557,Z5005,Z1557,Z1557⟩,⟨Z2334,Z5598,Z2334,Z2334⟩⟩,⟨⟨Z297,Z3503,Z6872,Z297⟩,⟨(R u84 Z894 84),(R Z4494 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1758,(R Z5250 u100 100),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z5715,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z443,Z3760,Z7051,Z443⟩,⟨Z1088,Z4768,Z1088,Z1088⟩,⟨Z1960,Z5365,Z1960,Z1960⟩,⟨Z2680,Z6074,Z2680,Z2680⟩⟩,⟨⟨(R u92 Z582 92),Z4022,Z7234,(R u92 Z582 92)⟩,⟨(R u121 Z1276 121),Z4889,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z5493,Z2166,Z2166⟩,⟨(R (R Z2900 u54 54) u64 64),Z6622,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z6798,Z88⟩,⟨Z783,Z4348,Z7641,Z783⟩,⟨Z1598,Z5044,Z1598,Z1598⟩,⟨(R u126 Z2393 126),Z5637,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3575,Z6898,(R u71 Z322 71)⟩,⟨Z932,Z4562,Z932,Z932⟩,⟨(R u107 Z1805 107),Z5286,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2602,Z5776,Z2602,Z2602⟩⟩,⟨⟨Z478,Z3823,Z7073,Z478⟩,⟨(R u7 Z1137 7),Z4796,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5397,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2757 117),Z6190,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z623,Z4078,Z7298,Z623⟩,⟨(R u92 Z1368 92),(R Z4938 u93 93),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u107 Z2221 107),(R (R Z5521 u93 93) u100 100),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z2952 121),Z6716,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3045 121),Z6740,(R u1 Z12 1)⟩,⟨Z680,Z4210,Z7375,Z680⟩,⟨(R u92 Z1433 92),(R Z4969 u93 93),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2255,(R Z5559 u93 93),Z2255,Z2255⟩⟩,⟨⟨Z194,Z3412,Z6823,Z194⟩,⟨Z808,(R Z4411 u93 93),Z7778,Z808⟩,⟨(R u1 Z1666 1),Z5207,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),(R Z5665 u100 100),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3653,Z6940,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4676,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u40 Z1836 40),(R Z5330 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2643,Z5862,Z2643,Z2643⟩⟩,⟨⟨(R Z517 u43 43),Z3881,Z7152,(R Z517 u43 43)⟩,⟨Z1197,Z4831,Z1197,Z1197⟩,⟨(R u40 Z2050 40),(R Z5426 u93 93),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2830,Z6370,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3118 u128 128),Z6758,(R u65 Z29 65)⟩,⟨(R u7 Z713 7),(R Z4267 u100 100),Z7464,(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z4990,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2294 u100 100),(R Z5584 u93 93),(R Z2294 u100 100),(R Z2294 u100 100)⟩⟩,⟨⟨Z284,Z3469,Z6857,Z284⟩,⟨(R u65 Z854 65),Z4459,Z7828,(R u65 Z854 65)⟩,⟨Z1723,(R Z5234 u93 93),Z1723,Z1723⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5692 u100 100),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z3713,Z7018,(R u1 Z405 1)⟩,⟨(R Z1046 u53 53),Z4734,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z5350,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2663,Z6014,Z2663,Z2663⟩⟩,⟨⟨Z557,Z3988,Z7199,Z557⟩,⟨Z1223,Z4861,Z1223,Z1223⟩,⟨(R u121 Z2126 121),(R Z5447 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2863 117),Z6502,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3261 u125 125) u128 128),Z6779,(R u1 Z45 1)⟩,⟨(R u71 Z749 71),Z4304,Z7562,(R u71 Z749 71)⟩,⟨Z1562,Z5014,Z1562,Z1562⟩,⟨(R Z2344 u125 125),Z5605,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3519,Z6884,(R u7 Z306 7)⟩,⟨(R u84 Z901 84),(R Z4506 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u100 100),(R Z5255 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5741,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z454,Z3776,Z7056,Z454⟩,⟨Z1109,Z4774,Z1109,Z1109⟩,⟨(R Z1972 u104 104),Z5371,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2694,Z6110,Z2694,Z2694⟩⟩,⟨⟨Z587,Z4038,Z7261,Z587⟩,⟨(R u30 Z1305 30),Z4895,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2175,Z5502,Z2175,Z2175⟩,⟨(R Z2926 u128 128),Z6642,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3352,Z6803,(R u7 (R u1 Z101 1) 7)⟩,⟨Z788,Z4366,Z7669,Z788⟩,⟨(R Z1603 u93 93),Z5050,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2409,Z5642,Z2409,Z2409⟩⟩,⟨⟨(R u71 Z327 71),Z3602,Z6904,(R u71 Z327 71)⟩,⟨(R Z941 u20 20),Z4582,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1820,Z5302,Z1820,Z1820⟩,⟨Z2610,Z5781,Z2610,Z2610⟩⟩,⟨⟨Z483,Z3830,Z7078,Z483⟩,⟨(R u7 Z1145 7),Z4800,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5402,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6226,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z632,Z4096,Z7305,Z632⟩,⟨(R u92 Z1373 92),Z4942,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u107 Z2225 107),(R (R Z5526 u93 93) u100 100),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2957 121),Z6720,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u107 Z3056 107) 121),Z6745,(R u1 Z16 1)⟩,⟨Z689,Z4235,Z7393,Z689⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z4976 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2259,(R Z5565 u93 93),Z2259,Z2259⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3424,Z6832,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z814 1),(R Z4419 u93 93),Z7794,(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5220,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2446 107),(R Z5670 u100 100),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 Z363 71),Z3668,Z6951,(R u71 Z363 71)⟩,⟨(R u84 Z1008 84),Z4688,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R Z5335 u93 93),Z1871,Z1871⟩,⟨Z2647,Z5958,Z2647,Z2647⟩⟩,⟨⟨(R u107 Z529 107),Z3895,Z7168,(R u107 Z529 107)⟩,⟨(R Z1207 u20 20),Z4837,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u40 Z2055 40),Z5432,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2849 u53 53),Z6394,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6763,(R u65 Z33 65)⟩,⟨(R u7 Z720 7),Z4274,Z7484,(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z4995 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5588 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z289,Z3488,Z6862,Z289⟩,⟨Z869,(R Z4472 u100 100),Z7849,Z869⟩,⟨Z1731,Z5240,Z1731,Z1731⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5697 u100 100),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3750,Z7040,(R u65 Z422 65)⟩,⟨(R u117 Z1062 117),(R Z4739 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u40 Z1925 40),(R Z5355 u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2667,Z6030,Z2667,Z2667⟩⟩,⟨⟨(R Z570 u28 28),Z3998,Z7216,(R Z570 u28 28)⟩,⟨Z1228,Z4866,Z1228,Z1228⟩,⟨Z2145,(R Z5453 u100 100),Z2145,Z2145⟩,⟨Z2868,Z6526,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z6785,(R u65 Z65 65)⟩,⟨Z765,(R Z4315 u93 93),Z7603,Z765⟩,⟨Z1572,Z5019,Z1572,Z1572⟩,⟨(R u126 Z2377 126),Z5615,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3546,Z6888,(R u7 Z314 7)⟩,⟨(R u84 Z905 84),Z4526,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1768,Z5261,Z1768,Z1768⟩,⟨Z2576,Z5750,Z2576,Z2576⟩⟩,⟨⟨Z461,Z3784,Z7061,Z461⟩,⟨(R Z1123 u94 94),(R Z4785 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1976 u104 104),Z5377,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2703,Z6126,Z2703,Z2703⟩⟩,⟨⟨(R u92 Z591 92),Z4058,Z7270,(R u92 Z591 92)⟩,⟨(R u92 Z1328 92),Z4924,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2185,(R Z5511 u93 93),Z2185,Z2185⟩,⟨(R u57 Z2939 57),Z6666,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3359,Z6809,(R u71 (R u65 Z127 65) 71)⟩,⟨Z795,(R (R Z4374 u93 93) u100 100),Z7703,Z795⟩,⟨(R u30 Z1608 30),Z5193,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2426 u43 43),Z5650,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u71 Z331 71),Z3613,Z6919,(R u71 Z331 71)⟩,⟨(R u84 Z947 84),Z4631,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u40 Z1824 40),(R Z5313 u93 93),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2619,Z5826,Z2619,Z2619⟩⟩,⟨⟨Z487,Z3854,Z7100,Z487⟩,⟨(R u71 Z1158 71),(R (R Z4814 u93 93) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5407,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6294,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z649 u93 93),Z4110,Z7328,(R Z649 u93 93)⟩,⟨Z1378,Z4947,Z1378,Z1378⟩,⟨(R u107 Z2233 107),(R (R Z5531 u93 93) u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6725,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u107 Z3060 107) 121),Z6749,(R u65 Z20 65)⟩,⟨(R Z699 u94 94),Z4244,Z7435,(R Z699 u94 94)⟩,⟨(R u30 Z1450 30),Z4980,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u107 Z2269 107),(R Z5570 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3430,Z6848,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z827 1),Z4441,Z7801,(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R Z5224 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,(R Z5682 u100 100),Z2461,Z2461⟩⟩,⟨⟨(R Z386 u104 104),Z3677,Z6980,(R Z386 u104 104)⟩,⟨(R u84 Z1012 84),Z4703,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1895 u53 53),(R Z5340 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2655,Z5974,Z2655,Z2655⟩⟩,⟨⟨Z540,Z3947,Z7177,Z540⟩,⟨Z1212,(R Z4843 u100 100),Z1212,Z1212⟩,⟨(R u57 Z2093 57),Z5437,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2853 117),Z6422,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3233 u61 61) u64 64),Z6768,(R u1 Z37 1)⟩,⟨(R u71 Z733 71),Z4286,Z7513,(R u71 Z733 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5000 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2323,(R Z5593 u100 100),Z2323,Z2323⟩⟩,⟨⟨Z293,Z3495,Z6867,Z293⟩,⟨(R Z887 u20 20),(R Z4484 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,Z5245,Z1746,Z1746⟩,⟨(R u57 Z2521 57),(R Z5705 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3756,Z7045,(R u65 Z430 65)⟩,⟨(R u30 Z1078 30),Z4746,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5360 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2672,Z6046,Z2672,Z2672⟩⟩,⟨⟨Z577,Z4006,Z7225,Z577⟩,⟨(R u57 Z1248 57),Z4884,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),Z5472,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u40 Z2884 40),Z6594,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,Z6790,(R u65 Z69 65)⟩,⟨Z776,Z4330,Z7614,Z776⟩,⟨Z1586,Z5039,Z1586,Z1586⟩,⟨(R u126 Z2386 126),Z5632,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3564,Z6893,(R u71 Z318 71)⟩,⟨Z909,Z4542,Z909,Z909⟩,⟨(R Z1789 u43 43),Z5271,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2587,Z5771,Z2587,Z2587⟩⟩,⟨⟨Z470,Z3818,Z7067,Z470⟩,⟨(R Z1128 u94 94),Z4789,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5390,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2713 u100 100),Z6154,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z609,(R Z4067 u93 93),Z7276,Z609⟩,⟨Z1358,Z4931,Z1358,Z1358⟩,⟨(R u107 Z2216 107),(R Z5516 u93 93),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2947 57),Z6710,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3378,Z6814,(R Z162 u20 20)⟩,⟨Z799,(R Z4384 u93 93),Z7715,Z799⟩,⟨(R (R Z1631 u28 28) u64 64),Z5197,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2430,(R Z5655 u100 100),Z2430,Z2430⟩⟩,⟨⟨(R u7 Z335 7),Z3633,Z6924,(R u7 Z335 7)⟩,⟨Z969,Z4650,Z969,Z969⟩,⟨Z1828,Z5317,Z1828,Z1828⟩,⟨Z2629,Z5846,Z2629,Z2629⟩⟩,⟨⟨Z491,Z3861,Z7137,Z491⟩,⟨(R u71 Z1167 71),(R Z4819 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2036 40),Z5415,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6326,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z653,Z4191,Z7345,Z653⟩,⟨(R u92 Z1421 92),(R Z4952 u93 93),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u107 Z2237 107),(R Z5539 u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6730,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3029 57),Z6735,(R u1 Z5 1)⟩,⟨(R u30 Z664 30),Z4204,Z7368,(R u30 Z664 30)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z4966 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2242,(R Z5548 u93 93),Z2242,Z2242⟩⟩,⟨⟨(R u84 Z181 84),Z3386,Z6820,(R u84 Z181 84)⟩,⟨Z805,(R Z4400 u93 93),Z7773,Z805⟩,⟨(R (R Z1656 u94 94) u128 128),Z5203,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2437,(R Z5661 u100 100),Z2437,Z2437⟩⟩,⟨⟨(R u7 Z340 7),Z3647,Z6937,(R u7 Z340 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4668,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1833,(R Z5327 u93 93),Z1833,Z1833⟩,⟨Z2635,Z5856,Z2635,Z2635⟩⟩,⟨⟨Z505,Z3868,Z7146,Z505⟩,⟨(R u71 Z1175 71),(R Z4826 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u40 Z2047 40),(R Z5423 u93 93),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z2816 126),Z6354,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z3097 u28 28) u58 58) u64 64),Z6755,(R u65 Z26 65)⟩,⟨Z705,Z4263,Z7457,Z705⟩,⟨Z1464,Z4986,Z1464,Z1464⟩,⟨(R u107 Z2278 107),(R Z5576 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z269,Z3446,Z6854,Z269⟩,⟨(R u65 Z849 65),Z4452,Z7815,(R u65 Z849 65)⟩,⟨Z1706,(R Z5230 u93 93),Z1706,Z1706⟩,⟨Z2484,(R Z5688 u100 100),Z2484,Z2484⟩⟩,⟨⟨(R u1 Z398 1),Z3708,Z7007,(R u1 Z398 1)⟩,⟨(R u84 Z1019 84),Z4724,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u117 Z1903 117),Z5346,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z5998,Z2660,Z2660⟩⟩,⟨⟨Z551,Z3982,Z7194,Z551⟩,⟨(R u84 Z1220 84),Z4852,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5443 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2859,Z6450,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3258 u125 125) u128 128),Z6775,(R u1 Z42 1)⟩,⟨(R u71 Z745 71),Z4296,Z7539,(R u71 Z745 71)⟩,⟨Z1558,Z5006,Z1558,Z1558⟩,⟨Z2336,Z5600,Z2336,Z2336⟩⟩,⟨⟨Z298,Z3505,Z6878,Z298⟩,⟨Z895,(R Z4495 u100 100),Z895,Z895⟩,⟨(R Z1759 u100 100),(R Z5251 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5731,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z446,Z3762,Z7052,Z446⟩,⟨Z1103,(R Z4770 u93 93),Z1103,Z1103⟩,⟨Z1968,Z5366,Z1968,Z1968⟩,⟨Z2683,Z6086,Z2683,Z2683⟩⟩,⟨⟨Z583,Z4026,Z7241,Z583⟩,⟨(R u121 Z1277 121),Z4891,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2167,Z5494,Z2167,Z2167⟩,⟨Z2905,Z6626,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3339,Z6799,(R u7 (R u1 Z89 1) 7)⟩,⟨Z784,Z4352,Z7660,Z784⟩,⟨(R Z1600 u93 93),Z5045,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2394 126),Z5638,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3579,Z6899,(R u71 Z324 71)⟩,⟨Z935,Z4566,Z935,Z935⟩,⟨(R u107 Z1808 107),Z5295,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2605,Z5777,Z2605,Z2605⟩⟩,⟨⟨Z479,Z3824,Z7074,Z479⟩,⟨(R u7 Z1139 7),Z4797,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5398,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2758 117),Z6202,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z625,Z4082,Z7299,Z625⟩,⟨(R u92 Z1369 92),Z4939,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u107 Z2222 107),(R (R Z5522 u93 93) u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z2953 121),Z6717,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 Z3046 121),Z6741,(R u1 Z13 1)⟩,⟨Z682,Z4226,Z7377,Z682⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z4971 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2256,(R Z5560 u93 93),Z2256,Z2256⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3413,Z6826,(R u7 (R u1 Z195 1) 7)⟩,⟨Z809,(R Z4412 u93 93),Z7780,Z809⟩,⟨(R u1 Z1672 1),(R Z5208 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,(R Z5666 u100 100),Z2441,Z2441⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3663,Z6942,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4683,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u40 Z1837 40),(R Z5332 u93 93),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2644,Z5866,Z2644,Z2644⟩⟩,⟨⟨(R Z518 u43 43),Z3882,Z7154,(R Z518 u43 43)⟩,⟨(R Z1203 u20 20),Z4832,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u40 Z2052 40),(R Z5428 u93 93),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2833,Z6374,Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3204 126),Z6760,(R u65 Z30 65)⟩,⟨(R u7 Z714 7),(R Z4268 u100 100),Z7470,(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z4991 u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2295,(R Z5585 u93 93),Z2295,Z2295⟩⟩,⟨⟨Z285,Z3470,Z6859,Z285⟩,⟨(R u65 Z856 65),Z4460,Z7829,(R u65 Z856 65)⟩,⟨Z1724,(R Z5235 u100 100),Z1724,Z1724⟩,⟨(R Z2503 u128 128),(R Z5693 u100 100),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3733,Z7032,(R u65 Z415 65)⟩,⟨(R Z1049 u53 53),Z4735,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),Z5351,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2664,Z6018,Z2664,Z2664⟩⟩,⟨⟨Z559,Z3990,Z7200,Z559⟩,⟨(R u84 Z1225 84),Z4862,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),(R Z5448 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2864 117),Z6506,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3263 u125 125),Z6780,(R u65 Z62 65)⟩,⟨(R u71 Z751 71),Z4307,Z7581,(R u71 Z751 71)⟩,⟨Z1563,Z5015,Z1563,Z1563⟩,⟨(R Z2345 u125 125),Z5606,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z3521,Z6885,(R u7 Z308 7)⟩,⟨(R u84 Z902 84),(R Z4508 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1763,(R Z5256 u100 100),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5742,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z455,Z3778,Z7057,Z455⟩,⟨Z1112,Z4777,Z1112,Z1112⟩,⟨(R Z1973 u104 104),Z5372,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u84 Z2696 84),Z6114,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u92 Z588 92),Z4042,Z7262,(R u92 Z588 92)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4901,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2177,Z5508,Z2177,Z2177⟩,⟨(R (R Z2928 u104 104) u128 128),Z6646,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3353,Z6804,(R u71 (R u65 Z115 65) 71)⟩,⟨Z790,(R Z4369 u93 93),Z7697,Z790⟩,⟨Z1604,Z5054,Z1604,Z1604⟩,⟨Z2411,Z5644,Z2411,Z2411⟩⟩,⟨⟨(R u71 Z328 71),Z3609,Z6905,(R u71 Z328 71)⟩,⟨(R Z942 u20 20),Z4584,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,Z5305,Z1821,Z1821⟩,⟨Z2611,Z5782,Z2611,Z2611⟩⟩,⟨⟨Z484,Z3833,Z7079,Z484⟩,⟨(R u7 Z1146 7),Z4806,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5403,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6234,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z638,Z4099,Z7321,Z638⟩,⟨(R u92 Z1375 92),Z4944,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u107 Z2226 107),(R (R Z5527 u93 93) u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2961 121),Z6722,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3057 121),Z6746,(R u1 Z17 1)⟩,⟨Z691,Z4236,Z7404,Z691⟩,⟨(R u92 Z1439 92),(R Z4977 u93 93),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2260,(R Z5566 u93 93),Z2260,Z2260⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3425,Z6833,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z817 1),(R Z4420 u93 93),Z7796,(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5221,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,(R Z5671 u100 100),Z2451,Z2451⟩⟩,⟨⟨(R u71 Z365 71),Z3670,Z6957,(R u71 Z365 71)⟩,⟨(R u84 Z1009 84),Z4691,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1873,(R Z5337 u93 93),Z1873,Z1873⟩,⟨Z2649,Z5962,Z2649,Z2649⟩⟩,⟨⟨(R u107 Z532 107),Z3915,Z7173,(R u107 Z532 107)⟩,⟨(R Z1208 u20 20),(R Z4838 u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2083,Z5433,Z2083,Z2083⟩,⟨Z2850,Z6398,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3211,Z6764,(R u65 Z34 65)⟩,⟨(R u7 Z722 7),Z4275,Z7494,(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z4996 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5590 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z290,Z3489,Z6863,Z290⟩,⟨Z881,(R Z4474 u100 100),Z7851,Z881⟩,⟨Z1735,Z5241,Z1735,Z1735⟩,⟨Z2507,(R Z5699 u100 100),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z424 65),Z3752,Z7041,(R u65 Z424 65)⟩,⟨(R Z1070 u93 93),Z4741,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 Z1928 40),(R Z5356 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2668,Z6034,Z2668,Z2668⟩⟩,⟨⟨(R Z571 u28 28),Z4000,Z7219,(R Z571 u28 28)⟩,⟨Z1232,Z4867,Z1232,Z1232⟩,⟨Z2151,Z5466,Z2151,Z2151⟩,⟨Z2869,Z6530,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3322,Z6786,(R u65 Z66 65)⟩,⟨Z770,(R Z4316 u93 93),Z7605,Z770⟩,⟨Z1574,Z5020,Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z5616,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3547,Z6889,(R u7 Z315 7)⟩,⟨(R u84 Z906 84),Z4530,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1771,Z5265,Z1771,Z1771⟩,⟨(R (R Z2581 u54 54) u58 58),Z5751,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z462,Z3789,Z7062,Z462⟩,⟨(R Z1124 u94 94),Z4786,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,Z5379,Z1977,Z1977⟩,⟨(R u84 Z2705 84),Z6134,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u92 Z592 92),Z4059,Z7272,(R u92 Z592 92)⟩,⟨(R Z1339 u94 94),(R Z4925 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2186,(R Z5513 u93 93),Z2186,Z2186⟩,⟨(R u57 Z2940 57),Z6690,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨Z141,Z3372,Z6810,Z141⟩,⟨Z796,(R (R Z4376 u93 93) u100 100),Z7705,Z796⟩,⟨(R u30 Z1609 30),(R Z5194 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2427 u43 43),Z5651,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u71 Z332 71),Z3619,Z6920,(R u71 Z332 71)⟩,⟨(R u84 Z950 84),Z4638,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1825 40),Z5314,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2620,Z5829,Z2620,Z2620⟩⟩,⟨⟨Z488,Z3858,Z7111,Z488⟩,⟨(R u71 Z1161 71),(R Z4815 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5409,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6298,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4112,Z7332,(R Z650 u93 93)⟩,⟨Z1384,Z4949,Z1384,Z1384⟩,⟨(R u107 Z2234 107),(R Z5532 u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6727,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3071,Z6750,(R u65 Z21 65)⟩,⟨(R Z701 u94 94),Z4248,Z7437,(R Z701 u94 94)⟩,⟨(R u30 Z1453 30),Z4981,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u107 Z2271 107),(R Z5571 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z247,Z3437,Z6849,Z247⟩,⟨(R u65 Z840 65),Z4442,Z7804,(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5225 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u40 Z2463 40),(R Z5684 u100 100),(R u40 Z2463 40),(R u40 Z2463 40)⟩⟩,⟨⟨Z387,Z3689,Z6983,Z387⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4704,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1897 u53 53),Z5341,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2656,Z5978,Z2656,Z2656⟩⟩,⟨⟨Z546,Z3955,Z7179,Z546⟩,⟨(R u84 Z1213 84),(R Z4846 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5438,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u117 Z2854 117),Z6426,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3234 u61 61) u64 64),Z6770,(R u1 Z38 1)⟩,⟨(R u71 Z736 71),Z4287,Z7520,(R u71 Z736 71)⟩,⟨(R u30 Z1521 30),(R Z5001 u100 100),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2325,(R Z5595 u100 100),Z2325,Z2325⟩⟩,⟨⟨Z294,Z3498,Z6868,Z294⟩,⟨(R Z888 u20 20),(R Z4486 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1755,Z5246,Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R Z5706 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3757,Z7046,(R u65 Z431 65)⟩,⟨Z1079,Z4748,Z1079,Z1079⟩,⟨Z1955,(R Z5361 u100 100),Z1955,Z1955⟩,⟨Z2674,Z6050,Z2674,Z2674⟩⟩,⟨⟨(R u92 Z578 92),Z4010,Z7227,(R u92 Z578 92)⟩,⟨(R u121 Z1265 121),Z4886,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5485,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2885,Z6602,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,Z6791,(R u65 Z70 65)⟩,⟨Z777,Z4338,Z7615,Z777⟩,⟨Z1588,Z5040,Z1588,Z1588⟩,⟨(R u126 Z2388 126),Z5633,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3570,Z6894,(R u71 Z319 71)⟩,⟨Z910,Z4544,Z910,Z910⟩,⟨(R Z1790 u43 43),Z5272,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2589,Z5772,Z2589,Z2589⟩⟩,⟨⟨Z472,Z3820,Z7069,Z472⟩,⟨Z1129,Z4792,Z1129,Z1129⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5391,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u117 Z2748 117),Z6162,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z615,(R Z4068 u93 93),Z7290,Z615⟩,⟨Z1361,Z4934,Z1361,Z1361⟩,⟨(R u107 Z2217 107),(R Z5518 u93 93),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6713,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨Z163,Z3380,Z6815,Z163⟩,⟨Z800,(R Z4391 u93 93),Z7716,Z800⟩,⟨(R u92 Z1637 92),Z5198,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u107 Z2432 107),(R Z5656 u100 100),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 Z336 7),Z3635,Z6925,(R u7 Z336 7)⟩,⟨(R u84 Z997 84),Z4654,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1829 40),Z5320,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2630,Z5850,Z2630,Z2630⟩⟩,⟨⟨Z492,Z3862,Z7138,Z492⟩,⟨(R u71 Z1169 71),(R Z4820 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2041 40),(R Z5418 u93 93),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z2809 126),Z6334,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z654,Z4192,Z7346,Z654⟩,⟨(R u92 (R u84 Z1422 84) 92),Z4953,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u107 Z2238 107),(R Z5540 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3018,Z6731,Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3031 57),Z6737,(R u1 Z6 1)⟩,⟨(R Z674 u46 46),(R Z4207 u100 100),Z7370,(R Z674 u46 46)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z4967 u93 93) u100 100),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2253,(R Z5549 u93 93),Z2253,Z2253⟩⟩,⟨⟨(R u84 Z184 84),Z3388,Z6821,(R u84 Z184 84)⟩,⟨Z806,(R Z4403 u93 93),Z7774,Z806⟩,⟨Z1659,Z5205,Z1659,Z1659⟩,⟨(R u107 Z2438 107),(R Z5662 u100 100),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3649,Z6938,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u84 Z1002 84),Z4670,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1834,(R (R Z5328 u93 93) u100 100),Z1834,Z1834⟩,⟨Z2640,Z5860,Z2640,Z2640⟩⟩,⟨⟨Z514,Z3875,Z7148,Z514⟩,⟨Z1182,Z4828,Z1182,Z1182⟩,⟨(R u40 Z2048 40),(R Z5424 u93 93),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u126 Z2818 126),Z6358,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z3106 92),Z6756,(R u65 Z27 65)⟩,⟨(R u7 Z707 7),Z4264,Z7459,(R u7 Z707 7)⟩,⟨(R Z1473 u61 61),Z4988,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2280,(R Z5579 u93 93),Z2280,Z2280⟩⟩,⟨⟨Z270,Z3447,Z6855,Z270⟩,⟨(R u65 Z851 65),Z4457,Z7817,(R u65 Z851 65)⟩,⟨Z1712,(R Z5232 u93 93),Z1712,Z1712⟩,⟨Z2487,(R Z5690 u100 100),Z2487,Z2487⟩⟩,⟨⟨(R u1 Z401 1),Z3710,Z7009,(R u1 Z401 1)⟩,⟨Z1023,Z4726,Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z5347,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,Z6002,Z2661,Z2661⟩⟩,⟨⟨Z553,Z3984,Z7195,Z553⟩,⟨(R u84 Z1221 84),Z4853,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5444 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2860,Z6478,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3259 u125 125) u128 128),Z6776,(R u1 Z43 1)⟩,⟨(R u71 Z746 71),Z4302,Z7542,(R u71 Z746 71)⟩,⟨Z1559,Z5009,Z1559,Z1559⟩,⟨Z2339,Z5601,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z304 7),Z3506,Z6879,(R u7 Z304 7)⟩,⟨Z897,(R Z4496 u100 100),Z897,Z897⟩,⟨(R Z1760 u100 100),(R Z5252 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2547 121),Z5736,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z452,Z3763,Z7053,Z452⟩,⟨Z1105,Z4771,Z1105,Z1105⟩,⟨Z1969,Z5367,Z1969,Z1969⟩,⟨(R Z2689 u20 20),Z6094,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u92 Z584 92),Z4030,Z7257,(R u92 Z584 92)⟩,⟨(R Z1282 u93 93),Z4892,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2171,Z5497,Z2171,Z2171⟩,⟨Z2911,Z6630,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3341,Z6800,(R u7 (R u1 Z99 1) 7)⟩,⟨Z785,Z4358,Z7663,Z785⟩,⟨(R Z1601 u93 93),Z5046,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2401,Z5640,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z325 71),Z3591,Z6900,(R u71 Z325 71)⟩,⟨(R Z938 u20 20),Z4571,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1814 u100 100),Z5296,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2607,Z5778,Z2607,Z2607⟩⟩,⟨⟨Z481,Z3825,Z7075,Z481⟩,⟨(R u7 Z1141 7),Z4798,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5400,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2761 117),Z6206,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z626,Z4084,Z7300,Z626⟩,⟨(R u92 Z1370 92),(R Z4940 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u107 Z2223 107),(R (R Z5524 u93 93) u100 100),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z2955 121),Z6718,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 (R u107 Z3047 107) 121),Z6742,(R u1 Z14 1)⟩,⟨Z683,Z4231,Z7379,Z683⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z4972 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2257,(R Z5563 u93 93),Z2257,Z2257⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3417,Z6830,(R u7 (R u1 Z205 1) 7)⟩,⟨Z810,(R Z4415 u93 93),Z7792,Z810⟩,⟨(R u1 Z1674 1),Z5209,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2443,(R Z5667 u100 100),Z2443,Z2443⟩⟩,⟨⟨(R u71 Z361 71),Z3665,Z6944,(R u71 Z361 71)⟩,⟨(R u84 Z1006 84),Z4684,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1838,(R Z5333 u93 93),Z1838,Z1838⟩,⟨Z2645,Z5867,Z2645,Z2645⟩⟩,⟨⟨(R Z519 u43 43),Z3883,Z7155,(R Z519 u43 43)⟩,⟨(R Z1204 u20 20),Z4835,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u40 Z2053 40),(R Z5429 u93 93),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2834,Z6386,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3205 126),Z6761,(R u65 Z31 65)⟩,⟨(R u7 Z716 7),Z4270,Z7471,(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z4992 u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2308,(R Z5586 u93 93),Z2308,Z2308⟩⟩,⟨⟨Z287,Z3471,Z6860,Z287⟩,⟨Z859,Z4464,Z7830,Z859⟩,⟨Z1726,Z5236,Z1726,Z1726⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z5695 u100 100),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3735,Z7037,(R u65 Z418 65)⟩,⟨(R u117 Z1053 117),(R Z4737 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,(R Z5352 u100 100),Z1919,Z1919⟩,⟨Z2665,Z6022,Z2665,Z2665⟩⟩,⟨⟨Z561,(R Z3994 u93 93),Z7202,Z561⟩,⟨(R u84 Z1226 84),Z4863,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2136,(R Z5451 u100 100),Z2136,Z2136⟩,⟨(R u117 Z2865 117),Z6510,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z6782,(R u65 Z63 65)⟩,⟨Z754,Z4308,Z7598,Z754⟩,⟨Z1566,Z5016,Z1566,Z1566⟩,⟨(R Z2346 u125 125),Z5607,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3524,Z6886,(R u7 Z309 7)⟩,⟨(R u84 Z903 84),(R Z4510 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1764 u100 100),(R Z5257 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2560,Z5744,Z2560,Z2560⟩⟩,⟨⟨Z456,Z3780,Z7059,Z456⟩,⟨Z1118,Z4782,Z1118,Z1118⟩,⟨(R Z1974 u104 104),Z5375,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u84 Z2699 84),Z6118,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u92 Z589 92),Z4046,Z7263,(R u92 Z589 92)⟩,⟨(R u92 Z1316 92),Z4921,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2180,(R (R Z5509 u93 93) u100 100),Z2180,Z2180⟩,⟨(R (R Z2929 u104 104) u128 128),Z6650,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3355,Z6806,(R u71 (R u65 Z125 65) 71)⟩,⟨Z791,(R Z4371 u93 93),Z7698,Z791⟩,⟨(R Z1605 u93 93),Z5055,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2423 u43 43),Z5645,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u71 Z329 71),Z3610,Z6906,(R u71 Z329 71)⟩,⟨Z943,Z4586,Z943,Z943⟩,⟨Z1822,Z5306,Z1822,Z1822⟩,⟨Z2612,Z5786,Z2612,Z2612⟩⟩,⟨⟨Z485,Z3835,Z7080,Z485⟩,⟨(R u7 Z1148 7),Z4812,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5405,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6262,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z646 u93 93),Z4100,Z7324,(R Z646 u93 93)⟩,⟨(R u92 Z1376 92),Z4945,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u107 Z2228 107),(R (R Z5529 u93 93) u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2962 121),Z6723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u107 Z3058 107) 121),Z6747,(R u1 Z18 1)⟩,⟨Z693,Z4242,Z7416,Z693⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z4978 u93 93),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2261,(R Z5567 u93 93),Z2261,Z2261⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3427,Z6835,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z823 1),(R Z4422 u100 100),Z7799,(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z5222 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z5680 u100 100),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z366 71),Z3672,Z6964,(R u71 Z366 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4699,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1893,(R Z5338 u93 93),Z1893,Z1893⟩,⟨Z2651,Z5966,Z2651,Z2651⟩⟩,⟨⟨(R u107 Z535 107),(R Z3927 u100 100),Z7175,(R u107 Z535 107)⟩,⟨(R u84 Z1209 84),(R Z4839 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z5435,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2851 u53 53),Z6406,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩⟩,⟨⟨⟨Z35,Z3231,Z6766,Z35⟩,⟨(R u7 Z723 7),Z4276,Z7505,(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z4997 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5591 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z291,Z3491,Z6865,Z291⟩,⟨Z882,(R Z4476 u100 100),Z882,Z882⟩,⟨Z1743,Z5242,Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R Z5700 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3753,Z7042,(R u65 Z427 65)⟩,⟨Z1076,Z4744,Z1076,Z1076⟩,⟨Z1931,(R Z5357 u100 100),Z1931,Z1931⟩,⟨Z2669,Z6038,Z2669,Z2669⟩⟩,⟨⟨(R Z572 u28 28),(R Z4002 u100 100),Z7220,(R Z572 u28 28)⟩,⟨Z1235,Z4882,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z5470,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2876,Z6574,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,Z6787,(R u65 Z67 65)⟩,⟨Z771,Z4318,Z7608,Z771⟩,⟨Z1578,Z5034,Z1578,Z1578⟩,⟨(R u126 Z2382 126),Z5625,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3550,Z6890,(R u7 Z316 7)⟩,⟨Z907,Z4532,Z907,Z907⟩,⟨(R Z1787 u43 43),Z5267,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5768,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z465,Z3799,Z7064,Z465⟩,⟨(R Z1126 u94 94),(R Z4787 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5380,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u84 Z2707 84),Z6138,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z594,Z4060,Z7274,Z594⟩,⟨Z1341,Z4926,Z1341,Z1341⟩,⟨Z2187,(R Z5514 u93 93),Z2187,Z2187⟩,⟨(R u57 Z2945 57),Z6694,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨Z156,Z3373,Z6811,Z156⟩,⟨Z797,(R Z4379 u93 93),Z7708,Z797⟩,⟨Z1614,Z5195,Z1614,Z1614⟩,⟨(R u107 Z2428 107),Z5652,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 Z333 71),Z3620,Z6921,(R u71 Z333 71)⟩,⟨(R u84 Z952 84),Z4644,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1826,(R Z5315 u100 100),Z1826,Z1826⟩,⟨Z2623,Z5841,Z2623,Z2623⟩⟩,⟨⟨Z489,Z3859,Z7121,Z489⟩,⟨(R u71 Z1163 71),(R Z4816 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2031 40),Z5410,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6306,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4116,Z7335,(R Z651 u93 93)⟩,⟨Z1385,Z4950,Z1385,Z1385⟩,⟨(R u107 Z2235 107),(R Z5534 u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6728,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3092 u58 58) u64 64),Z6751,(R u65 Z22 65)⟩,⟨(R Z702 u94 94),Z4255,Z7443,(R Z702 u94 94)⟩,⟨(R u30 Z1455 30),Z4983,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u107 Z2272 107),(R Z5572 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z261,Z3439,Z6850,Z261⟩,⟨(R u65 Z843 65),Z4443,Z7806,(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5227 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u40 Z2472 40),(R Z5685 u100 100),(R u40 Z2472 40),(R u40 Z2472 40)⟩⟩,⟨⟨(R u1 Z389 1),Z3690,Z6990,(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4707,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1899,Z5342,Z1899,Z1899⟩,⟨Z2657,Z5982,Z2657,Z2657⟩⟩,⟨⟨Z547,Z3963,Z7181,Z547⟩,⟨(R u84 Z1215 84),(R Z4847 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2115 121),Z5440,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2855 117),Z6434,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3254,Z6771,(R u1 Z39 1)⟩,⟨(R u71 Z739 71),Z4291,Z7532,(R u71 Z739 71)⟩,⟨Z1553,Z5002,Z1553,Z1553⟩,⟨Z2330,(R Z5596 u100 100),Z2330,Z2330⟩⟩,⟨⟨Z295,Z3500,Z6870,Z295⟩,⟨Z889,(R Z4490 u100 100),Z889,Z889⟩,⟨Z1756,(R Z5247 u100 100),Z1756,Z1756⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5707 u100 100),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z436,Z3758,Z7049,Z436⟩,⟨Z1082,Z4749,Z1082,Z1082⟩,⟨Z1956,(R Z5362 u100 100),Z1956,Z1956⟩,⟨Z2677,Z6054,Z2677,Z2677⟩⟩,⟨⟨(R u92 Z580 92),Z4012,Z7230,(R u92 Z580 92)⟩,⟨(R u121 Z1270 121),Z4887,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5491,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u40 Z2888 40),Z6614,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3328,Z6794,(R u65 Z71 65)⟩,⟨Z779,Z4342,Z7616,Z779⟩,⟨Z1589,Z5041,Z1589,Z1589⟩,⟨(R u126 Z2390 126),Z5635,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3572,Z6895,(R u71 Z320 71)⟩,⟨Z915,Z4546,Z915,Z915⟩,⟨(R Z1791 u43 43),Z5275,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2596,Z5773,Z2596,Z2596⟩⟩,⟨⟨Z473,Z3821,Z7070,Z473⟩,⟨(R u7 Z1132 7),Z4793,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z5394,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2749 117),Z6178,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z620,Z4072,Z7294,Z620⟩,⟨(R Z1363 u28 28),Z4935,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2219 107),(R Z5519 u93 93),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2949 121),Z6714,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3382,Z6816,(R Z164 u20 20)⟩,⟨Z802,(R Z4392 u93 93),Z7728,Z802⟩,⟨(R u92 Z1638 92),Z5200,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u107 Z2433 107),(R Z5657 u100 100),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u7 Z337 7),Z3642,Z6928,(R u7 Z337 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4655,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u40 Z1830 40),Z5321,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2632,Z5852,Z2632,Z2632⟩⟩,⟨⟨Z493,Z3863,Z7141,Z493⟩,⟨(R u71 Z1171 71),(R Z4823 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2042 40),(R (R Z5419 u93 93) u100 100),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 Z2812 126),Z6338,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4197 u93 93),Z7347,(R u30 Z655 30)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z4954 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u107 Z2239 107),(R Z5541 u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u57 Z3019 57),Z6732,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3033 57),Z6739,(R u1 Z7 1)⟩,⟨Z679,(R Z4208 u100 100),Z7373,Z679⟩,⟨(R u92 Z1432 92),(R Z4968 u93 93),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2254,(R Z5550 u93 93),Z2254,Z2254⟩⟩,⟨⟨(R Z189 u100 100),Z3390,Z6822,(R Z189 u100 100)⟩,⟨Z807,(R Z4404 u93 93),Z7775,Z807⟩,⟨(R u1 Z1663 1),Z5206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2439 107),(R Z5664 u100 100),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u7 Z342 7),Z3651,Z6939,(R u7 Z342 7)⟩,⟨(R u84 Z1003 84),Z4675,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u40 Z1835 40),(R Z5329 u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2642,Z5861,Z2642,Z2642⟩⟩,⟨⟨(R Z515 u43 43),Z3880,Z7150,(R Z515 u43 43)⟩,⟨Z1191,Z4830,Z1191,Z1191⟩,⟨(R u40 Z2049 40),(R Z5425 u93 93),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2825,Z6366,Z2825,Z2825⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 Z3117 92),Z6757,(R u65 Z28 65)⟩,⟨(R u7 Z710 7),(R Z4266 u100 100),Z7461,(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z4989,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2281,(R Z5580 u93 93),Z2281,Z2281⟩⟩,⟨⟨Z271,Z3452,Z6856,Z271⟩,⟨(R u65 Z853 65),Z4458,Z7827,(R u65 Z853 65)⟩,⟨Z1714,(R Z5233 u93 93),Z1714,Z1714⟩,⟨Z2493,(R Z5691 u100 100),Z2493,Z2493⟩⟩,⟨⟨(R u1 Z402 1),Z3712,Z7012,(R u1 Z402 1)⟩,⟨Z1044,Z4732,Z1044,Z1044⟩,⟨(R u117 Z1909 117),Z5349,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2662,Z6006,Z2662,Z2662⟩⟩,⟨⟨Z555,Z3986,Z7198,Z555⟩,⟨Z1222,Z4856,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5446 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u117 Z2862 117),Z6486,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3260 u125 125) u128 128),Z6777,(R u1 Z44 1)⟩,⟨(R u71 Z748 71),Z4303,Z7548,(R u71 Z748 71)⟩,⟨Z1560,Z5010,Z1560,Z1560⟩,⟨(R Z2342 u125 125),Z5603,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3517,Z6881,(R u7 Z305 7)⟩,⟨Z899,(R Z4504 u100 100),Z899,Z899⟩,⟨(R Z1761 u100 100),(R Z5253 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2548 121),Z5740,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z453,Z3775,Z7055,Z453⟩,⟨Z1108,(R Z4772 u100 100),Z1108,Z1108⟩,⟨(R Z1971 u104 104),Z5370,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2693,Z6098,Z2693,Z2693⟩⟩,⟨⟨(R u92 Z586 92),Z4031,Z7258,(R u92 Z586 92)⟩,⟨Z1288,Z4893,Z1288,Z1288⟩,⟨Z2173,Z5498,Z2173,Z2173⟩,⟨(R (R Z2925 u104 104) u128 128),Z6638,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3351,Z6802,(R u7 (R u1 Z100 1) 7)⟩,⟨Z787,Z4364,Z7665,Z787⟩,⟨(R Z1602 u93 93),Z5048,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2404,Z5641,Z2404,Z2404⟩⟩,⟨⟨(R u71 Z326 71),Z3598,Z6901,(R u71 Z326 71)⟩,⟨(R Z940 u20 20),Z4578,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1819 40),Z5301,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2608,Z5780,Z2608,Z2608⟩⟩,⟨⟨Z482,Z3829,Z7076,Z482⟩,⟨(R u7 Z1143 7),(R Z4799 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5401,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2764 117),Z6218,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z629,Z4094,Z7303,Z629⟩,⟨(R u92 Z1372 92),Z4941,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u107 Z2224 107),(R (R Z5525 u93 93) u100 100),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2956 121),Z6719,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3055 121),Z6744,(R u1 Z15 1)⟩,⟨Z687,Z4232,Z7381,Z687⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z4973 u93 93),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2258,(R Z5564 u93 93),Z2258,Z2258⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3422,Z6831,(R u7 (R u1 Z206 1) 7)⟩,⟨Z811,(R Z4416 u93 93),Z7793,Z811⟩,⟨(R u1 Z1675 1),(R Z5210 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2444 107),(R Z5669 u100 100),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u71 Z362 71),Z3666,Z6950,(R u71 Z362 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4686,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1842,(R Z5334 u93 93),Z1842,Z1842⟩,⟨Z2646,Z5954,Z2646,Z2646⟩⟩,⟨⟨(R u107 Z526 107),Z3885,Z7156,(R u107 Z526 107)⟩,⟨(R Z1205 u20 20),Z4836,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u40 Z2054 40),(R Z5431 u100 100),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2848 u53 53),Z6390,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3207 126),Z6762,(R u65 Z32 65)⟩,⟨(R u7 Z719 7),Z4271,Z7472,(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z4994 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2310,(R Z5587 u100 100),Z2310,Z2310⟩⟩,⟨⟨Z288,Z3472,Z6861,Z288⟩,⟨Z864,(R Z4470 u100 100),Z7838,Z864⟩,⟨Z1729,Z5237,Z1729,Z1729⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z5696 u100 100),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3737,Z7039,(R u65 Z421 65)⟩,⟨(R u117 Z1056 117),Z4738,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R Z5353 u100 100),Z1924,Z1924⟩,⟨Z2666,Z6026,Z2666,Z2666⟩⟩,⟨⟨Z564,(R Z3996 u93 93),Z7208,Z564⟩,⟨(R u84 Z1227 84),Z4865,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2140,(R Z5452 u100 100),Z2140,Z2140⟩,⟨(R u117 Z2866 117),Z6518,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z6784,(R u65 Z64 65)⟩,⟨Z758,Z4311,Z7601,Z758⟩,⟨Z1571,Z5018,Z1571,Z1571⟩,⟨(R Z2347 u125 125),Z5610,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z3545,Z6887,(R u7 Z310 7)⟩,⟨(R u84 Z904 84),Z4514,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,Z5258,Z1765,Z1765⟩,⟨Z2570,Z5746,Z2570,Z2570⟩⟩,⟨⟨Z459,Z3782,Z7060,Z459⟩,⟨Z1121,Z4783,Z1121,Z1121⟩,⟨Z1975,Z5376,Z1975,Z1975⟩,⟨(R u84 Z2701 84),Z6122,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z590,Z4056,Z7265,Z590⟩,⟨(R u92 Z1317 92),(R Z4923 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2183,(R Z5510 u93 93),Z2183,Z2183⟩,⟨(R (R Z2930 u104 104) u128 128),Z6662,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3357,Z6807,(R u71 (R u65 Z126 65) 71)⟩,⟨Z794,(R Z4372 u93 93),Z7701,Z794⟩,⟨Z1606,Z5056,Z1606,Z1606⟩,⟨Z2425,Z5646,Z2425,Z2425⟩⟩,⟨⟨(R u71 Z330 71),Z3611,Z6910,(R u71 Z330 71)⟩,⟨(R u84 Z945 84),Z4628,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u40 Z1823 40),Z5310,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2613,Z5788,Z2613,Z2613⟩⟩,⟨⟨Z486,Z3837,Z7088,Z486⟩,⟨(R u7 Z1149 7),(R Z4813 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5406,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6286,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z647,Z4103,Z7325,Z647⟩,⟨(R u92 Z1377 92),Z4946,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u107 Z2232 107),(R (R Z5530 u93 93) u100 100),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2963 121),Z6724,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z3059 121),Z6748,(R u65 Z19 65)⟩,⟨Z696,Z4243,Z7427,Z696⟩,⟨(R u92 Z1443 92),(R Z4979 u100 100),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2262,(R Z5569 u93 93),Z2262,Z2262⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3428,Z6837,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z825 1),(R Z4424 u100 100),Z7800,(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R (R Z5223 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u40 Z2459 40),(R Z5681 u100 100),(R u40 Z2459 40),(R u40 Z2459 40)⟩⟩,⟨⟨(R u71 Z368 71),Z3674,Z6967,(R u71 Z368 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4700,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1894 u53 53),(R Z5339 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2652,Z5970,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z538 107),Z3931,Z7176,(R u107 Z538 107)⟩,⟨Z1210,(R Z4842 u100 100),Z1210,Z1210⟩,⟨(R u57 Z2091 57),Z5436,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2852 117),Z6418,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3232 u61 61) u64 64),Z6767,(R u1 Z36 1)⟩,⟨(R u7 Z725 7),Z4283,Z7510,(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z4999 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5592 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z292,Z3493,Z6866,Z292⟩,⟨(R Z885 u20 20),(R Z4482 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1744,Z5244,Z1744,Z1744⟩,⟨(R u57 Z2515 57),(R Z5701 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3754,Z7044,(R u65 Z428 65)⟩,⟨Z1077,Z4745,Z1077,Z1077⟩,⟨(R u40 Z1937 40),(R Z5358 u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2671,Z6042,Z2671,Z2671⟩⟩,⟨⟨(R u92 Z575 92),(R Z4004 u100 100),Z7223,(R u92 Z575 92)⟩,⟨(R u57 Z1239 57),Z4883,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5471,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2878,Z6586,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,Z6789,(R u65 Z68 65)⟩,⟨Z774,(R Z4322 u100 100),Z7612,Z774⟩,⟨Z1579,Z5036,Z1579,Z1579⟩,⟨(R u126 Z2384 126),Z5631,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3551,Z6892,(R u7 Z317 7)⟩,⟨Z908,Z4535,Z908,Z908⟩,⟨Z1788,Z5270,Z1788,Z1788⟩,⟨(R (R Z2586 u54 54) u58 58),Z5769,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z467,Z3800,Z7066,Z467⟩,⟨(R Z1127 u94 94),Z4788,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5381,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u84 Z2710 84),Z6142,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z599,(R Z4065 u93 93),Z7275,Z599⟩,⟨Z1355,Z4927,Z1355,Z1355⟩,⟨Z2188,(R Z5515 u93 93),Z2188,Z2188⟩,⟨(R u57 Z2946 57),Z6702,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨Z159,Z3375,Z6812,Z159⟩,⟨Z798,(R Z4383 u93 93),Z7714,Z798⟩,⟨(R u30 Z1620 30),(R Z5196 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2429,(R Z5653 u100 100),Z2429,Z2429⟩⟩,⟨⟨Z334,Z3632,Z6923,Z334⟩,⟨Z958,Z4646,Z958,Z958⟩,⟨Z1827,Z5316,Z1827,Z1827⟩,⟨Z2626,Z5844,Z2626,Z2626⟩⟩,⟨⟨Z490,Z3860,Z7122,Z490⟩,⟨(R u71 Z1165 71),(R Z4818 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2035 40),Z5411,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6322,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z652,Z4189,Z7339,Z652⟩,⟨Z1393,Z4951,Z1393,Z1393⟩,⟨(R u107 Z2236 107),(R Z5535 u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6729,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3093 u28 28) u58 58) u64 64),Z6752,(R u65 Z23 65)⟩,⟨(R Z703 u94 94),(R Z4259 u93 93),Z7453,(R Z703 u94 94)⟩,⟨Z1459,Z4984,Z1459,Z1459⟩,⟨(R u107 Z2274 107),(R Z5574 u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z267,Z3443,Z6852,Z267⟩,⟨(R u65 Z845 65),Z4448,Z7813,(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5228 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5686 u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3691,Z6991,(R u1 Z392 1)⟩,⟨(R u84 Z1015 84),Z4721,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u117 Z1900 117),Z5344,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2658,Z5986,Z2658,Z2658⟩⟩,⟨⟨Z548,Z3974,Z7185,Z548⟩,⟨Z1217,(R Z4848 u100 100),Z1217,Z1217⟩,⟨(R u121 Z2117 121),Z5441,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2856,Z6442,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3255,Z6772,(R u1 Z40 1)⟩,⟨(R u71 Z740 71),Z4292,Z7535,(R u71 Z740 71)⟩,⟨Z1554,Z5004,Z1554,Z1554⟩,⟨Z2332,(R Z5597 u100 100),Z2332,Z2332⟩⟩,⟨⟨Z296,Z3501,Z6871,Z296⟩,⟨(R u84 Z892 84),(R Z4492 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R Z5248 u100 100),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z5714,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z440,Z3759,Z7050,Z440⟩,⟨(R u30 Z1087 30),Z4750,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1957,Z5363,Z1957,Z1957⟩,⟨Z2678,Z6058,Z2678,Z2678⟩⟩,⟨⟨Z581,Z4018,Z7231,Z581⟩,⟨(R u121 Z1271 121),Z4888,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z5492,Z2164,Z2164⟩,⟨(R u40 Z2897 40),Z6618,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩⟩,⟨⟨⟨Z87,Z3335,Z6797,Z87⟩,⟨Z780,Z4347,Z7628,Z780⟩,⟨Z1597,Z5042,Z1597,Z1597⟩,⟨(R u126 Z2391 126),Z5636,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3574,Z6897,(R u71 Z321 71)⟩,⟨Z917,Z4548,Z917,Z917⟩,⟨(R u107 Z1802 107),Z5276,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2598,Z5774,Z2598,Z2598⟩⟩,⟨⟨Z476,Z3822,Z7071,Z476⟩,⟨(R u7 Z1135 7),Z4794,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z5395,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2755 117),Z6182,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z621,(R Z4076 u100 100),Z7295,Z621⟩,⟨(R Z1364 u28 28),Z4937,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2220 107),(R Z5520 u93 93),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2951 121),Z6715,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3384,Z6817,(R Z165 u20 20)⟩,⟨Z803,(R Z4396 u93 93),Z7769,Z803⟩,⟨Z1640,Z5201,Z1640,Z1640⟩,⟨(R u107 Z2434 107),(R Z5658 u100 100),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3644,Z6930,(R u40 (R u7 Z338 7) 40)⟩,⟨(R u84 Z999 84),Z4662,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u40 Z1831 40),Z5325,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2633,Z5854,Z2633,Z2633⟩⟩,⟨⟨Z496,Z3864,Z7143,Z496⟩,⟨(R u71 Z1172 71),(R Z4824 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z2044 40),(R Z5420 u93 93),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z2813 126),Z6342,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z657,(R Z4199 u93 93),Z7349,Z657⟩,⟨(R u92 Z1426 92),Z4964,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u107 Z2240 107),(R Z5544 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u57 Z3020 57),Z6733,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40170 ok40170)
