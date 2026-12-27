import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s42487 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 892989) (lf 909823888732012592) (lf 90117)) (node (lf 10625473221738958618640) (lf 131948912263179) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4094124085) (lf 8265060173910305767468) (lf 4094124085) (lf 4094124085)) (node (lf 6241820749) (lf 9150611998930776129622) (lf 6241820749) (lf 6241820749))) (node (node (lf 80999653353768227677749252) (lf 3326231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059377319) (lf 16107044888) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687883331) (lf 9150548929844295155764) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076773038304034852) (lf 7969732104954111623176) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (node (lf 26941055131661) (lf 8412535038512355262492) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 8633995063081749282874) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1071986469458690218) (lf 7969714097152671875092) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 87421711769747) (lf 3441009) (lf 87421711769747) (lf 87421711769747)) (node (lf 1080961229026295952) (lf 117659019165736) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 47834326425623) (lf 128658296356966) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153054011731837104) (lf 720660609754202138) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1597575) (lf 17248936127) (lf 8781560015069509140550) (lf 1597575)) (node (lf 11476983971) (lf 1080949679992307736) (lf 11476983971) (lf 11476983971)) (node (lf 1432179319744348190) (lf 1080958476085837868) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12913153249393756454942) (lf 1080992560946430042) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 253969) (lf 3195173) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 1035945568885194776) (lf 26940786663433) (lf 26940786663433)) (node (lf 13356277897) (lf 9150620987438333214772) (lf 13356277897) (lf 13356277897)) (node (lf 56631493189671) (lf 7010429357724455305228) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117110136283269) (lf 3424597) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915460010125) (lf 126454307012636) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 8486529196882861523002) (lf 16040714443) (lf 16040714443)) (node (lf 15906726117) (lf 81370840432660) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143888187405) (lf 3219847) (lf 18143888187405) (lf 18143888187405)) (node (lf 134152566636692) (lf 9150539916047970631720) (lf 134152566636692) (lf 134152566636692)) (node (lf 118211661586583) (lf 1035940071327088716) (lf 118211661586583) (lf 118211661586583)) (node (lf 679987) (lf 7453277327278972731424) (lf 679987) (lf 679987)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063587) (lf 1080958476085461016) (lf 99517145063587) (lf 99517145063587)) (node (lf 15235326147) (lf 7896026217641687826484) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 9150666050922397696102) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1433735) (lf 3260721) (lf 1433735) (lf 1433735)) (node (lf 92919941079177) (lf 1080992560946429976) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 8265060179407863906358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108012517094375590) (lf 693631313797922828) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 118209782145171) (lf 3293535) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243495) (lf 8855392004271011168284) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 131955086458956) (lf 5839151123) (lf 5839151123)) (node (lf 13503521126143666995246) (lf 7969732112650693017622) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 8117414157133615939732) (lf 126452897726488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 135252682399910) (lf 7527082324569524437036) (lf 135252682399910) (lf 135252682399910)) (node (lf 66526426882073) (lf 9150639015030982262860) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007221) (lf 87967910199328) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 1026920777309929496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369543875) (lf 128654940913716) (lf 15369543875) (lf 15369543875)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235))) (node (node (lf 9731940489) (lf 3522875) (lf 9731940489) (lf 9731940489)) (node (lf 102816082665643) (lf 774704903854850076) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710789) (lf 8855473083357955145782) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196226605860044840) (lf 7453376395475658784780) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 18143619751945) (lf 3178857) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124826914795126824) (lf 6862963506918730334248) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510599237843) (lf 136353804124246) (lf 121510599237843) (lf 121510599237843)) (node (lf 16040943823) (lf 891795194960723990) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805829783) (lf 15033171975) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399003) (lf 8486340038001930223660) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570708) (lf 9150593983432754987092) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577781943) (lf 7305703380186586021930) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 155659) (lf 2105581) (lf 891817186803892286) (lf 155659)) (node (lf 123705863938193) (lf 1080992562489983082) (lf 123705863938193) (lf 123705863938193)) (node (lf 4094074909) (lf 9150503889449974857772) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1026943867054456922) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293082253) (lf 3277083) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875364007) (lf 1080976068271767576) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 1053941275965472820) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307497435301) (lf 747672311913824264) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 29139004497941) (lf 3375437) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538393350181) (lf 8264979100320919928860) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465227) (lf 8265096210403906191418) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 6494019607249497178132) (lf 1941613) (lf 1941613))) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959873587) (lf 126455112319016) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 136355146301546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663525040) (lf 7969786158045244817434) (lf 140753663525040) (lf 140753663525040)))) (node (node (node (lf 873787397950718084) (lf 16040845503) (lf 999907975907491910) (lf 873787397950718084)) (node (lf 1351717) (lf 963862685005709336) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 8855446056262632734764) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 9150612004428334268512) (lf 15101321423) (lf 15101321423))) (node (node (lf 385035) (lf 3227943) (lf 385035) (lf 385035)) (node (lf 57727112241161) (lf 131948912263192) (lf 57727112241161) (lf 57727112241161)) (node (lf 118760544960648) (lf 102266795671606) (lf 118760544960648) (lf 118760544960648)) (node (lf 108203214782563847118798886) (lf 666609716033650700) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 954862087049461892) (lf 3359063) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8707655931444491223180) (lf 7822338307344378200092) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978770998051014) (lf 8634112156672061128762) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177933) (lf 6493947550754970746902) (lf 16175177933) (lf 16175177933))) (node (node (lf 85837127663780156267462668) (lf 3441021) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309031) (lf 1026913080728829992) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571270) (lf 8412724216084984234060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 8781442900588476366880) (lf 2007251) (lf 2007251)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436579) (lf 954862082686615576) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 102266661453876) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 666609718919331852) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 96768366002340) (lf 6862945485923151052828) (lf 96768366002340) (lf 96768366002340)) (node (lf 129206509478091) (lf 8265096208204882935862) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 963870385950048390) (lf 3408225) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11879702695) (lf 1116978477548650524) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 123159530176596) (lf 14295916739) (lf 14295916739)) (node (lf 13503516619794991923246) (lf 7305703369191469744150) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302559) (lf 1080958477629521964) (lf 1302559) (lf 1302559)) (node (lf 3691421721) (lf 8412526040109193527340) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769369) (lf 8855401042256591503444) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147447) (lf 6494001601647080685604) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9740061028098481635332) (lf 3162383) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526040113757855876) (lf 954865381221548056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14295867589) (lf 8412634130898297126964) (lf 14295867589) (lf 14295867589)) (node (lf 15504007363) (lf 5534689829625983565832) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456905) (lf 3309887) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 8855211860285916020764) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 116560715481146) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 8781559983183671934988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5972893717) (lf 3359083) (lf 5972893717) (lf 5972893717)) (node (lf 11216124826914660876304) (lf 9150359772062875484200) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 117112149942421) (lf 15704342618) (lf 117112149942421) (lf 117112149942421)) (node (lf 8855513644349823500462) (lf 972859988790345750) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12819095707) (lf 15704580202) (lf 12819095707) (lf 12819095707)) (node (lf 34638576050203) (lf 112161729380396) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 8634112170965712289876) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121032793) (lf 8781541985277836836906) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 548883) (lf 2007261) (lf 8781541999571487998020) (lf 548883)) (node (lf 123156108116112) (lf 10469212184) (lf 123156108116112) (lf 123156108116112)) (node (lf 12685107357) (lf 8634031084182186917932) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 1117015860944044122) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3490077) (lf 112710479093893) (lf 112710479093893)) (node (lf 8486322024707362447494) (lf 1008922871206674456) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14430036163) (lf 8634085131775761973300) (lf 14430036163) (lf 14430036163)) (node (lf 9003074083391570215076) (lf 972852293282758664) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238057828838834188) (lf 8855274910680699322396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214727) (lf 8412679170193105797178) (lf 5302214727) (lf 5302214727)) (node (lf 7315742765) (lf 792714905257377812) (lf 7315742765) (lf 7315742765))) (node (node (lf 102265185853586) (lf 3252619) (lf 102265185853586) (lf 102265185853586)) (node (lf 33538661834789) (lf 7822338313941447966760) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748119) (lf 8412670172889455689804) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007735) (lf 84669375315994) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 140753462083774) (lf 118754235842640) (lf 4630585349)) (node (lf 55528357437477) (lf 1116985074618007576) (lf 55528357437477) (lf 55528357437477)) (node (lf 860289795624386718) (lf 9150611975841031946284) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926440472734) (lf 9150666047623862812768) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 647199) (lf 3195179) (lf 647199) (lf 647199)) (node (lf 2751766537) (lf 1053965465221333016) (lf 2751766537) (lf 2751766537)) (node (lf 14497120392) (lf 12214550582) (lf 14497120392) (lf 14497120392)) (node (lf 127008828350631) (lf 8781316788803793485836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 47830836387863) (lf 3342681) (lf 47830836387863) (lf 47830836387863)) (node (lf 1433647) (lf 8633995046589074866204) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 9150666026733141884986) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906480301) (lf 8781343815899115896854) (lf 15906480301) (lf 15906480301))) (node (node (lf 86322065875085) (lf 3383707) (lf 86322065875085) (lf 86322065875085)) (node (lf 30239992635415) (lf 8486529186987256873000) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 9150593979034708475980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135256306630866) (lf 7453376406470775062560) (lf 135256306630866) (lf 135256306630866)))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 99517145063557) (lf 1035926877187244056) (lf 99517145063557) (lf 99517145063557)) (node (lf 55530505150531) (lf 9150422829054728552500) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153045214564941984) (lf 76974069186572) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3288473613) (lf 3227961) (lf 3288473613) (lf 3288473613)) (node (lf 96768365985928) (lf 756690505345335324) (lf 96768365985928) (lf 96768365985928)) (node (lf 1053955576194228418) (lf 8486466144289054965814) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500754985) (lf 7969732107153134878732) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1677910037) (lf 3375461) (lf 1677910037) (lf 1677910037)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 12819226795) (lf 12819226795)) (node (lf 963886882651390098) (lf 131955623329876) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507192090799) (lf 8191147084731138834454) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6375612447) (lf 12214255623) (lf 6375612447) (lf 6375612447)) (node (lf 8120623129) (lf 100067101294636) (lf 8120623129) (lf 8120623129)) (node (lf 136903762043093) (lf 1035944469373599828) (lf 136903762043093) (lf 136903762043093)) (node (lf 2040055) (lf 765702103586127908) (lf 2040055) (lf 2040055)))) (node (node (node (lf 11342585993) (lf 3293455) (lf 11342585993) (lf 11342585993)) (node (lf 56628540203047) (lf 13690830872) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295801989) (lf 9150503893848021368884) (lf 14295801989) (lf 14295801989)) (node (lf 8634112179769926238370) (lf 7969669054559328321544) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1543675923) (lf 3178821) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 810733700873879580) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 100344827939109294114897932) (lf 125356808634426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261412394) (lf 6493929535256949604372) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5972893705) (lf 3506539) (lf 5972893705) (lf 5972893705)) (node (lf 97318390276241) (lf 8633886966795087544360) (lf 97318390276241) (lf 97318390276241)) (node (lf 9002984002601856041108) (lf 126458870415456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856716849) (lf 8781623039076013375510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (node (lf 94905178115550791936065562) (lf 123156845821996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 9150639019429028773972) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284696) (lf 882802289357127728) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 1335429) (lf 1810621) (lf 8191327254005001420868) (lf 1335429)) (node (lf 2886000675) (lf 1008892084880637976) (lf 2886000675) (lf 2886000675)) (node (lf 851282596235411612) (lf 8412679162496524402732) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 53332690034767) (lf 1117018059967332442) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 918820095555379332) (lf 3244321) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 2751782949) (lf 1080980466318344216) (lf 2751782949) (lf 2751782949)) (node (lf 15503909063) (lf 8855464075059188760628) (lf 15503909063) (lf 15503909063)) (node (lf 61029942616135) (lf 6051198665889813790732) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136283283) (lf 3293521) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915460059301) (lf 117658213859356) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 1053944574500356154) (lf 7449731143) (lf 7449731143)) (node (lf 7315693645) (lf 891794097059708948) (lf 7315693645) (lf 7315693645))) (node (node (lf 33537319477275) (lf 3449251) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568025196665124454420) (lf 7896161319033439420456) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 9150539935839179931724) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007715) (lf 747685506053357600) (lf 1007715) (lf 1007715)))) (node (node (node (lf 4630814725) (lf 2105569) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404677) (lf 963864884028997656) (lf 55528357404677) (lf 55528357404677)) (node (lf 5033746499) (lf 8855491092258906521644) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 9150639028225121796196) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302673) (lf 3522861) (lf 1302673) (lf 1302673)) (node (lf 7046832169) (lf 1080989262411497496) (lf 7046832169) (lf 7046832169)) (node (lf 58829979623499) (lf 128655075131446) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 675616915288408076) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517546404981246148614) (lf 3473755) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7449485359) (lf 8265096193911231774748) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 123158993305676) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929839) (lf 7969714098252183502870) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 121506840682637) (lf 1105944) (lf 121506840682637) (lf 121506840682637)) (node (lf 135802505322663) (lf 9150620980841263448104) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 8634112166567665778764) (lf 66526426882133) (lf 66526426882133)) (node (lf 958517) (lf 909815091028377632) (lf 958517) (lf 958517)))) (node (node (node (lf 1122439) (lf 3227913) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 12214255640) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918561476612) (lf 12080332852) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913040483) (lf 87969185464352) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957257) (lf 3391803) (lf 5435957257) (lf 5435957257)) (node (lf 58827831861283) (lf 6641602571436743295004) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 8634085132875273601078) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 7305703363693911605260) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 48930482233367) (lf 3506533) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040583343) (lf 8855473069064303984668) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 125358687682646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194319) (lf 855766399552307222) (lf 16175194319) (lf 16175194319))) (node (node (lf 4228112407) (lf 14227767303) (lf 4228112407) (lf 4228112407)) (node (lf 8120508441) (lf 9150404810258172526636) (lf 8120508441) (lf 8120508441)) (node (lf 15101272277) (lf 8412724220483030745172) (lf 15101272277) (lf 15101272277)) (node (lf 2023655) (lf 792724800862027814) (lf 2023655) (lf 2023655)))) (node (node (node (lf 352267) (lf 3211543) (lf 352267) (lf 352267)) (node (lf 88859811120685952419553286) (lf 15033171992) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907840311429) (lf 8634031088580233429044) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930162274341) (lf 720650714149552136) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 8633886960198017777692) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849485) (lf 136351925076026) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411962027) (lf 7969687075554907602964) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (node (lf 797232803100295312) (lf 8633913988392851816488) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 126459138850916) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510992432) (lf 7305631313796454940698) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 53328528793625) (lf 1080980467862077524) (lf 53328528793625) (lf 53328528793625)) (node (lf 104466222637210) (lf 131952938975276) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869853) (lf 8855446079352376918102) (lf 6241869853) (lf 6241869853)) (node (lf 1007707) (lf 891809490222497840) (lf 1007707) (lf 1007707)))))) (node (node (node (node (node (lf 155653) (lf 761917) (lf 96764003221552) (lf 155653)) (node (lf 87046200935750735069642768) (lf 1117015860944044043) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4094124077) (lf 8412634126500250615852) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 9150621006130030886998) (lf 6241820701) (lf 6241820701))) (node (node (lf 81000833945388945089052676) (lf 3162395) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338443943) (lf 16643981336) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 1008905279020679220) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307497681093) (lf 738665112659066888) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 14161240211) (lf 3162443) (lf 14161240211) (lf 14161240211)) (node (lf 33538124898341) (lf 102265050841116) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854107422429315212) (lf 8855355991966666555450) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458493610) (lf 8191075026037589147668) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (node (lf 1080961228892078224) (lf 11275026472) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 65427317907527) (lf 131956831289446) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507124990128) (lf 8781370839695903424538) (lf 132507124990128) (lf 132507124990128)))) (node (node (node (lf 1335443) (lf 17248805055) (lf 108858631127110) (lf 1335443)) (node (lf 15235080355) (lf 1116978477548142616) (lf 15235080355) (lf 15235080355)) (node (lf 11732412989545260630046) (lf 1116987273641672748) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393488019486) (lf 1117021358502264922) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 57727649128487) (lf 1053959967663112216) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564253833) (lf 8855491096656953032756) (lf 14564253833) (lf 14564253833)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 810733704834072708) (lf 3473749) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 130303739076749) (lf 128653330300956) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 8634103149472806371386) (lf 14966972615) (lf 14966972615)) (node (lf 15906726093) (lf 8191327227616722354196) (lf 15906726093) (lf 15906726093))) (node (node (lf 33537319477269) (lf 3375485) (lf 33537319477269) (lf 33537319477269)) (node (lf 1098981675319459988) (lf 8265105207707556298792) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804653068487) (lf 1053954470105006156) (lf 135804653068487) (lf 135804653068487)) (node (lf 111830139851395718072385586) (lf 792721500716531744) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 125905424130211) (lf 1116987273641295896) (lf 125905424130211) (lf 125905424130211)) (node (lf 13624729795) (lf 8264961099116549947444) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 9150666053121420951658) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 97318121824393) (lf 1117021358502264856) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291233317385855918090) (lf 8486421108292781178934) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1108016365720617126) (lf 7969687071156861091852) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 118209782210711) (lf 3318163) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468967) (lf 9150539909450900865052) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 136353133035596) (lf 6107586627) (lf 6107586627)) (node (lf 110620845065368920025317422) (lf 7969741119849947774998) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8117414157133615939724) (lf 11275395112) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 135252682399894) (lf 7822230229749414133804) (lf 135252682399894) (lf 135252682399894)) (node (lf 66526963769429) (lf 9150666036628746534988) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 1071944679627030560) (lf 2023543) (lf 2023543)))) (node (node (node (lf 79790579942186610048679940) (lf 3195149) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 1053942375476805656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289283) (lf 131953475846196) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 6051162634893771505672) (lf 15369789635) (lf 15369789635))) (node (node (lf 10805715085) (lf 3162431) (lf 10805715085) (lf 10805715085)) (node (lf 102815948431523) (lf 8412490002516081475612) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 8855491097756464660534) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860028456) (lf 891789697402585100) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 2214797333) (lf 3228009) (lf 2214797333) (lf 2214797333)) (node (lf 91882494582086001678942224) (lf 94569274638376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 15033172058) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040943791) (lf 7969885235038023893014) (lf 16040943791) (lf 16040943791))) (node (node (lf 12819112095) (lf 15033491552) (lf 12819112095) (lf 12819112095)) (node (lf 33539064422427) (lf 8633913990591875072044) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398212635) (lf 8634103163766457532500) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577650871) (lf 7969786166841337839658) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 286731) (lf 2105565) (lf 104460584615998) (lf 286731)) (node (lf 88521290514576) (lf 1117021359509012586) (lf 88521290514576) (lf 88521290514576)) (node (lf 4094009373) (lf 8265096202707324796972) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1035951066443415642) (lf 15101304989) (lf 15101304989))) (node (node (lf 112710479126669) (lf 3326235) (lf 112710479126669) (lf 112710479126669)) (node (lf 6715398561535624495238) (lf 1117004865827602456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504854511622) (lf 1080962874132348980) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099008066820260036) (lf 6494019600652427411464) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 46731190542357) (lf 3391821) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055082509) (lf 8412553052910864777244) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8634031091878768312378) (lf 5436465223) (lf 5436465223)) (node (lf 7584194667) (lf 7969759133148945661972) (lf 7584194667) (lf 7584194667))) (node (node (lf 86871888846994) (lf 3424627) (lf 86871888846994) (lf 86871888846994)) (node (lf 1482805) (lf 128654135607336) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 136355548954736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974965) (lf 891797395594592282) (lf 974965) (lf 974965)))) (node (node (node (lf 1089541) (lf 140753999085790) (lf 1071965570348154950) (lf 1089541)) (node (lf 29140078338083) (lf 1008898681950502936) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325087) (lf 9150593961442522431532) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 8855473106447699329120) (lf 15101321375) (lf 15101321375))) (node (node (lf 647179) (lf 3260711) (lf 647179) (lf 647179)) (node (lf 3288670245) (lf 136347495645208) (lf 3288670245) (lf 3288670245)) (node (lf 13289160840) (lf 112162400469046) (lf 13289160840) (lf 13289160840)) (node (lf 108203214755541699262988326) (lf 7969660049559096819724) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8707709976289488486540) (lf 918820091930968092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 8855473085556978401338) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 693636811356061718) (lf 16175177901) (lf 16175177901))) (node (node (lf 85837127663781805736230924) (lf 3473789) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309015) (lf 1116985074618417192) (lf 4228309015) (lf 4228309015)) (node (lf 8191327264458147414166) (lf 8486511192379956658252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 882793493264105504) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 13221666949) (lf 13221666949)) (node (lf 99517413531813) (lf 963869282075574296) (lf 99517413531813) (lf 99517413531813)) (node (lf 15235375299) (lf 7822257255745224917044) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942040) (lf 720652914045222924) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 792726454291169416) (lf 92369446043676) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206375243971) (lf 8412670160794827784246) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273498665) (lf 720652911562194956) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 963870386419851398) (lf 3490145) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 125358553464916) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090855) (lf 7453277321781414592534) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214846491) (lf 1116987274648551468) (lf 2214846491) (lf 2214846491)) (node (lf 8120623157) (lf 8633886968994110799916) (lf 8120623157) (lf 8120623157)) (node (lf 12691900407449987498008) (lf 9150548947436481200212) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 7986798679) (lf 7969741127546529169444) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9740061028098951421958) (lf 3211535) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1368103) (lf 102260621656088) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 8486421107193269551156) (lf 15369609413) (lf 15369609413)) (node (lf 15504007331) (lf 5903624711100845686792) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879587985) (lf 3326271) (lf 11879587985) (lf 11879587985)) (node (lf 129204361715875) (lf 9150359765465805717532) (lf 129204361715875) (lf 129204361715875)) (node (lf 100344827939109294114947140) (lf 117660227125306) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 58830516477995) (lf 76972793921548) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214797321) (lf 3391851) (lf 2214797321) (lf 2214797321)) (node (lf 97318524526761) (lf 98967321215016) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510599237781) (lf 16107044954) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 82470352060438) (lf 1974385) (lf 1974385))) (node (node (lf 14966579355) (lf 16107044871) (lf 14966579355) (lf 14966579355)) (node (lf 32439015923739) (lf 116559775957036) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 8855473099850629562452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164312) (lf 93465468338218) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 548899) (lf 2007229) (lf 8781560013969997512772) (lf 548899)) (node (lf 1335331) (lf 918820090991050776) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 8855392013067104190508) (lf 12685058221) (lf 12685058221)) (node (lf 1008927826794610844) (lf 1035953265466703962) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112711552835717) (lf 3522845) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486322024707295297670) (lf 1026937269984591896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777987) (lf 9150593965840568942644) (lf 15503777987) (lf 15503777987)) (node (lf 1099008066820014244) (lf 5534689831825006821388) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390292645) (lf 9150422815860589019164) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8634040099078023069754) (lf 6375989323) (lf 6375989323)) (node (lf 7584194661) (lf 8781442893991406600212) (lf 7584194661) (lf 7584194661))) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (node (lf 4094074917) (lf 8265060171711282511912) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881991) (lf 8486457149184428113996) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 972862188887408666) (lf 974947) (lf 974947)))) (node (node (node (lf 1409392645) (lf 135255903944894) (lf 130849266532432) (lf 1409392645)) (node (lf 55528894308389) (lf 810742494416699416) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 8634112148975479734316) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8855473108646722584676) (lf 1843297) (lf 1843297))) (node (node (lf 647215) (lf 3244331) (lf 647215) (lf 647215)) (node (lf 7046766629) (lf 1080987063388209176) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 6493929530858903093260) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 47832447000599) (lf 3359067) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719403) (lf 8855355975473992138780) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078771728) (lf 116561923440716) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855504637150434525356) (lf 6493974572352735019030) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 121506572230805) (lf 92361661284363) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638307581975) (lf 8855464068462118993960) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 8634103159368411021388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991349) (lf 891800692518862880) (lf 991349) (lf 991349)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 1053941275965161496) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042086981) (lf 112162266251316) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909216) (lf 972858891627593748) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 5435957261) (lf 3277113) (lf 5435957261) (lf 5435957261)) (node (lf 1400875) (lf 8412471988117571960860) (lf 1400875) (lf 1400875)) (node (lf 128656686547147) (lf 9150548930943806783542) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642341) (lf 738667311682322444) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 48929945346069) (lf 3391845) (lf 48929945346069) (lf 48929945346069)) (node (lf 16040452267) (lf 8486529180390187106332) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 136353669906516) (lf 1744981) (lf 1744981)) (node (lf 16175194343) (lf 792716004769005590) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080595991) (lf 12214919222) (lf 2080595991) (lf 2080595991)) (node (lf 3557105689) (lf 8412535047308448284716) (lf 3557105689) (lf 3557105689)) (node (lf 15101272279) (lf 1053958868151517268) (lf 15101272279) (lf 15101272279)) (node (lf 16712130791) (lf 7969786163542802956324) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 756683911430455428) (lf 3326223) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88858040197222780681601030) (lf 14227767320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543813) (lf 954862083089530932) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 675614717875765256) (lf 1876069) (lf 1876069))) (node (node (lf 1812111379) (lf 3195205) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 8264952078723155656732) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 121509793849541) (lf 126456320278586) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288167125515646877738) (lf 7969669061156398088212) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 8855247895680004816936) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002017000365523092) (lf 128657893703776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 999881587628425238) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140627843104918) (lf 16643981323) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 125355869110316) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321755) (lf 9150666041026793046100) (lf 6510321755) (lf 6510321755)) (node (lf 136905708437720) (lf 7453376415266868084784) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 1597573) (lf 1153055660864929980) (lf 909835981749305414) (lf 1597573)) (node (lf 11208532131) (lf 1026906483658555416) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 53332690034719) (lf 1053968763756265562) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 918828891648401540) (lf 3277089) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 22542605918217) (lf 1117009263874179096) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044291) (lf 9150611980239078457396) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616103) (lf 6124985642184786214924) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 99516339626117) (lf 3342673) (lf 99516339626117) (lf 99516339626117)) (node (lf 95119232770189) (lf 10469720092) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1080966172667232314) (lf 7449862223) (lf 7449862223)) (node (lf 7315693613) (lf 909808493958610964) (lf 7315693613) (lf 7315693613))) (node (node (lf 51129505521691) (lf 3473785) (lf 51129505521691) (lf 51129505521691)) (node (lf 103915996881045) (lf 954855486019764264) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 8265105227498765598796) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007699) (lf 7969759139746015428640) (lf 1007699) (lf 1007699)))) (node (node (node (lf 9463472261) (lf 17249018097) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 94564040146968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 9150638997438796218412) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800657) (lf 9150666049822886068324) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1433745) (lf 3178801) (lf 1433745) (lf 1433745)) (node (lf 57727649128457) (lf 1117018059967332376) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979639883) (lf 131953610063926) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720846534) (lf 675616916899020812) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 84023517546408279848181766) (lf 3490139) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3154468903) (lf 8412670146501176623132) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 125358016593996) (lf 6107603027) (lf 6107603027)) (node (lf 62129856897103) (lf 8191075027137100775446) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 121506572181645) (lf 196619) (lf 121506572181645) (lf 121506572181645)) (node (lf 135802505322647) (lf 9150638995239772962856) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 8855473095452583051340) (lf 48934106603545) (lf 48934106603545)) (node (lf 2040053) (lf 7969903254934091546656) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1237127) (lf 3260681) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 918834384642424856) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512599404548) (lf 123157382692916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181475939) (lf 972870985852846122) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288604689) (lf 3440955) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 94568469331996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 8486529194683838267446) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860044900) (lf 792710505600253964) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1677910025) (lf 3359079) (lf 1677910025) (lf 1677910025)) (node (lf 1450033) (lf 9150620974244193681436) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 126458199326806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 7453367393773962166294) (lf 16175194287) (lf 16175194287))) (node (node (lf 6375596055) (lf 14228185172) (lf 6375596055) (lf 6375596055)) (node (lf 1405152774043533336) (lf 102266124582956) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 136904298930389) (lf 8486511196778003169364) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023639) (lf 7969849215037097885734) (lf 2023639) (lf 2023639)))) (node (node (node (lf 614411) (lf 3227927) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 15301640216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 8855392017465150701620) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280644) (lf 6125057697579801018376) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 7822338323837052616762) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407411765419) (lf 7305631310497920057364) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 85231410240267290920763402) (lf 3309935) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1080961229026328744) (lf 9150422822457658785832) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232775720983) (lf 128658162139236) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510795824) (lf 720660608143589402) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 53328528777241) (lf 1117010364392734806) (lf 53328528777241) (lf 53328528777241)) (node (lf 103366643761306) (lf 136350985551916) (lf 103366643761306) (lf 103366643761306)) (node (lf 6510321749) (lf 9150593984532266614870) (lf 6510321749) (lf 6510321749)) (node (lf 1007675) (lf 8781541988576371720240) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 286725) (lf 14020074998952721350716) (lf 8191327243009885143088) (lf 286725)) (node (lf 10625756950164884619280) (lf 1080990363466727526) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4094124061) (lf 8633995055385167888428) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 9150639020528540401750) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3195163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875314855) (lf 963882476215304216) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027664488512300269574) (lf 1026919677798596660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307497681061) (lf 6494001586253917896712) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 945840594210685075) (lf 3195211) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 24741897609229) (lf 7822257242551085383708) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097415308) (lf 7896161328929044070458) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1062978719843958954) (lf 720657311219318804) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421747) (lf 123156577386536) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 136354877866086) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731837104) (lf 765696606027989018) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1597587) (lf 16577847519) (lf 1071965570347958342) (lf 1597587)) (node (lf 15235113123) (lf 819747494782369816) (lf 15235113123) (lf 15235113123)) (node (lf 105015911309471) (lf 8412724198492798189612) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913148743045081579550) (lf 1117024657037197402) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 647185) (lf 3162407) (lf 647185) (lf 647185)) (node (lf 2751782921) (lf 1080981565829988376) (lf 2751782921) (lf 2751782921)) (node (lf 14564237449) (lf 9150639001836842729524) (lf 14564237449) (lf 14564237449)) (node (lf 65427854647335) (lf 7305577262904345001996) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 954848892909928580) (lf 3490133) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6936768500368374268044) (lf 131951865233436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 8855464078357723643962) (lf 16040714439) (lf 16040714439)) (node (lf 15906726061) (lf 972858890352525332) (lf 15906726061) (lf 15906726061))) (node (node (lf 85837127663781805736280084) (lf 3391869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1499191) (lf 8412679160297501147176) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1080976068271882316) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 7969786161343779700768) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 837768490630152216) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 8633895980591412068404) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600452128) (lf 666609718516678668) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1433759) (lf 3326257) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 1117024657037197336) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385788735498) (lf 9150503894947532996662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 693631315408535564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 819742003734659206) (lf 3342687) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7449600047) (lf 1053928081825939484) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 117661971955796) (lf 6107586579) (lf 6107586579)) (node (lf 13503521126143666798638) (lf 765694407004733462) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 8117414155484147122316) (lf 1080956277062172679) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 135252212498582) (lf 7896017206044386557996) (lf 135252212498582) (lf 135252212498582)) (node (lf 53332287332377) (lf 8265105231896812109908) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 972865487422292000) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 9739988966106397196292) (lf 3260685) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526037914533249156) (lf 1116992771199516696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 136351522422836) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 6272523563778688778248) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879456909) (lf 3244351) (lf 11879456909) (lf 11879456909)) (node (lf 129204227498147) (lf 8486276978811053899804) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928551710733) (lf 9150639002936354357302) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 891789699013197836) (lf 1925227) (lf 1925227))) (node (node (lf 48930482233365) (lf 3309929) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124826914795126800) (lf 8412490009113151242280) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 15301640282) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040911055) (lf 891795196571336726) (lf 16040911055) (lf 16040911055))) (node (node (lf 14966595743) (lf 15436144742) (lf 14966595743) (lf 14966595743)) (node (lf 34638576115755) (lf 8855274919476792344620) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 8855464092651374805076) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 792726999885283370) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548875) (lf 2105533) (lf 972881980096708670) (lf 548875)) (node (lf 123156108132508) (lf 1117024658043895920) (lf 123156108132508) (lf 123156108132508)) (node (lf 12685107381) (lf 8412670155297269645356) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 1053965465221333082) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3375389) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486285992611741450374) (lf 963886874261880856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 1116991671688183860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820260004) (lf 7969786148149640167432) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 46732801155093) (lf 3457357) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538124849165) (lf 8486340029205837201436) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005711) (lf 9150539925943575281722) (lf 6376005711) (lf 6376005711)) (node (lf 7315742821) (lf 7453277320681902964756) (lf 7315742821) (lf 7315742821))) (node (node (lf 102265185861787) (lf 3473779) (lf 102265185861787) (lf 102265185861787)) (node (lf 3557187621) (lf 131952670539816) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215052822) (lf 954875277229064268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958563) (lf 8781541976481743814682) (lf 958563) (lf 958563)))) (node (node (node (lf 1409359877) (lf 140753999085758) (lf 111057654382666) (lf 1409359877)) (node (lf 55528357404707) (lf 1026913080728420376) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819292335) (lf 8634103141776224976940) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 9150621011627589025888) (lf 14967038159) (lf 14967038159))) (node (node (lf 385031) (lf 3309863) (lf 385031) (lf 385031)) (node (lf 26940786647049) (lf 1026943867054456856) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760544960648) (lf 116560447045686) (lf 118760544960648) (lf 118760544960648)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 954862087519248516) (lf 3424599) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 8855491099955487916090) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676941) (lf 7969687076654419230742) (lf 15906676941) (lf 15906676941))) (node (node (lf 88521223397525) (lf 3506557) (lf 88521223397525) (lf 88521223397525)) (node (lf 3691307031) (lf 8412724196293774934056) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571222) (lf 8634085144969901506636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 7969876233336327274528) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552453) (lf 98962086723608) (lf 95119098552453) (lf 95119098552453)) (node (lf 8338874188302428700867) (lf 8412553066105004310580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 720652914447876108) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 92919873962120) (lf 7527028272577902870556) (lf 92919873962120) (lf 92919873962120)) (node (lf 129206509461699) (lf 8486457137089800208438) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642343) (lf 7969714092754625363980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040468655) (lf 8634085118581622439964) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 126458065109076) (lf 14430134467) (lf 14430134467)) (node (lf 16175194347) (lf 792716003158392854) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214846487) (lf 12080021511) (lf 2214846487) (lf 2214846487)) (node (lf 3691323417) (lf 8855247897879028072492) (lf 3691323417) (lf 3691323417)) (node (lf 123709622509781) (lf 1008922871206723668) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 747687705076613156) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 9731907717) (lf 3244303) (lf 9731907717) (lf 9731907717)) (node (lf 56628003282983) (lf 1053944574500093976) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758931077) (lf 8633995059783214399540) (lf 13758931077) (lf 13758931077)) (node (lf 15772442819) (lf 7969660047360073564168) (lf 15772442819) (lf 15772442819))) (node (node (lf 792721505079361672) (lf 3350935) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 129205167055019) (lf 98966515908636) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114947084) (lf 12482986042) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261609034) (lf 972854492306014220) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 48930482233353) (lf 3441003) (lf 48930482233353) (lf 48930482233353)) (node (lf 132503030849709) (lf 8412526037910170271784) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406084) (lf 16643981402) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 1071939182068891670) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12819095703) (lf 16107233392) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665770) (lf 117659287601196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 9150621005030519259220) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284696) (lf 972870984980430890) (lf 1153058410315284696) (lf 1153058410315284696))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1941725) (lf 999906875724660804) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 954848888546885656) (lf 2617548835) (lf 2617548835)) (node (lf 12685058205) (lf 9150539918246993887276) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1053967664244621402) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3178785) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 1035944469373550616) (lf 1384489) (lf 1384489)) (node (lf 14430101703) (lf 8486529193584326639668) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3244369) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390292621) (lf 112160655638556) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1008908577555562554) (lf 7449731147) (lf 7449731147)) (node (lf 7584194637) (lf 855765300040679444) (lf 7584194637) (lf 7584194637))) (node (node (lf 18143888236565) (lf 3408249) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074901) (lf 8855355982071061905448) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881943) (lf 8634031101774372962380) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 7969732118148251156512) (lf 974931) (lf 974931)))) (node (node (node (lf 2483134469) (lf 2105593) (lf 999917871512141912) (lf 2483134469)) (node (lf 29140078338053) (lf 11543085080) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294659) (lf 8855473077860397006892) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 9150621013826612281444) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81605370723245044590002182) (lf 3309867) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 57727112224777) (lf 1117015860944044056) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829174317131) (lf 125356540198966) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805726941351) (lf 7231799293808627335180) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84022336846697872777953286) (lf 3391835) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719399) (lf 9150503880653881835548) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078755344) (lf 117661435084876) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1957999) (lf 7305631311597431685142) (lf 1957999) (lf 1957999))) (node (node (lf 88521223348365) (lf 100064618266648) (lf 88521223348365) (lf 88521223348365)) (node (lf 65425170161703) (lf 9150611973642008690728) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 8855464088253328293964) (lf 1777753) (lf 1777753)) (node (lf 958565) (lf 891800694129475616) (lf 958565) (lf 958565)))) (node (node (node (lf 319495) (lf 3178761) (lf 319495) (lf 319495)) (node (lf 125905424130181) (lf 1080962874132037656) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412128261) (lf 116560312827956) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214430691488) (lf 909809595953266710) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 2214731785) (lf 3309881) (lf 2214731785) (lf 2214731785)) (node (lf 58827831877675) (lf 8855193845887406506012) (lf 58827831877675) (lf 58827831877675)) (node (lf 128656552321218) (lf 1008906378532306998) (lf 128656552321218) (lf 128656552321218)) (node (lf 62129454227497) (lf 7969759128750899150860) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 18143619768329) (lf 3424613) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 8855464061865049227292) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 14362034262) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058063) (lf 8781442895090918227990) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 4228112411) (lf 12214255627) (lf 4228112411) (lf 4228112411)) (node (lf 8120606761) (lf 8633895976193365557292) (lf 8120606761) (lf 8120606761)) (node (lf 136904298930391) (lf 1080980466318393428) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 792723701350400036) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 106507) (lf 3195157) (lf 106507) (lf 106507)) (node (lf 88859811084653856798556166) (lf 14362001432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 8412670159695316156468) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139264549) (lf 6125039683181291503624) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 8412526031313100505116) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130305886871749) (lf 128655343566906) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900334251) (lf 675621314945531924) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 32437673631771) (lf 3244399) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030833297) (lf 100066832859176) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 131956428636256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129454063665) (lf 1071939182069088278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1318945) (lf 1080976068271767559) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 126455380754476) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869909) (lf 1117010363385856086) (lf 6241869909) (lf 6241869909)) (node (lf 140754200461528) (lf 891809488611885104) (lf 140754200461528) (lf 140754200461528))))) (node (node (node (node (lf 1204359) (lf 17249001711) (lf 7969903275824812474438) (lf 1204359)) (node (lf 11476967587) (lf 1035913683047514136) (lf 11476967587) (lf 11476967587)) (node (lf 11732412989545260630046) (lf 1026915279752085548) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690001999) (lf 1080990361923141722) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 918828892453732493) (lf 3293473) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727112241189) (lf 1008923970718318616) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 8634112153373526245428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65427989127239) (lf 6272559594774731063308) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 117108525670533) (lf 3375445) (lf 117108525670533) (lf 117108525670533)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 1116994970223067194) (lf 13893198023) (lf 13893198023)) (node (lf 7315497005) (lf 972858889278717972) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944730714125) (lf 3506553) (lf 15944730714125) (lf 15944730714125)) (node (lf 134153036538020) (lf 8265096200508301541416) (lf 134153036538020) (lf 134153036538020)) (node (lf 122609976631495) (lf 1008918473160212556) (lf 122609976631495) (lf 122609976631495)) (node (lf 811091) (lf 765699904562872352) (lf 811091) (lf 811091)))) (node (node (node (lf 10000343173) (lf 17249018081) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 1008900880973791256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 9150666019036560490540) (lf 13624713411) (lf 13624713411)) (node (lf 53332555735073) (lf 8855491124144743727206) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1695889) (lf 3211569) (lf 1695889) (lf 1695889)) (node (lf 7046766601) (lf 1080990361923141656) (lf 7046766601) (lf 7046766601)) (node (lf 58829979607107) (lf 136351656640566) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108016365720846502) (lf 6493947545257412608012) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 84023517546408279781031942) (lf 3162463) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243499) (lf 8486457122796149047324) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 126457528238156) (lf 6107619411) (lf 6107619411)) (node (lf 62129856897071) (lf 720658410730946582) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6936696433977169445004) (lf 123151744958471) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 135801968320663) (lf 9150666016837537234984) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 9150621000632472748108) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007269) (lf 8781559994178788212768) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1368199) (lf 3293449) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 954863182198259736) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758931139) (lf 125356405981236) (lf 13758931139) (lf 13758931139)) (node (lf 7181492323) (lf 972874284387729456) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436088337) (lf 3473723) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 7527046286976412385308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 8634103147273783115830) (lf 59928820162635) (lf 59928820162635)) (node (lf 13282160193960349040680) (lf 7969786150348663422988) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 48929945346057) (lf 3424615) (lf 48929945346057) (lf 48929945346057)) (node (lf 62125695672361) (lf 8855491083462813499420) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 128657222615126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040943847) (lf 882787995705966614) (lf 16040943847) (lf 16040943847))) (node (node (lf 6375858207) (lf 14227767307) (lf 6375858207) (lf 6375858207)) (node (lf 1405189058061467672) (lf 7822257251347178405932) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 16711885013) (lf 8634085149367948017748) (lf 16711885013) (lf 16711885013)) (node (lf 2023607) (lf 972868785957175334) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (node (lf 100616656707747) (lf 15435874328) (lf 100616656707747) (lf 100616656707747)) (node (lf 8412670172895966150788) (lf 9150539922645040398388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280612) (lf 6272631650169745866760) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3260743) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131685) (lf 7527091322972686172188) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 918836584605384762) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 129207851638955) (lf 7453205263087864905748) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 85232590831888008332066826) (lf 3342703) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855234388183685070992) (lf 112161460944936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 131956697071716) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 7969714100451206758426) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 53328528777233) (lf 131948912263175) (lf 53328528777233) (lf 53328528777233)) (node (lf 104466155389082) (lf 7822338316140471222316) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510321741) (lf 8634103164865969160278) (lf 6510321741) (lf 6510321741)) (node (lf 1007709) (lf 909823887121399856) (lf 1007709) (lf 1007709)))))) (node (node (node (node (node (lf 548869) (lf 2105589) (lf 972874283515314224) (lf 548869)) (node (lf 123705863954589) (lf 1117019160485757030) (lf 123705863954589) (lf 123705863954589)) (node (lf 4094074925) (lf 8855355984270085161004) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 9150666042126304673878) (lf 15101305045) (lf 15101305045))) (node (node (lf 112709673787525) (lf 3244315) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005875298467) (lf 112156226453528) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106338197510) (lf 1035926877187555380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 7969741112153366380552) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 33538124898317) (lf 837755298638151708) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 954865381624414266) (lf 1695823) (lf 1695823)) (node (lf 1071985919098699946) (lf 7969732111551181389844) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 102815008776339) (lf 3359091) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959857203) (lf 125355600674856) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 131957099724906) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663541424) (lf 792718202181648410) (lf 140753663541424) (lf 140753663541424)))) (node (node (node (lf 1597603) (lf 16577847487) (lf 972886378143219782) (lf 1597603)) (node (lf 1017906985415508131) (lf 11274616856) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 12819325111) (lf 8634085127377715462188) (lf 12819325111) (lf 12819325111)) (node (lf 15101321431) (lf 8855464099248444571744) (lf 15101321431) (lf 15101321431))) (node (node (lf 253963) (lf 3211559) (lf 253963) (lf 253963)) (node (lf 7046766631) (lf 1117010363385823256) (lf 7046766631) (lf 7046766631)) (node (lf 14497136836) (lf 9150666023434607001652) (lf 14497136836) (lf 14497136836)) (node (lf 108203214782563847118798918) (lf 7453151215494289850380) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 954862087519248530) (lf 3539285) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8707709976289488486564) (lf 136349911810076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 9150611983537613340730) (lf 16040845519) (lf 16040845519)) (node (lf 16175177957) (lf 999880488116797460) (lf 16175177957) (lf 16175177957))) (node (node (lf 85837127663781805736280076) (lf 3416479) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3691405335) (lf 9150548923247225389096) (lf 3691405335) (lf 3691405335)) (node (lf 135804116066455) (lf 1117004865827717196) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 792721502327144480) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 12080021528) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 8855256909476329340980) (lf 15235342531) (lf 15235342531)) (node (lf 12986944727638820388896) (lf 1103463281961631756) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1695903) (lf 3375413) (lf 1695903) (lf 1695903)) (node (lf 792726454291169416) (lf 6346436651858344083484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 113813212455107) (lf 954863182601158710) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454243941) (lf 6493974566855176880140) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 963857191810515078) (lf 3375457) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879702699) (lf 1080949679992815644) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 14227816532) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143398363182) (lf 7231916392896497319958) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8117414157133615890572) (lf 1080956277062172683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1107989974220062870) (lf 810742496966901804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426865689) (lf 8486466160781729382484) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147479) (lf 1071944679627227168) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 9740061023700435124228) (lf 3326221) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526040113556504708) (lf 12482723864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 918833286070501428) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 6493884492663606050824) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715081) (lf 3277119) (lf 10805715081) (lf 10805715081)) (node (lf 129205167038635) (lf 8633850931400998748188) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162629) (lf 112162668904506) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564976683) (lf 8781541968785162420236) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1677893641) (lf 3342697) (lf 1677893641) (lf 1677893641)) (node (lf 11216124826914795094032) (lf 8855211866882985787432) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785941) (lf 15435874394) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040911023) (lf 909809595080851478) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671579287) (lf 15435874315) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 9150422824656682041388) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 9150611997831264501844) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147481) (lf 891806191687614506) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 286739) (lf 2007277) (lf 891820483728162884) (lf 286739)) (node (lf 123156108132496) (lf 774704900767711256) (lf 123156108132496) (lf 123156108132496)) (node (lf 12685107373) (lf 8486457131592242069548) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 1080987063388209242) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3440925) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322021408760414342) (lf 116554273030168) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165251) (lf 8412724202890844700724) (lf 13893165251) (lf 13893165251)) (node (lf 1099004218327990436) (lf 792708308187611144) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 46731190509573) (lf 3490125) (lf 46731190509573) (lf 46731190509573)) (node (lf 90673421238059478307651620) (lf 8633913981795782049820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747535) (lf 963872580879171642) (lf 7449747535) (lf 7449747535)) (node (lf 7315742797) (lf 7969786154746709934100) (lf 7315742797) (lf 7315742797))) (node (node (lf 102265051635858) (lf 3506547) (lf 102265051635858) (lf 102265051635858)) (node (lf 3557187605) (lf 136350717116456) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748167) (lf 8265096220299510841420) (lf 119311441748167) (lf 119311441748167)) (node (lf 958547) (lf 8781559990880253329434) (lf 958547) (lf 958547)))) (node (node (node (lf 2483101701) (lf 140753998954686) (lf 972888577166475338) (lf 2483101701)) (node (lf 55528894275619) (lf 1080956277062172696) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819292319) (lf 8855464070661142249516) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 9150639026026098540640) (lf 14967038111) (lf 14967038111))) (node (node (lf 385055) (lf 3326247) (lf 385055) (lf 385055)) (node (lf 57727649128485) (lf 1035951066443415576) (lf 57727649128485) (lf 57727649128485)) (node (lf 14497136776) (lf 117659958689846) (lf 14497136776) (lf 14497136776)) (node (lf 131407143526567) (lf 666609717644263436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488437388) (lf 8412634117704157593628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502292496) (lf 9150639005135377612858) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906676909) (lf 693636812966674454) (lf 15906676909) (lf 15906676909))) (node (node (lf 88521223397517) (lf 3539325) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638307680295) (lf 9150593959243499175976) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 8855446073854818779212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 8191237162221244547104) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 1008905279020367896) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 8633913994989921583156) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 882782501033508876) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 2214731789) (lf 3178809) (lf 2214731789) (lf 2214731789)) (node (lf 96768366002312) (lf 7822176177757792567324) (lf 96768366002312) (lf 96768366002312)) (node (lf 113263389532354) (lf 9150539923744552026166) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129454243881) (lf 720652913172807692) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 18143619768341) (lf 3539297) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 8855446047466539712540) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 128657088397396) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090831) (lf 7969786155846221561878) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 4228128799) (lf 12080701492) (lf 4228128799) (lf 4228128799)) (node (lf 8120623145) (lf 9150395803058917769260) (lf 8120623145) (lf 8120623145)) (node (lf 14564384981) (lf 1026937269984641108) (lf 14564384981) (lf 14564384981)) (node (lf 7986667575) (lf 7969759141945038684196) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11342520453) (lf 3260687) (lf 11342520453) (lf 11342520453)) (node (lf 56628540153895) (lf 1116994970222805016) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369674949) (lf 8855355988668131672116) (lf 15369674949) (lf 15369674949)) (node (lf 15772442787) (lf 5903633718300100444168) (lf 15772442787) (lf 15772442787))) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 7822230220953321111580) (lf 129205167022243) (lf 129205167022243)) (node (lf 100344827939107644646129676) (lf 123157785346106) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261609002) (lf 5903633724897170210836) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 5972959257) (lf 3457387) (lf 5972959257) (lf 5972959257)) (node (lf 132503030849705) (lf 8486313014205142695976) (lf 132503030849705) (lf 132503030849705)) (node (lf 9003002018649834406036) (lf 125359358771296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 972859989864153110) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (node (lf 94905178124558541550665754) (lf 11543461932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 8855491114249139077204) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140754200477940) (lf 7305793455477668479024) (lf 140754200477940) (lf 140754200477940))))) (node (node (node (node (lf 1204357) (lf 1941693) (lf 1071964470836330564) (lf 1204357)) (node (lf 2885984291) (lf 963856087935844376) (lf 2885984291) (lf 2885984291)) (node (lf 12684992669) (lf 8265105209906579554348) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034775) (lf 1080989262411497562) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 774704907479523460) (lf 3211553) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26940786663461) (lf 1053958868151468056) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 8634103146174271488052) (lf 15503843527) (lf 15503843527)) (node (lf 57731273482311) (lf 5903624713299868942348) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 117108525670547) (lf 3260753) (lf 117108525670547) (lf 117108525670547)) (node (lf 130304007577771) (lf 116558702215196) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 1026922976333479994) (lf 6375989319) (lf 6375989319)) (node (lf 7584194605) (lf 7453376399873705295892) (lf 7584194605) (lf 7584194605))) (node (node (lf 18143888236557) (lf 3424633) (lf 18143888236557) (lf 18143888236557)) (node (lf 3557072917) (lf 9150503887250951602216) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415303) (lf 8855392030659290234956) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 6494001599448057430048) (lf 974899) (lf 974899)))) (node (node (node (lf 4630618117) (lf 2105585) (lf 1071975465952804952) (lf 4630618117)) (node (lf 55528894341157) (lf 954857684640038936) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 8855491123045232099428) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1187975) (lf 3457325) (lf 1187975) (lf 1187975)) (node (lf 3288670217) (lf 1053967664244621336) (lf 3288670217) (lf 3288670217)) (node (lf 58829040083011) (lf 126456051843126) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407143297191) (lf 7453160222693544607756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517438318590189256710) (lf 3440987) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259887) (lf 954848888949997596) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 13690945612) (lf 1728595) (lf 1728595)) (node (lf 62129856929895) (lf 720658409120333846) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 103914654638221) (lf 196615) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015642742935) (lf 8855473075661373751336) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 9150611993433217990732) (lf 53332287348821) (lf 53332287348821)) (node (lf 958549) (lf 8781541979780278698016) (lf 958549) (lf 958549)))) (node (node (node (lf 581639) (lf 3211529) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 1116991671687872536) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505150469) (lf 117659824472116) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 87968782811168) (lf 1859683) (lf 1859683))) (node (node (lf 3288473609) (lf 3359035) (lf 3288473609) (lf 3288473609)) (node (lf 58827831894059) (lf 9150341751067296202780) (lf 58827831894059) (lf 58827831894059)) (node (lf 128656686538946) (lf 1116992771199811638) (lf 128656686538946) (lf 128656686538946)) (node (lf 66527500738601) (lf 765688909446594572) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214797335) (lf 3457381) (lf 2214797335) (lf 2214797335)) (node (lf 16040452263) (lf 9150611967044938924060) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 123159664394326) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 7969849206241004863510) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6375596059) (lf 1080963973643681803) (lf 6375596059) (lf 6375596059)) (node (lf 8120606745) (lf 8855256905078282829868) (lf 8120606745) (lf 8120606745)) (node (lf 16711885015) (lf 1117009263874228308) (lf 16711885015) (lf 16711885015)) (node (lf 16712130743) (lf 7969786164642314584102) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 221195) (lf 3162391) (lf 221195) (lf 221195)) (node (lf 88859811120682653817520134) (lf 737304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 8486457135990288580660) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 6493974564656153624584) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3422740499) (lf 3162439) (lf 3422740499) (lf 3422740499)) (node (lf 1053944578930204834) (lf 8486313007608072929308) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 112713566560397) (lf 131953878499386) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 7305604288900155785236) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 32437539397651) (lf 3260783) (lf 32437539397651) (lf 32437539397651)) (node (lf 132503030800529) (lf 102265856147496) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761367) (lf 136354475212896) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992464) (lf 6493974574551758274586) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 53328528793629) (lf 1080976069815566412) (lf 53328528793629) (lf 53328528793629)) (node (lf 104466222637226) (lf 128654404042796) (lf 104466222637226) (lf 104466222637226)) (node (lf 6241869901) (lf 8412724221582542372950) (lf 6241869901) (lf 6241869901)) (node (lf 1007723) (lf 7969885249331675054128) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335431) (lf 17249001663) (lf 909835983359918150) (lf 1335431)) (node (lf 15235063971) (lf 1053928081825431576) (lf 15235063971) (lf 15235063971)) (node (lf 1432179320012849182) (lf 1053936877918961708) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 105784551419033653416149022) (lf 1117019159478976602) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 918828892453707908) (lf 3326241) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288670247) (lf 1026938369496236056) (lf 3288670247) (lf 3288670247)) (node (lf 14564253893) (lf 8855473082258443518004) (lf 14564253893) (lf 14564253893)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390243469) (lf 125354795368476) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 8634085135074296856634) (lf 14966972619) (lf 14966972619)) (node (lf 16175177963) (lf 999880487445594132) (lf 16175177963) (lf 16175177963))) (node (node (lf 33537051025429) (lf 3187075) (lf 33537051025429) (lf 33537051025429)) (node (lf 134153036538004) (lf 8412670153098246389800) (lf 134153036538004) (lf 134153036538004)) (node (lf 122609976631447) (lf 1026932871938129996) (lf 122609976631447) (lf 122609976631447)) (node (lf 811059) (lf 7231916398394055458848) (lf 811059) (lf 811059)))) (node (node (node (lf 11074084997) (lf 17248952545) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552483) (lf 1026915279751708696) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161584323) (lf 100067638165556) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 9150639029324633423974) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1302663) (lf 3244337) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 1117019159478976536) (lf 97318121824421) (lf 97318121824421)) (node (lf 99739700883462732043010058) (lf 7822338321638029361206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071983720075411622) (lf 7305604284502109274124) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 100615985488019) (lf 3277151) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 8634031075386093895708) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 128656551526476) (lf 5839151171) (lf 5839151171)) (node (lf 13503521126143666995278) (lf 8781370837496880168982) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 8117288054694580748428) (lf 123151744958475) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 104465886920854) (lf 98967589650476) (lf 104465886920854) (lf 104465886920854)) (node (lf 53332287348761) (lf 8855491109851092566092) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007253) (lf 972865486348484640) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1630343) (lf 3326217) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 1008906378532012056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295802051) (lf 126455917625396) (lf 14295802051) (lf 14295802051)) (node (lf 15504023779) (lf 118755511042136) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219409) (lf 3506491) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267569981440010) (lf 7822194192156302082076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 8855464076158700388406) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196222757368004648) (lf 792710507210866700) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5972893719) (lf 3457383) (lf 5972893719) (lf 5972893719)) (node (lf 11215841098488869093392) (lf 9150666010240467468316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 131955757547606) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407411994799) (lf 882787997316579350) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805829787) (lf 1106010) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 8412553061706957799468) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 8855446078252865290324) (lf 16711950553) (lf 16711950553)) (node (lf 16577781975) (lf 1071947978162110502) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 42334217805837) (lf 3293463) (lf 42334217805837) (lf 42334217805837)) (node (lf 127004935774371) (lf 15704342552) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 8412679166894570913844) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 6493992579054663139336) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403111059) (lf 3293511) (lf 10403111059) (lf 10403111059)) (node (lf 33538393350187) (lf 8264961085922410414108) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062962225558880396) (lf 8265060181606887161914) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1071986469458690250) (lf 720657309608706068) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 85232590957989897410068490) (lf 3408241) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1080961229026328720) (lf 116559507521576) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641470535) (lf 136354743648356) (lf 52232641470535) (lf 52232641470535)) (node (lf 140753663541484) (lf 8191075029336124031002) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 53328528744465) (lf 131950455947354) (lf 53328528744465) (lf 53328528744465)) (node (lf 1548349) (lf 918828888023990316) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 8855464093750886432854) (lf 6510321693) (lf 6510321693)) (node (lf 893021) (lf 7969903263730184568880) (lf 893021) (lf 893021)))))))
set_option maxRecDepth 524288 in
private def p42487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467e1a380caa33b0ea413d519b80a202d4434899f10aa019c00290e4a3330dd40655197808e0262888c0b5222204da89cc05d0692032a035c06b227208128c6c1d500ee46328cac6330a5d464e022809ea32303ac32a518f876643ba8c6c0f5076644da8bac0d70a2245d2891c50900a2448a8c5c051090d462605a8869133e2444298518786a6461617c80272307148426b518186a60be2032c051000e0192439c873016945fe8bc8500a2fb011c04b517b80a2055409b5179887a135a8bbc63910e945d615d884980a221228a8c15522a145ce43480b4a2e30144035516f816a21a44cf885500cd439687282749313269c4c487a2a2db014414d802f00c545ae42c88bea1b7436c035516982aa0354150833521dd459e0288064a2cb01440188064a2c718e42995161817203143a391198ed60e02877c051221e250c4568273001e0014877510f80a2217443f9118a1ef443c13c48e792f2239a878c0b521e20812422c015016a43dc42248b5928622d2883c05b03de16540a348f5932223d2480c8ed120143e688380b490d721ac05a506987d202d487c817a90eb02d4299906910d1044e1a6877e805b00b402880d5032a019443a8112a2bf03941bc515da27208028adc0b906f10b6e1f482daa2b317cc29e86170bd5435602e90d4a2af01e416d515586920de28a9c34705f123664d388d8a2a3014406a81cd040204d48a7d115113144be2da864e90cf246c4768866952f039418f912e94a708841a782f8943f287c5298c7902162be250fca1f0212043459f4a1f952e044450f484b9286212a8a6c3490515452e4028995134e2692039c0b9017e01ca8a4c5d30c9d214e4298924a1ab0d2486a4935934e24d28a3d1151165265e4cc899690e321c405a491f934e247a8a2c2810781450e07d8190a1b3038c86c487590ea268442b484f81c2213a8a0c2dd227f02d487b88b0a27b0864351827aa27726444545139913221664c88858a26f014c05a91110279235e4d888d6a26b22c445e836290c726844315133a1ba0d8a898c8bb06cd416e3d1880520b6261a897c045012d44b611f82c8a2572684458510fa21e22a2892c0552249441e434899f10c12296023809a909f00ec04b484d920202d44278872908722944568843109a215447f910691f721b405a4849816a21a443688431092215447d9107a20e019a894c99111f5449e456894311fd449610c8274a24710e4243512188721614246511f86a20be288ec15b2205446e02980d7056e056c05a886910da210c424885510f6446603180030269442688480b4917b268445e4073807a01ca88bd1110169443688680b4a22b264443d511381b6437a888c87b221f2644436510d90de423409a510b816a1dc4884c87106cb0d94461c84d1185441e0038486a1b306d486c4877933e21da882c053005e03540aa910380c6436e05a90db10a922264bc8888a1d743ac452510183a604d287fc99f114943f602c8072910b268444248f7933e23da87dc0b521f3221487bc9a110d543d610090f3816a43c686d889490fb21f44bc88aaa1df04d403190ed90ee43ae4cf8854a1d308040898897134221d2873c84d115925ae4d3896aa1cb22b405a884d10e109a61a882f484c3098400c8268a1c7086413950e181fe064286fc35f21bb02d445d90db933e21a286cc043012d435e02e835521ab086c145498380ba0d5410d828c90a321444c150d38036009c12f50d181ce01ca867c8370ea620b2866c7bf08d218342b650cb84461ec2429c853133943262ff81fb0c85431e0458504a18b05e40d2439f8f820e7a861c7bb10761fb2860d0830051262e4c587a2a17f223c490c99912411f4e3dd87d30fdd42f649d894d11bd42ee48e8933936224ca85cc9331362264a85bc0eb06f142d63dd87eca167182c0e150b18f4624dc4cc898a925326c449448c993322322857c023004a19c2856c611011608240e150ab844a0d4c17950a98f9e16fc099858aa14f0d4417848f1869e0bca420c53b0a8a116622c801511e2267c42050a5906a1fba851c21d07f542861fc83fb043a427e1a882f28633087418c82f0a13b16942ce8104a137016407482c500e5426622185b0a12f147422184d6a12b0d8c849c8a5133e22ea848c40f07f5238e4cf88e2a11f23f4846c97910f9422e206839ca113030c01450878f6a1a04842c80512aa26644d45083843e1ec2840c51f09ad41fe3bf8789069a41f629380caa0f703f42a850798c12140283bc7ab0f5e16b283ac1e50c6141ce3e987f2927b267c49e507181f20492108c6090a09083610880b9041941be5fd840f19f11fd62ef87f48fe31eec3e887f0a0db03ac1bf506b91ee41a64cf89108b63147426745ab8b621eb42d550678f82094c34947a98a9a153c3d4839d20cb09741248028a0c71cc43d48611082e206a830c6111035417e2fb87f909721c3c2f4905d900a24cc82dc9b1134541661a982f4a0af088417850558ff21c3c25c86f0a0a726544a9c9a712a54146304881aa09f1fe42fb84b90bdd413635b903ea09717cc2f550498206062a823d0471bbe16e46fc50478b7a170c6e45045964a101467b504388162fe2820c5490a9600a281fc221069e0a4a81ec5f30ff2185c29e85e8a0771c542fe84eaa07340e41e78caf0b7a32ca81ccb810b7a2e123f5c7b30fd5) (ReplayFast.packedGroup 6 0x3ac1055249888e11143d8524792021212834c079067a41a2922c415073944fe03c833d07d244fa921d0eb04e944868908274a4830a948d2523f805e01a291ec83724771ca43bf52398ba648de313864aa46b1d644155233842a45b48758272a4631eac3f7522f8a461272916c05b03da032a915c7db1072189c417522983de0512913c7230e0948963b0882aa447198434552218e3e1d34381521f875246928ddc05b237548760f88430a437183440d417b87d207540bd51618716458283ec08110ca226c10048a383e241f211dc21705ba228c11d521988d213ea90bc39d025948562e785472199484e21a8484a4231d3c065520f8aee051a906c03f21a1482e13a92098026121a1ddc3bb0f61481e19a869b0ede1d0a83ec35920f948163308704a4070eb488043238c7e080a190c3230642206a8ffc94d10e6215448091fea403420c13151ff80ce001c2425095866a1a6c3b7909504e947f62c2813ca3f704541208028a3f30e9421851eda3da10c28fbc43b093947d62bb91f38d2a12728f8d08304cd47be21887db23db0d6441551eb8d3e47a621a848686530d6443d43258652205c1925135866644d416e51e7836e025a8f2c7231035478e842867ea3c3008c1cf8266a3bf21dc88051dd8a1625328edc7250655471e8768062a357110421f87b0a31b018c8769100a31720d43f85051907241428bdc8390fb6189c41548b390761fc2451c8a3116545d6073803d21f945ce4d4894b0c8145a61ee86cd1355458e0aa9100a2c30bec12f513d84e6439c42e8066a24f051c3f183c0a243449c24351058fd20f7287cc85900cd21a602e8868a1ef146c8b0406b80a201aa872c07521f1412e02a90e49083015487b45438a86210281dc07b22e926c628891aa9087015c42149af839a441216dc07905b526b6286916293570cdc1b349a7868246324d2c057227926862899120805b03cc016499f839a471a4ccc1cd22f526460e691689317142c8c547f58f761fd2033c05100cd018e028806280d3014403446f18fee1bc2379c7f70de51bbe3fb86ee8ddb1fdc37645ed8ff217b22f4c7f90bd119fe3da867e82f701dc0bd427380aa09ca042c07501090b7603c82dc82fb01dc0be417f80ee05fa244c0570911121e02b8486810301d404044c180f61302242c0570909123602b848c8917015c245427780aa09da13dc05504f509d602a827484f3015413c413d80a604f209bc053026d04e602981388277014c09d413580a604d225fc07b097d130e03d84c2810701d404149858a5640ea1ccc7b90731157e3db855e8abb1edc2ae455b8f6e156a16fc07905bd131603d84c487db1fec1f645ef8ff217ba2f5c7f90bd525f63fc904a87e31fec1f843ef8ff60fba2acc7b70ab125ee8218b248d031ed4340467b8f6a19ea33ec7b50cf91fb63dd87ec92f326644c5495d93322572496c999125925564cc895492e7269c4d2490b934e242a00ac9910029258e4c8896291a3264446848a39322228a4a6c99f22e5240e4cf897291df267c48148e191de2382466c8ef119922e647788b8912723bc449494b929a252a49dc94d127524be4a6892e924b2534492490f929a243a448c94d112125be4c2896e92bf26144af490d930a24324abc98512ad211e4d8884692d326c44b4495b9362256a476c8ed12f9259e4768966928b23b44a2493191da24c248dc8ed1235250e4a1897a92cb250c4b248d59286235249fc979127d234e4bc88d2913725e444d48f3934223ca450c9a1114120164d78804935326b440249a5934a20124d1c9a31009263e4d58804931b26a440247a3931e1e8a4c3c98d0f45211e4c387a2802b211c00a515d81aa01448ae51d987d2075419e841ca34b01548d2510181ea014c88051d781c200ec87e514d80ba45328acc7f922b1434602c90d0a14b1eec85250738f7641ca346c7bd0d190e863e083a0a09b0174826428b80ba0a2a149c05d05250a3e02e828e851b0174146429180ba0a422b7c7bf0add051602d81448297016c0a5414d80b605320a4c05b0291051e02d81468d171ef434546938f7a1a4a347c7bd0d1d1a463de86908aeb1efc2ba45718f7e15c22b6c7bf0ad915ce3df857287471f041d1439d8f820e723f7c7bb0fdd1fce3dd87f2a1171f04845503f80ba40fa8e8c1b523a1475641c881aa2bb4574031406b8c7e01aa8e9c66d005122de4c288b6a3a3038c10541bf80b607840a241bd837e20640de51cf88261cc419347ed8bae1f543f651cd866e472e06d835e917b1cb423584fa916322f445851c98e6213ea871c6490419127602f849c91cb445447248e9928623a2454c34100aa22a2483c3ad21dd22a60ea83e921c6108c454899111c922b647689069107267c441484b802a212c45651c781e2053c09a51c5804a11f28e1c0230321470607490fca13700fc84d51bf989246f61eb8a66a377078406551b9804e11f28dbc527227146d610d8262a36712642d751b181d20b0c8d7c349070144fe89f82dea33b05bc10245e78bce178c82d486f80aa467205ac86f016943e687c808490f71494065486d81d2032a434c051016a0144434886d133e264442a887b00c604d414a83a5051546b647b8854a357014403d884d224546a644288f8a34f453c10250f7a1ee02d28d2c33b21c5468e302905aa34323e4482c9a11209)) (q (ReplayFast.packedGroup 6 0x27de4fb93d313fd37566ea93d31b2d418e20b81c3228649a2554c7b327ae45ec39a8a890b6a1f143e487970f2a2d1c085855b258e4f2a544caa927a62a225a3cb4727a62cca4e4c7c30f2a1e44328864b0b6a272483c84fd0e121cc422789a9273a304a4e4d28101c6016c02f89c90416418c2d953df89ae0084334854d0f621944407928124f94f76670875d19c527e69eb917b2456189c3e285f127b227e29edc5210dee112c26853d98c4e20e42e6864a93f30d6441c93d90bea17e44fc8deb16821d949ea53d986b220e470e89ff1baa1d9430193d5168d4f5e3e38d5ea7ab081c9dc53d38f221e4c25c870f27a3263c4b786eca79f25bc49c53cda4fa41e29e5cd6b245645ec1ac841b13da360c65d87650eba10bc21380cb1b0e33dc1f683ef05aa05cc0bc8bf9164a105c044860b040e070a9e4c4b30dd94f1e02d80caa78b1d4c9e1c7d910554f063e287eaa77f151c9dec7e30f614eee32d867aa773182c32853b783c64c9a9dac65f0d154ece4878958a7631f8c2d453af82320e8a9d6c7370cba1bb29d5c4170e62025419553a988c211cc01451c5802e47129d3c047013d4e9629b905aa7470d6c3bc498192aa2602921d24300cd4e863e6865d20b5433e3ec90cea73f041c2ad53838e1e4e0a996c6590f6a416a75ad32d1d72136c75a532d89be138c7ae51738a5645ca321d32d0c8517562ea92ee8f471e8c9cec9250ab14e6e393881aa73312e481e53978c221402465c95711954e5608381c4a727181c2e692cea72314549c7c747128621c29c6c65b0cf94e2e25c85e8a71317149c3c53b0ab54e1629c85bb0ab54e0e32d82d509721bca9c0c6150bd523764b788dca6ff263c4ab867aa6fb25bc377527b8a2249ea9bdc2d525574aac3775379924a156a9bbc6270c9d214e429855a9d8306840ca8ec0a6eb21444c753738a764ae695c898ca6e34bc42ac536f8e9a1e129b6c7b30fd626544a989730f3219f2766c19d1d994dae3ed882ea6d30d3c110828ca6cf43b409a5155857e45529b2c34904360afc14653638e220b544d188d707d94d8611287b0a6bf1ec411283faa6bb01e41998870a6b7144421c848d234213129acc0f5222140661a081dd11f53ebe31a86229f5b3eb431a863f1f5d3eb680c86391f594d5e0f483f503114d56075935383c6032a9a8c0eb269f0794065534d868e0c4c9a5c21d05e14cbe0f1932ea693009498e904102494d1e9a38e8f054a3f629a3c2b9053e0adc74453458e264c1a9a1c49100514cf602d933ca517182c2e6854725154d0632d867e9e27137c26d8ea29e1b24844b64f099e1a3c4c3748f08a4cf499c242415d9d560574749533f8e0e1c8c267533d80be16aa99dc52510554ce60718ea8a4ef142c93b848aa26b1ba489a533789be020a99ac04902514cce35b8292a6631ba4260532f869610c2996c94b13514cae06c850922214ca63748744a64f0d440655325a12e4264991c7230e014c8607880f51d2944460299110a63f0134014531d8cd24c6e3f087b0a6330234195531786660d7c458915685bb0ccc10b82fd05b94c5628c8699090d4c4e3b88366a623079c07f814ca22f073488b813aa61f10541cf530d83d20fd4985c35108614c261fa90a687070d24161837c86f70e0c05d837a9e870eac7a153078cb219f2982c5390b6e156a981c6d70fd54c06303856c825b1f5c41d87ee824f04b400b8126a5ff1ebc34552fd8e3e206a97dc56d0f5a42d297cc95512d94bde41d881aa5eb1c9c3c452f3931e21443be52f1924a26a2977c7d521694bb62f98642a5d7247c4a9867b0f3a1562974c0950a094b9e12c83a2a5cb268c4b486f0a5c71f8c2d952e18fc60f0a96fc46f25bb151c2b852db88de15d296cc0eb0c96079483f52d7907e206a96ac83f0ca94b4e4c792d192de1bca967c5470add4b362ec856ca59711d434852c985ce4242963c92111b54b1633086fea58722444d452c19292190295fc817101a1dfa95ed2890a764aee49b92b99242156a95bc46b0a094ad64798912a56714ac38a84eca563113c33d52af823a15ca956c6650cc600a2955c96913454aa62e18559089e14128ccc36d233144be0fa912ea54f103c40d52898bea4a22952c75b0eb2081c32852a38eb6032a103c209040e032a950c3590ed14a7e129839ca53b1764325529b927617b294cc9a3070e235c1f8514ba2961faa94bc2e707ed4a561c383f0a51f01ec03a928ea527047c1d15291932e25b2947c52b09d94a3632d86f2a517047c2b752898a7617ba943c7db10654a1602a88ff2252439c47d800b04e94a0e03d851512994a0607180caa4ff205c40c84fa930f1aa44af8986a4fb134c26b843d042149ee21c9279890e49de8d68066a4eb148c0ef859d20920824318527380a616144d0908f027921860198053019e02044cf887710c102060d08080a4e30cdc20e526f8062035c15d8066a4db199c37f526b866e21c4474841c81a303442718037010949a630581c6a4cf46b48b3526580760262931c0ff037d49860f380ff0311497e39885028ca70eac09a464d8ca6202c326515d839e457292ec1d9076604d292dc7e90dc148163909204a26b0bf410b9134a4b320e491c52578ba6192a92ac57b0279474e33791d28d671ab435987b0a4a719c43d852518c1e206a927c5a5028d49363ee882aa497) (q (ReplayFast.packedGroup 6 0x2682016c16100594b3630392cca8cf07ac0c552358c2248d2a32c1e1028d4d063869340a75b1c2c9d6438381d20e0a9a2c6c726894cce1ab9332a60b17ec982499f80a6267a3fac83d0fe94b1639092c486330d4418c45d5907a17529e2c8372789518e0f59048a1571be48555057869e415aa30c43d0ae5517e03884aaa8bb0324268545b8d46210aa2cc79d0bdd515e2938353019551562958640a8a71ee43fd8401131d51460869384a89f173c2b6544d881a0fdaa25c34905215126011801704c9479e07191e6a88f086c1475445929a003424254438e2619ea87cd0f904ed510633087210d194cfe99f8700a87f0554361543da1da459aa1dc40d07f1435615f90d4a87310d424454378a420d4c37d8768908743e4421445584321152a1ac839105d50ce6748405162d50c62028b18965717d4595542f8da61b34690542d88a64d02a15d42b285a1c543898db2a85b50ac71b87191b7d50ae385870f0e1a36d2766cc110e2e37ba595c6030c022caa761cec31d9a3df2a14c6070add2a3e54785f50c022a1a547ca8f0bf22852734c1691cd1509e075864ca84b039418f837ea8471f8432f86baa8430fec18990a0a83f37b42298dbca83b1c4c34089810ef1506e31f8532a83308541a08272a4cb03849325417807a41c2a0ac21d04c543162fc90c4a8271ec48d594118cd600a2a07c5fb0b864db2a06c6fb09ad23c611088f0a8170d041d48840a81305ac06a806288b700e433b845aa49b49342184e3d882638f2a03c7230cda132c37f540586f21cac1c0540381d6082c107837907024f763058417107e4f72a00d4011a9216e46bb54018b6e16f46a953ff84360a4a9fec33701be21d63ba88749cdb39b40ad8ef2a7f701dc07a81d310894fe62dd85bf0b8237829fbc7190cf52d1e3518b46a7eb18440e353f38c1a15ca9aec5f50a76156214bc215052d0c661f98318a2af455c45a935ca7e30e94986507d819e41f29f7c5510f613b0e0d081951d854fb641b881aa7d7076c9f4c585026d06de0db881a93f74cf44fd53e78c1e4b3a9f2c7af0ae54f8e34f82a3066a036c942848d001a004c68149918766264230fc61f128a22029f0c05f00b61ebc3d585b2a7bf0864825512586764492919c29b24654f76395881a852f0a5c68153d782b2073410250a58fba42929c3c5f5270d4f4e4238992a79723f4894908d11f6002409b53638cb61c3433e53598cbe1a32974c7af0f5616ba747ce8f1d1139de3e08e76a58f196433d46c38682463a35fc6c30f561afa93cc60d259d3b260e68e929d7f3afc7bc819d1d913afe0d081951d7d49c643b8134a46b1cc49745149887212fa8a1c1d326b144be11b871b0d0143e6009800524f143d6393868aa0c314e42ac4e8d852e0a6c7464e6f82ae39a2735ce6f02a239aa777c16b02ce056c777487d84f621f409e4e8f852e3a3a450c8a1215139de20a90609ceb39d41518e769f2f0aa415d8f96a14b017402d8427078d3e663e890a49c7b09641ce4e1d80ba016c1e249478cbe1b02450c929128d08f610a88f911fe22848738965047a09dc1e586de9bab43f400c828a80cb216c47e8065090936ee37d86fd0d7536960e792709a570a7c1b34d1b8d5e1ec2681c3352095241e0ad89069087210c13a4c3585f20bcc5aec40f07f12d6610a8b47868609d2554c52f151343e448a4a099f4e0a847cc4a05906e48d2500c0c7017a083a4ffc43d099d27f60e790f493f31f7441649f785720d9a4e4c41120c11e5e2f2817e8f0f07741a284228f07074c07a813c89cb014c0ed887089c3038c0d78096896f153425ac44b0f61115619d827a85b31e0c404878685af04042d0814c834f076409e410f8f8a1f243d9883927ae48ac8bd8627021e495c2f886090c16069c2138cba834f1cd46958d031a3641143ae93d31a59043e1ef810f034e182c82241a7a4b24f5a087d3d7245645ec1ac862710721f1408782d9140a38f43b081a705ae2d620d3d3d7245645ec1ac87c505b21f2408793dd085e281471e87611c3a27e420d862710721e5c3ca87910f6605e41f788db11be23844908891127620142f787090966069c9ec8deb08aa12d46dd41a78f8a1e5430386091bd6069c6dd42d9a7ae48ac3e487c522f6043c9ee842f13f2106c31387970f2a1e443d987650eba388416c8b5d02f20fbc46d88df11c22484448893b100a17bc25b86070c1237bc6df81a789ca13840d3855903ea16d432644b789661c24915917b06b2282431388390f2a4f646f784551b7e12d6328928120f1115627284e1034e44bc2ac42d9a45645ec1ac87650eba2824313883905af182c1039148821f1f2465d89f927ae48ac8bd83590e6a106c31387c50f2e1e543c887930f6610bc4e486070c12182c6ea89f7168e2aa44ff8765151227f45008da501961c3c0668805134626a44708969124a0fb41f786ed05b20b5c0ba8177096e12d447d801508aa043c2ae4a898c12182c5a3879702f20fbc46f88910c9a18243058b470c0e37540fa81a502162a224ffce1d27a636ea4e4d3d7245610bc3cb87b30f22106c4fc936322f61cd431388390f8a272405e87650a42194461a8e1d27a6082c6dd80950e6241e24e4c7c310724f5c915862722f60d64372842f0ed24f7c9ec87970f661e4420d89f926c61cd44e48dd513ee194432582071551) (ReplayFast.packedGroup 6 0x32140bc8af495f3313c6448af902f24a228c2c5210efd32663e8883528f220ac1a89184833f0be401384d6825704ac648819f1931405680a8936a93751cc63254878d9a4f02968c7af0f5616a294cc46b276931ee1e186f183ce03fc0c5419f8f7a103c259905129361fdc0cf87b918f61024a4f9485164e2c6c29d86f1253220cc94387c30fba1f6458c8afb164242c681e83850cba42c294cc42725311bc62e1880105a612cc39a92d10de131ee0cf87b92936425c16984b318f6354438592e525a61cd439b8657299e353263dc19f0f72526c84b82d3096631ec592870b25ca4b4c39a87370cae533c5904c7b833e1ee4a4d87f705a612cc08894d7033e31ec20787bd20a20b8c17081110f7a12cc6ba8d6b0b8614ec2ad891d126640f49448d5f02e6521ca6d9287084e5362a6dc821186953661e58cba98f712cc16990972936067c3dc8c7aa9af1c2c4c692d31192248432b879d0f3e53561cc855d0452113c34850bba07a42ec9824c7b9b161c2c97292d30e6a1cdc32b94cf1b09067ea4d909705a612cc63e8c65033e31eca42870b25ca4b4c39a87370cae533c63b419f881e1ef4828909705a612cca6a8c6315da200462d8c590b86067c9d686f10de6317c39a8657299d067e29d896d12e2248449d819ea9ab12cc169909718c61c2c97292d30e6a1cdc32b8c5f299f1f6435d549b9a9e2c8c20787bd20a231842598d89022235cc6b485c30a76156c48e8933251205cca4d84271e05526e17182e11869521e3ed882b096e457264ccc9102563262a39c409164d4b464b6901592420e542ad419fa512067c2ad4c99881e32643048839103651ec3d2842b1056148426b94cf087a02341084c9985a612cc64c92d1293651cca429014a8e7521ca398b25164e2c6c58f85c30a76196c36986f312da2554490867d072e156aa43c7b9081251c408887f71afa1c2c4c692d312421e742ad85c31afd4b466a79491164635cc08887b91b0e36246b48d7b0b861fe429d8713257132662598c5b193252e46308aed18fa521c6328c5d18b24b442e1865b0a76067c3798f0d9e1a156aa69c4b709ad534678f8c60a99f135c0109326a99b4b0c0d554cb8cb21b1c389937ea993093c34954c7a5e21572a62c65d25a5439602b90e4a9870d0448354c1a1fa12a2a5bc7bb0faa12da648c7bb0fa220d4415852109ae11242258c90825704ac29094b710161dfaa5fd07b0f6152f62a787b0a9771f4450254b7881e5252a58c83f0efd526629d928921761562a4aca05106e52c295ec54f02824b8a8c4d2eb132942e6088810d142104ae09584d7087a0dcc1ba801b212e43f42554c918fa21ec2095c12b063652ea63cc42b296504ae26b80210256103c19782e1011a032c2158b5c8aab1ee4204947128fd0c5606f91888257135c012843d0896112416984b302e60fd40c581df296e0c54189837324fa1a44a5e8c790f721a44169850510221ec4648812b290a5262095cc91004a006c09582d32936155495e949499231f746c48cb9079e2e2a63cc025003604ac21e844b089212cc28288110f621f0c9688c79191232445b88c97194a4a242aa90b9260552f641d9478a96f52dca5d4f238aaa3c8a95ec7b908120444a3892bd1ac952ee26b843d29754bde3dd92f6a97714144058788a9735214a4152d1a8da4b4462a54b787ea103c27c94b2a96b20fc32854b3906e20bca58c7a510354b4662c8c5d2512196c9688938a95f0d449ea4d21a8e252bc69287371a4150bea178cf6a95f51c4972870b1a4952b62009294a95720dc41854a992f225b437954a7843a1a42a52c21d0d194a661e58afaa02b1ee494c4de38f72378c80a8d0a98fb1ecc3db8c7ca947077c06554a188f21412a4dd49b293f102458e549d88d61a42a4dcd6f0f7251c288bc053222d4b4e3fb92d2a8df20144c788e112de51baa4cd471173e0f546f35497a5f219f2a4acb2707aa2b2aa49cd8907aa2e2aa48c409164527ee2da85c30b6e27eaa47c9950fd552360fd8a7aa91731242028aeca9131edc6309487a8e23172a42cc5508122c5aa41cc7518f252063da9470a8ff35fca3ec3cb196951ee418882f0fb250daa3cc7d1105d51de2de8a8ca02b1c4c80a547588da1412a39c70b0e1a2d5294cc7f72532352a625cc7515de312c63c946b0f6a1c3432d840525a551c63fb92998e1a4a62791cf011e3a18e479152998cb64b4a80ac7fb25313eb6200840916053c7e6c48f03879632e22aac5b51e3e18d431f8fad0aaa3c0a78fcf1f202a18dc7d5546f8de61e7c32d83f1189951b6630870d18b951ae3fd87f7189d4b963fb92e49e3f155478f86371dfd328e2e185c514ad32666518c970e163262651c7130e1a328a554c0d91551418e3059062a3f709448fd506983aa41a289fc1d5227d01ae06c806aa3c303e48f0540d81b2506a8aec52128193e5e0b5915c80cb03640324d2b866e34aa483c2a5120d27de19b89f694133e5c504531381be4c4a80cc05520313ebe2868faea4ef036493b527383b649ca84ac2a3212926c606c89b0a85b1c34a1650c5880a43129c4c5f527111e5e0eb8796a77f1efc9df525583b649529aac34b26a94dde41c9376810300cc040465383b2194a947c715251d51a641f8788935b1ca43c442db867a0b6a4d5c0dd1359269606d89aa93430cfc4d2416180ae)))) (q (q (ReplayFast.packedGroup 6 0x52d430494f925ee135ca99927caa7708dca6d553987ae28d2a9bc71117e554d69448d64aa67006c8f355318c12192aa97c73505b154b62c28eaca9cf25549834b718fee2dc264ec2d32519325e4b288fe988b539c4ac430d88a618044b6897112aa243ca16830d09dd2dc6300947084df0f2c5e84261993a31145e58c970f120ddc1308b71289608c4365826f1f9954ae39a9526aa530ddc3c45527a7a231725e4c70d0e222f22a36c7f72a06180c3db8c6518b63174a368c5f0b8625cc4ca94ee8227044c3c455258fc20f12a91c0c504154dc63db9370a8a31edca2889a8aa43101c56d551f8bf62c72a8ec37701953eb60458faca8a32494a28551ba9de317aa8cc37706de032aa8bc8f107815456a8793d0aa27021ca3a55118fa220aa9d9c4ef276619faa87c7350efd430e2ef90c2aa1b16d4253547188a61c3c3db89a9131a51c4487895509de0c14a1644b5889212d2a85c7e10d7554263eb87eea9f71c34a7d55078e221c3c5e0550590761dfaa81c40b177d54062038beaa9ff2554a1654fda1561b026d9cdb30e361c646024db3985a1c746d954fb8e221c3c60154f99076461259ccd490bfe2c5a596cb2d29f22ca42fe8b38a9f317fc3028d8e965b18042fd8603165953de0228098a9e72caca7954f5968618146cc54f39a66181458b54f1993631528c4cc6518b631746298c5f0b86114c3649189278153be36493c0a9db0a143604c698e1e1c346345493a9263182a75c373049e0c9aa74c70f0e1a36daa73c9250abd53961e586c9196d538e1e58caaa9bb30fc1e78b6aa4cb0b44932832ea9730f545be52af8a421e1264ad4b918ca325440092af18ba317c94686c912da25549dd845318a532563db8c9529023182a62c4270fba20ba64acc69192e3254a24c70f29894bc61b98788a1474bc42af4de38fbe1aea625c4a7008212ba27cc4f929ba13cc62580c71bc5312e095840f29ba202c1fb80c30efe14841ac931889f304ac20794dd09f20cac196837328920fdca7180c703d2135c8518c4aa9c7062c1fd54e1a9c20fdaa6fc17307f55376a6e840f0256537ca70c1e907f5537e20783f6a9bb103c09583fb081e062c012949509ad536e3fb865b0e1a535e842867ca7a31fdc32d870d27a14c668cc93190195454e05c9152a9ab1f6c3d854cf87ae29e2a52d0410ada15bc21e9491822e00a2a46d3ad2522521aa45c6570d1551864aa9340a66b02f4063820aa5cb00a40919460a583523458f481d8a42207425a84d6a55f52446305153831602f401284d688ef183423b92aea17b25b44aa93baa16342f41f842e3822242ea170cd6d1b0a35dc6b08cbd0a7642c20cfc2e10186281441784d708561124225843d0f62032c408808d0a0904ae0958611082e0254171819f258206440e2933502520cbc00c9152a583008c01282f90192135a0cfc0c5018e067a6f7c935258132464b7928c9897006c13242e38256312c6f78c9105c6461e1eb8a7299370f2c656478f87ae2a02171cc9125ca312c20b82d30966461c64c878f05c6522464d928d28f952261e58cb0992352246488d52a913105ca4487bd20a20b8aa44d2e505a612cc6488d6d1936362c38586f30cb635fa972cc4b25ca520e1eb8a7e88f31f2465c42e3882e0b8c04a847881870084061483d8f7620f440d547b8a9a00a2972cc911b1137be6f7812aa5530f5c53d528d8e1a4a3268fc3d714ed312e68f8c4a993714ec04a84170c2212cc9724c4b9bde312c400841705a612cc6488c61230e31643c78c55012a326c29d8c5d0c22196c379896d12424aa462d4c9b8a76025420b86111936196c37992e592da25c4490893b251205cc0e281070aba4a562279234a30f025420b86110a4250dc26b87d9004a006c224844b1f5a0fd43d8880728f53eb609481c49bdf025420b86111bdd384e14286be9bdf52cca4a83f509ae0714012801b025111e691a846508f2030e06184d69bc71a2c690c44b09ad312e68f8c4a9933109c64c4d138c22344a23cc61108ca11e426b8029017a031c0c2820f0385347e23592349a27265448f92a898970b4c259948929052d4e41c93c28f1f20e482887a5105504ae095878f15eb3eb4a45478f82562bd43c78c4b1a261ee48c38a53212e0b4c2598b531a42347c592870b25ca1cdc5904d218fee1ee4690870b0f1a4b9496981790e6e195c6278cf29a4333dc0bc929511be24ec9448d5096a71ee4a3887f71bc61c2c3c692e525a61cdc32b8c4f1a4205e45a94de39bca2d54a528d249a271ee48c38a53212e0b4c2598d1319da351c58d83870fee1ee40888d6b0e16263496988c91242195c3ce94d49a2751c470b870b25ca4b4c39b8657189e384a625c12b15ea35a43c78c4b164532663ee8832989732648c38a53212e0b4c2598d1302f24a5446f893b251237bc6258de29a271fe43dc8d2d1a1634bc29d81111a26156c492899d1352521c3898d291a46347e3ec865f0d89344e2e185b91a3e45ec68954a582f24a2485e9294a93f1574a2cc92512b11e3e8c3883729560d4417c802709ae031c926478da8b21e343c786f328df4f3c2f7545993464b4c499945895eb04ac6258af4989f1f643624c4b98960be406484d7189b112c21e868a98970894a524af585a612cc625946d15e92be63f083c095eb1edca3589a312662be4a38946f189a) (q (ReplayFast.packedGroup 6 0x135401380250036112421e92e50ae610440d6881b0e562bca0cfc19f18ca0b8426a84d3106e28143ed93c5033e40e4224802702561efc2598bc90c1e104440d87090e561c9c5798173178e1ee43fb898d134624cc848865b1aee35b42f7903d0f42323c60d50919c3238a481e8e0097931ee426a84d3207210f422580250a42031c259818b28e62f2439590910f0a0b4c189869129d246225e4c02717914626a4092d30cba38d281cd0390bee17cc6d850399c2217f46d34c8f846e3132170c19f18ca067c09587290f7e20dc4e4860d10360b842598837165e0ffc6bf87b90e525452642c41118ff545c1fb4c739ada17cc6bb4bc7880e2fea5e2c7e115e319ac3d8496d8086039404b419f8256540c57884d309aa009c224843d106e4f14a628a050f861f6c0cf8607296a31cc2b981ad08222bcc3959494833f135400d8025004e134c06187f70f7e12cc0cf870d0cb625b43078411294a206c2da872b29a2317c36494ef2296265462d8953126a25ac33e928d06062f1c81e8bc492db148406384b303162f243959091255e0b4c1b9928d12da265c81c918897934afc579419f833e3172578d5030f661fdc09587bf09661ca430684e1106e272495382e118f22bc45e489a3126654546428c8f207a485463f509f91e20fda641c60d08ee00a421e8505036215ca579c3fb213e0fe2578caf115e617e46414af18be617fc5785503906e5314a72c3cb07ae2962a68ce091a7217dc6b14e098be617f469b4da99b5217dc70454b78cfa52ce82987ea89c3183439487bf107e272427054af963617cc58e514b8f66452a270d2a709c152ae255884f0a0931ce063860718e5529e1ea83d7144d52162fc85ff1ac513863068729107e52d427080c718e551fe4c68c4d919225541cc8c4d0cfd51e62278572965f2cbc6bb546d8cca090c34653038fbe1ec297bc70d2a6d454e142952498eb0f4461f4c73817a082ca5a4c4d889e041c2b94b2f8bfe2c9a577caef166a17f45a84aef8c0a17fc6d8426184c217f42ff8b2e89f313e469c87bb8c0a2c7227cc5fd0bfe2c52130cda90c0a2d2a0cfc727189904ae0958d4f04c24c0c394954b09f2067c981872904c21eec41d89c90256521439487bb1076272497b8b3909662bbc39a87b927a2352a577c7292a09067e0cf930289f304ac13093030e521eec41d89c918e62bbc2fc84f929f22f0c2058c750f6a12cca959152a73b37442fb8d92a607134ca5d8260998f529c1794c69998e17cc6644261825609848c38d52874f0dcc19742e38b7a0e9a130cc55025720dc170812b106e53149e280c309664c0c3dd9479297631a4214842b09ae134c06594b70e52067c4e482611ae635a46ae82e316454c6638d8972a60704ac41b94c529a115562fa955a825720dc0958c6905c21552634d4bb09a61ca40cf92f68aab04ac41b85550e5218240cf94b518d213828c2d3bb16e34e744ac45558256134c26a80c9004e15541798b70a17714ec6fac5391be92dc62908a050f8620dca6293c509662dc464a8815102e192c1fd85b502e6551ca7d87f72a6a52bcaaa949908a6350a5b8c8370966555c5b88815102e192c1fd85b502e6317462c955b18a5325641b877e8aab134c2908837298a4f1426a8a050f861e94095917b004a031c259872b254e4abc2f8860b06e6062c84882d3192a1554a40928d081225b45938b191596265c2dc93028aab155458f42e18e4e54ca095c12b0e4e20dca99412b906e12cc1708729033e04ac3dd87d12976272441584d70e6a52dc8c290c71b361edc9e88b1f022242ea8c2c8370fa220ac39a8d9b0f6e12cca938c79aa062bb2095c12b05c2067c6348837298a1edc06184b309ae10f48a987350eb631e46cd947f27a2431e204952098f31ca4208861118f2431c065515389ae10f40138729106e030ca55882b085210ac3d282f3019627248a9878507f6039440c85049b37180ca8f419f8e5220dc061840f2a924a9ca4a94b318f21e94214819f263104ae1708c5d0cb61c34a9e812b0e524f143db80c30966366c26b8027087a461439a875b27a21bb417983ff2a0625b41fb89970856032c8638c6515e6170c8c450c78c22431a8c4d51b18c94616170953d02561ca441b93c510561e944e4946d15d9366e1708c698e522dc641b918482571ca4061840f2a9204ac63c949523310e9e30b903d126e24b44bc83a70b150b8641b94c5278a12cc26984d501922814a5d80270f861f6c63491890e12205c39582f307f605cc6ce87f72a6a0b84a5785c30b72305c5b88d9aa95f5394a5742e18fee1edc17054af8f6e54ecaa289950fd63024a57955b88a65262aa2c93525122fbaa9ac7b717e6101c4d4893b2a69462641b9544a17735bc6ac90bb1ac931a66ce8c69231155662fa86011b3d555e2fa860118cd55566d38b711845529e33294a6aaa71c6c5fb55518bea17ec706554f8e32114c9b8554d820e0e62aa5cc4d29f2135aaa4c5f10c2213e2a57cc232a763862270c0c309ae49f400d80e323ce138404b83fb295e0fe2aa3c5f50c0234daaa2d18509a5550e2fa85fb1ac5550629d9370aa7f114c9754af9850a2be2a9dc4072a754eae1c7905a96e3101c5b8412b89f204ac9d5553d8bea17ec6414d9d8bea18042fd8d9ca5ef53e497b84d2a9bf0b4ca6f5533989a461426b52f78c12) (ReplayFast.packedGroup 6 0x1fe42e88d9d08221ef4a3f909f28e605cc0c1944f180a26a497f893b089e528430a94f92a4d31b62088c6c98032f246b98c010a761fe43dc85d11b3a10444d4893b1a72413c0b9947f29d1378e24c8de2aa6b324c24c87df2a0f1b0447883faaa031f84a9a4dcd8e4e4d625fec5d12a0e326c2e88bfd0ff23674208947f28e605cc16995011b9a353aa9ac4990d81541e2e88d329b3b36746c74c11921a248a5fecbfd0e3a1c3c6084bfd9b2a1c445fe4c6d992642845798691003220540714bcbaa0e31b45e554a18a7625f2071c1c1038a038c04d54998972319aa48c53b209d513e3ee8427106e53144fc8759215618c42cf87b09b9b12e43c64d8f9b1e17f42f98d8c9b1f363c2fb8dcca7c31e549b853d3992642843464c278f7a197c98d4c01984e1c3c3888c00984f36b438e8c269887095434940c38cca198caaf40c18e5a11ac62194d101863394060868b082219941fb955f10464f82766cbc718c93846766870b0e22304a6d1c7b30f8a19749e99486999b1f243e28ccc99cb184439680912941331e1ae92f2992719945794c8d8bf617d47084c8387aa0f2c5ba4c81aa92291a638c3d516fd030e23580c298cf17d4a4c481f8be6375a2eed5712abd030e308872d0ba2310c2ee80c309f51776a6886110e5a104428285dd0122207c06083f69887198c34545dd8c221cb428285dd0122513caaf412b825613ea060ccc701820ba4aaf45dd88221ebc2a88691030a42822e8c46f0ba220d430785dc94ab134c28f85211b4517462088c470c1e545c64195350822183c9f685d1190232346218c6718e2183c20893ed2a6a17446208a550c1e15cc08e81170f7a324c366956b2922317c34787d9210600a424986bb089a1d942694c938fd62654630893518ae316481e84b918a5310e6498c4307a2293a640d56d192632042df8a56991b104430793ed0ba2320ca9a8c5b18ce5594638cca5191a329c6388ce5190155963d7853718825594ab595690d1d55963f589952ade5592848c65d0e6e1bba644c7f90fee3222620c7c90f8e3102641d0910e5a10443078c830ae5311e08f839e94ab29541e88c46a9231994331865f2922422424e8059095555c606082f2aadf1a3c0b990a0aadb316c2e485bd149555ae02c805f095555a663186d916d6090c12a9040aacf104482f83f903c6070264fc6d90da2327a636c71d18d9559649a8c6118a6413c62c4c678bfa17cc6335563948616fc60d55618a8e5352aafc411005255760c28af2aab71044a3f8185082251fc84f8183028d174623785d0aa9702f431855479846456460d55418822547a995c07b2655547e21387dd18fd33163e487c7195d17463079535198a1744aa44cc58c1e551c3078cc52a9615b42da95352a3e10449f694e52a823822662cf9919892a1655184b915092a1e2fe85f3150d3316aa585470a6e54d4a8f87b92ab62f1caa08cc4aab754d4a7255558b7a172453a505f83820714071820e9c1338246588cab195e32ec65c8ce58a565552669c7f90fee388a662ccd719a63314672861720bd555e3fc87f71ad1555625c8e20aa9754d4a6888352a93539465e954187922a0aa9ac60f08221ef421387dd28fe0fdc0c1954105e654d49b05541884e0fdc84f80c906a63264aa086310b2a15b2a8fd51f0c1e35dcaa3c8350bb955062a39540aa8b0d4c416551f8822183ca8f95450ada15cc08b910729d2427e21387dd213e0f1aaa2d53529d155063d683f707f207ac31880c90a4e331ca9ec809105954de0648630aa6b1eb4a99c4112a57109c63f551f88221ef4a8f94e92a4f326421387dd2a430fdc85587b0aa3f1044a7494f99932109c1fb835329f1546e4d18933209d53e63d6882f07ee20246634c839906140c0d894f899071cb464153ed8f7a1c9c9f651738bfa45caa27c7bd0cca1ec297dc5470c1e513a2eec5dd25f5545e2a3944e9c43185c6f7903c980b301438787110e16301a60fcc1f1c421c446104c1f8e161c5c60f4dd39ba61c443858c3caa2b545438787111811545661d871d1b812f5e388870b17ad54463f082850cbe1af2a82d5050e1e1c445f4550597ee1c7469f550382e60fe2a48c60f0f5e199433194910ae553e685086928ba3151c2e8856ca9d30f2c65952998e5a4a62a68c7bd0e5a2722a5dc72d294b11d43454c858fae32129cac7b9131a263c46488b707320c4403e9394903b3264a628521100e2074a4ac44909ad51fe21383f8a8e7109c1fb52ff8ff25502972c84f09554b4e6c3871717ed374e7218717187536fe2fd85f31ba530e63ec9412980b30146df871d18714abe2ff85fd166124b649b892d2151301638a871718094a9e41a8d888b1316248c4c92d126d424639692fe9b4720d4a884c8399061a2a616cda30e2e1c4c6164e378672437a6d1ce370e3630e2641c60d08ea15cc39680c30cca112c57984d701f6031c641818a89c31f148a5419f89c2067c63044e189c2067c6d184d3297636226d1c19f2905367e2fe85f31b4513860cf8c61033e04ac2708d9e968b17fc2f98b449e3f101c5fb4d9f906e531478f4c8f8e4e1a4a5e4c40717e120ee203823728fd1e862fe85f31b3d1386061883b0f7e1ca430689c929f2135c013802500361124972419f8256067c41d85dd0fe10b861a48780833f04ac3df80c3033e181c41f94b509c2))) (q (ReplayFast.packedGroup 6 0x32f22cfccb10b3e32baac8c5c307a229dc2cf8a74ab1f17ec6b68a831ac2185c29d85c523131f3c8c4492daab655ac0b9892ca31304cc8c4558da8b250b28c4d1890bd5562e22786570cfd51c625c903ca7671fdca384307860e4eca463c4990d7d155e32d87f70f6a14e44238951118e4d042ab8398aabb1044011955c97932f2462d55899ac6319c69c558592aa4d12626c3850f6a55fc29b8c4caaff0e143e78978a8e312e4a38557d820e08a41d15575809246d2ab9c8f10d7953fe114839ca92f196c3bc82ff0612525ca7d44ed8faa13b2786cf0d29f530b6616870b0e221c34617505da0ba45629cac237272953ee32d86eea6bf4d7c57954f98fee42149dd54e98fae1fcaa68c9c3094d311e2088c46a93b25549c64e158ff21fdc70a537d931e196c9be492d925a351a9e9c1830c224f4c0655189a312162a9e9c08b09f94a9e29084b509ad40f69448fdfa79e1bb2710c05f10f53826abf897c9bdf009c2a84db38aba51649dd4da3a9d25282275c4b909d53396a7f898c993b08a48454c678972114c9ae8c67124605cc4b78c9d07f531b64b493ac980324a44d14a658f9e416a52ac7b52a7527eea7d8db2925b32b45398d450a7a24b2450caf307f6008c450492d8c2e24b48ac49e5926625424f1c789213612aa4e1d24909392286013855126c117463da94da8763114c9ae94590d01052629c8d54818718542c540c18ba20ec46a783b11ad2228406185c30181030e1d88149254e5342060c3b113d20ec4208814929a220d40608ce50f7a030c84590a1049205ccaaf859f2b0e35721d8c3b10292534441a80c10ba2270a4edc72d2939270e4ed93d287630524a68883501820ec44ef93d287630ec4450c9e30292534441a93d30181208e385871117f1167e2fa853b2afe45621d8c14929a220d4060853b0fee1044a6888350c224fb467293d3003e008402d805d00be42942ee944d104620844fd86bf13da27c44f289d30d9a1cdc6d18f7507623f7a0a4c59f082205249f69573180105260a4859f9f3203020a4d3890292167c5c283d914f1175e2a690648b3f05242cf85d727122e2a2ebc3d914fd167e0a4859f27122e0c1ec8a768b3f05242cf85d127122dfc1ec8a728b3f167c0a485d717d24e2420885c3097214ec2958def0c2a22845b183cf17a122863de947f2a4e53e40b9844f18cd175e0a485d7271220765be83d914e1175e9c484b90a7605242e1859f0a5637bc30a85d11b3a10441bd85d7144e228436c835d103a4002450ca270f530f3c52c45d78b8612e4a4687bd07b238245c489c30fb6197caba459f9ad617446a88d4109722a040a485c30822543c3de89ed0186175ca3f909f2ab605cca6a859f18ce113ca7c45d78f7a1ea481e4149914235dc6b98d6314aa34e453c8bf10972104494f8d7506f6299441a87d10bae1044a8787bd13c632cc06187ed0f62355c09981491e9522864508d6d1a6e29dc5f78411253e35ac295837b0f7a299441a87d12a1e55f44ef8cb101861ec43f68d5502663d340a4c101029122862e88d9d18da36242e88a651b0e353c450852b1a7d228653f88350b8a14ec65c87ed1aba185c450864098db31b4ac285d11c42354a9c4c253211538866ce883523161fb42da8d33097214ac7108d4498db31b47cc8a8298db56142e88d9d18da1714208950f0f7a350c4f884b90a56030c7108d610f531ea4a6a4c6d8ba2367463688350b8a1fb45f484b90a5638845f64c6d88224a7c41a85c50ba236743f68c6d16fa382625c852b1c422e02636c8350fda104494f837b14aa29942e2853b06ba3824ac48d350c2e42a4495891f126a4e249ae8c6d2941562625c852b1ff956162e895851aa1561e2a694d4ab0b362c53288350fda2a0481ecd410a7612e465d8d5f0c2e40f2ac1c4b309f556062e38a78aaff55c449b556d924a55b2abec35d170537be2f98def0bd155ee129868eaaf30d743bc55778a9a1ec2abac7a90f6155ce0d9839ea7a7104439693d3030a543c061868b0d1a11948325571924255b2ab7c44f09f531b6227810718d955b6a83855aaad71044ab4d0a1211554d649985eaaa1f046c12e83a2aa0f041c1cf503d925a40f2a74c93712424d729d0c53d0c2e42a236fc9650dbd405625c93ac992711cc3474c85889e1a4a532c427190924e63008dae8baf0d745c244ed8bae1fca060ca6518b2299463280c114ca316c5e585d11b3a10446308c550a76170c62984b9202a324c49b8939126a248448689490ab64d746318107089e14aca4684ed0c8e317c03e81f5276a20540e34c9388222f2c25c90150b864a2481e81731926318ca468c5f0fb2315c24c9506a02b170c3938837202a24dc49c892112de4d7422790f50cae543c37650158e4e4a240b993d29e3f04349c44c018e4e4f4a5fec7590efd29960608bfd1ada2f1c66995150f7217446ce8411135224ec600853b1e3e36246bb85c50b6e40546a1904f02e63584a9a8a650f720e149d08d84a02b51fc0b9904f15153c7e600853b0ba236743dc8cd32a2a26a449292ff0ab6041c6c487b919a654544d4893b0a76113c6a1904f18db05cc6364c018ba2354a5fecbfd2a8252225fec0c117fa30042e194e91e3e101c1374f1f880e14ec2e88d9d082251fc0b98f1f17d2405482754e99802170c3dc94e929c9559632f868ea9d3) (q (ReplayFast.packedGroup 6 0x11e41e5852d197104ae4be82390362368c2e184271c1214ec208830918c604ac1c1cc6118ce314a095c837084e30fc3e48c61139e10ac38d85c30bf618443948383230a1fac2278d130256022c83f43838d920c3462f4309987e1f2463085fb0b86382429d87f90e361dac3698d5722964614ac487350e6e113c181830918be126425586bf070623c47f24e09a91231626d1cf9917f608e44be83b11f32334c0d88c65080e1c6c2fd87b5131a248478f8a8287633e646b6430d906e12ea0d8c1b1061a0ec42088da317dd0ec60d8830d076250ec0c1944d0f8210447048c231b0e513c84f4e0987621c6ca2682d308221f043ed8da31ad620dc8678739105a359c69b87350d92114c66b43b18822368c1d88d689b4750ec0b9944d0b8617ec29d908b043a0bcc1a98e09250d14a63c9867c8763555c369871b287605cca2685fb1aae1cd439b92870c2a0ec4a50908b126e08a4a4e43b191e2231c6b3430d884e14a418685c30f8210445fc8c2317de1ce46338be8861b1b4c38984270b860ec41868bd08a53109c2948c23997227a61e88a7e8a5314a438d84270b861f042fd841113d227b4633908b045256243e48cbb0e7232aa4f6ccb11ad61f2439c87eb1a6e54fc4ca49e98a521c6c2e1955d08221f042fd87db0d921b5c4f4853b18ce308c6d18f0d02e627b49e28e098c2a38224f6c9ed1c462e32786c7c126be0fec3d795729b47360c39c8d3c984710444f48c670a76557439a8c231b4635043a98d3c9b47109c21587c10e7227b46c18b8d028a4172611d0a107f60e8c16981071e1927a6214842b13be35ac6b38b830ea64f14316940f019514a638d84270852308c1d8c6d3084e10a42e184110bf635a465c89e90a761f2484587eb2ae208a48508995126e0ec40b9895325d617ac9448d3f268a113c30a84b31b0212649e987650a51308e369871b0b8610442fd87f71aae1cd439b8c230a76319c8c2844f211608a48509589271a05cc3e4895113a632dc6558933093217ac9448615096614a49e94c238da6170c38d8cb1061b1f2464e958883631f043ed8f9908220c34a1d944d02e6368c61d8c230e1a196c0d88c3d106e1ce44168fad181106c63ed8173184630ec38688f10f82455ca009287105a1854316880910165284a69893712aa4eec9c6844f08a608a460483a30362140aa00cc3b0cb61c3461182d302e61f0439a92a706a640f466b82f30972113c10e8c0907464fee30881b109f9455e3638c37093253f435f4da3861a3e643e08da322ae36229d9c93b2701455e2fd83069f5b1cd4a384da39b125134478955d08221f6c7d68da318fe32f27d6c6c70daa36147d6849929f90c361868f9917f542f6316882aa0bb126421487db10524a9c3b285b327a61ebc2a6846d0d8209fc014430d9f32109c65e8d89061a368e669955d08221f042fd87db060e355c39a87371f5a0f361e68a829aaf1c6c3da8d5712e6268ca6d897f12d21de417e94fa861b1f042fd8da3060f196c38d8d6d1b161ce46a184b908a64ecc18686f306060c1a6d1d55d08221f6c36386d51b463eb64f88d85171e388e24c86bb0cd619a4014811b04a20e8a6d1c65b0e361f043ed92a70e6a10a4aae84111ada27c46c28b8f09321d946d1817307ea40f425c8d4327a611b422e941300521ebc13f8241044d368e3e0935f07f61ebc47886c09aaf525c4bf895312d64e3418194fa99af42f4a7d497d92fa08e43ed84112a5624b264dc93512d617aca7d86150e6a20ca5ecc33322ad2f2606f8771067244ca4e6c3d114e525f67cc8d528e7320dcac8459f85a61cd437744bd99a61ed425e865b1876388c203905c897b155c2039547097a2f622abc98d135255fc49d915919ad12f6abf89368473167c11c8f991a922f246bb8bf11ae6355c62d871b046e50043e395890d921b4c6b88d75219e109c6598739070a155a11cc0c104721c6c97b8bf68473326cacd85fb0b3e08e4acb84bd0e733c0c137852d906e1ed4a6c953b0e520f2c36484bb196d12f6aab85c30f6a273c6308c3f1882315c62c865b0a720b8c25984b918a61844394852d02e612f2296c6172ade368a25ec8372aba1ca4308841107f60fe4579842b00323eb45fe932689771d4c3bf42398822547c11c847904dd08e6aab85c30bf61ed45df89cd18c2318c61f8c4118ae316432d86d30a72185c17195890fd6452c25d84bd060608e41168309132a266c4c9893512d62144494897d29f61df42c587390a5a4feaa6cc237080e538c7818ce58f6a1fdc672540f86ee0b6223cc5fb0f6a08dc20394d90da6503ca9d8478ab37326c2fd859f0f6a3e642088d611b122fec63285390fee1c3432d84071352263449d957f197a51fc0b991591ad9565e41b8411084e1f74a3f94c5105a060cac7c7590c61326e7cc859f1aa6351462a8beb1a9e50043e382370e36562436486d31a9a35448678427193556263f590532719167e2cf87c11f321044ac79597106e56446b98d5728025622acbc4111f32167cac780c1185a566cacb4a9d8b8e16e454e559b9ae6355c6ba8d6328021f1c29c86d30bea56663f589952afb254c48f938d2afa156aacbc59f2b2b3e646bb559387a229daac7cf992ab6563aac8c7291391563e6a9892d94e60f44656459f925a3e64208955b2ad605ccac785c32b22167aac7c1732b1e) (ReplayFast.packedGroup 6 0xf2a294c0c1107e1f04ac895410822319c65583d114e10f2e305883f0822206c384876b13da277c36486d71ace2e0c1c1d3c50ea6433c31482d908525472137c383004209bc63183cb2a8232ea137c0210da60e0c61684111b4e09bc2fa8c591ad22fbc11b83cb2b121f0c658426faaae1b4c61687b504de31845fb8407046e26348a589550a5109be369858b177e5504137458baaae030441c84110f6a182c6ab953b0e6a31644e589cf22f61f649e18c57105a185431495330852081c61f858b148d369e3698c551a9e2fac11b83cb2b1232b43e1c7c32a55329e3f086bc870730b41c18020940f4c741ce4383994e0e0c50385f51ad1281e1c19541194e10440608d691b0e32e429d86d30f9255c43f58937132a247c2ad8107074642840b99381140d0e0eaa08ca7070617d42088d6b19621b4c3e494ff2b110e0eaa08ca701820e0c2088bf9141a369a1c1d541194e030420883832a8237de65d83d115010e0e3fb83830e6a45ec6d3c149198a1b4cacc41498a760522653d5411259329631393c494cb17d432d8a64994314f44234bc7907248da010c0210182283630592588f9f54d44d1458b8bea14e43e781332312162c0b9892b0382247c9cf47d78fae513a505ca0b0bea17dc6cc4a0b9bae18046d34021804225c46b685f51aa5060e208842b03060fe2503c83908223c7c9dc48a1835e18a4065808b279920f6214875b1059177e9a28d84860f255c9a240218042030441c860b0822177c3d287d110361ccc450883d0ed61f443d28d89060e354a450c7d11ad920f660a8c3b18ce30222efc021107a36242ef8021107a10446a98c671a8520f6060860b082220f486187328bbf51c46b641af9072182c952882a8043177c01087d10fba5522010c5df140e1fe47cc8239178e008460a8c1b28a2290a010c7f904721ed45e389a31266263c45b89572912030441c955d046e22840b985eb0bde1854259882f08520084407860b277206bc2804021830600843d886570cfe113c4f88df69143030441c841107f22bcc1fd90ad114210ac00f82d3264e203c188862900fa20ac2909078940f35b44b8c7f50181177e2ef87f912e2281c3d287d10fb21ce46528bcf194250046534a078bbe25c4a388c6493973184a008c5e92e31f0439c87f928221f443ec948912e2282c4e58a0d2802281a4b8d56b030605cc3ec87d1018220e473b87090f821ce4208947d182a30ec61e8c370cb61b1c39b9185207a113c2598df708520fdc169835329f620c49d98970a8fb1f643e887c10e721fe4a3e54898a7614f46e5547da912362aa08d47113e2104406088390f8255744508021282210a4a3e87b10306525caaf821f0739525e8d5844b1bed52266c494011b0951f608d839ea8e30304a27c8390fdd177e2ef8c58a823548441654018d8e1cdc6ab45df882255a46b6841101820e7c41c860b035a177c32a4021830620e420887ad0aa200848d584491bee4f3e214954507ed37de41c860b09fa06bc04593b90c52032a556caad0b8237da827d3cf209d04ae2de812a83634aa462e412b8b922a7a060c4112a3e50040d880c1025651f2a00c12b0182500462e41b1818204ac0d84cd58bea335241dc7b510754e5637693cf0bd94e363ba9132a43317dc6d642e38fee17dca8d412ba43204ac17194cea4330b8caca50a98fbe1ec4852c6692821427e394921898eb19ac13f86c0989b2a746e285c1152104ae09582e3188e316a620c4630ae528e62e485bd14710e1648d889e85c704ac62082e3070a3134a724c4185c60e14aad94e485c70e1417185c92802291a171d40118c20b8c09583852802313425ecc75148d0b8e208951f097a0e14a00812b187e1efc620865b0ff21ed462b86170a7a0b8c25c8c530e72318c36987eb132624a48548a46989b42949df85470c1e1efc3f1841128e6427c9c69527044a165408e856d2356557a2abcd1f18b112f625e8d1f070912f6a008c58870b0e1420884bd0fc654aa25ecf9928020ec6aa48c64870b55041d8812b0c1e3e64a009413097a05cc1c244bd978e17cc3fc82390f6a12f46268237183614f42ab44bd84721e7432d84bd1c0931362f987f9178e08e43da898d197a31346b04385a8020ec420883fb05a6504c2f987f90256183c7cc8bc704722fec2089395070a32f2a09cf9918c95006623812aa7a71c34ac452cf8b9e4b3a9c6c60f0822427caad8547259e1654a93531d848209440145157873a47ec1cf507f8fc20a1433484930d814176ac98cb09f5b428478fc1ad073d3c3624c84a69c471ca42824da388a63114a164c9b8a9a4c7211cc71b0e1a30ea095c23902560304208951f12fb32d423cc3d114f508e609580c103633e646bf412b836208e4095897d08221f6c63f847892fb109c23cccb307a229e20d8d595025708e4208897d0362368c0958479177e1f6c63f826e88f3109c181c26f177d04ae4be8da3047204ac18143838da6355a181c71b0b8617ec3ed87b50822555c1818407079625cc4ca94ef18fe1c6c23c90cf196d0c0e20887db18fe06c463089cf082217ec2e18e230a76555c3ed8c3f0f920c0c6318837219e0e0c394882d105e317c3ac875b0c5e53bc065808b1a250c0e38d86d322961facac489950606540c64d4e238fb631fc70443098e5212ea095c97d0bf6368c213871b0256))))) (q (q (q (ReplayFast.packedGroup 6 0x157aae5c2532b93197cae3c39d102e1a3224dc66909361b02ae2c6d30e26570e3da936d0f261e44a6b55c18962163c25555bf823e4c3aadec51f099d302e6058a3d0b8628daaddcc15185617145214c0b8b92171c60555b989b61ddaadbc6670d7956d6820856cab671adc25655b1a07e0b22ad7c8190ca155be2028972a6fb196c4ab896f2ade19f2608c04d279926163da937c837318042db8985182241820dbc1b9036d45be028916eab5b037c1b1853112362312ad5c25f28ca429aad4c2c104360a2aad3c4db08b549061d69240ab4b0d3c06555a38a2210e424255a185ea0bc411286fea8cf03fca33559f83a604da8fec1db23f956763928661049e1a32acdc6610e0156663a68700ab2f035c033559390b6459a4f8cf9913e1564637d84d0a8ab17f4a2a515982f24562ac4c38708020fbaabfd08527ed55de3d583c4908f1fec1c38846a0a74c1c82993c090a7214c3f555738b0a0192ab8c83713f155be863822905a60c9a94bc40f252d55ae23793b4aad30d4c9b08c34aacf1adc7d6556384ca543e13194fb88260e7a425c21510965062989c3392625499e0a79266a92f1c7ca4b49ed812a27b23e1c70d0f85431e38694faa13f183484f4d9b882a543a59ccd9b167131e68638c78aabf1cbca6453bb8e1a4eea965c72d259502060678080a51f17f494742478e5e091aa32c40d073d4f6607c9464a797181c9ec5349804e4d222f3c7f90bcd43de1a290f6847b0acc11e539180f64e42886c053221949ae0e7926a89ff014c9e544fd89fe205427e49f7866e21c446189f6a4cf07349cf406582aa019484689990022000c933514380ee450aaaed49d01814c663da9318aab717dc4c6464f8bb2193aaa4c7c70b821faaaa3c41304960e72aa2c7d90ece20b2a9dc68b28da4ea2a45c41310354a8e3ac92a2a17f092c84549718d9a25c282dc5f90a76042c2ad90bf21893d061a69350871f2634490855b26e20e3c227948b20b53c1e7838e430e2a3702783c70b0e1e370a768cf951e0e3b444308f40aa73050497455358fc20a140a083c48eaf0dbc3ab82d8aa671eb408254d981c2026a233c66308ce1a2a25ed4d91a6e18046a343b18762552425e52ff8bea4bfaa95c7ab0785549e4428856aa3b1ad43d8551b8fc21b02952c60f254a00a2123c665048e1a32a81c1df032153f60258128a9e319948e154ef805206141fc54e58fc655da1b6c32d065e0db417c43d396d60f4aa71c7a929bb2dd4a6dc3d1144d1ea61ec87a8a97352e4629430f85aa0c3aa6cc5f50bee34caa5ed563185552762088e08a92f1d2c38054898fbe52f26d8cdb11bc217f46cc4db18bf618046d851c38e4e1a327f1d1c305e13f3e40687809dab3b547f18edd060a3f4a76acfcf05fa0c2c76a4fcf9da20c047e7547d97d617ec5f85471868e0bd20b3c0c902cd456e1a382f09ce3079c0a34e6d818a456a0b3c0bd06f10546736816702a239c2a27c1e701fe0512a08c1e903214f3621e802891d723b447553b3826e00244a6539f81e204da224c449099d4e061e283c126b707b40a353478f7a4ef42ebc7bd1e3e175a63ec7b918f9461620a9184a67b154407e839ea5af0d541464b6ba94e291c1ec8b6aa56f16148a15127a24e0efa6fad4891bea375a952c11725270614ab35185a30a419292fcc5707aa2e02638cc7118a946261e2918782021ec28c2c115073d430e34686630cca0e8c831c115005140f620a92928b37166c2c887b09f5b0d5c14648a188ee228278fc7e329793c0e30790410052045c2b74e098c164b5a6d3c095272d0f4e6328b8f07a62a0a1e6ccbd079a2e3a641c5e526b532069a382bd05720a9c7424c6781fa1ec261fc611256d27b6308925e939f086489f49cb840e032c044906292e31c548a547f199065372296c4111f5a0e7223bc9710b7225c42e38a74835b00842da84770359131e2e08a98836b06d483c44778822030441c9473084e27e41a9852c836b49f42639080835b00843f885b5018206d40d685b50182272c313922b267a11da4e5c9cb12e325c46a249cb8fca171c64049718b8229ca0d6c5b50306104406088390c16192c32a862904123c7c0d648b38a7617d43e747f191661fc41d841ad87f22bcc0d683fa8fe3030441c80210b6a1fc2459c0c1004216d43058bc7188e00844b888a19aa635842dd8a82907b246c298458b8b5e48a42d440218042162caa094e48b1700842c5954109791776369878e88ef10a445041b58c1611a486685750a9220e430586550c9606d484084fc85d3539425e41ad803e4c9a010c58b107a008445995410761008641e80c10c1600843df84111072206c39981ad018220e4305841107ee14b41748353105a1eb42b6847708c61772296c52d114106b6010883d0852030430584111072228400f8af3139606b4a1487ad216a27c24e5c8390ca9228641c860b0c9619543148206907b0304305802127b2162c2ed955b07611f0e32d86ec8b17311c010452d803e0bca294d539177d0f2e62983d714e10c0e24c85d3095909be8c38c54804309bc01083cb2a8214a41818f0318c10c0e1e59541060655040c184111c12319c0608e090bea1c3441f852d18a6273c2c54529aa8214a22c5d5910e521e9441e88a08a53008413794f1079755044968c2301821f04aa081830a5220fcac88d370c02) (q (ReplayFast.packedGroup 6 0x492629ca7118a60f5c6a14bbfad12165c5df566f8e560dccb37568f9ade170c6a54597ad12100c624458f8b2e163c3d8459d8b3a168c865568dad1a0a428a3c2db228e1e0ab46d3ff05a156ee6a98b2702223192605cc0b2b752f0e2d387b095b31f8c2d64a0f941e2f0c56f810d15b12f0e084810b1785283e51b8a0f022228cab45c8372c655a26203840117b534663fc87fb1a315a1e30884faad0b1f741e14f1bad0a3c6c2718ea8ad0b13a426d8ea6ad073b545db8ada951303645448e88ac13055409d55db886a4c52a0fc525283d56de3de87c104360992a0fd5670d6e009c24e541ba83e38d29e8c1cd0afa04ea994c50b28354aee03c93d0940b18a45024fcd809a11f2777c4db1d121ba4747c913120a1302744c4db2bb53a161a182a9233539fe846885b00d139ee28d89ae9ceb0cfc994474b8e9656da59ed11109fe00442424af795ee3f3415e8e7a95ef0ac41598e88943b287459e810d15ed28265048e751cf12e165c28a269cdf14ec95d85e8970b2e140fd8aca82ef3a3c74281771cde3a3c74281771cfd3a1674782af056a0a747424e6f854639ea735ceef1cde39aa279c4f32c1104a602580f902510b8e38782e289771c9c25d56318ea658c2b40c5472605588e2359622acff1ebc3d695dc8c8f14ac323438f8a720e3ab3ec5390b72156ab3dc25308de5592761c53b0216156a5dbcec3176d59e62ec92d4acef182c8ea567588de545a96dc6070bb24b6ab39c147078559c622795169fbf12e43878fdf0bd158c641b9630a7a30cf488644bb907e12ea733c7b527a1399616a9448908b0a14167417785520aec15a8fc882eb05d40bb884497673afc5d94e639cca59c473182fd1ccd59c618083051cfd58fe74c86771d45080e0cb8202a35344a42434e8b865a0dfa73ec8d72b1105860b091a90f2d39967328e7d06163a2aa59c7d90cce58fa978c80d102e4bc2a57c7ab2b8d4f96396868a88eb183423a93e5259552163fb870f0c0a25ca578c7d915e12d46a5993ba96772d0c2fd8b50961317fc2fd8b3a960f2c2468a85ff160d2c262fc85f316114866a4294ae9c1b14842674d9f9b3e48647064099865a039404c4b45968a2d342fc8e0cacdf104c1258326ab73422ca3280492b7159b620585ff12e559ae40a877eacd31b4c54054ed8c720744102480f8a4a46ea3d2c7a70f4a1264a764807900e203c3c44abd8d922af2b33d0ed027159960788138a9cf0e541cb94e71319598e1b989acacc346b4034565f8e264dfe32c937ea9f31c34a7c565da54645eab2dc62d140959666ed85c915292abe2e185c7155d595e2e185c715654b660a2802305251e063ad878090232044403880f25b151be7a0877ea5b351a496c92d4a72b038425750dd81be437282ac7e1078d1e769ca84b920aa1e74a3753958e1e12e42fb9394acab1c943338700ab730b9c1778262a75b1cdcadc93acaca71d74380565186e20cbab27c089065d59360f88630a6fb0d6c9be52518f7e105c928564b86aa435c8458430ac9308c49b1564798ce00a2b22c7bf07820f140f69189277e051ab21c42715f10c3e201830eac834baca47563f8eba1aeab1ec043013d434e39790d2ac771cbc12c9358ac73093cb1bc72f0d1958d678f80289e83149c7a056338fb618bc41756318e4e1dfab17c7d90eba1af27eccbf51b020b546794e8f9fb23a3c7414fd99fb20a8414d8fd49fb33f341568fd8ac5b176423e4f7383a6075c7b94f3b83a6072c0eb8f3aac57035c15d87752bed58a640a8817038556d640a88190655536630795b4807700eca6c4317862e0deab13d3930c0e1734b12c04b0ad94e2e29e938aa92f199ca4b56238e5a1a4ab10c60f0ae5587e1d4961aac3b1f043d84e039c062afc2dd8decac370d0413c56198d3e579a7c2c07900ee3e12b0bc7df18ea126c01456158fd205bc54156138582086c1db83550515516e28c945aa4cf15f493356118ed2149c4174efb9df60ae415982a71f913bee77d829905563f6277dcfd5053e3f3277cc28505913bde30685749c831edc30189729c671b4ca7c4bb397663a925dbceab1df2065c7804bb39df6065c77b4bb1976239045da8bbd0d8e2ee25d8ce33176e2ecc3668bb0976f1b243698bb69c671b4436b86d91c6539067208e3b0d9e38d2720c6cb0daa3902b03c02f2c0d583e15d9170ac1b00bc8b3560ba6c20bc2b04c51f13fd3c9e79385851e3145ae9b090a686bf45ac1af5607855a018ab02c4390a22121ab01c5d9285158060f7814a9cdf058c73755ff91862692737c1f51dde39ba86ec33921ba4c4a98bc21705fa4c5aafdc1cd2bf557f60e681572bf7469c09a55f980f20ccc17e90deabef0ccc1b3425f807e099412f872f0d150c8e06e8322837f06fc00b90d0abeb08841a7828aabe756a4af8c03f2bdf02ec87e51af81d246ba0e0d05f03c20702738c0ff1ce157b601e8128abd7039c10755e98a3a110c24e49678d362d6445789670db908f634f823d090d579e94284872bcb0034009904a8c83146c2878640ab371c84acd47498a361d22af1c357052157860f6814aabbf1f7c24c86c4a5db185c97655dd8ea61aea8dcc04d2372099aaedc5090a6157660268266abaf17fc321523184a60e7440b880d24621a32aeac7570861574e20683a2aba3181c41f929cab9f128416555cd8216) (ReplayFast.packedGroup 6 0xd6c0fa80ed00e2128c755863f02de0ae451556df8b4a3ab28bbc50d22ed5b762878ea8a6170fd40f8930aadb7241c74d56d981d23a7c51796d785723aba517c0e71d2e3aa40748e9f00e2128c7578eab0eea056431f8a2b945e28ac41f8789102a4b52b6ac6e505f14ece48a8911222a4eca87cd52d21f121b602c886cad770e941db96bb1d255b4e1d283df084e107c7505467a8ce49a420890e0ada3073c19b894ca35b0af424391ad22e127f60e78079067a02d44fe88e70326476420e8e9507be0622b67c079067a23ea3afc0a50162142c284850d0a1e3a947538ead1d6257a47a0875f1d3d5b3615e8eaea63f46ac98f56c980ba391cb0380631d3200ac10d8031005246ac75156c382e25b0a890c05901ce12940f28ea309463a9475484350a163abc11e85cb1d3e149c065833106a60d5c74e8e9b04321a7c1519120ad8f07240e681cb1d263a542ca80ff028d5b0e8838eaaad7f0edc74d56bd83de051aa96c69f1d5d5436017927aa9d3053474951af8442086c19280e922720d248d79405065a20345fe53fd8a1e3ac295ac21b1d32340c701c01921f92d9674e8e991d3e0c9417e8b649a07088c1108e9d045203a474f832505fa1284757868f2c7e2d961578b6485573a4c0298e9d2d5e43f406680e701d23a5c74f81cd055657e2498c8a32a5919de10d82c10519116e21a850b0b9608f433b8e9f01be1dd436d869f1d360d5c22d8485126214847538e89256a569a498c0e700b246ec0658e9303ca54b222dc677007210d447c88f32b4e116c75384d91202217c47f8965192e39842e5823d0a423a7c3ba89310db9325e06c806692631a64758869f1d360d5c02e890110be44a4285805701be49bcb5f8e6101ce032c0e481e311f61b7e19b8ea08db7325c243423d8b9613cc75584a51d4610d4073850b21363a64b1f8039056608f474d82c321fa0e8400c8fad0d2a55942438b6d145a23fc1eb86de8b9713cc75584a51d4610d475896a10eda3a7c84d86db1d3113ce27985ca8db70accb5e45cb88fe5432279c0e700b2142c02b80410db6003400984391d4e13ccb6185211a061a7c2408e9b06ae46ec0658e93039207940f18ead1d4218d49fe8e9f2d9222043f4815f1262172a681c0e700b2142c24585770afa15e47498ead03c2434473893c71e82228c14a8e9506ae3a7c75081d51d36037c68144f380821b6c21c8ea70b6a142c23f8eb12d421a6474f87e92d8e122c2bb857d0af23a4c75681e12c0243440a384f329d20b0c080856f0d7e380ab63c76d0d32039c47f896524b60a5487e46dbad8e3ac434c93150eda23fc4b2925b0fd20a5415382b30db63a6c74c86732d97086cab156c781ce142cb618487090a1a7c2be85791d363a4c756835703c2149c9e356c381ce016428588fd11fe44a484690e7122a5b1cb648e9f2d865b12b64c0e700b20d347a09355019646ec7568ea103be3a4c99083ab23f95b1e894891511fe439c47e893f01ce142c2938ead0af218d4b628e9f213643f474c829505863a6c34f821504ea02bc7d756c581be1dd429956c38c6a3ab40f280cb06620d4c1ab8e9d1d36086434f82a304e95b0675584a51d455afe03d8ea700f23a74b508eb10a421bec26956bd8d3258fc98a8c97992e1b72a4ac51f29295aee0ab9100ad730154439904b115a004c26253df80f24f7ab5bc2a31d5d5ad614f96b5117e4c4ab5ac6a30a3244a489d848700262d1ab59c0df06860a84a2d56b181b6074484a56af8a163aa2b55d6af1d3a449445788ed2d561d0ab57c52303e2016499383f501ce3a5c0e690e11d255ab634d82a3224a22bc47687412d571b94374961ba12e3a9a903c76f0d360a8c19a80550426002c009800504323a741a882f305f20bec1fa83631d2a22fc8948859262a019c7528e61240e3ab428d81d7052d481e02f852303e24c9c75480e70a1e2f240e58e968e831dbc34d83350e8142563b7869b05460cd414b807900ee002c74e8e95212a09d41fa835105f622bc17a88ed0dca1d0a14bc33500aa412c43882972266084c10c89431d320bec74e874306324c2485386e515e53a1634d92431d0926460588ea92d423a94221851d0ede426426b84d90dca14c4903894312311ab67548695066a490c030835b1c8e466c285850f0a1a3a947588ead00be1d7c74b80ed11463a844c88e9303de1ab2921c0010016490a3afc69503ca148c02f86b71d363abc19a82a30ece032c75480e71cc243ac3af8ea6a1d701ec284919a8ebf3abc0738e610d6e3a6c151869503ca391c4148ea10d5a3a4c3af83b31d46586c875926e8d5b126435682d7028e5aa6080931aad4f45c4730475f9d261adc74d805f1e823a7c19a8ea901be20a475081d900be3d0474f8eaf0d6e3a6c151849f087a079428f8e471d42426426b96a70ebe463c06580e71cc15a9e356843d08d2126416b931b0202154216bc2d70d65463e749815d231d5a9675796a1ad420ae498956a3858246d2b50c69906721dc428588bb12061d1ab4fce9f06721dc414a80df1d5e5a7447f885d262a001c033569d91860d9ab4dc2a71d5d25de3a38faf127e25dab4cc76d1d515a5e1f98417214d5a5620b8089038d346641b92a30f0931fe3ee8837084e1034416874d18fd28663fb8d18942b285450c85c314455a4e03784b0ad230e741cf96898092))) (q (ReplayFast.packedGroup 6 0x3a7493182fd042e3a541b088b105b51fce1ab880e837f13cc11e8eaf08b606fc8688eab077a00643f487f32ace3aa416c8eb10eda2ef2279c23d12c63a847578e9309e63ab489085231d56233c1d58976919f08f402c80e703ca032c1ab8eb122723a7c46888bf0b974c4c75444f3847a258c7508e9303b213cc75883450b962d9c46783ab0e8b238c21045cb9d2613cc4758695047a258c750861503b2116c755857b0b961d144a08b648e8b08f49b48e9d09e63ac428d8eaf12861d1428e8ea91d4e1db473a4745928623a411e93691d3a01e42798eb10a36258c750834503b2014c75780e7256a44e41478e9f074a1dbc3c3874505aa2f2475444f3847a13cc43f88d516ce4ad4ab34b67847a258c7508eaf05863a7c1d597071d5625de0af910491d708f44b18ea11d2607647578eb1068a146c4bb82c31d3e0eac3b7842111d61d1a4bbceb10a3608f44b18ea1068a3a4c0ec8eaf08b63aac2bd8ea90eda25da5b2cfaf1d51172e11e8963018a4ad414686b9106513ce11e89631d42039c02c83570a4a032c0ef93210756495211ec4f31d5608f414ec4a31d4908f62798eab22423ab42528ea30b960a7414a8e9b1d5e039c34f84350a2e121c47f912921ce24548928e9d06a62d9474991bb0a423aa4753823d1d3e037c3ba8e8896cb3a6c14e82951d5e1a7c2798eab094a3a8c21a91211d5a145c24388ff21ce23f484683ad04ee003c8fe44f39d52172c14e82951d363abc073805909e63a9429297031d3a2d9406591bb03c6077c7498ea11d2a0ecc4544b658b960a7414a8e9b1d5e0d641a68ea11d3e037c3ba83a91a56424c8d24961869a0b222e5c5cb0e8312947558eaf09421b8675484f31d49172e7578e9b1d621a6c1a1829d052a259c2e58eab16ce0b1474f87e90dc2258487f89032c3e09d4b7e8ea1240e1b943a045cb9d5e128c75485cb1d49259eb4c8eae853b3a6c75780e716ca3ac47a08e9f213643f474c8041053a58fcb4c89669e83451c7528eaf0ede0a8c90684a116cf3a64b1f896696cb3a6c7578f411d3e0a8c8a38ea52e063a7490684a11d3258fc1928ea905fa2d943ba86930e4e2d9a8a3ceaf0546116c75584f31d51116e757920d1d52128c74c845b1d493d067578f411d52128c11e8ea49e833a6cb8483a51d5601647578f411d5a0d3407390b705f63aa411e8ea50a4a5c0c9aa886d23763a7475081df1d26086474a857b228d5c2675580591d5e3d04756834d037e3a4c2bd90b705f63aa411e8ea50a4a5c0c9aa886d1d3a3a840ef82190766451c74a4963ae12039c87e829505823a6475789631d4a5b06754845b88b613ccb6057099d5e0104751803f1d32258c1598ea508b63aa24b1c05901ce078c1aa80cb1d521494758876d0a463ab428397091d3e0ae406f96ff0fd218d4299891512c61b8c92d86950cee1284b1f570983c60d5472382c328055c1e0ec83370946398406b815b056e5c16b80910eae0714940738059276e0d4c75080cb23760d040e481e503be3a4c75683b32642495443f970191d2108292ad2552dff128c75543298d3e1a6c75283291d615bf606f8ea8a71f0d3c74e807906923a7c1ab8eb100a60cc406f850f0ee24e3ab7dc8ed0e8d5be60ec8053076621f447d91372276003c13d487d8012002c43e43158ee20c52b7bc1cd039e5bd67499311876e3a8289ec0790d6e3a9402b8eaf019a02f405c80bb227a3984073886d1d523a5c74f850b0eea0ccc17e82af22660d8c0e888c51d5a246cb6393291d5544f675780cd005e0ad4033885510ba44f44618e9f06660bf41b192778eea3aa289ecea9227a142c2878ea50d6e3ac289ec0eb1d2e3aa406680b9005e1a5403c8e47227a3a9493b857726220cf419f8ea11d621abc35a940d1d265bc62c296ef90523ab2a06c3b7230e0532988c051135e253474981cb039e3a5475083b7262144f60758e971d5200bc64b86950452215442e885f21fe259448d913d1d361adc7588eaf056a1db436e940d2c7e5bb624f8eaaa27b085c19d829b04e90b5e0748e61005e3aa406680b91c8e02cc284850b0a1a143c7538ea51d5a3ac42d295e905ae1adc1d282b1227a3a6ab06c0e91cc200bc0758e971d52033405d81cd02aa5bb474d960d0a12142cb778ea71d4a0a3414995e9052a0e942bb806321da5822b06c0cd01d239840758e972dda3a6c0aa81cd005e01e405e80bb1c8e583475296f1051a0a4c14a83a500c626bc42a833d10ee3a8409d83b90aee270ab06c0eb1d2e03a47308155039a01e40288ea9019a01942c2960d1d5a215442c894d2d9e0cfc75096f390523ac2b78c0cd01d2398475480eb1d2e5bb474d8223004e05540e680bd1c8e12742c785770b3a3aacb068ead0c7e215449e8622addf391c284850b0a1a3a9c7528ead0b3a57a2b76c1cd0676241ab75c155028a3a4ab74ceb12dcf1a6475754e98aee1614a7456d983b6075c0e88e931d2a498c74b487b86aa391c011887b0f623c7c3ef829290f703bc011812f03d215dc1aa805d0f561abc1468293052a0e9443d8139211a216cb6c882925795b660f4852501965b6406696a690f73a4c0af815702b63aac74b8e612242039c43d85b2adcb23dc43b96e5074a0edc749815b02755b96826903f1d4a1a5424556e3874a0edc3c18e92adc33aac3f981710fd228c2515ceaf0eea) (q (ReplayFast.packedGroup 6 0x4da148ce6102aa035422d81c92dba0a4433a8001000600bc8868e9906720cfc4798e9f12c63a7233ac15508b60a4406a81c90cea018c00493668ceb2504028845b03920354148918d22063a541a281e91d41161e0ab85770b0e3aac2be8ea5283e3aa433a8eb08b0f3754097845b018a128c75285851d5a07c4750952b0b0e3a6410d86771452542a6eac0b9018a375222dc2951cea02e487e803f08b543de4408901091539ee15c8e9e88b7116c74c4e759cea3aba1bec37d1d3d39d615e8e60945303141468eaf2ace3a9414583a50d2a072405c8a291cf6398442b8ead0a2e43dc74985851ce943de0f08e9701aa45c47a0c85b113639fe4468ea890af07bc0f881e51d26215c74b4e7b9d5e43f4252803f2aca58fc5164a29aace3a94062828d1d5e3aac14583a50d2a02e473f8a291d5a07bc0f28e931d2e215c2be93d121fa2204020890128723a8a514d5671d4a031414585170af239ec51481431d2539fe75581ed03e23a4c2d58ead0af628a273dc57b03920314146828b2ace1a541d28ea51ceb04ec440890109c934ae0f0816f1d2d2ef6755815d02da078474b49f58c0e15ca4a0c16b1d2e0784468c15b1d251d1687b8e9e89cb161424540bf852a1d140f181e903e23a5c74a8ead017e01dc0aa84e51cc11d1614a81c91d420d1446881bf05863a5c7578e9f0ede036c1d583670e8a22ea475c85510ee194a468ce6102b63984750834511e63a5c0ef81e51d2a3ab428d88d1005e3a6415f86dd01ae3a7a468c1df26420a5473f8652817f07a40f88e951d5a01dc2728e61017e234447589f489cb146c1618eaf1d3e0ce43b780db2d3a1392468c1f11d5a146c0f48e9500ee4c840e480c51cc2035405f92b712823a9205fc0bf1d5d0a461d280b9018a0a2cafa829104363a7474c8079067e2d9c47588d11cc12d9e1d58ea092ef13fc88b8079001a3a74246869526d123ce75788579cc20af475083ab177a3ac473080d5039225dc74c802f231a018c74a885510ae07ac43b88f31d5a582409a85770b0a15ec0088ea51d561adc24f95e91d463a9cad38ea892ef2ef47588e6101aa25dc7528b6722e23ab442a81eb10ee2f268b18e94977b398405f82bd1d420eac75080d503925c124bbc977074a398406a821b1d42072435b956726ca0a5474f910f14fa230c46a916896cf03542c2851700ca3aa24fac21b1d3126663b7836692ef3a841d58a588dbb03d403b81c90756443205fc0c70172031405f8e6101460cfc1a283391d3a3a8474f8221276e07b40f481f11d2e3a4c74a93211d5a05544b18e99005e0ad4031918d10aa21741d2887712ca0a4c4cc93eb0d2a15ec7528eab093e58fcb4c86dc92c74354212934c928301dc8a188690af600c4755849f1d4524c602f80cb264e0d541a58e9d1d365ab474f49178686141c3a348ef8d32598424548eb83c607c474b8e7b1d59234613f8e02803f088474e821b1d32007c46886b7227a24c475248d18aee009c45896f11d49233e1108e9d04363a642bb8027003e0cfc758888f11463ab42c28ea50d6e22c6292849c911f0cfc75883331d3e44f4b06473f876e3a4c0ad91ac8d3b147c75642b381d20b0c1a4828d21fa3abc01f80412aca010401f963f1d323a4c0df8e970586055c1598a2c8d2f19a435d44dd85623a621f3c0eb23750f86285802f192e217c48d885d12ca215448188f701b20f84758876d0d324c5429985310dba448c21a85fd0e3213bc48489690e7e1d1c19f928c87c3031c285802f192e217c48d885511de220c47b80d9069214842938ea71d5a10e489195a30b0a15fc34a869d0d2e15dc74983e70a6213741f043e78d2a031c0178c9710aa23bc44183490ee60f867228e49028e4b6473880ef076e3a543cb8ea103aa17941f083e702fa468c25f488d81b205aca76480f80ba1ec48d58101208215423f9c5250ed119d628780dd0c7e19d444f891b0a661d063b68eae8ceb037431f93d68c7b0b0c155d6a51d3d03de2c38ea12dd21a5431e8e9b025e03dc74f82c31f5a4da400c82aa81ef142c33a81bf1d2e016407b891711461b867568eaf0c725b1233ac6950c7a3a6c0df8e9701ba073402b80e91d3e57e474e807126d118f6a96821504ee03dc45545879d520d8422dc2b31d5d0d8602b81bf1d2e07340ab850b01ba0d8474d83ab083611fc07b88fd08b621fc88a88e911aa2264b6783db040a080474e83930c7a08841a7841f02e601dc05a8337068a3a7c75882c31f5a1ad461a86951b763a9c2c0c439090d107e0d4888d11ae52b420f445b837e3a5c0e68057027604d42c2800926423ab405a81eb066e0d1474f8eb101d246da07bc1bf1d2e03742858157039a3914724908d1136234c09d81352202081410083db0b0e160400880f70c7a10240d4888f112625e44028eaf0d2e19d43b986da86c30eac10a8299068209cc455913b211a23ec0048134837f3abc11e81bf1d4a0d8422d82c12d823a62279c3ab1d25116e757836108b63aac37081bf837e0d8614a8eaf241a0acc74c41bf847a391c27981e1037e3a7c1618349280506fe0738eaf047a13cc3f98eb10e82258c750835b0ede203c1b081be901f3abc758876f066e0d6c75185070a4614747568ea905b23a9c27e8f1b03ba01ec4fa831486c308f41608e9912c63a8419b81e101ce016406595a50502) (ReplayFast.packedGroup 6 0x3a6c0ba8e61037e3a5c25084a31d5e3a8c755869b0c7e3ac40ef81991d4a3aa400f8e9b00aa07240cd822b129a2444297823589b24262115c1991d4a110c00f8e9b0676457474e419b9d52007c74d8055039203147538f1b086e14bc48a8913122223d4482894d2b4e130419d83351d321b9474e8e9f043a0c4c17941758336007c74d834104e209b4750832512c605d20cdc695003e3a6c1158eab177a3abc15482350002066a115c1991d4a007c74d81c9093e3abc75182a9045600c4758916f03bf01e403d80771d3a3a9c74a95e9286e07a4b4541999d52007c74d850b03323a4c0f681e11d423a5c1a080dd03be3984a96884307bb0aa47574291854a210a0efcea90a16066474981e71d2a01dc0e4801f1d3601540f08e9701ba07b47508341016a24fc47d912903de3ab41ee8eab0af23eba0cccea90a16007c74d80550392066475581df1d2e037414885851d5a07c40f58ea11d2a4c841a083b300ee23ec886912902aa39841eec4a51d5e47ac751429187ba3aa40ef8e9705223a840f88ead0c72142c0e4848b11fa24fc31143dd803e54b474d42919d52077c74b850b01ba007c74d83412a5a5be20efcea90a16007c74d823d03be07940f18e611d2a3ab475080d90b0a269a0cccea90a16007c74d857d03323a5c11e81df03c6398474a8ea101b2269a0cccea90392037431f8159234e056400f8e9b27a20a440cc432583c607b474b81551d2508d600f8e9b055202fc756917110aa216443b90191d4207b40f48e931d2a15ec990959e83372ef400f8e9b00aa072488180771d2a079c0f4819a84570aa41a18e84817f007c74d81c903de07c40f28e93017e3a820cdd18f1d4106661d98ea0817f50fc74b401f803e02fc74b81bf03c2234473040bf803e06640e481f5017e398416181571d5e3a7c74980db03da079c0f78ea11d2a3ab403b8ea90a1a18e43ba89f713d62784a5a883f01af20543c440bf82d6007e0cc822b10ee02fc74f82c31d5e398400f885701ae3a84756885b1136066c73f8e9683370784279819a817f5bf411a40699d2e06fc730401f845621dc0348199039207b40f482911d264c8475280bf026e3ac400f9332846b08ac481887700d206640e480c5046a22fc46088591136035c73081bf05823a5c7578e99040a0f74752832505f60bf474e8221207e413417986951d621b9493b80bf06721d0c749851b03de3ab21eec1bf1d2e0a4475083dd1d5a18e475443dd83de07ac74993210ca50c960cc8eaf037e0d6c115890300d2391c19286950d6e49dc75880bf1d2607bc756851b06721d1a192c2c1018e0314149903f004e0c9424e84a30942167496e8f23146d08d61ad80690332116c11a83dd1d4a0b4410d93331d5e04ec75843dd846a398406b885900a208ac43b8069039203141488ea1066e0f749ff8eaf0d2a215c756851711f600348d643dd86b60b440cc4235845621dc034819908b603140df82c11d2e3abc74c813b1d6208d474e8221209a3a9402b82911d42473417d82f30df63a9c03d85112da10a460e481ed03d207c4749932127d23ab2115c0690332116c42a88bb01ae39840df82c305823a5c74f8e99045640fc74e823586660bf48e5422b88b6066475782c31d3e06fc74b80db02763ac4062869504fe1adc35a8ea524ee26941b495f71d420bec74e81ed03d207c41798dbb1d263a5475686e51d4e1614641413b8672266206bceaf0332116c06b8e9f057e48fc74c40d781ae583a034c1990276398403482bf1d3e3abc06b822b10aa583a115c13b033201a473082bf1d3e0e940e488e310ee05d47508337084101a609d8e6108b63a64017806910aa04ec74c8eaf10ae3ab4730802f074a116c43b819b1d2e3d04a04419b83c2077c74991011d2905d60f181ed03d23a5c5e48e928277066414283a508b60b0c16081751d263abc0e4819b0aee04ec43f88d507ba44147558a7d0d9a1b245408a7b094a323a0cdce9f01ee3a540f58ead14ea16142bd96ff1d4903de74c910110fe23548828eab094612947528ea91d4658fc21a80f70e8905d60cc82c107420a141d281bf1d2e0b0c74f80db1d32116c0e480c71c8e07b40f383bd02863a8474a81bd136e291c53a8a11138626ec53e83371d4a120c240911324d608ac11a81748333116c05c80c50522079c0f781e11d2a06f47568e970b0e39846ea814321fa006401f828d0742289c34a80b921fa0104751803f1c9205bc75584a31d523a9475795650a1618e421a963f175a1b6c5d28ad316da17643b98199033651445cf45878522078474b816b08b6289a148c2910b0e3a9447989768b0f3abc6ea83a5037e3a5c33a8eb11d26116c0e492b505663a7c06d83390ede055c2c3813b06ce230c43f49779baa0e940df8e970cea3ac474981c90a3228a41598e9f01b60ce42c38976945302e47014963a11a216c8b846759d26116c33a8a2911e625060ad8e6091e73a4c0df81571d2d1d163ba850b0db519d605c801921fa0a467498e610cea0a44749467582b619d236ec50d22dd19d674b81e31d42079475681df1d2a116c0628675051a0a2c5148695074a3ac4880851b068a21fc36e894301ae1d1233ace9703c63a840ef8e9508b6088474e83fd07d22dda148ce6108b603540aa82911d6228a410d8e99005e018c42a887711e607240f4801f2642)))) (q (q (ReplayFast.packedGroup 6 0x391c1a2833d1d623a7435b86f912073c7c458488787ea3a52441c4270dbf12cc05680a90662009400b801d0046391c149828b2666199c93686b9052a3ac496287231d5e0ce474f969921aa0b0c3d88ea91d323984820802f151211f475140ad81520cc4077801d0046003c0568eb1068a0cfc19c8ea11d3a3a7c52988f107ea0f7c1898e951d321b7c145829506e20b0c75780cb1cc200bc75483e1192e3a9442a85230a3a220c75687971d4d1b7e05480ad1d620cfc74e8a53068a109c75044c3910e04f2056c0a9066203bc01180ad0a4a149c2908ea51d5a3a9c2618293074a1b7c749858523fa221e84795a28dbf008c054833109860a4c72380ff02020ef41db8ea12ad2240a310c0ff076e066a261c765015b02a405980a306620074011800f1c8e032c05682f91d3a0ccc19e8e9f1d4221b40758e611d2e0a6c34a86af0d6e44f47578ea51d3243541d2931b076e1cfc0b582bd02063a4c003918d1d290a6e3b48377051902b6198801d001e032c05480231c8e02b40b082930ed20a341bb84270dbe3a7a0b0c6af2a3902b601283df01520cc407780230202040c74984d71d2a3a9c05686950d6e3a940cd81612ddd066e5ae88f107f902b61498427186a0ff2054c0a3066203bc012801d0046003c74d834306820cd419d8eb11d423a7c74e8ea901524d544368e971cc202b41ef83f507e63a540cd82f32842466474c88290ed200bc14d8ead104e18e426181011d26135c0aa8ea722da549c3cb44c38d2a02cc0518e470f621acc752927b15523a9c26c93da83373a6c1a08ea106863ac4b778e9b06763a741a18eb10df63a9c37283411d4202b41fa8e9507be0cd474f800f066202a44368e61003a4d5474b8ea9016603bc2f28797110e222c42c88ad098a130c00384391e263a9424f822b1d5502b674d83351d3e003c19880a910da39841a08ea1003a4d5474b8ea906763a741a18eb10166028c01280231c8e0be437c84311e3e20a44b1875d1d5a04044588e932ae63a92054ce9b06863ac42908ea70a4a3a9421c85271d5a3aa419d8e9d066a3a7c1a08ea1016602bc05680a9066203bc011876105e60be418983df07ea3a6474a82150bca1e5c443888b002a251401786211cc218e40cd4963904e1be43d849178a42244e37b84d6920b05c475548f58a1e3a9c78d83250dd210dc74748f38d360d0c1548275115e23b448b485780a60154b5f8e92883f258c09a401186ae00bc14a80d9001e3abc20f80672272215442d80eb06e2238c47b8877127a226c74b816b11e63a4c0e688d50022215cb068e9d20ae5b4c81f48f39d2e391c4798ea1039e2234756882511ea0e94b69842120ae240e19e8e9c91eb0d5c91480230202346c14948f386ae003c72383b710523ab4413850d03a218e43118577281a088c357829291ab3a5c00781cd0ca604d475083a508622306a328f9907611dce0ec885900a60364b678e9d10aa23dc097800f0012004400180f5129a0d0419b8e9b1d3e1dcc730885726d24d9481f82951d323abc20f83a522720f6c0758e96883f14941f08ea487b7216c469889b10aa238c0ec81551f2e0f6c10285ff0726107a42bc6950d6e262c752477384420aca3a2c1d900a603640aa86750db6215442c88f710ee582409a8577001200442ce8eb1283e3a94285898b2d9e1a549b48e9c8db703648b3467583b2014c06c8001000e000c01781351d32220488a936512021a544c58ea50d6e3ac42cec50f068a23ea2c3c2a12b2d14d675296e71d4a10d42858487225224543a089aa89ff3a8c75284350a16015c06c800f0a3e13fc75885351d2e12ac02c80e910da44e48cf834b1d363a7475086a3039e46a4b6745359d4a142c06c800f037e03ac73091391d361a8c1a1829089ff147c007834d098321b4255448392023a8c31f80d908b63a9402b850b265210d4909876b0ee2121c2bc8eb10d2a3ab4a1b88291d3a3a8403c81cf2da222548ce4481ad8a3aba22dc63f01b23abc3ba82350a690c9606c8ea71e361424297429d8a4a003c138c34d10d908f606c8e9b1d4a08545a388af123606fc74b8741265108ae06a816d22cd077e16186be83933abc1f08e98833301e417e913282eb13fc24240bf8a1e02fa00fc00f06620ce400f40bf839a014c06c863f0eda4ecc299401f90da3a7a007cea901b2007c74d800f0a1a3ab40ba8e6107ba02fa0bac1991d4a5bfc00f8e9b1d52003c2868ead03e23a840f78e930766079474b81eb2642036431f81592bf5003e75481c903be3a5c0078ea103da07a40f88e9326423ab40ab81751d5615ec09b8881128a3eba0bac22b1cc2066414e400f9d5203640ba822b1cc208f40ef8e9703323a9400f8e9b00aa07241a080b51136003c74981ef1d5a18e410284a31a563aaa007c01f1d36015475480d9047a07241a088fb2276066475283b304f6003c251910d04db0564755423d9d5203640cc8ea5003e3a6c03b80a91d2a079c0f481eb1d263a8475696f90af65bfa115c1df1d2e3aa406c801f1d3608ac03b800100123a540f381e91d263a840aa943d24b908ae75480d902ea007c74d81c91d5e0aa48cd83411d4207b40f483251d263a540f0d17110aa21dc90141df9d52036400f8e9b039208f40f081e31cc23a4ca618ea081b3036406e8068833706fc74b41758d2a06647528ea9003e) (q (ReplayFast.packedGroup 6 0x3fc74a80a3168e1a8c45793df1202075c2d38ead0872147c753417f8a0e02a474d80ff1d2a028c0bf81d703963ab474b85270a4606fc7588ea51cc21a8c148417f8a0e02f407b8ea101523a6c02a80ff1d2a01dc05180b510e223ec439888921ce250c89488ad02fe3ac416d851d0a3e3a9435185a700262d1c14a96b71d3e067c37291190e85067e01182f905e60fcc18983a3033e0e022d3c507090d0b6e07f8e9500ee028c28380a91d36015405a888910e622b40bf8eb111f644a407780231d4e169c17c83df0f2e0b6a2d3cea71d62141c03b80a300aa21cc45688fb10b244a437281df0bca0b6e75685231d4a1a8c2c041df8a0e131421c84371d4a3a8c250849f1cc23abc48282a922e105fe28380ef0046149429385211d4a3ab475385e50f2e10e40ef40f781523a6c02a80ff1d2a01dc05180ef0046106c0ea80f7062e21bc444817f0a0e1494293852110e63a947568ea7115a17943cb843907d21b7c262417f81ee0c5c07f8e9503aa106c0548e9b00ee040405180231c8e05fc34a86b31d4a3abc1d783b51d3a30d416d86e50df63ab475385170bca5ae21dac1d50146009410c83e927be449428888a71d4e44ac26b86e505bd0ebe00782a305523a7c4368e6085b730d437c88250f6105fe07b831701fe3a540548e9b0202009446085a702fe3a9c4bb908082ff009407b85a7062e03fc74a8077014607540548e9b00aa04044608871116a21bc4738889083603bc0118e451c8e251461a8e9d104a08641f4906923b20b6c3d8913f02fe102c1da83af0cae1c442f3494580aa391c37288250f621be44a245a781ee0c5c07f8e9500ee028c0ea80a91d3601540128101118221cc456886f1112106c07780231c8e3ab44cc8ea70bca1e5c1f48e9d186a1be437287b1098a10e475285a71161266674a84d712ef015437286fb128b273c74e48c19c8e230475685170a263a9475389039162245c5e148c190f6220eb578ea490f71694458486f81ee0c5c07f8e9503aa02a474d805500ee04040518e47016a21247568ea90a1614247528ea70b4a1accaf448498a1a3aa207bc31701ed1b7e3728c351d3903de75880ff1d2a07540548e9b00aa01dc05186df107a21c405a88fb21ce24fc89480f70aee212475286a3091a004c43748498aee03fc74a81d50b4a16647568b651d5503de07f8e9500ee028c0ea80a91d36015441e88711286212475680f70e931a6c75740f781461d2437280f6909302a474d805501fe3a5403b80a303aa20f447d912910e2439c012922f1d4a1a8c1d4827ba41209ea41ec0ff0a36146428a8ead1d4a3a9c84e95e88dbf003c36f87df0fc2052a07bc0ff1d2a106c0548e9b004630d474e83a901ed1b7e75880ff1d2a075420d80a91d36015408080a3004a008c72387b10cce30d474e821907d21b7c16f86e91d4e420441946df80ee028c895886b0a321454b0d8ea481ef115445588e723b102a607f8e9500ee04040518e4701520e941de83b70f623a840ea80f71d4a015c36f81610cce3ac43108a530a323a7418b887111d2476236fc31700460a3407b8ea500ae03fc74a80a9076e3a840ea81011c8e0ef43d883a500ee028c36f8eb11d52142c43888e903aa028c01191d9083a3a741ef86f923011b7e0ea80770d73028c31ecea9083f146414a863d1cc25b9c42440f781520edc0808e47077a1ec40a080250d6222c424e8523106502a608080231c8e0a4c0548ea5015b1ac435c87b08153391c080802305260584758828b01fe3a54051847f015202b4730831701ee075c756851f1d4e3aa443d969e862f036475441df898a0f7cb6a40f79c8e05840568e611d62146414a869500ee2122056ceb10a32015c23f829500ee06fc0ef8e971d3e3abc0e580db10e2230c09d40a99c8e0404011829302c23ac414580a91cc218f475440a9803a003c06580cd1c8e0404011829302c23ac428c828b052a1a5407f8e9500ee028c424801d001e032c0eb81cb1d5a3a5c99c93512d3d028e19880ad062e3ac401180a901461d7414940a3862e3ac4056875d074a0c5c75880ad015202bc051833101de008c723828d052a1b7c74f8333066e3a7475086f9076e0ee43d88e9302063a5420f8e61037e0b0474b8eaf02ae03da20fc15b083d1b7e9b282c31d3239840088ea8862f1b7c75280ad015202cc051833100461cd41a2833f06723a8474e8e9f107a3a9c21c887b076e3a4c18b828d05863984757815b0d3246b218bd26d050a1c7c18b487b9d4a0a4c14590d50d2a0a540ef8e992a1a398241ec6df015a02a41988023107a52cc149483d815a0cfc74e86fd06723a7c1a28ea10e6a1b7c05480a30662008c72383a5076e0ee43d88e9302063a5435d828d26ca0a541618e991cc200bc0ad918c8dbf02b40548e470dbe3a9c37b8eb1068a20f475046f7804a008c99986b70dee240a41ec331003a003c36f8ea70a3a032c0548023067e0ce474e8e9f107a0a2c1b888c105e120f619c8e9f1d521b7c753851d003a4d5400f80a9016602bc05180ef074a0edc7498e6b026a4264440874109b220f236fc0ad015202bc051833101de008c25986df074a251475083b711063a4c43d8eb1067e0ce474e8e9f214e4d343928e9924da0a3415982951cc2056c01791c7026921ee74980250d6e22c42a7887b0209251605680a9004a) (ReplayFast.packedGroup 6 0x15dc0548e9300a6028c077861503b614340cf8e61037e128c1368e971d5e3aac2d6864d22224ecc4d586370faa279c3668a02833f00940bf849d0aee02a474980a301de067c09b82972221067e05488d082ff02841d280a91d26008c0648293014b0eb474d40a181523a4c02980a301de028428385230a3a14947568ea71d523ac40ed807b01b221cc89b891b0af63aac24f8ea31d5e1db474440a181520284846885b05b639840528e9b033e3a7c148815d093e05fc7514291adfa583c75742839c8e143c75886f7212d067e011800f1c8e067c1a491392dba0a0c75440a585b63984050908d10b621fc87380a304f20a4474f80a5033d0b6e0508881123606fc25084a31d2e3aa47518eab0c7e0c942418e9f033e0a749fe429181460f74002c00500cd09e61508587000b001413940a181523a4c012800f1c8e0b6c75082df0162076c0e681d3033e3ab474b8e951d3e06fc0818e6101423a6c1508291093a09e4359933901ef03dc758429181523a4c07785770b26057409c4279833e3a7c05180251c8e127434a86b304f23ac445787712df50286050835505210b7e0548e9301de04d4136894085b702a474980a301de009400e81d9034e04d42bb849d0d2a09b4730815d02aa127c74b8ea31d523abc3af803101b2067c14d8e9f1d361dd415d86b722de0b644e3828513ad0a6e1549243108109b60df84a304da3a5a0cfc0a91d26014c05180ef004a0a6c1a4834b068e3a6c7508e9d03b201e40cf831711f50a6e0548e93014603bc00e800f019621b406680eb1cc23a5c0aa81cd026a443414bd08d0002564a148c01d001e032c0548e9301de00940118e4703b607340e98ead1d2e3a540df92751cc202b4146849d052a15dc2c9815d2cce45c2141c5091d623a9c35b86f70535077e05484f2833f445489d813d23ea11520bfd26f1d5d02a605180ef004a391c07f81011d2a01dc054817f033e3ac41a6835906a60d5c74f8ea11d3a3a6cb7e83e900aa077c1418ea510f63ab44818ea70f2e144c87d42838152067c758834d1d3e0d5c74d829f06b23a841a98e9d243e02a40cf8eb106ae3a6c02a80ff1d2a0d6475083531d3a0fa410c834d1d3e5bf40bf80c900ee028c01288a7227644ac47d82df0a221b9414841df8152067c75883571d360d4c74e834d1d3e5bf41ac8ea1019203fc74a81011c8e1a543598ea51d5e0a8c1da419f8152067c74f834b068e0d247508e9d1d36077c45382830d2a0ea422a428383be229c054819f1d3e0d2474d834b1d420d1c74e82831d4a0ea44d042838152067c74f80ff06961cd40648025093a427494341df81fe3a54054819f1d3e0d2c75083471d3a0fa41a48e9b04320324051802522560b7c37286e90521067e05480c9020200940118e47033e3a6c14b8ea503be02b424e8141051d077e14b8ea5033e3a6c0ef8e61056e014407f8e9501520d54750834f1d3a5bf40bf80c9017601dc05180ef004a003c141883d093a23ec834859910b2064c755917102da082c74b429783be398415b805101fe3a54b7e817f00ee028c28c88711186172a0efc0ff1d2a02a40cf8e9b06aa3a841a78e9d07d20ff4b6b96fd262e3a641608b76833f5adc0bf80a901fe3a5403b80a3033e3ab428d87492dfa4f7c74e835128163a820cfd6dd00aa5bf40bf80ff1d2a01dc05188711186067c75081df1cc206fc74b89a50ede3aba0efc17f01fe3a5403b80a30152032401281df1d4a1a8ca0541df8b4a127434a919a833f5bf484a8eae82ff02a406480bb01fe3a54051801d0142075c0e581d51d5a3a5c75088a3037e4d541aa8eb11cc23a7c74d82a102fe516c752417f801e03de4988eae8153007400780a91d3605fc06580cd03be3ac416d8ea707c63a5c1f38e9f01ee264475740f7803a003c0bf80cb07c63a5c99c81df1d620f9c74f87710a1e067c06680f71d4202a474d80ff1d2a01dc1f9829687c7077c75896dd07c50fce0ef8eb101521d2474d43e381fe3a540e580a91d36077c758874901523a6c02a80ff1d2a01dc051801d001e05fc06580cd10e2250c16d8ea703be3ac401284d70dca259c3a142db83be3ac40cf801d001e05fc06580cd01523a6c07f8e950146145416d8ea50d460f8c74b81cb2bcd0f8e06681bf28b6398216dc1df1d6214540cf801d001e05fc06580cd01ee3a840548e9b00aa03fc74a81010146009472382db093a1a543ec87b10cce3abcb4c93910e8e072c4ba8e9722760f9c13a92071d3d0b6e0ef8eb10a2a0074007817f019603340548e9b00aa03fc74a8077014615dc84e8ead03ae179405a893f0c490a4626b8ea683bf067c00e800f02fe032c06680f71d4202a474d805501fe3a5403b8101014603bc01280231c8e209c41487b11d5a075c4898ea70a26179405a887110e6222449f90e7115a1e5c31283df0aee077c17c8e9d23f246920efc6e50cce131445884391d49067e0bf80a91d360ebc757417f81523a6cb4d80a91d360c5c0bf8e9d0a0e015407f8e9500ee028c0cf8ea50a4614742928ead1d4e3ac40eb85e525061ba44398855115a077a0cfc0a91d360c5c0bf8e9d0432141c02a80ff1d2a01dc05180ef1c8a39240cf8eb10a4e14847568ea703ae179421c80b511f621cc8258889225222b435086a50f2e05f4ad184c5097e0f8c1f5857f0dce468a0cfc2190a0e))) (q (ReplayFast.packedGroup 6 0x3a7403c80a306923a7cb7e80a91d26014c1aa8ea103b2253444a887111d20324077800f02623a5c13681d90aee18c4319820502661082098c06501523a4c06480bf1d5a028475281310aee15f4755864920e904c60df8e6100ca0d2474f96fd01523a4c1aa8ea103b20d3c74e8079017602fc75680a301de003c888806982f60572032c0bf1d5a01a474a810301523a4c05180ef0046391c18b813100ca3ac40b0819f05260e9489b81d9016901960988ea9017e3ab418b80a11d4a02a474980ef004605fc73080651d2e04dc34a848b11fa2404846885f05060a2c1d2815b02710a0e0548e93052a07260ad9170826f05fc73080a11d4a0074011828d052a5a7c9b281c926a104c675480bf1d5a0c5c0508ea501523a4c05180230aee15f4755813702620a0c758817f1cc2055474b864903be3a9c03d89b1083e1a541464283815202fc75680691d2a040c0118e4702c20a4c4149684826f3aa418b80691d2a040c0548e93014603bc0118e47026e39840df8e97039a05fc7588161033e0a4c1d2910c82ff028475280a900463abc15996a11d3d04de0508ea501523a4c2be8eab0aee3aa405f8ead062e028c077802302fe04dc0e681d91d2e3a8414180bd017e3ab4324800f041d0a0e0508ea510523ac400e93510555077e28f907482ff02fc7568025001e01ec0008ea722ce147c267885f0c62136448d9194826f014c886887310d20e94480800705261a544c540bf80d23a5408180a11d4a02a474980231c8e161405f8e9b026e0d540bf83a505260a2c0b082951d62077cb7e8e9f21aa0b0c74c8eaf1cc200bc0ad88ee83bf01a474a813702fe0e9401180bf1d360d541498e47020605849868e9d00f23ac414580a91d26076c05086b91d4905fe05f8e9b026e0d540548e9303b60284752858500d23a5408180a301de008c72391fd1102240418b913700f201ec0068e9d1d4e12341fa869514a60a4c37e83b90f6104de18b8ea101423a9407780a91d26077c8fe88811202445405f8e9b03b6161402980a3004644dcb67800d1d3a12341a786952d0a0a4a05fc13701423a9405f8eb10d4602a474981db0b0a028c077831710fa44da05fc0bf1d3e02a474981db01423a942c280691d2a028c077800f069a0c5c0cf913702fe0e941d98e971d4203ac21881850415067e012807900f63a748ae8ea682ff0c5c0548e9303b602847528585014603bc13640bf81523a4c0ed80a11d4a161405180ef2dfa02fc73081bf1d2e067c758817f04db055c888417f804601e403d8e9d1d4e05fc37d9180833f5bf40548e9303b60284752858501461a8cb5b80a482ff01a474a80a11d4a02a474980ef07be0fd475083b323fa23946d240bfadfa02a474980a303b6241a052d2852bca1232034c069014902d64148ea080d302d475880691d3602a474981d30146003c1a68317017e21b44838e60817f02d475880a91d26074c03b80a11d4a014c05185070a42149c4398ea71d5a240421c8585090902960548e9300d23a6c1d680a11d4a5abc74f80a51d425bf405a8eb101523a4c0e9807701423a9405180ef2de244da052d6fd01523a4c0e9807700a6028c052970110e102d618b80a91d2601a474d83ad01423a9428c80a91d26074c051807700a621cc480887121ce01a474d86a304f501a618b80a501523a4c034834f06aa0d2474e8ea11d3e0eac05f4069816a3ac403b80a91d26074c051806901423a94011863d051902d603b80a91d26074c051805302e601a405280b5211a54cc0508ea501de008c1ab8293074a47f4756882907850296050888280d302847528023014a0d5418b817f1d3e067c14583a500d2146428b96ef1d6101a60548e9303a601dc05180ef221a446c0ab8068833f3aa405283170d2a02a474981d300ee028475280530146142c20f88731d62240427296ee82ff0c5c0548e9303a601dc0508ea50146008c754817f229a435420f82c31d323ac40088e6082ff01dc0548e9303a6028c052831700a602847528ea90a1602d484680ef001e0e94b7196bb23fa15f474b8ead1d5603ac0bdc649041d02fe0508ea501523a4c03b81d301de028c89b857d1d561614756805310d622140bd83e9032649ac8718e96814b3a840508ea52d5e02a40508173014a0c5c34a8e9303a601dc7528053014621c443988e91202077c24384391d4e47642118e9d07be1bec52940a5aa661aec3d78104814302a47498053014a391c05f80a11d3605fc74a81d3014601dc18b887112863abc35b8eb10d2a5a643a3417f820602b209bc0a9075a3a4a050c0a91d260eb405040a5814202a47498ea90a123a9c14180a4817f3aa4012817f093a153c05083a501523a4c051801d1c8e0a5c75685930b4602fc730815d026e02c40e681d903a63a5c7508e9526aa3a7c3d8930b0cae067c74e4235806203645448531046a3a9a0cfce611d5603647228e491d5e12c4b0787750576113c42e885f1186259448d83630a6614c438e82ff05fa18ec4c689550fd219fc3714137804a05fc24e82971d5a164c05480bf1cc2057406c85771d26028c0778137033e4cac8468ea710b60a0c8b883dd1d3502fe012817f093a0a5c75685931d5615dc0548e93014603bc0df84a104da3a5c7578ea3039a18fc05f81371d62220414e891b1d3e116c192429781b200940bf849d0a9e) (q (ReplayFast.packedGroup 6 0x3a54b4c96aa81433abc00f80a11d3e5bf43b783670313015402c8065117e22ec89d928304ea2d6475382131d32110c01f80288143007c02c800f01d2467c4368e9d06963a841d491251156239c032800f014102ae18b80aa814322a4050841c815702ac74f82c51d320b0c74d821501d20a5475781bf1d2e0164032800f031221b4283823d015e0d0c1a08ea91d623a8414e82710a4e0ca47528ea71d5a10e431c848711fa23fc49f90e704ee0e94a748622847b3abc00780ab1d3e0624436850705863a6c14a81bf1d2e08f4758829d0a4e3a94756869f03a2579a11eceaf001e02ac74f818910da141c1618e9b00aa0b1474c8295037e3a5c34d8b5922760a5c47d81d11d5a5b1c2918ea9047a3aaa14bceaf1d361a6c39a807b13ce3a9c28e86be831302ac74f82c31d360a5475781bf1d2e0cc41a6834b068e3ac47508e9d0d36073cb6e93de815702ac754413b852e0622055c295037e3a5c0558e9b05ba3a4c0e6815702760d84752413b9d5e1dd4b7e81bf1d2e0e141028899113a445446195f7134a0da409d8e9d1d420bec7588221209a4c24b5d8e94870b06fc74b863f2dfd0d860558e9b037e3a5c16e8e9302ae07341608e992dfa0a5475780592d420d847588ea1070a18e4756807111450e162858205070a5b1216ec1bf1d2e02ac74d8eaf0eea0a54032800f05660514b7b83b71d420cdc4d282dd118a3a9448d850b2d8902ae7578775052a06fc74b8065001e0cd40558e9305660f947528367118a246c4d5924f1d590d9eb7e836687cb0cd4285869f2d8a2454894913b241502ae19a96fd052a3abc0df8e97039a02ac752850b2c3102ae1f282952dfe02ac0df8e97039a0cd402a8eaf0eea5bf402c91771d5a28bc1f3850f0a123ac475388a308b63a84aff891887cf0cd402a8874815706fc74b81cd066a0154b7e8eaf00f602ac0058ea7088614742518eab02b25b1448a93b3227615dc8f9827487cb06fc74b81cd1d5e003c31986390c7e3ab475583e500f602ac753851f0c6215dc2c993e31d490f960df8e970c7e3aac0e6833500aa3abc3ba96fd052a128c1b38ea523ba22ea0bac50b039a05642be8175001a2cf20bac15902e909c6290827087c73a5c00781d103963ab474a851f28ce18c216ece9701b2019400781470b3216947558ead0c9a05bc28689bf137a43c2159c1bf1d2e019431c863f056505d60e6857d02e909ee28591e8826f06fc74b850b0a4e1b82002cea51d360cd406c85072d6a3ac429085271d4e3ab4002952d2bcd0016032800f03a2076c74b8e93037e04dc73095a311fe2404873885f04f600120ccceb10a423a9c2938ead087201ec109805701b2141c032800f1c8a3924135821b04423a6474e833305fa0f8c0cc887111f62f643ba88b522520b7424284870dd653a42c1857f0b0a261c74983e526210f8e19296d8876b3a7c3ba96fd0a4a147475882d91d4e0ed410d82211d323a741579134876b1474753807b0a463ab42928eb10eea141c149828d052a0c944f590dc864b076c0ee96f485b70a44756850d01b24d9474c802f01aa149428e8eb11d4e3abc15a876d00ce2a2442f8ea3123614cc31a96ec8523148c06a82db1d56148c02e8051001e3a7c192849d0b4a3a4c0ae829110b20ed406583db80c23aba1dac0d906aa0d3c1ab8ea11d3a3ac40ec80790b390c9606c8027086610ec2218ea31d4e1424192829526d23eb474e8eb10ee23bba192c43b1d4600c42218ea715120b7e3ba8eae85b7148c24f85931d4657a40188ea71d5e035474f82bb0eea2a2206ac00f002244e2035c16b2dee03541d2805100ca003c4fe96dd1d623aa4b66806b0a1614242868eab1d4a3a9c75686b70b2657a214bc3df1b4900460758e9702d64d9474c802f01d63a5c75480cd00ca0a5ca25903f052a004474e80631d62583442f87411d26246c4d592291d590a5e7578ea901d63a5c1d293651d32033403282b522e2216c44d88d3052e3a4c882888d05673aac155d1071d590a5e06693651d320ad48b8885510ee03ac74b83a5005e58348808e9d1d2a0f6c9b482211d420dc498440619d3e0aec14b885b11a6018405d81712d1a0e948824297819a08ac74c93651d3e05c4b07422b805e033411580671d2e0ab40758e9e85070a8419a96fd00ca003c42c913b22e209e40ae827b874a0512136c2a12dfa1ab20cfce9303b2463a0bfc6610d2105ee0b89170826f0194007920e826301940078147028a16941d28ead0f0e22a4050c3df014102fe1a4828b017e3a9414684350d2a3abc75480d90a161cfa05fc34905160edc749828d0fc21a5402e80651c8e559c9248eb11d5e0accb6e96991cc200a40ad82bd1d5200ac06c86db10ba217c4b2891b24b614c475584d9093e3a8c2d88f1a81530d2c85b40a38e4a0cba050c1911d2901960508ea52d5e0c5c0508ea501523a4c0328e9b017e3ab40518131039a076474b8ea1037e20a47308eb1054a516a098c0a91d26019474d83ad026e3a8405f8ead02625bca09bc0a11d4a02a474980651d360ecc0988eb1033e54b40548e930146014c47d913b2252019474d80a104f63a92098c0651d36028475280a91d26014c05186a3026223ec894913b04f504c60508ea500ca3a6c3518735017e3ab4012807900f6279c74e8ea70a3e135c37e8c4e80cb02fc7568065069e) (ReplayFast.packedGroup 6 0xbf41af806681ab3aa402e805b2dfa0d6c0028e6100a2003c75782bb0eea032c28380d5076a3a94b508eb10332149c29082931d5a3a9c1d2832500f6036474983b713ee3a8206cc5850986568c001821881ab3abc06a84971d49035634a8507000a398402d8775001e5a8475885270a423ab4753912322522454b6289ab0c66083c74b40a18666028202dce9f00b63aba05ad6eb1d2d016e0028e6100b61a5405a80d500b6003c34d869f1d623a941a68e2080b703640028e610262016c749815b138104c606c805d00b6549406c805d000a398474d805b1d26056c1d689b481b3001473082bd01b23ac40028e61001e059c0df8e9b0d7e0d0c09b919f01963a7418b834b224a3a8445588e702623a4c0ec83b32dba0a6a0dfc167001e44e424b8ea51d52001473080651c8e06fc74c90d504361f8498f8ea304f600c410cc90110be325a0b3c0051cc2059c06ace9b01aa4d9474c81bf1d4a0b6c75441d7a1960a320dfc0051cc20f84754416781b23ac40028e61001e0d0c09b919f01963a7418b834b224a3a8445590ff11ce21540b38ea50a32210a0b3c0051cc245c4033803102623a8c24f815c826f0d0c0028e610a0e0c5c4218ea50a4614747548ead1d4e1db487588f303ae077410c8e951d423a741fa934d042a3a6206cc0051cc2003c1a68ea90196036428385250a42149c7528ea71d5a448c03d88ff2252439c3b280b524f600bc74c93651d3640648928ea11d3a1d849a6831907ea508205ac0051cc20aa415a8e9b26ca3a62055cea31d32007e10d931e800b003c02c801f1d6202ac05a80051d3e0d3414b87550195001675480b501561a5411e8ea5003e3ac47578059001e142c3ba800506ae032c29081371d4e245421c91a8816b3abc0748e9f057202ac00f8eb102ce3a6c35a86af1d5e03a474f8ea90eea08f4752850b0d2a06fc74b800f1c8e02d474982b32d8a245448c91291186122c4d28577281a3a8205ac1671d363abc0748e9f1d521dd411e8ea50a160334055869500ae06fc74b805900ca073405a96c5122a246448891291186121c13d848b134a003421c8ea31d4225347538041119e4f3205ac0ab003e3ac475480e91d3e033434a823d1d4a3abc0df8e970c723ab41388337016909c60e6850b00ae09c447b894d001a121a138c7752261059e11e8ea51d5e3aa428580e91d3e033405e80bb01561a540df8e97075e0cd413883e4815708f47528eaf037e3a5c0b38e9b0d3e02ac05d80bd019a03a41d78e9f1d520f9419a850b04e30acc76495e6815708f47528eaf02ce3a6c34f801f1d6206fc74b8059001e02ac0028e9f069a09c475480cb1d4e142c29384391d5a121c83589aa800b3a6c11e8eaf00b2003c151829d01960014754429d9d5e0a8c11e8ea50d3e007c75881bf1d2e0d4c1ac8e9d1d42449484989a4815708f47528eaf02ce3a6c34f80ab0ed60a5c74f82a317110a5e00f8eb101560d341c04167803e3ac40558eaf037e3a5c02c800f06ae578c9b48fad0cee5bdc74e8e99052e032c75491af02ce1dac3ba837c82cf06fc74b801f1d623aa42938ead01b201e411e8ea500ae02ac8bb833302ce3a7a14bc079047a3a9402b8eaf019a03a474f8ea906660bf4157850b271908f600f8eb1053a3a7c11e8ea9037e28ac74b4277adbe3a4a0c4c0290876110c0c48ea2847b007c758829d1d3e149475781bf1d2e016400780cb06620d5c1a983591d363a7475082a3043208f434a8275227622fc93b89a4847b06fc74b801f1d620d6475081cf06a63a7403c829d1d3e3abc1ab8e9b0546015419896fd1d521dd44d288bf117644ec4a691a50a1214341d98ea71d5a3a4c221887a803f02ac757805900ca007c34a869b0d323a6c75293691d3a3aa406c850f0eda08f474c803f043600a4219843b08863a8c7778ea6847b3abc00f86991d4a1a6c74d8695015608f405d8d03051908f675780ab003e1a5434c8ea51d521db428780d90d363a6c9b48e9d067e06fc74b800f0942128c7518eab0c7e14cc47a89190a3a230c89c8e9f055e028617e8362803f3aa400f8eab01423a9475796a11d3e1db406c81bf1d2e1294751827b0a6a44a4756891509fe062200fc23d13ce02847528eaf0eda036428c8057037e3a5c9948915123644a4243848b087215dc2bc857d1d4e3ab474983e30a3e007c439423d81423a9475796a11d3e03a43b680d90a321cd40df8e97001e1afc89c823d1d4612947559329122a44a4243848b087215e434e8ea6847b028475287350d7e3abc00796a11d3e03a489c876d01b206fc74b827b0a6a44a475689150a3e06267448ea68143028424b80a11d5e3aa43b681bf1d2e148c7568639031238ac251864c83131cd40508ea9037e3a5c2918ead0c7235c4a5a883f2cd5028675780a11cf6028400780e922725a6c74d40a1801e028474d81891d3e03a489c41898156028474d92b5037e3a5c0c48ea1039e3aa42878eaf0ede0d6c39a80ab1d520b644e389c521b90626757876f06b61cd405581bf1d2e0d541458ea905b25bdc42b850f138e4372050ceaf003e06fc74b80a11d5a074411e8ea104ee3a7cb7e876f0312269213bc0a11d5a06fc74b81d10a36007c02c800f01d2467c74e831727bd08f628d8eaf037e3a5c00796b11d3e0d2c43640a19d5e007c0df8e97014202c40e781cb1d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a474d83b304f101a6009800b1d263a840ec80051cc2014402d80cd00c2253442a80691d4602ac015802f1d3202d610d805b017602dc0028e6100ca0a4c34a8029279a10ec7538ea520763aba055c00b1d263a840ec80051cc2014402d80cd00c24472034c0051cc200c4034406180263a840058e9300b602dc0028e6100ca01e403d800100123a7475380611d3208746088ea300d601a442a887702b6194a035c05b01760014730829505420a2c74d406980b603340028e6100ca003c0c48063267202d2030cea1000a39840058e9302b60014730800900163a4c0ec805b019a0eac05540139d42004c74d806100d23a8c03280791d3a088403d8ea700b602dc6088e99001200041d2800b1d26076406680051cc201ac74f80ed0156057406a885510ee069c2bb849f1d4a47f4756864903bd03560028e61055a019e02d80cd00cd02ae09a90ed2c0d01ae0058e9300b6001473080eb00223a5c1428155056226ca034c061001200041d2800b1d26076402d80cd000a39840348e9f01d63a5c0aa936722cd01a603080771d2a00241d2800b1d26076402d80051cc20194007806926723a5c0aa813522a221fc0c988e9027501a61d2800b1d260014730806910ee056c09a4069800a398442a82b703110186754800b1d2607640028e61074a018488d8e9e80c3016c0028e6100163a4c1d280eb00223a5c14287448027002c13583be8017016c0028e61002603ac74b816b01b2018487f805b0026067c06680051cc2391c03483a50fc601ac74d80d5052a0dc48d28e9d00160d0c75890ab0f6243e42d08ea4801701ac74d806121fe01a41d280d5052a469474e805b002602ac0cf87e301b203ac74b80cd000a39840288273001625341e081cb110d03560358e9b000a398415280d481b33aa40cf850b0a1a5b7c75240d580d63a6c03483a500c243fc471805b002603ac74b91a51d3a02ac1ef80d51d42073c1a0842281ab067c02d801301d63a5c1fa9465037a0f4c2ea8b84815701ac74d806121fe01a41d291a51d3a24f402d801301d63a5c754819f0aee03340028e61269a3a6410a923328320b5c05783431d423ac44148ead0c72188a035c19f00d20e9403088e300b6004c0758e97000a39847238011076e5bdc750806b07be10741a28eb10d6e0584052c591095d01ae0028e6100b6004c0758e9700d20edc750806b1d3a0044142934d1d320ac45134069801e01940a2406180b6004c0758e97033e03340028e6100ca003c723885500c23a6c00887df00d23aac2c890cb014a4534b7580d4814b016c0098ea901d63a5c0cf80691d561654756863900c23a6c44a80cd000a39840b596f7040901a60cf805b000a398400980611d3600443ef885501d63a5c06680b700ca391c0b6822b22ca02aa030c855000a3984152805b002603ac74b80cd000a39840b591708027067c0098ea50b4a3ab42cc8eab000a398474f80611d360a0c48a8ea90a1a18d424040139d3e018474d8335000a3984150819f0aee01a442a88f721fe54b413a8013091101a6032800f028a00147308e9f00c23a6c150819f0aee016c06683a500d23ab42ca817a80d30cd40028e610542016c28b806903a23a5c99c8c9704f2001c92388ae80d3016c06680a480c33a7c0cf857700b603340028e6100a2019400781450fc60edc7508337056e0364752806110aa5b24b61816b1d5a3a5c28b8325267247fc0008c9680c3036475280051cc23a7c0078065028a0adc1db8ea1066e067c2bb805b019a014447b8eaf00d2018475591071d5a145c192944480d3003c0328145033e1f8c2bb80051cc21a54142806905565b8206cc0051cc2067c02d8e470b32168475580ad07b5035614a917080d3145c47b848a80bf16f42e18d4480b7019400780d91d4a066402d85231d5a076c749814703320364752805b0a463ab40ed81311d25016e0cc80051cc2003c07b8e9303b607347568e9700d2036475280051cc2035474d819901ee3a4c0ec8ea1001e017c9938e9d00b6215487f924081ef03dc0cfc065001e051a02dc0051cc2016c06a8e9b05425bf48b8417b82f63aaa07bc19f1d42066406c8ea500be003c0988e9303b63ab445180f682633aa409880d91d4a035474d805b000a39842cc85a51d563ab431a8283122a12020cfc19901b23a940ec81dd04ed06660cf8e9d02620364752805f00b6035474d8335000a398415096fd00a2003c0cc88fb00f63a9c28e80cb06a63ac40df8695248506fe06a8e9b0e92279a0cfc13100b6035474d8335000a3984b7e805100f223ec0ccc0051cc2016c06a8e9b05423aa442c81891d460364752849f050506260188c96829b073474b41319d522124756805b01aa3a6c19a96fd000a3984150814d0262067c75080d91d4a017c28788a31d6104c609880d91d4a164c75480051cc202c406c8ea500b6035474d85091d4e09b4af4414d81b23a94032800f028e1694098c8491d590296a9680a481b33aa402d80d51d360cd40028e6105425bf4285952d1085035606a83571d62016c75487710a1e0d3c74e807906aa3a84198805d2dfa00147308065001e036474c821b02625a9475281891d5a0a4434a84990512053474981d9271d06260028e6100a201940ee86dd129a00ac488818882cf46d409bd4fb04c904c60028e61056e016a06cc02f055a) (q (ReplayFast.packedGroup 6 0x1f6c41b882c846b0a9c57b422b95ee0a9414c8e828443009c17882f706a6501a10ec5c322950866aed851910990856011801704c5084e956868e841f1c94173840f06590786295877683bf1c344c241dd8e5609341d341d98236574a0e4c74d105906fe41b836f0f01069ea9d946d255a4ea4621419f8ea248420ccc693102e0e8a0c4c45327ed05f632f8c9282f70e749708257028200a20b8c0d91ac505b624c8e1281b303643e3917b1aa9057e3ca87910c064ae20aec8170739055624c894682a3104c973413ba2fe141206cc13b0ea603646b187670eca1f1c6aa88390f921e543c886272796351c0aa89df24ae4f5440a85f10c12054469b4155a796351c2e38a7682a31c540a8844f08a64ed46b241518c4e20e49b88cb1298a33b42028b1a81ef180c07b414d817a48ac21786271072174c92b864d0c16082a09dc7c51acd04c62e985aa81ef042c95c40d9821e383a05ad3f9016a171c2e48dc481ab2abcb2c40bf8a3e4d3a007c00f1dbe3b4c17e8ed6816f0b0490640b5a7f237ec9fc85c51b9502ce0598ab5153616dc55340b381662a7454840b38b8651da058c7ad078502be062828c8157392c72694cc814f1c4c36386590eee260433d405d80ba007a051c44f16a102863e0948a81071c2c848406b88d23bda034c53908a618042ac4067a1361e22032cb3b0c0617fc6f040638e461cc40604061991a207c6f0405b9016202427d40518ff21edc45940318e62369a017c7ab078100ae397824f26b1004e0a8815f02e239a2008c35926a5001e28680d309be17940be888b111222b443284bf000e020a007c00f1fca0c147ea400f86160c047e8400b886e4cc2002c4110009002632885e0800b0244a77400389ee2292000c00b1d2600245b38009074a014474d801300163a4c0028e6100063a5c0aa800100b6033405d8065001e004486a8e99005e223c0318e9d10aa21dc030932111a900460028003006100260058e93000a39840018e9702aa000402d80cd00ca003c0048e9f06660cdc74e8ea11d5e583c030885523be3a52004c0511d3600040058e9300b602dc0028e6100ca391c00880671d4200ac74e888f067e3a64758821b057e1ad4004402b80ce3a840288e9b0026002c74980051cc2000c74b815500b60334032800f0442018474a918d005600bc74c82bf062656aa033c05b1d52014474d801300163a4c0028e6100063a5c0aa8001016602bc06683450cea3ac403188550ee649c2028c00100ca003c1a0833b1d423a740288e9500c30fd40c8405180163a4c02d8013000a39840018e9702aa03340f04013800a39d2001c00100b6001473080eb1d3e0cd419b8e9b1d42014400182ad00263a62028c00100b603ac74f83371d420ccc74e83391d620cd474d80b3015e002c74980051cc20144752806110aa5bc4b72406180b60014730800b1d2603340e4405180020cdc75083331d3a0ce475883351d3602cc057800b1d26016c06680bd000a39840328e470d6e41341dc89c302b615dcb6496e510a900c6076805a80030004058800b1d26016c06680051cc23aa4b6d96af1d4a0014730850d0a1e3ab475886b70521004e02d80bb04360a5414687e1016e001473080651c8e4c7c15b8ea3017e3a7a000c05b016e001473080651c8e004c0308e9b00020a5400183b9056e0ac474f8e990436002600f80bf1d45000e14a80051cc2435c26e400180163a4c0028e6102b6002c7498003029a000c06a885d1186215447b800b1d26076c75681d31d2a004c0308e9b000201a474f805b00ca4ce400483b900623a940288e9900ce3a7411083f526ae4c2452996970145019e02d80cd01421dc4b79405180b64ce405d80b7000a39840328e470436007c751827b0d2a0a34b4f96f28063016c99c800b1d26076c75681d31d2a00147308e47052249d4056400980b64ce400180d510ba230c0058e9303a63a54009800100d23a7c0028e61261a3a74b158eae8007004c0308e9b000201a474f800b1d26016c06680051cc20144881802b000600c4017910d1d463a641d280b48003002c749805b019a02ec0028e61001e01e403b80a70002002474e8e9500c60fd442a887723f204d2030c00b1d265a6c0308e99042a019c42a90ff075a09ca033c0611d320014730802f2d36019a030c0051cc2002c749815b00d63a7cb4d801300163a4c02d80051cc202ac03081db039a3ab474b933901aa215442f90ff1236036475296b32de5036602d800b1d26073474b933903b63ab40e98e952d3602f405b80051cc20194723927501b23a8c16f823481b3013421d80290426420c13a85a30d2a47da06ac05b019a0014b534061ad36018402d40ab80163a4c02d80cd000a398403c8077014e3a7474a93f121dd01ae0058e9300b603340028e6101d63a5c0e6890680d3002c749805b01d63a5c0e68061819a0014730805121b5004e0058e9300b603340028e611d4207640308e9f01d63a5c0aa80131d360f74361401380163a4c0028e6100b6018474f80eb1d2e05540098ea1019a435474c802f00d226bc031800911d501a60028e6121aa3a64017805b00163a4c0758e9702aa3aa40ec80cd00a20a54afa8e9d2d9e216436d4061802600147308061055a0a840358e9904363a6a030c05b019a0014730805100163a4c75081d900c223ec89d894d10aa) (ReplayFast.packedGroup 6 0x104c01a8c648277206440b813a82d3203497a4163806a104c3128c650d5a00d420b8625165e058c3ef8413101a205c1ff82fb0f7241bc6b68d770ff60e1c0bc81692b76354c29d83d507de106c2f694a1126e24ec4648921066a15741149359135219e46bf45ed8c2a20ba1eac8db11be2484448893b270e0e1431b94a080a314ec0bc87fb00a24ae431b827482d300d431282fb20de058c6b68179070e1fec35687b9082e2cbc3ef880d102e0ffc0b489a9134624ec46b83ef083620bc41686150eba17b46c484b9079348546a1416982d2106cac488df079236243ae882b24da1854259929a87931c343878d7f1a86197ca524169a19e20b46c5875d0e1636220b1c80d0826105c01a8b272a122bec57683c91421042629d8852806b00d435684170d72058c3f2841310320ffc0848169076108ee295877c82d34854a8b92cf08e20f5c90c87fb0fca1ecc32992a914ee048c629817901f21c64970869f1345042637b816307ae29cc11d81630d5a105c90c86b902121f94209853b02d2247449988d7101a0ffc35086528477347c0b140358d5a105c90c86f70d721fec0b181091032205c1ff83d52cea00d46a38b830b865674a6483b31ad2113c69b870f057500d640c81632cea0f54356841724321bdc35c83870ff604241ff82fb047605e401a423b882e205c58b86eb159614ec12786fc806b0f5c01a88db124205a4539403587ae0f5433983870ff61ecc1f794ad067a29cc29d85c302d24ae44938921112624dc94488cd03521b9c19a803504751bde0b186ad299d1ae620791bd02c7058c20986ad0fca042420b840f101a1bdc10683b11892316c62c87e30b9207ec0bc90c50d72224c4a790c90c2a20bc217818d0b9e3df237bc413148d05a62e1938682c7104c20b8aec82131ab420b84130dee1be40b1810915d9058e0b48a4f0b862922084c10902c6104c37b8a468e871d7493641098df2104c37b86b902111d060f196328e7f00a433793be8dfb1a4c9ac868d089e2c8432b87c50a291bde20b90b90dee1be640c8107259d1bde20b8305860a29ca377c80d102e1e22084c40f082e104c5818c490212299a375cb1d0b862c5a374c37325e91b963ed8627105e4ddc0f1829a84b7096c34546e38f5e1b860a081048dbf17e453b425ba55a096c34944378fda35b21aacacb0db22c92058c0b106aa10da36ec62723dd1b6e11f824d00511b0e10586548d733164523905b18a91ab62e986a59032203491b46a38a8e4c02350c38702f20fbc2f5841b0c2a4daa34fc41b1cf91a7608290a48d3717f43028b4e8c7b204c31e46998d323e8c3b78fc28d331dd43b68fa88ceb33ec2e18cfe8ca72bb450883d7164d191e66f870d19c518f605683c48c7318e455c870d158118ee04981228c731c4c3858ab6884310846b94625901a1fb2311c1b11afd187e316933a8b5f1d7499f45898a7a16242d742038396080a1b1c66706c50ebe38c83ae870b10241c245178bea3b0a225c44b122d139628b84e482eb03740ba45e782b24f422e5c5f51cdd16c63df9680861f1c4418745af8bee4e2a2d4c72d187d06b633981ac804319cc01045a78a22452206cc63301b10a661db8298839320dc0e445a3807e5a8a2cbc2fb0b2d161e3068c408b0b199cb17449b8fbe126a2c1c71f2b3115fe2e792de85bf20e416f45798e42488a29ac7db2cb514c62a3962683cf079c87045258e3620ea291c7c512e1146e20a90c28a2b1edc3d145138ff21e32286c41129dd0db6395836c89ff1fdc6ab44f38e32339226ec7f7280113163008da2897f005c8f0448d8f824ef2244c5fd256512163868cd6890720dc5fe44818e5e53aa22dc61f273d115602490c08407033c101428f851e0a341d28331221910ee1fa80b9017650447f180fb2d2910e60f580fb0366062a21bc7ad078910d630488bc886720fca984423a78a0acc867442194fe07ec591441f8bfa114c2e19640883b17f432343f38cb208d4363945903110fa6395925087cf1ef49cd43e58f8a1b2438d914a87c712c48fb84ae83c31c540f043e1850e089a1efc7b725710f763db937287b71f74a3f842718f50efe2fc81790f9d0ed632f92ca8767093cb1143af8c0254fa07bc7b701ed0eae24c87df0a8e16a21d3c10b10a50e6641f86090ca10ca6194903f07ed0e16088860303490df633e88cb06690dbe3ef85ae86d30b04af943678e1a554a1b1c75d24da1c1c392905686c31f749c0435f8cce19ac17c434f90320e7a1a2c46b21e90d0ea378788868318342b6433f80f2450219dc5af01f2162a19ac38708020e620ebc3c3078a0d540eb432986aa0a4a192c4b9209e1bb2191c723139105fe390817e86331fec1c48988846b16dc034422b846a08aa18bc5951ce10c4e1ec86d7079e2982185c16506450c16084810d162d0b7e3ec862905bb1d9441542db95b24ec40a0934285af2b6c2018b02857b147c8bc42bb8f6e428a005c51500150ad600c802302490ace1aa921c855f02eca9142ab89d2138c7fe42a98236045485242a7943a0a9c085811114a10a9e54a810918ed0a8e3fd956e853b135c27e429ba3da20ba14cc1ed06aa10c214bc049008a0712148c2d501050a0eae38bb084f7114c6d9427981fa51ea13bc6ef11ba0fb213ac40525864312139c0fb031509c67dc84e31d9509b641f92fc847b))) (q (ReplayFast.packedGroup 6 0x129425082c1007e086c1d280031e4240c481181530afa5994ab1888108c211ac48095a3205a139c11994232b36517414640038582086c01f800301a757bc14640038006129402c86950512034c28580e1110224040ba84e5091615f47e2903501ce02fa070c3a50006003425280b71e0a3f1407881530afa04e2069c0790d5e0a2434a83a50006003425284a1058200fcadb821b00b23ed48138f1901ce054cab1846108d603d41478f8b1c1a074c88088811202407c28480f1204e054c02c80e10af6034a070c0f1204e054c02c901f01c2034e814852710520794940820301a63b92070c15301c10a3e9d48103263503d6235846102a61f8409786cb27524c6c80f83c3020614244518f8b1ee640a42bd80e18bca18d422d4003801a129425082c1007e56dc0e680f500060e9407093690d2a01e4357828f133e220488a890111320cc4813830b03260684772831b109d0cc634a850b02ea139424586fb0afa4c6ca4a9034851f3c9478c850b0bce07d62be90f681c3426c41386770582128425280f5000601e43f08695074a07340fa800d007e56dc10d805901c2168c235803b02c24c7c08180ef04660a3c414833111024454480889902ea409c78c8ebf06150cc60e6899f1e4e04f2147c0dd039a0cdc0a7899f211e080a070c2c10942129407a8003104e19dc3f0800d007e1fb4344963b01c243f2101c1751fce402480f8509257505d6285884281c30384195880d216a0f4a03cc7e1001a129425082c1007e508c3e786bb236a205439887af0cd215bc23e400381ba0734029821b2bea435414590d7288e02ec19883570d2a207c0ba90271fda403481b850b00f21dc42ce910922520bec180884300063bb20bac0dd039a014c31f81751fce40ac03c850f21e64f5a07ac1cd001a129425082c104363c848189023029e03c42be80f52bea43541458feb20060cc41ab807901b6444428c903281eb0b042509023094a40c42be800d1e42499c44089012b4640b401f83a5213643f48eb80bb1dd619dc43087e105f6169c6dd88f0801b1294250881306d20ee4097883b02ae003481890230afa03ec7c880fd0582086c01f90fd23ae02ec7758677032e0dbc6138a17022a0992006c83b01f603bc40983b9039a0da41d284a509420b0409a9115113200348138f8b0c7e080c8eb8ee4801b03bc0e683a5026a220448080dd01fa03ec160803f2b6e086c285828f0d2a122c243857d001a03d40b0903721360ce4803428fa6d23e14147483b86d220ec4204843891616042be902e81eb07342858175221a03d47c94841807e0b0487e481f903e3fe241dc2c1007e56dc10d80590176210498f43b986d20b0401f95b7043601641dc883b01f20ef498f483ba1363d4a1dcc36910261284160803f2b6e086c02c80db1076210c7b58f651eb2142c02b92d707724c7c07d80fd1e5e309c0b08077039646d47ba82fb0672442a421c2c1007e56dc02c884290770da4160803f2b6e016441d884381f20ef400f483b85820da401f95b704360164413883b10831f8433b483d81f201cc0a3483b883654ac633931e904f0b04af8481fa00605d4803481389420b048ba8fb51f82142c2528fc5007e56dc10d805921360da487e91d71f4e0e9405d80cd1d9e19dc03a87e1263e03bc07c80fb01fa3cf47c081610afa074c7e38339226d1f3e3e787ed8582086c01f81668fab15f426143379e2a3c947908f191e220cdc0ba47cfa846197c250868a8f770e7c40b868a8f471f84a11865f249218923cbc65503ca192a3c6c56920f51e1e2fb865d0e6e3f7a3c0c8390c951dce3fc85f72cbd1dae40b88090e12109ca39859f10591d7e2fe87ba8ea32a041eb8c628b6f411c7188e070b6e37ca3a4c27d058d1d160e68f7a8cdf1c9433782e50e011bf637c8f3f03963cc237cc1d3039a3e0a37bc40f05ce476a376c41304960e8a373d05704d20f02263c5b9098d1a6e34d8b330bfe36ba365c5212b21139eafa93690fc236ec26a44db89ce136c37646b98f7e486a31dd4872522020a312c059007a591a020c04108f9186ea7a86030c022cd230cc40b17b90c5628783148b4f3fac7758301200510de3d8839f01fa4c7a1f7c079066623ea1eac5a72342568a1e4c83f0c121e2428080e506790e1641b936e84b71cbc12d824727510df62a4854b263a40f219fc60108a631140c4433d8a0245f427d4335866a36dc38e8c30866b1c6c38c8c08847308e461887111c7108ce29089fe842f152c31d416385ca19bc1134035806a1ab440681630fda35da0b1c163101a00d421b416986e605a20b1c0350c4a085c6a988192cea00d43128d7f042e354c0b187190791058e3128035066a362c10b8d531032058c6c292cf020e08cc365833c8467058c01a8d850cb20bec83783ef06fa08cc19ed2f1171d0cd601a82170c4a354c0b18d851032105c3fc86ad24320fbc3dc83ff066a35fc36396712cbd0cd640c8035042e1894b3a8d52842f203410b85b525de171401a8a82842f0fbc01a86ad082e104c17d82170c4a41bc0bc8b26842f486440687ed0a76154c3dc83ff20de2c9c4f795bb07aa4e1c0289589295a2474493833d1266224c46685eb25120e1419a86190c361b9c0fe8217067d1a86389932c8d3f07ec34f43ef8c4a0fba34fc5c520b519e63da8713054517b63da94f887df) (q (ReplayFast.packedGroup 6 0x1dc43a3407980a61be409e8881222a24040a9807909163fec1f78fe882a74094a1c901680131f8402c93b50cbe1e8c6138809102a02d441485650fde0022070c76f0ee23f0202bc2c100ae511c01f821b2ac64b5c00f812f000603820a7c4b90aa904de3da87b71bcd021601b850909be14bc433808481a7034c5a040ff950235446c38d6b1a822c9408584b90b9503d6395946881e71f94369800c81e31764303857481cf41042b940b5a9ca58d2059c0b50165015e00182c1043600fc02b807681c354ac3dd825e81bf14f46a340dd81ce18c2028c40500a1033e41c9544816f1dc40708365123102062fc8d46803f007c1b4803f058243f405d8677000656dc10d805900ee015c07c883d193600a200fcf99003d01de01f82650cbe097a03ac7af0d39007e00f803386d200fc16090fd017619dc3f08003043601641e1807504be00cc1cd805680eb197c85280fb2d9500ce01f82c121fa0da405d86770fc202e405b80032b6e086c02c825f0f62015c0819041024a06cc21d94730321007e1b4803f058243f405d86770fc2475c05b80032b6e086c02c801f0d6e1abc253825f02c2410402b839b18ce09e409290b30bc1007e033801f06d200fc16090fd017619dc3f080030436508c8da826505f6104c1cf869706d200fc16090fd017619dc3f080cd017a475c84d80b72b6e086c31286671ebe3dac7a98ebb1e7a3cbc7ba8f6500ea00dc0e5850f0672439200fc369007e0b0487e80bb0cee1f8406680bd23ae426c05b80030436016403394230d76007c8da82652d96199c33490a505f601d408a803280eb136475a84d11eb613a475b406786d200fc16090fd017619dc3f080032b6e086c358849304be189402bd6cb073e205c9da403386d200fc16090fd017619dc3f080cd017a475c84d80b70006508c35d86670cd2007c14e803305b2134402b8633170a34ec36a86d71b15007e75c8075003d015e16c80790a5e245489480f11eaa3d24aed8f46803f3cdc7b68f4d1ec23cac7ae833900ae072c10c40078e620842001c2c1007e56dc10d80590942129400180b721360da487e80bb0cee1f8400f80cf000e03e463380fb0cbe1abc97491b504ca0bec08c9073238a136403388a11ed1019e01988a11e5a3dc47b18f4f00ee072c19c8057062900ce34c8f331e6a3cfc2858339057256b2003c0cf06d200fc16090fd017619dc3f080032b6e016410d84a1003e03bc05b84a50066020483996cb07861a1ca11828f1e3e037441484a50c9a11bc34491d72136001c4108066800f06f406f8b8505723d440e8800681bf3ccc06f8f38800f3acc7a88f4b1e52001c77840f18eea0032067c03f058243f405d867701ea033c32f96ca819f00fc16090fd017619dc25084a5000601641b487e101ea00cc09795b7003e03bc1d291d7016e1aec3d88f1f01ba152c08183c3105203cc07880ce81e704bc0e68f3b03b63dfa067c4a51052193483991d7037a1a5484d84a1019e03cc07f8ff71ffe49cc80240ff816a2852067cbb7019e2eca079c4a50eea41cc8eb81bd213603cc377839f07a503ce15c8ad4819f03cc06740f586d200fc16090fd017619dc3f091d7213656dc10d8059003e319c07d865f236a09942098119238a1cc4195947f06bd033e067857d02b2130c77e40f382a6033a078c5090a163c5c770901d1f620684185914f133d039e41c882c81bf1dd42db40d3965618146cb40cf83ea04d203dc5b90b862e8a003c195000d01e6285850f0a124082019c4a1094a000c03c807b007e0b0405b91d7010200cc07890fd019a0da43f083a52b6e016400f81050f5e1aec06e80cf1ef63efc7d98fb903a61f52067c1cd133e053c88a88991d820802019c21b1e563da475c8f37039605940194081807e0b041b487e12b6e086c02c801f0202309c0b3407b816e3c7477f90732c2901e603c85a309420b0401f836921fa02ec33b8081284501e625082c1007e56dc02c836921fa02ec33b87e100f21abc03d4079a84601e2040c21b05823eb435786b5007e56dc02c807b8f62040c00f40798582086c01f8136801b35f46c586d71719000e25282c1043600fc02c800d000601e479090311ed643447e0816500f63e4407f93a902cd01ee160803f21a23f04b09900b039e3c8410d803323ae3baa019c19501e6033c01990e922c241f203cc00d0fda01e41ab95a904360b047d686af0d2a1ad484d80e70942129400680030102142c01f95b700b211ac03d93a91e3e0a3c4078ef51ece3d4c797858101be23e443180d31d760c6c01d40d38066067499b407b80f20d5cad4821b05823eb4357909b01ce1284252800d0006020401f95b700b24ea4b548fad0d5e1a5428580571ece3d4c7a2828f00f6160406f83331e5e44a447d8f7303aa20a47ac4079858200fc10d836900f2034a073c00d0582086c01f843d01ba03d4afa828b288e032407391b504ca595420984d109ee13d419540e7887a039a07ac43d001a0b0410d803f00f24da414680c92ac6039e235959b09a10376119846b0fd90206160803f2b6e016481190271e323d9486896131f6a402406e81650c7e073c1028897113e218c48d80e701d2455418f82fb01023b92073cfb501ba039c1de821b1ff203848158fad02c2040400f40e7843643541458ff906ae40ac070c50f0ee214ca001c369001a) (ReplayFast.packedGroup 6 0x1f3c867481f85aa52a22f1c1790a7a178a2f7c4b90a7a05e485885ee83cb0fa43df860f03c9204e1d0822904a2090428880e72b165872408c69d0741178e827938283cb10440f243b98bc64a32160c3b90581203eb08882c8fdf25444b490c68fdb1f6435b87b08fab54844fc47cf83e254dc21847c3882615cc1d1854b0a92095c12280288f770dac1b880ca8f4718343df87b1254e158c27d47839062078c92647778fb21d74419476b8fba1daa3bac62d01951dc6a0881910c5650d216ec7db0c5a0b72155c2ab0389056e748815b1edd176e2ed918a819f10b4067443b882e10ea3b6c27d00511d1e164886d05991d16398841e87070ad41d14159a78a18ac1c1409d81ca0272073c15901cd1cfe0ac94568dfb0564a51407582b201d205ac15901691bee0ac873e88ab056422a437d82b20df221bc159086d1b6e0ac86da84b7056412d434382b20d0a37cc1592a31084e0ac8212817f056405f417b82b205ea13cc15904f11b2e0ac93d48d6f056485246b582b242a2154c15905510b6e0ac82da833f05640cf400582b2001234ec159263d1a5e0ac8c1080230564008469582b2346233bc159255918fe0ac94d88c6b0564b0b463382b220422f3c1592cb917960ac92a2834f05640d3450d82b2143228dc1590a35175e0ac92a48b9705649e645a782b2175a2d1c159230916760ac93468b0b0564781438382b20e0a0d7c159035d16060ac89ca8afb056498e457b82b230e22bbc159275115560ac93488a6705649aa452f82b24662293c1592501081e0ac82068a3f05648fd451982b24192065c159019500a60ac80288a230564820450f8e560c32285c8370fba109ca62958f10591426305841127ba09b401044f7884e48aa27ac66d2b0d13a621384e7a8fe139673883c289bf1cc4050431d863a214a26dc1590fba06ba13bc3890cb60b5413b44d185aa5202261c65b0631128e369880308a60ebc3c9879516e2510a245c60108a606843c9879516e24fda1d7c3af291d121e1148351820e0e8217cc2f923020d44416445b8b8e03da224c7232ca510ee39880950659107e428871326fa1de21fac41307390fbe11483a087d720341ce43bd850a16121dcc3512b420cdc8b542c1a4420b042c1436987121f244bc414f8cb612e429d84530bee053c034851512460fac64843658e6a399a01bc4b9006d0d8e38f874d19290d7e0ac87d910722d4c16f943506b24f521abc0231bdd0d4ea59858521320d8a1a0c07f03510cde3d6844900124892199c3ff26e10cc6333875d0e0d0c7e3ec875d2a7a1d0a18ec10728c90c6e3d8831582b2474a185c159140d0b0633695bc85731c7c1c242ad8cce1d74380880927850aaea8181c6851f118c1a0428b87ea0632138c1590236418a132c287194d097e07c81468467461c0a342199ce605ac79e415782b6055c73c42058f221e6c42942038a720f7a100c7290d7107d629c831883cb4bf406041db8a7603da0eac7351fbd074e08f9620839f094ca2041cb8ff2556a0dec417012a1cc419741a18e32107a09ac6030269065e38c86592afd05d639580a082b305644e987dd1c39059e303929c82cb181c325415993e20f444dc41538e1a55f209ec70b0e6e1dda09cc5f9054504d62dc906081df0ab474340e18cb21b1c33d40d18c0e59e2066c7b5299502de2ff914a810b1bfc38283532c1501e608180e280ef1cdc26d877680af1f7402b40738c06042cb3e40678cca086c3464059885e5a2a02bc0c1084e072200ec025003a455a01bd3bb25f21f0a019c6092391007e39693588017382c9ae8dda8013147c22440038012000c03384a680130b0402b9175003e04bc001803f2b6e086c02c909b06d243f405d86770fc20f0c00491b500160b64096872b28d21abc0b080b50aca1782005c03f0582086cadb800300ae45d41b490fd017619dc03b84a321361f8400f812f078600248da82fb0d2a033405e83a500e6475c02c800b0c66001c0198079006e1cd435d8669214a0aa426880ef01a202dc04281cd01c222040ab813481c3143c480891b0a661db47fc9605200102167d08ec7010a3e7a05bc339016d034606895fd1f5603841388fc105722e52068cfa31f0e3fc476d81570556065c50940798fc2016433386f700f2189201bc01f025e015c10d82c1000600fc87e80bb0cee0da43f0800b006656dc8ba84a321360f0c00491b523ae001c31982fb017a0e940398059006e1abc312842700f3272c9a440378d2a04bc35d86fd0cd2429426880ef00f203447c690111f6e00dc77340d18a22581447e9129211a245409a81571f863ea4b628fc680f304bc37e90131f7a3ba47c7803782ae00dc0cb907c801700fc160821b2b6e000c02b917506d243f405d867700ee128c84d87e1003e04bc1e18009236a0e6c8eb800b065652cc2138a52801700fc160821b2b6e000c02b917506d243f405d867700ee128c84d87e1003e04bc1e18009236a0bec34a80cd017a0e948eb805910120c7439887250fde00ccb1493490c4a00a426886af01de04642f0857700f2002c09c88791102218c480813d1fea3b8c80d80d1201d04f628c848a82731e0c3a2813c8017143c005848b11fa23fc84689430f0604f40a981cd1eed002e00588810f0604e40ab8f78801722b447681531db23f847f78ff309d2002a0a9c50f0672)))) (q (q (ReplayFast.packedGroup 6 0x485437c8d3d057236046b384d311ab12e47dd48c38d92003445d80411185234e3e0969111a342bc78f48c394fa353459083d718be551c63f88c319e5233e38d870d186523362de85c31b8d069620581a491971f0484594652a8e0944120851f018219b405a48c588be1612461c69f1acd220641f888091831cac45fc52f0f1122ee02086d78dae35e43688b8685af0b5c202840b17b522d6013801b04c51b5e36486d7171121c63fd8870915b45d4255487da9fa57b425545558a221ec20f9c14303e509963d79602808321f4020800d115a048408c86b7023e1efc3a9855504ca21aa459c5cf094d22b643e800d11471d4c95f839e913b0d3c2b942e382f20b8a442d1d70a091e9e23887a7096121ce3df851126351e9e01e85708eab000c25546af889e4182312c4930aa202b2036cb990b7a2e72020c873001a010406480bd0eaa0b64a02830c808301043f286250bc22274143828910e6003445683d3110a1d4c036462589321f8400695dd113a228c43987e1001a1ebc3d386690d5e4afc16c887d0c4a07c41ce839f0a5e22be10a84548c4b228c31292e0913b228c020800d113a593486748a5885a032a44ec7e10932546c1e28625893205042ca8c4b0d6d01b63e087e1001a1aec95f82d9092601b4a4b934d0746319c3128029009612c2036c00d0fc221cc95f82d90d76124c03687c1114a00a4633839e80db1f041bc806d0052098c63383a2910b22b414387c10fc21034442941f095e129c00191ab0c4a0e8a442c8ad0fc21aec16c8493110a56e4a4b48858f821ec420688af110a2272457c19b02061542452c019114901b63e08019002e01b4258869d00960e8a456c6b10d5e12bc62591c105b122ae10a85509153205c7e748a784e2417a452c41304ae0e8c021836c91474f14006489fa3ae12aa020c00d0ea6010244ec39f18ce5a4244dc01b0aa9226644b84251129225e1e38e7128750106006887329624afc395887d00820e7caba839c80830034a5887e110e6010495f82d90e5639b443e88958c660f122c4c5890f8e2e0436b8d588b13225436b8d591af634ec2c48d64912b2e045be8b830b122e2a319c14701f20e7a1a1c7c7029d010624c85d3095e129c3198c4b068601048e28858911f1ebc334886b0add223641f80cb23220b62435c12110d5222e04580ca91130f04272819a910f17d42fd8d14910b109429780c091031ca44d680e5036921fea4281cb166d21f64398b6a90ef20fc91d484d84e24c3a219d6250add035e41f942701ae192a1a1c83f0e5210cc1a1884c90eb11542b9487381e6003207ac37301e9204e305820725a904bea0780ca81e721bc43390cf085e1be4422400d801a04bc36986c91b05003609786d30fca0034079812f10fa1e96142849b0fc60f14439877a8d6b218c3d784990f4a54e462586b481e704bc36486d31b0603cc43f4193a36a2192079c12f0da6357c40982850fc203cc0c983c1078a07b40a380f90202580a0c9c19310ee0a143f0812f0da6318c3e0954710ea0f041e281ed0466199c6168cf720861fec6a8853908b5204eb34812e8bbb03ec0c741938bba04ba079c12f0d921b4c6c1812f01e604bc0c986d31ae9064e44085ff03260a1409786d30fc21ecc2ee8c632a8e21d41e2877b20860ef41b08c2d023212fc40c881312ae28644c741938fca1784142812f0da621a444081930fc208341e28e710ef6219c1b0884501f22a5c5db48838ff6196c9bd488190ee21fa421c7fb108521fe079812e90ef04bc43b86d3164921de43b812f10fb1b4c3a8486990d237e42e08ab290d317242de8aa48ef70a1443382cc825f35f4434877b025e21ee24c85d32456189c96885ab076e546a435c119005104be6be812f10d1163629c80f6825f1b645c38d590ef61f840678285077a21ec16f907f10d6385441c87b30f8e2c7c43e81b110ce2be4aa38845059a10bc1e28361185a2a5c2998251097e063409780f902762edc1ff88192c5a19442558d3b0c2a11fc3028c010b1921f62e08a7a90f720e421394c5078e18ac738814707fa008c61a486b90d635f436c8b87036221de3f08415261e00741ce82850a3e0f041e2849b26b51dee6be86d9170e1dec0d884150d9a4c3c1ce851f20fe35e23bdcd7d10ee1dea43cc5a10f6121de43b86d9170d21de0d8886910eb422c1289547081a1f043f08285078a12fc18586b72492546a439c1410af9219e43782850fc201c41e083c5085a48b23bdcd7d0db22e1c58f886b1afa219c0d89547185a35bc3f08285078a551c1e0842d085e21bc3a3907f0afa12fc1ff922d00e249843d985ff0ef625fc151897310e31fdc691486f892e1d94709477ba0fe1f8414283c5041a551c3f487e5108a0b341ad8a970afa03e40808141097e2edc40c85e10ae6127c2348e130e6a1dec2958d3a90d735f4434c6cd1af1219e6be86d9170e35f436681b10f8235e43f08667050a218c432d1892701218e142950090c32c243018b4a90bf09e4981485d902a15b242dc57d10b3153435a485784a24284a32885581f60492351c4cb00b50e9e2e383a68b9b1734351484d907e212630486549087100c98c48418e5239da41dc8090e01137e30484de8bdf0b542f74831a6c20bda413c1ef03d6066c1e346f18de20f1a055c07f01550b0641b874d0e3e0b040e447cfa78a) (q (ReplayFast.packedGroup 6 0xfa400687f30b320a0cae3868300cd166664f88da850700343f987dd0fca1a3c349866510121cbc48885a525ae0dec1418efb11b50fa62bb87dd001a1c9c41b80590a6a211c065878901d216640068727108e15dc41b80590f1214d406580e90fba0fa22bbc7dd001a1ef43f2865f09323c7c4a382870aee55942ce83d28b271a340d39077093e4af2005cdeb001645cc6c94213922a164c0a083b70426241e03782cc91db035436688ec91df23bc36688c08fe7241c486862d87ae29f43668a808b272454217842d0a4a1a3c34987af10121fcc31680cb00e2164c25547f38fba20ac3f992e2922b1f74b428141034e20242d2c82f0b4a16542534913a45645ec216814d829a1da22c9c593096124463ee800d0f7a1a3c3d781d6921b241c3ee800d0e4e20dc02c8535108e032c97a837701d20fa42ccc47300821ef40a0867729aa02962d080a487d343d425884ab0f5e16641f44907801a197c43194a6920b54a406549038df24bd2423c42d0eb655c2413c8272aca211c48182850935240e32f95650d16434c42349018c4e194247ec46f11f90666129819891ff14442b648fd8bb24b3442e85490a96239247dc6011a7923e66c3870f1a8123de3668d4c91eb094c1d09245253e041c5958817190a0aea479cc630d9a317a460c8c11b5618046ed48ef91de377c2fe8d9691df17ec49c48edacae377c2e48a9891d731bc63084b9191514963f187bd0e4251042bc852528da1a72474c65f10c5239612a82430051232e342859c80f701ec46548e389264cf2199c44f0492197c3f087bd184e10dc29b833291bf2e443028ace91b72dbc3668b7290bb1a3c34987af10b9234e1cf881901cd232e4658b8c83331a3c0cc88cf8cc6199443548cd8f561ebc3de81d701f2051c06281ed0685232e3668b88917712c42cc84aa85070a0c1d094af073a19941e2881701f215dc349488d8bc20f8a03dc6d90da2360a036d0470db201ec03648758eaa1a3a439c511184d211e3de868b102a21d2413c65f08f621ca403d3350ca1179e5e5870f2905161620a8e088a4b1ef43308f1e826b1ecc4c68921057604d40858a4a8a174da47d6870089df02f41f144e38aee19dc34544db8282019a1f4c7bd03ad0b861468fad05c10d0e332828d005d017e02f8c4c859753dc19540d18f7a19dc34e90f480cf1eac02040578a32198c2ce4041878a0f0c03392d6801b003402088bb00ae20fc3ee8363140a0b2c0b386f90dde0b642f2807107c603441a184db1052138c0d843438bb2201c3ee83e90361034602b8041001a1f7450282cb117620fc0b386f905b2179403883e30bb216d440389ad06c61b2406885090685138e00e9672868728646ad8d811a7a353467983431acd034602b8041001a1f7450282cb11760d8c06843e9ad220e7c0ead0af18cd059e3ee842f0c5620ba068c0f50d92233c41f8b2114fa356c6c0865b07d23534303816701a2176447286150c560abc69e8d67111a181429e81d487d3196c5fa8b2100e6180c491890d12de0e4469e807f08a613bc25c8d66872321dc39488d307910b2e02b800d00b2179c31385d301ad0ae653e83d718bd03de29c954e80af015c6b7804100ae1b246b8405781ee00341b188371176010402b95bf03ca0ae40d8883707d21b244678d81106e0fa430787b318be2fd46798d5b08020e1c3e382cb0be6359a165c65b0fee4e9429242b9906e0fa4adf860f0f7e1f7402c85350a8e173ca8b86f90866117c8f8858504fa0b2c16c80710bc9043600184ac80af015c07b800d06c620dc45d80411af2352c6bd87c50b8617ec3fb865d11c6043415c8d5919e214e41c8840108063174aa38bf287231ecc4d183df108e041c9878c5c821b003445d883706c635ec47185fb0b8601046bc80f700b214d446f86f90dde34ec53d810d07ae3174aa388cb06232fcc2018cf0821b1fdc3d98805036222e4aa388cb261e0e745f98cf1020e08a416a82bb0622138ca24405781ee00341b188bb00821b24086805685731f7441b8427298a209c28542358be617ec6e84057919a35346c08d5b0bf61fdc32d87c70a72015c69e823508a6553c491851507fe255ca16822907220ae202bcd810fee20dc91e87292cc61cd473b805717ea3f642cb81de918317ec2fe8d92821b003445d80f70a6a0104364836311be236c02c86f90dde35346c08d3d0b8617ec53e810d1182317caa388cb11cf2fd42018cf2918320dc20388c117e9043622987f709e60aec114810d05730e7462f40f7857203dc6b748e58e52183484f84692cc62356af494aa91a71cd49e440f78572003441b88bb0f662c7c1b18d7b0fee238c07b8d590b7a4aa462e954717e629ecb3681fb12924bb46b240f7857200341b18d7b163e03dc29a85cf242a083453d8d3b1aca134c2e481fb11a903de15c8d6f05722c7c006836305722c2441b88bb1a9635ec2e187f711a6356429c88e311ca3174aa38c7f05ae03dc53d48e5881204441ef48e38e1e4bdcb318d3a91a70ae400683631176010402c85350df21bbc53d83d711a6317246fc729118720dc02c85350df21e2215cc0410d9235c4461820d057123762e485bd1541236e38c870d1b710ae6364800d117601043d98a7d164217240fd82b91ab60f5c62f954718fe2fd416b8cf30e361fecaeb86171acd0ae602c85350b9e) (ReplayFast.packedGroup 6 0x108c35e88170f5e19a41ce88af073d209e8459465042a435402486b70fb21d4c35e481f873a0e7c10a96888fe72bf42fe8afe8ecb4abc5a64743a19e4f140f8967f0a8e125e24b86308dd3433c9e281f102b257520aac7df02a91a3669d8605163d1a0e58488611bb118b61c4881e8bdf21dc3ad883f135a42dc1bc888107311696b37824b06e656c22d1c7fb0fee34a22ccc7c70f923342105c07f0415164e1e88a7c8aef17dc2fe8e0a8ab320dc37442cb85960c9a299c38905aa05e41f845078e621ae226dcd410c0a2c92260c60d0a01119e1e88b7488cb002c174428197e635ec16a8cf08487102c5f9420b821600020e6c7bd0e5a41420e3cbf9080633da0dcc04b0249007e129801e81b71fec3fb8d2c80f71e6c2ac4067871217ba01dc40508062b1a006c5f51ac9002e006800b007606e42378067033201ec121825510e6036a03dc00d007611bc0338199001606e4ab280da80cf0034005803b0372019c03d41c184360a32033c7e5001a002c01d81c100ce0f4a0e0c46f2aca1a3c34987af102a23342b941b988de1c9cb188837192a323c23381299162278a033c24904ba21ca020c1ef0c6100ee006804100760ef41b1944104a6036a01dc04100161f7400680670076094c94f83a1248a205c406881920ce012c09280f9078610bc0dc81290f021954314820b00e20f8a094c041001a00ec12987dd0742491494f881720ce012c09280f90786019c406842f025216d4aa39623180a422c50c83ff11ea23dc6a841b9808200ec0068253253e205c40687dd07424914833804b024a03e41e1842f025210b41e2844f2a8e0ad484582f7020e0ffc033800b0fca1784059962309b623bc602809f1daa286415d8c0f0d9a304a09ac7fb0fee2f8a094d5290bca325207fd3350c9900ee0068041007610dc03380da8077019c01d80db8c5a23ca01dc00d00821c9c41b8c950eb2130401d8067106e1f7400683c126ca4bd2029c13f078500ee094842f085a11940338041001600343f280ff102a205c396872f03720704038803b06fe014c1db82c8807757ac01d81c680a703fc0dc8129084e0034397826900ce119439688ef0fca10bc216800b0166178402082950fba0e941068135089e0f1425884db00e200ec0658ed51da2141c5078f011e163bcc78781cd00a6036cafc41b980ce1194006872d0e5e04a4217842d00161f9402081b903830a0416841b9824e57b4af5803b01f658a207fc4650016019c0068693089e07043f2826f18a618b407f8c5718c606e462d413580ce002c3f28c0505ae09bc316865328d604d226dd1b1050314cc1bf41c1ac460032094c46500ce01043ee84db001a1a4c346804128da04a4232800b0fca02cc2f080670fba54ac0178e71050230d4407880b101a070410696230aee0b44193803b2d0515de8d88533232e3a2a299c0bd111904a6006804100ce11943ee812909b72024407882d05022582094c68d0d2604a4a954465808200343938837192a1d6423284c1885e240a232c00d0e4e470c2328040890305a42404465906e1f744178c952a5254ac0f785e4886f20e40b387dd140a240a199c46527c9019e0338041001a1f74142865f0f7a01b68c4907f11c9019e3bd8041808201ec036800d05be019c39087430af211ac4ff4067801a01b441c81670cbe002c3ee87bd04665a14213800d0f7a2dacae4865f0fba130412484370fd200345b595c909820104b1d9299082a019c50c8c05066615dc5bf44c1801a197c3ee87bd00162dac61388650cbe1a2c40b88e310e91186acd920506ab1d8426740d18fba109c206947326d2225a036c4c1001a1f940058b6b2b9211843448817102a03442178c2704ba092426d87dd0bc201b41aa84930a32040c4534355821a251a036c00b0fca17840068b6b184e58ec32f804100da1f743de809f20920d541068bb709c7319c092446180822dac005806d0fca0034b1d8c2709b657249da824904ba138c08184610f1a17842d185328aef1b646a840d1801a2dac00595c901a2197c3ee88090d1220bc41687650c6207bc82a941f10e903460068b6b184e572412e82490fba03442714533a74e08345db835489b74a6400644c1808201ea069c5b50959019e595806681a304041e1406791be1b64069404180161f7400687bd0e4e58c441b8847192a1d645b589c300ce092412e82e101a20104217878910da12ac343918880bb289c3688a7c808358c43ee87bd0e4e32543ac89c3108e20dc417804100ba07bc26092f480cf2dac0068727192a1d6442388372c62002c3f28067085e20a43c4886d0a6622341a1d4b5050720641ce421395962ddc0bc8b8280bb1ef43ee86870f621c9cb188041020201741e04067801a58c48e188470685002e3ee800d0fe6002c109806709b611bc0cc88f28427151c3de865f178a3c7c246882681ff318447586cd18d612e4643400b801a136c14180670fe6002c12988f28017136c141800d00ce14943d989132c46084c477844f08e615dcaa3929f2b8e422c1d09245180a23b41ff88170cee041c50c8141057626a42c989250c2a002c36680fe8aef1fcc26d828311e5136e006806707d320dc02c853512050a0e00688e900cf1fcc006857707d2166403380570b3a232c26d40678fe60fa42bb8599001a0a0c2398067028219dcae340678aee))) (q (ReplayFast.packedGroup 6 0x28644b9898d132a25543b2845b128a251c2da8942928f1ecc4b9899500ba1facae287950f9208a46568351257125163d98973132a1f940598cc50fd5250e3ec87c1093231d4253844f08ba11b433d80290cae522222dd68f08b61faa3b2c7e5128216d405987651e1925063d9898d12aa25cc4ca87eb0f261e543e4845b195a062495c8a5b02162bf222dc7c90f2a332c530845b16011fce1ce839f0452041cae283df19951d9624c87d90f8246ac625847c84c356fc13046bf873a04642be426184c21f042cfd08b28ca09041288119084314443f6427f881a1f049b1865b0452574c9d781210d6e1ec4288827f044e167c35e43aba55e1d943028dac86f308343fb84211cb109861308379259a03c43d687af0a96152409083aa893f176423484a70962425c42784fc875700a42be83aa86f30d1c335824104fe1afc113434788e2117c43585112c0504d63fd87f7026a3944587807f1a01098661687c100ba1ecc50c83470fc20a141bc83c1078a173c0f686330466051c40c87af02320e842b98229089e11a4252849f059e384c1ad8735283a1de41309374868f017450c8347185a1624662921922950d1e2da8379068d0eae13f822720b21af21bcc7e1050a0f041e281ed2c8a19ac1bc86331032223a1bcc16d10520eaa1a3cc2d06f219ac120834686f316d43f9844f06f215c44a082510a210de61bc886a928315d440c83a2927f0f4453f8a7114ce28d49c18a76927b17c42b6893d0ae91fce2da893f0fe6162409547f38f6625043f98e3319b2172453149418f660f4427c8e3314fd24fe866806b127b1524435403b80762b242058b6080f320543d88c6700f10d1e13f82c9059a089c1a3807106fd24ee0608bbe8d7f4164a3895cf0d7d24e649c8b0b08162f7a49cc403080a2b8a232c46519e1249e6ac967d1a951b66060831088cf119c588840315d1119e202840b17c911962028b1e80bb1194005892700ba1b3465b800b00ba1b64493893908ce289249cd5cb001601743698927196904ae0958aac91d7183c475492780ba249c3698478926f1b343698d78870709241c149318b8656020bec25326b2205c1d1817d0cbe1ef40aa827f10bd09563ec8254924f1194493805d0d9a572c2c9492780ba1b64a6d46fd838a280437e40ff8ba6189c07f88e2833311bc0cc405d80ba002c65d83d100ba2a022c4c5470b9e16243ef849910320cec1cf4917922e0f4455e8ab88b57174c24c922b22f60d642d5836f08611d9ea3187b084ab1d9c35e417d84aa05f2263c4c71b92171c55248ed91da170c2e48a5c92371fdc10149198bf2363248bc00b19be1b246704915922a2cfc3008b30922b180c3028d949207240c5a085ff1bbd240e2fd8603169d238e91592a122f5061e2a3818691ab173c96e46d788de323a1a1c86b073d0c4e1b986d680bb0c4c46a84650686017246ac31308ca017400585a486270174232963b0626017446a846506e6092cb378a53059118d624c863491ab017423288d52c760c4a46ac05d217e11921b6c36d03761ebc3d5810503de07b441746d78e5649921a1ce3d0dad02a671e82e880bb017447180a8830f173c48881138fb6032c916862f0b5902a646a8727090602a4a34805d0df2069c41b811328da0bcc0c3862b0016119412991c30f5620bc997834281532354393800b01520174477c1a7002e23bc174434586ee4bd2054c8d50e4e120c41b805d120623543938483106e0d1402e81a7037e51b4179800b01520a4c0c3861327da106412990672386113c50c82d7165a1fa416683a1094a505c250810725d254143d982bb135224ec6a28ce91a922c5c8ac8d46830f10ac0c383fc922320dcb1985e5047918b632e84b90c5924363fd87f716f10d16b11846b068a26b454b86630539035eaac8d910bee373a008c6270a6a45ec2e9922b01ae004432648f38f2a1f243e28ccd11e6330a47bc4531a9923d6215968a91e7553c66d45998f8a1662477c2530a3523b652f85c7199123ae08f92ce91c72354237819908c92356054887c8487090c58f487d801621f4364897c90fb002c430c593196d1fc639492150c1a11a446a909e8da357a4972405d8152002c3f886d108ce0172413c82715ca10145f048278816100c58640fb881a094c57980fb2ba51fc65c483cf196d02a643080a92b7e11922f7c40319dd16263ef84990b9e151c19d92ce86f3124c253434ba48a0b66120884c81cb32cc2fe85fb197d02a6430800b0fe2182cb18830d0ea6433c9e286e90bde18ac652881705b202a430a834b25aa10c41bc85b5104e0394b149269030a21f423f85888627002c18994dc8fe3218400580c1114e1fc22a6c0250a9a162a3f8c8610182002c3ec830d0ea6108c40b86bd0fe20aa41cf45ab83e207b42d548df9952100c5e847f38fe617fc3028cc091b7232c1e88a110c0629ca465cafb0c0632b23afc75f172617fc5664861ac622182457c17929312186232800b10c20c3440b93c5219e07c4453908b28ca09cc85048a7a78a433c0f895d4912f0f4457d48818b9e0dbe3ef849918ea2bcca27836f28c616aa439c87317a61c345ea48738e221c6c66e436786ce4bdc6bd486188ca002c43087d9061a1d4c86793c5102e07c4b2586bf0d7a0e7c249866b10d521862328861081a207a430c4650f82002c3ec830d0ea6) (q (ReplayFast.packedGroup 6 0x5b2334c3b90fbe1f042a3935f289e46ca263c1532a8e00b440183ff00ba131c06081b92b7e11f494f839d073e0c44114810726c64f4c4ac879526f116ae129903c898f551c07d802d07fe0ee41da415381f6054c2da84c70c162f1a263d54701f600b41ff82d7077216aa0a9d54701f600b440183ff00ba054c16b81b9251611f4263822904a60c449b193d312b21e54ab644c7805a0ffc1ce447d97d6100c6744153aa8e03ec01683ff0f820ee40a9908b04a242840c2885a87730e2c1ce4153805a551c07d83ff0b5503ee01683ff00ba551c07d815284ff09fc2e0837881f703ecaa380c1005a0ffc23e83b5863a0e0e1e883799422102c51a431d95f6102c5e8427f97da102c58c41f59422101453340fb805a0ffc02e954701f6054e16b81b903ea0de40a941f58fc20a141cf83c1078a04549ad415385ae200c66287eb132a247c0a983110cbe094cabd844f207a07d42018ce920c233aa0facbeb20c22fb20a9ccc50fd6265446f82d710060ffc9e9865b045240f40fa840319d2054c67541f58f662fac5f681f517b5054e29c815283732fdc2018cf481f703ec23b85b52116519412082510a2221ac22f930081f700b41ff847d2a8e200c02e80fb04fe007c0dc81ad198a352c6ac8539063906e607d801f037109feadf80fb04fe06e6aa3802d00ba0ee40dc824284ff094c1da41b987fe11f46628c9d27a503ee01683ff08fa551c02e827f01f600840dc8cc50fd6265448f89352b96200c1ff8d3b1a96249c08395d3214205cca488d64837300b4401805d198a35ec6a78d5d0fd6197c4ca957b123e1aba07dc02d07fe11f402e84c70486197c12983832af6574c07d81b8898f108c66283af09872fac2058b1688fb1f84142889884ff311caa3802d04fe59ec121427f805a551c1dc880100ba33143f58b51132a113c4a9896b259a1eb413f4423962a102c5f443b997ee102c59143798fca0de4adf88a086f30de420294310b8228421bcca670b8233aa1b7cce7080a2c521a3c731011a594217acd9f27761e846d440f3a356036e025847c805b551cae580db01e600b2130c54b0a9215f41d0410f868e4b3206dc0db0dd200b206dc0db021e098406088da84c3043c06d802d00ba1f9406180b30bc21d5c17a8856821f00b406d810f081a1f94087816d018201741bc830d0e121ca44a0416d818216d41b780b2821f030c3e740db81b656fc90c40db81b600b402e810f114e030418683790e121d92087c7d90f8216d43a1830d15e21ec440a888e81b700b4061840d01822202061c7530846231a016c3b90fc20a141e083c503da00b461687c100ba036c0618633028e219420a8023002e009407c81010cae0e84114826102da131c08794b71af909862f8888f01ce16d4261810f0fd626544a982611af9130e234869a81871f0464d80c302da17c492c416d8696240a06dc3b90fc20a141e083c503da00b461687c100ba130c0b68633098e051c432840d01f2195c06d83a104521ecc8a5898f0f8e255c33e8dfe82db0ee426187c119360d2c3f08285078210b43e083c503da326c0a09691101a0b740b644c387721f8414283c1078a07b40168c2d00ba591433580c30c66051c40c840d002e03e444780db01ce0e842da844f0452452c84387c71bfd030e3f08285078a591433481410185111602e914a877300b46fb43a78cd2561a1c5c7e1050a0f143e08141193615f21afcddd0bfe2cfa130c6570cd219ac33d886b28f105b62be8746818715f406140eb963e17e46b240c38a8e1f042d88af1074219a4435402d82da030c3f082850782109c437842d078a07b41308c2d071601743f28e710c660d849e38817101a206420a80f900e21d1c422822906b650940758255005a178493e907906be286448a914b2b8a1f1c6fe435f897a1fdc3d9898f2296571445b87c718320c3c688402d9f263c947e2802d1d2109562da8655016505b6061907f04c230b4431866b109a0a143f0816d0e6a21ec1e0842700ba1ecc50c8b3912e625fc3bc835b10ce2112103c0211969030e1d3826101861f6420a87c10182060c305883905be475492c93cf0e66081c0658071215a022c0c2926905521ec42a88445087e12aa061c3a704c230b43f9894304aa030c65685f51961030e02e87b30f9211dc3f58995132624a41af85f501860ee46b440c39a1e29ac29c80c2877305242618d6486bf01743e487eb132624a44ca896b11b22fac1af8d4b1a9e0e2416a83f10772351a1afcd051a0e29a429e80c38266030c1af425584aa01743f280b30bc2215e7f6885728f9095647882f705ea19ac12a485790ae554416a888690af215c16a8d070be634224a1cc2d00ba1f9450c89428fe71fcc2f88947128a253663485fb19a9251e41c85d30dc92516aa189cc90af36fc6ee47f39432105402e8857128a452c3ca87f2928b16d44a288ec90af01743e4914b0b6a215c4a2c60b126320e4372485787a210ae4988a72874f098442b83a6885310ac21480ca90af103442b908a8b57174c1b7445ba2961e543e487f2874f098446d83a681bf037c6a243a788b60984616805d0fca0e9c2d5860924b2250e66288a122950e9e02e87fb0f221e6c3fb8b0f1a160e9c53645ab80ba1f944a085b5114220e42d588190dc9116e1308b3908b51d96662914a88b70984616805d0f66) (ReplayFast.packedGroup 6 0x52406f40fb8bde2fc2010c021184501ce41c860700d64334234854902ca1e5c32a91d1210213f2010c07314b201cc01085c7195a00842e485c100e632bc9e58cb280e709fc1e880fb004210ac3f2802111420ba4039802d002203fa13fc3d101f600843f288a1141a10aa07dc0fb05d2066403940fb87a20ce453d836706824f2c1a0833907a228d401082e900e656fc07d827f142229f436f82e901f601742f684dd089e0df46fb434186720f4451a87f7004201743d98a790b7a29d490a8a710bfa295452395bf06f2263c2e8896f0452422c49f433985d2551c03940218672296419c802107b22dd219cc02100e50c7632f85b0860b1acc2d942ffa1720c12103c11d022e19da05bc243163e2fcc34683411a7502a691a85cb006101ce1e794da8043008465c802100ba02dc03980a917ae081c174802d04a61fdc18e8339196e11d43e288cb229502a605b80a900e6081c17f802100ba0ba401683398f662bec18e8cab196e52144ca93c085ff1c9c1e488770666460a103c02100e602dc3fb82e9005a2f4465a8afb063a32dc1f285f9196101ce02e802107060ba40168073006a092c103872f196e32eca43870b0e6e18ec4cd82d310a24e8c193420780420e0c174802d00e6017430c8035196a32dc65d865b0f8a521c39b8b51132a266c20f896b10a21cc403b8caa815302dc010805d01520ba401687f717a232cc57d831d196e1c442ff84e081530ba471e838305d200b40398035004202dc14a805d0c320bec65d8cb3196e32d457d8737290e17fc4cd899d10a2107c4a58731015102de03982e9005a0bfc19c820704a602da103c02106720e44174802d040e2f4465d8cb70eea32a21c8c33900e60ba417f802d049602da19cc2ff0c160ba420a883f07ce008403982e905fe4a2c656802d196e1f1465a805d075e210465542ff85d200b43fb802100ba0bfc1c8833901822f5c46f8cb3195a32dc3e2821c86730e4417f802105d200b402e824b0a3632ec65b87c50c760ce4169843a815329644e889d5197632cc0548caa87230ba41c8872704a6131a1c8c0210706030446f82ff05d200b43fb8bd1196632b465b8cb50bf60f921c1c2e9005a169219cccb3195a32d40d08caa85ff0ba44758072804300844f441d58216180c1028e4083a342bca6a40a9a8aa14ac0f0841d03a21df432083390f39028e0ea81248043008405487c90722028c3fb83831046236c222402180e60e4401082e904a602a43c5805d0f92028c3fb838305fe452a054c0a900410e4601082e9005a169412991c30cae028c3e4805d0ef21e843ff8b3929e61fac94883908f43028c174802104a6323c227802d0b4a1f243bc838300ba1fdc3f5914b132a1c4448f8beb146a573456d477984a61b5a18cc8e3266a1d0a17fc5f12ce902de3ed88390c4e238c06382fe814701743e480a30fd6266c4288995004201cc174802d0b56146c50680b685ff422c14d40b792d61fdc3e4805d018202dc17f83190e1608745f88d71052233ba18cc7f700ba2fe46ba871104390bfe5f58d511a9a0a4467440b78f921ecc40081c708fa239c32e87370c761de417f8bdb17de14ec18c40a380421c9c477402180ba1f2405b87eb132a00843d08c2d014601cc174802d07061fdc3ef402188f21e8401080b705d200b41e885931bee28d4533877585aa18ea05bc4790eea1e84039805d0e1a1fdc3e483d10f1a0de400880b68eeb028c174884108f21f2402e83d10ee9212e10e8d38908320dc42047f397d2100c67347df80ba390410e80ff16391e86aa382e88eeb0ebc53845cd8be2496459c4175906e05d2051c9cd05d2551c3fb87c900e601741b383d108f21dd43c68379016e028c2e640b7816e29e23bac0a303a518be31787748f3b07fc86f407380e632e403989e88d4f094cb11458586920a4a28dc2530e5e131a1c8c729093a0e4209cc72720cd01ce662813900ba1fac4ca891f12a6331402e82e901f6146c6568a59195e32dc039878d248a551c114825310e64c1c65a451b92a61ecc2c983d10cba29cc53a85390632299caa3908b146a08a41298711260e11e2263cd9b0a350f561ea86a6893b1f042c2437d8bb2574496684a70c52152424e4139898e166402e87eb132a0df4174819919720ba4adf878d0f66254c65a93630e1a08a48458ca9027232c21bec4c70b3201743f58997132a1ecc17483d10b2629fc32e837d033211e21bec7f72b7e28444a993630e1a4eec114844f211607d4533898d063217fc29b92cd14f1074e1be81d28f1b225c508478b980a11d696588cf08e91d5e9608d6e8e8f24ec63c44c18e5213023a1c8391201122e2e1848a803b105400e428b83d20a2a070c71301c110fe21f878c8c3f1f6c30f41679072059a199c663066504de3d981368b0f15242c347098f72539a357c5fb1a250efe3fd83be8d371fdc95542758ff609d20bdc41302f5015602a884a84f71c6413d415f8f16057a10ec5fb0439169e3d785a6864b1c3c19241df8fee077a334c5f71fbd191e2fb879c89e7180427946198c8e1c4c3858cdc898f00b417443b9808614120b6c16d080a18620b6cb0508062b7a0a9c1530816100c587415397c61014573402d805a1f9407d954702a6131c2da816d05ae0ee4605847d0806170c67743b9823e4f9a0b6c5b5005a0ffc1dc86690fca))))) (q (q (q (ReplayFast.packedGroup 6 0x21601087e5043205bc3ed8589035216d42a3887305ae00843d98df710fa13e43f987fb131e255c4be886101c2113c96e856d067642643e088151032021432b94ff0d7106a643982d71bee21f427c81a90ff612fe8a587c50f9232da0d4cced19e612fc673416f80421f9410c835310e600843f2821905ae1ecc3b285b510d204ac3bc878d09f21fcc4298805089e224c28d85a502de041c130857082df05e413a81a902de01fc51a476590e60b5c43e84f90eca23763fc87fb19d9214e27c87f30ff6033446e8d708fe733bc2e48a668ef31fe43fd8a6b0b82343a372c0210fca1f04206832904311b4e3ec875d124d0b0641b874d0fb60b02366c7f90f36156c68345d7906e1d34160c2c11055148e6b38d4d14fa145c590447d907200841ff81c705ae0c4423e83290c161fcc25184658b6a1b9423b40fb88ca03ec188847d09161fca25fc7f90a450ed63ec875d0cce45eca5f43298e46414210cc363081a1f041da8183188e422ca32834b048212fc08384f50166178410c83291bed124e33687d90eba492435d43298926331406f86d310a624b210ccd9d129a0c8ca03875d10420ca410c41d384a209040e9845f0bad1a8e51d9387146d16f6206886b0e461a8a1dac3b52116090490c85bc892733146be8d591a9614e442986cd1af2124ca5945bda11608a46fb85bd07a232cc4a08cb48b7b422c114840d14f229ecae285bd079e1de453a49418b92571249fc93f0e2e1c6c6be493f97f21c4c5f9428f8a8e0a3c43592788d8720fc2ec86070d85102e2058bfa844b0fec112827395e60bcc13943fb87f6538413948cf9506233c59342f3818a0bcca70493b9b1213745fd4683a46a113c070418988a6527c0c44131892204c20edc68303b630da49ccd851a86114ca6549358c02553a1b7c36f2089249e333932320ae1af2252c84f094a084248cc46d2d2511960e386d306210dbea19836f08c9216642c8c3d0e2630c2481c60d23c916162c28bfa9203094c1d048ff839e0082408c7c1102123ce4d68e2306ee213c54b88f3012d225ea3485d90b61220644082b507412206211887780e212943614797894a108a0a5d2cf029609840628897074215bc9ff88768d871e5c36148578242043a401c80310ae2202479c019084523be09088fe91bf12d4014443d8cae1ae215ec43d057a201c26b487b84c215ca36ccd2705aa30c231dc96d0a09163e338858e8c33492484489c28137026c15544cb88ba1c8c26596868b0b100c67c44c59be6080c703409b813602e40c84031899600c21bfcdf10c7634321a6c34b0cda0886110887a864f0d341bf41b98db211f40dc84c50fe50bb6176887a8133026419344c38e261c646a040f7931a518407b41498c32375c2fc8b4281030524040442385a2161416640f79be2370407b8e04848725ec12184230946130a46dc7230421102e2058b2691b3114c6a948cf83f635da465c10b114f08140af410f8a22043a44cc6590d7112fe25f814486df128c1b7429381760a4a35cc7b529ad1a8e23186a30d71225e06280b906fd178e5618a23154e2aac5378abb1516178c5214895a1760f7a447c15315620f9c551488b8fb61d8485e48878ff21fec68e445b88b657143fc82051b9d215e38b8713147e2f7c6068c1d184a1a7c57148039006215a440ca4115d22f946098c290d3e308243fc7f90ff6345a3bcc7c109ea0d0a1afc35f0ef11dce2298772891f117425395e9091e222c27e487b8996489a383c66d0e0d21de25282ce8d83124c8d5810d0d811a0e55f8ded0b8a38b21eec7f907b9076e5ad8abf1bda387c20581da86bf1a0c9e9835e90e721cc38b87150e26300a439c873185e1c746da48738e321c6c603485b96be37cc7128d31158a1a7c71848598e2e1c6c71d48578e2e1c6c55c48038e2e1c6c5aa8e271a4a379434f8e16853f3f7414f9006900316441e247ffa48a091442647798ef2452a1eac7c109c617bc1ea47df97562dec5d08ad714621a7c5d746778cee2eea3d0c66702d51e7638f878882d7522442c802882b73a440b5815b27b23f123c5c0c105de51323bec65f11991de60a993d312711156a0a82a1862a1c02077c0ef1d1a3a041508fd281df3f5c0778fca875b012c27143a98092420c3d884550cc6098a10cc219075a0ea47ab42199e863f6a0abc15704311dd62cc914a8e23009400d81248dbf485c1d142b7932a247c4cb855f02db05b44c642b18fc22252152c2b705620a947e441339b9604cc66746b3abc25804a1a4677972e12e45d5464185aa1a6a31dc2d51829186630185f5169117be1ce839f009241c21eac6b107890cfe3638659067d01dea4680770e6e0f522d8c83f25aa1e5c92545778aee36842f98daa8707200c1c189191651169669a85c114e1146e53b85c11aa9138627086050bee2b82270cadd0bf22ffa1bec37d1a6e17e458a44c795a217d4567408181022c5a006c00d1a95111658f81791ac910ae3e287c71ab50d9e3ee836682bf057c8a5441f9a72114c6a443e78f8e16f48a543cf885617242e38d488793436432a439191e6452a1afc35f0bf6180c5a641498c0605221c1c70f10fd0df630285f716350de623e85c301f50d9e41b882e86831d1c8a54339a296363c3d98973043a180469c42e98a5e593c065427f909e12a20b2c6f90f0905262fa8b1a81bf) (q (ReplayFast.packedGroup 6 0x471434b866d0e221bfca4e874f11190ce6162871f0962178441f849d2962278c38888b0833f067c38042f5935a0b0c1f14221862a0884014428f86c6003211ac71f037e4d2a05bc00d06c60082042c71f106e1d342eb87850f56456c2c1400d810a0ce41b48085067256fc00685b500161ecc3e087dd046a4efc32b82f504520904128828f076a21cc468816f0d3a0b5c50c88d3127a041c40286b9016d0bd619c8085046a4efc32b8547279656fc00685b500161ecc3e083a1073a422c083812102320ffc40c856d089e0efc0b888731432110c17a867b100a02de4498cf1088a02da221ca1912a2255c4b4898f160e15dc5a284db0522138211ac0850fba0ce400687c1046a110c120844784a215543ee90af0ce21104223810d2701110e006808506721f742da83a1073a046440c938104fa0f4608c81210f8200a48d588ee846b003404283390b6a08d41208251076b1f040b88511004a04642b78819068508d60428235067302143e083b50fc20ce21dac0850fba0f4400685b50f820ed400c8017003619c418587b1103215445e383ce876b0ed4042800d248a090498781150fba16d43e0834b0d3a492425343b5810a1f741e8800d0b6a1f0405183b5073d107e3ee842d22890f463e083d1083e13d4042800d048209443ee85b50f8202d42be87af028216b431383ce883f1f94450800c87a300342da839d076b203440c8477246e0f3a086c5b5021903ae18a8029096a1bfc382876305e10036042800d01d60da63f08285005a199cb22429b876a00a2075c00d010a1f04075840d28ca035c35f40eb810a1f7400695bf00161f0414d83690452090412885110f62195c61681c701d60d449e5921887230984073961d215e20421b4c29b010a0034adf839d185a0b5c00583bf07221a341b4439185ae0df41c843bf874204641ce87dd0f820ed4435827d242a0d821dac463096a49fa1c8ca19103230b400587b3131a452c4aa8793085659c433d429b927e0a6a1c5c42f07850a6e042800b053608a40e385f104a2090400695bf0fba1f040b885110232587432b92cf01d60d4633e8957133610ac3f543118856452a14dc085001a08d63e083a1024204640b8c7dd062a1ec4b22827d0a2103ee3d9899511ba25ca006c08505361054922800d0fc20a14a9283c103da0e2c319400d810a0a6c9228241082a1f04006884d01af1f74a8f947f084e13d4272400d85360034616834d10e50036042829b248a08a400580d7069a002c07d800d06221f1411a81710bea3532188c7eb27a626544a993071c3617d46f440d7838e0d4482980d6838f071c188836990fe452c3e28d78838f071c3c987910f8a239c35c41c78fd64db44ca8953038d0d4647d939c81f7002c07d899527821fac6bc88e70b460cee3c986b881f7254c07d81c7838e0c449a288e6853702143e087dd05360ce61429525005a1d741e081ed0cce1b1443c8232853702140b7893f010a0b5c040810980161ecc084899527821fac3c8898d1242148a121d583291908663e293d283531e541ef416f881a0f6a095cb390ab63532084c953123e25cc3cc87fb10fe19f424386cc81f7002c3d9895312e61e643fd87f710e219f4685822906a20812042c7c1004203ec0428c47069613d423b80210f8203ec042834b09ea422c2498599188e519408382290dca21cc09587eb132a12f40848953260e1a042c988f7198504266a581091ac9021607d908b04825194042885702de03ec206908b00420214128946507f61f0442a812507f203f44b1917b08ed05be07d908b04820214a32885701f6422c010808528ca041c11486e510e610343e082430e220ed409594f308b637da07dc085107200843e082b301f6105430583292b7e119443987c108fa04ac46e84bd072103ee010808505661ecc16b893f01f61f9c0b788dd27961e3428d88610bf2268c10c83d108f206a453a86591941086665785c114b106a61e8838914cd05be04280fb0b6a20e423b87db0c4e0a6c3a0864c81f724fc0108085056604ac16b80fb27961e3446e87750bf2417207dc08500420acc46e893f02560b5c04083910eea03963049258810b00843f28219010a06a41a6887301f608b41e7812b02de0e4407288c10f924f0418fc339132908b63ec875d0cce08b41a586c5004e110c38390a7063d06a601087e5043206a4159c7d90eba199c35e822d8cce1d743ec9057055a1c04159953c835300843f28219010a06a446e812b127e0cecb4787e70fca1ecc59c82d7131a255426c88ed18160da41c4822d043a35d46b88d630a761a82116cd4713b227746a692c7260e4cb401c822c86d333a410e8cee845b08b42a1433b927e0b5c0958b39097d06a601087e504320b5c0428873165a06840d487e90fce1bacb478c0b06760da420f85c3077e0e24656441f9aea35c420f80cc877f1ecc40288e1131a25542e18d471a9a35440bc93070a560fc417e92f286d3212c699433b8f6633b433a8cf319ee1dcc67441a9965a04ac1c841a18ff21fec3c8887f1a0e50bc67e81a11a2905be3fd8791285e33a467383af19e104ae49b8916810b56fc01087e504320214369808500421f9410c82d70f1a486449f921510fa23743d98775131a05bc2da812b219a01ac28d88610a6e041c32c8369077e09d431b8cb282df50bc67583e719dd) (ReplayFast.packedGroup 6 0x41494f841f102e2064833844f10ee0b4483684230ca2185419b8dc31a6237cc7218e25115e2d7a19bcd851a86037c6b687871b110416006923100cd02de8c9820a810b041405b81cf0f820ad4aa38085020e0bae0068f99015502de08287c1023204840b88105024204643e080b723161f442b2831a816f073c0829547016e09040068107066a58f442b801a816f0d8c0068105020e551c0e783352c7a006c1ce8819101a205c08c8121062a551c3e080b701d61ec4013843f0aca0cdc13087810dfe18ac917873f00e212a205bc11902420c5442b8819101a205c01380b704c240fc17582c920da193a130c2a106aa1c12082d547001a0e848c981051f32082a082cf99020a1f743e095470bae0e841288241001a221c08790392a8e0e84129839f10320b5c006887b1b16113c6bf80cd1b0904161cf88190742094c114954705ae00347cc8363066a098423e954707423e64130839f101a10ec0de86b3020909868c9800d041504161cf88170742094412095470f82098408280ea88fb0034443903908f908d62eb8235096d11f6006847d089e21ea063c839018d0896112956109c30ad413944db91161d8441d42f385e6030485081d1031513664438db11afe2a0c65e8d851a86354c67c8d6d1aee114c32c87cd071214ec2e2851483a3153c0e842e5826e0b946c5420b84162a0a267ca0b1bce36dc7008abb1c7238d470c84b9270a1974491891d12de24cc37994df292104ce3db8133153513366698a0b112a268c6eb8df11b3237b44b49014897f221c5fd8cbd1b0a350c6a98cf901be35b46c487cd0f6e18b2099c7b71bae37c40998d990972395225ec67f2682196471f447d9afe11f484344b78f56160a23fc6c30bb213ba033c40b17f62c9c65e8d431ac233e41be8d6d00ce3622055c0ab1b15082e5fd8b271a86082c6a9401b841a2bbc205801a88fb362c231cd7f08bb1b1c6c2445b841a1ed43ab8e56888b2fec5938d431ada33e40bc807f1d8910ee3d69602884720e412a43e98ff61fdc697436b9b1635fc49d8d8484d34164134882c818f238c9158627018e47ba028cd6d1aa601446bb4347906e4bf200dc01b17f50cfe5418cbd1ac235b406ed3a11aed032617890a7018a03243b180dc85cb35fc49c8d5283d70bc485390ab018a032406ec0dd106502ae6bf88a11b0a350c19f8d5280372c9c6a188cf0155006600d80190ec61d8417884cf0e0906f60c681e903d620ba006d547001900c61258347012a06f421d836b05ca0fa4018827087d3184437e93f4870700a413c80f90b59044e01e842281ab13343b086fe805b20e491585d31116044a006c00d01aa073c01640d5801a1a9c06a43398a0a010c04b84fb017a3482147c7b322961fac48a8b2b132a265c1c140d5801a4a7c40b80d520cd04ae22d89a881f7138418840d5851e003494f87c10fba094c1d0804b0672422c20f92452c7a041c40c880d102e0ffc00587b308de138c09280f9026a0f0c1e2842f04d611141f49259180a2cb407d89a31352256c49280d522964f043ca812a81ab195c00585b501aa54e43e2847f0d5511163f2844510ee0b0c0388b2d01661a54223cc0506211116168844509061be2222c7e520da0954602906d02ae2a3c1884339839e003217ad1ab27dd0a3e47f800c816f2094ade86fe801b003405b802d0e3e0c32086c7e1050a1d2a05bc0b7021a31fc006410d801a043419c828e810f1834adf87e30e521f0442388370a6a0164468820129a6032c37c850124fe213c0438463005215f43a4428f816e0bd43f1800d021a1f04147930f082a0454185872908ba12dcb43428f85ea0034086828f016e0eae3f187c1106e14d446896911032534c19ec729135a0ddc19e42f5801a043419c82f486f31f04090811905350bd6006810d0e5202dc17a946929620ddc1afc1670bc90bd6086800d051e02dc3f287c10bc21ca441b848305ea1192140c20d0eae0a047ce42bf8a8e20643d895170cae4ac2086c0b7057e0a3c00687c10fba211c1af853500b24efc2a388d106f216d41d582410ce246ac92480cb021a4b448938829281d0eae3e0839d103215b48d5844486f302dc15f835f051e56fc50c93cb05ae27ec00583790452086623e868d075608642bb4379816e0afc1af87c1051e00341ce8819277e016429a87dd06f21116338827d0df20b221bcd1ab2a2d0d7e05b828f0fba0afc3e0846504fa0d7c22385b5016e09f41d0839d10320f421afc0b7051e0afcadf82d700160d7c8c9813513f60df4188435f801a0afcadf839d102e206444b828f016e0afcadf8a1905ae27ec00584f906210afe2228229051e02dc00582bf06be4c3c0838a0d037328644fd8d9d03720de424341b993f606e423ec47d22951276248858e86bf0a3c05b800b088a464c09a87c1057e234416b822913f61734b48881924b20d7c243c0d511325a3a1afd193026a08a44fd82d706be11f63c987c50d7235e215fc0b70fba11141288241051e1f0415f930f022a119407984798c321d5215fc28f016e111400687dd04a21f040518465073e0afc37744658fba0d848578864888b02dc1ce880d102e003442384450a6a0164482445b924a1e543e2812a888b1f0405b83a10fba491414783b5856a0da60518711002e19c49f74339ab7e1fc206dc2410e3e1f04162833901b6))) (q (ReplayFast.packedGroup 6 0x216c0ed8d7f1352532c448844f0c7606ac1dc80a2835708340838149083e222c0a2807101da01f459388cf03550516065862f085e07ca063c1d100b70b5c00680c70452094c42c81bf005a031c128824101ae1f743e08469046a04640a288df00b50516063802d001a094c0a28469046a1f041cd8b2f12060daa11ac60d10f5031e06b802d001a1f041d0839d102e203440c810f046a1c4442c81070fba0b5c443907b0f62195c6c5826d0166031a136c1491afe221c09b810705ae118c8429443089e084486c8255018f0524063423581ae0efc01641e38bf209d20c3c13710b20b5c443814910b635fc0ed95851319035e0f1800d005a043c0c380d7026e216416b8235150635dc2e28d52846b019444389a9124a2c9c5418d530a2e35b206bc5d301ad078e0c381d1a42a00b20c3c187001a043c6bf8bfb05ae221c597931912560cfa0c3c00d021e216416b8145030e08a40dfc137110e35fc0a48d8b210a177a0c3c02d028a20e4304888107420ad4388818711b613f40d9c4d72102201a0c3c84f12da010c1638293012d051601681398bb201ac098c8390c1211a42ec80730792236a087c6a7005904168bd922b0c4e1d6c21881e30731036e99a80da81ef2cbc1b540db855e1da43c140d78c1224c2055cb271506042c6a9402d9f3200b2042c137112a263c6f68de7060e37ca016c02d010a519408a908b04a20904aa3834b082a1f040c180d7028a02ac3ed827909ea492406086270b6502ae00680852a8e422c129833528ca041c0168c47082a1f04055852d214203040d99677099e1ccc28485b525a902ae0168085211651940068253020e311c1b180aa818f22546a94085aa8e3e64042802d082a00343e0858501b6031c3ee841f253e4c3cadf839d01e6046c08a8db104520904041810500b214d41a580cb0922517a063c0c7001a094c06d84d901ee23ac01640f7818e094c11480db001a02141f485852a2a00b46bf87b52b7e36c405980f681b7021401684150f82182c06d87dd253e4c3cadf839d01e6046c08a824124b204163ee847908c9036e3e0802d082a59dc41c8085001a031c1298733261e047c06d917b0c4e14d43ad86ca81b7545425f40c7a48a00b2042c02d010a10543e0839d09ea0b62042c02d0f820214aa38235248902160e780c7010a00347cc8104818f00b430587c1082a59dc98781070e4209b41758085ab7e00b6016908b04825194128808504f2551c206827307f6041c8c98253001a1f0427a94d5068642ac37a917b0c260d1c40d8873106a006a042cf99001a031c0428613102a00b4206946521160904aa38273020e094c05580db28d1031e3e0802d21160904aa39465081a09cc1a3808504a6003408380aa810b003401695472116094c19a94650482041c8c98251010902de237885c810b043c00d40418f6a478a016d5470f82010401682c10a6a021405b80c700b2234437c86ef2d21031e06380b7008200b43e082c1010a1f6c089c7c101460ad41288112818f01040168535018e01641cf86f90ddd031e020802d0f820b0404287db0f820e8406381d10afa49242a640c7848220dc3ed87c103a20e7c408849d102e278a05bc041005a14d49e580b72c7a0834063841f00b21be4065807101d9031e05b802d008204642a387db0b9e162c248857d0a6a20dc1ce88172a5206fc0c340b7818e0102042c535106e1f6c129890102721c9c8e1804b088254a40df946d0c5e24440658383085e1e5a016cf99016e00b40068aef06d6003405b802d180a094c04283a0816f00b416b800d02622cb40e78f99016d04c602087c10a8e031c08c8121062a5352063c34f259d00b602088392796189c01680c711c6187c95e93352b5e5a42016c0412796189c01685d324b220641cf96910bde03f456c402d808248ac8bd83590c4e20e436e80b903da4964098802d1032153c18542c39c02379c9828e28810704dc1f489fb1346263c4b48957010612f4a0d93451c86370ca168df2810738e471d8e350586020a172c9fb05ae36dc71c8d2716ae386416181790972144a07bc0f711b2350a161c6d91c71092e290882a820b362c6bf8d851a8635846bb83f31aa502de44382e4810b041cb1e801a80833e640208107020a1f7404295470dce107c05b800d0f82092c15a871120f61ec4338929f102e20341619529034e120c07c838b01950b0e2f080b32a2a40e416b8a1910b62254266837f1cb5092e0068085020a551c02087dd016e1f0408c812106c209f430c886b0a2212d48d5844d0cc6052c41b81dd085e12ac038800305861794454839c83bb1f741e196bd105d052e81c836a8083041420f87dd2a8e02dc1068085001a1f041d0839f04a6203423280031f32178c73583b713f220bc4078759008104160428f99001a551c03340b79f32052c08280850f8207743ee846504fa0da4aa3814b001a02dc1d041dd801a052c082808506aa041c033824b08261b7c02181dd01550d5600680850dda019a0a5c14b066f11fc03886c28297551c04281050bb600343e0814b02420cdc232827d021d0cde2ed80668297181c082808502960e843ee824104a20e420a5c105001a02142f18607107203c42ec814b10ee004a082c83904a638f40828727191e53c4a94839d103251a42d894b106be1e5a082c00d010a48c40cc82531072) (q (ReplayFast.packedGroup 6 0x35e60f93871c21031e02e80c68077017401d890d229501de32e8076818f1fec3fb82051a15030e51c8a3d0b82305a060c4c70bf2180c5cd4085a2ea195203ac21508a9019e00694dc80a32bac1878b1280832b5c3678b5a805b0c54130401f8f0a2a5c9a68505009a0a8200ec24904ba11bc073400d8f8200b400f83a70696007c00e9547001a10343e0802d074e1f64112866718ce0c2a013c7d922f6189c182401f8f8200b43ec801d003e0aa43d88115023e0bd42a895470082003401380c0808300b43e08492804f1f04006802d0fb212d4013840d02b259dc028825309260102028d08b0019010657993fb0e65007e00e802d0fb2003420687c1003e1c4415a907b0f62199caa38272803f1f04016859f00190076a32800d805a0104006801d0f4a00b2006d547003a00b43e0800d074e0d2a006c067001a031c016801d0186007c0838bfb10b61c5c03a813700a101d6ae5802c80cf0074016800d194a45ec91582b30e6a106c03a8dd30109007e98780c7001a019c03086ed120200b400e80c310b2221c09b8585131e22dc5fd885b1afe33e41598d8905aa077c1f7801e80cf007491588390dba07b40f4802d0f820e84120825100cd031e00e8589005902ae3e083a10f6208a421e407582fa00b2033c07502d50076016801d008320d43e9401f8ba21dbc187401d801a221c00e802d0f821f6400f85e100c20104aa382852a4a0d842c295cb10ca03e46bf81370cae199c1d082390452421433f8867089e12c2020c00d0082551c2c24041801a007401687cf1b16007c02080671b121c2c20a8d530f6e221ca83810e80cf00b4aa3822c8083003400e801f1aa61edc01687cf1b16221c04380411b121c2c055810e80830034043801d003e354c3db802d0f9e362c44381cf1afe0acc38986ed020e043a00fc02d0fb20034443801d0f82007caa3828506c256fc2c295cb10ca008c00b8119165e195c33388d3074208e4227822908d20104172401f803a00b43e795bf001a007400f8199110e2cbc6c48d8b0e16021c6bf87b5134624cc67c8b271ac235dc8ac8d6c803f00b4aa382b2803b019c016801f0fc20a141e0952503da572caa3800d0f8221949c082b104be00741d082291afe052433382390fc20a1432b9525078207b412f8887026e161416f8d21210a19fc2278867108a49fc04e820a80cf007c01687e1050a0f04a9281ed0f82219412f8264803f00b4033801f018e56fc09b800d1072137c36983e90b0a1ba442c8d7f197a358467c8d6d1b12037c6a9838914c9031e033802d1072137c006801f018e052409b86d307d216143748859100a23845fd8b27197a33e46b685331b11031e01680671072137c369849e810f2c9c2028cf880cf551c01686e905be1f6400687c10b0a0acca8a84d300ce1054b3b873304a655942d583a30d66113c50581070266031a033c00d005a0acc03340858b0a2fec6bf8cbd19f209dc6c440318f820ed2016cf990062103494f9547005a0034042834b09960372042c03102de551c0168031081a1f04042883704021ce404384e128c9021e1b18085aa8e00b40438611010a00c406b92590181035e308840d0f821c8c19484f50646035c2be851f2525035eae981d9022a09c43c582ef10420a82043c031217e0034043885908160214018840d005a1f0406b8113065201945418d771aa635b405585c507b9044e206802d0f82044c098824105e504c620684e12ba5044e304831881af0744042d5470062035c043800d010a00b406ec1ad1afd035eaa380d7010a00c420684e10225035e0068085010e03dc0428031081a035c12082730225035e018802d0262574a042c031010a1f04016840d0652035c2f0818301ba094408981150a3e0c54176848e8227519401840dd81ae02cc00695d3020e01846a98d6d2176156c48e8929150632f406e8d60821f018405989a9112a24bc6678a9b1b9637849d08dd681af074c81e4085806242fc0168031081a0e74114839f020e0034043885908161f0419480d700ca04dc6b687f9010a26a44c785b7124a255c2ef82c281af00b4018846901ae574c2c393f30a9615f206bc40d0b7a0bbc1fd4087a71200c6aa3803080b717842564031801a00c4016805b1082021c0878d531ada17d41b5403180b6105401687c106520d3420a8030810f56fc02dd547005a016c06b8113037e016429a8165010e043c1d54087805a016429a8165106e08041cd8475010d059639488370e9a05920dfc05b106e035c3ee8113005a06ac0df87c1021e0ed20dfc02d040204649c0827d06f104ee12f83c48227035c1cf881900b61f7401688370f8206ac91e92a70679041625a850281af016c09d8105037e035c3ed810f022506fe01681ab8e9a48f2082c05b1202035c09d802d020a0b5c0068bfb247a1cd43a68d7f0e3604dc0328d89110633e209dc1ab01ae178402d8837005a26b491e83770e9a1d641f18919012e0b1409d86de8357016c0168609106e23cc91e833d0e9a0af206bc05b0fe200b202dd54700b5014667c806500a22c9a063c887131a24846a990bb0ab9016e063810f00b6035c3ee802d001a1f040d58229048209440c3860910720c640de832904420e6c37180b4835700340638149110e043c09b885900b6035c3ee82d7005a1f041d0839d0bba205c40688192472) (ReplayFast.packedGroup 6 0x97406c805100ce00643ee8193032a00940ce8097017602f405c876909ae20ac40588bc833b00344ed825d08d60a7427e80bd0a3a53020cac7af13b6097412480670fba1f042a882f50c3212d413f84fc8327010400687af0026276c124872d00ce1f743e0850b10c90366009801900821ebc1128067001a20e40b386090c9618a406c8449019e52540ce805106ae064c40b83a3116a06520cec72d032741e4293884881b3004c020800d00a2036c03387dd0f821ebc0b3823304a6276a028c01900d6004ea7d80510026010400680da80a3019c020801300321ebc3ee83a1001a1f041cf8865103246d402685748027064cb18819300260144006806706f60e848c98225008202cc10680190f5e1f743e086c10aa2040c10581ce80a301042a585490a320e82009c19309764b6c10c88a1232608a4112804103260024602800d00ce0dec00c8a190fba20e40de82d70026186c5c78d8b1b1205247878e5d1dba3e24402819d11720142009c2250082064c0048c0500ce1f743e087af02ce08cc00c8a1910720b5c29b87b300ba02041cf88651032000c32580130c2a268c14789330f8e036454285e884330e8c40b9358832753ec0b6c04102da019c00c87af0fba00343e083a1018201340c940c1896200fc06041cfa00e3fb47768bb706022b6a061c00f018652f20b6c0410f5e019c3ee800d0f820e84124839f10ca02c440689830202077207bc72728d1036e1d088b51155007641c80db0c990066a7d80410f5e006400e85e102da03dc1128449001a019c2b187dd039d05b641b875302d903de020801d0bc2089400c8009143203dc03382d70a9608341d082290f5e1f743e08873073e2194406800303ba0a647358a790bc62a1c02e888f07ce174454f4009855a002419840f7803a178400c82652ad50076a7d83a1001a09b400c9299073e01041d080190976089400e80670bb2464c3d785b50a6e205c345844f01ee082e005820a81ef286416b820b180a020414793710f8e351200ec75d2b35006602082610bc215842b187c3008209842f0854b0ac615841d087af044a019c3ee800d003a006407b81cf873e090412840f7845216d43ee822113f6286416b8bb1043203da00cc067044a01043d783a104c217842a587dd001a00649918763039d006602087af044a09842f0854b0a920062130d4fb07420984006826d842a22d402085d90aa1006600c8265902e0e7a130c0410742019c3ee87c10f5e059c1198253849202c63d7800d0f822194058828c84a3205c93f84ab0f464c92120c819102e221211cd1c505e90066380801904c104fe217813f078d0656006883905be137c26b8263008a013427e4041832a01043e080670fba00341d0908329f6098c01f804d096108d6059820d01de2e145b18f951f360bf47d24221908e073e0e093808367475c11041958f82019c3ee800d032a178441c81b3039e432c0a883a1105a000c1db92d7073e18f425541cf87420104a7d81ce8443426c19541cf80ce1f7400682152701054600687c102a106ce0ca85e11072010403387dd001a1f040d984df08da48041d041b3832a019c3ee87c1235601047e683a0817302e4aa54195913a019c3ee87c10742420c020800d08e2543a0a8c1611f59010603387c10fba1ec40208c2707421a1c12e81298962030600687c121fa02f4a6840418f82019c3ee87b10cca309c00680411f5a4b5c4fc880b101a20e41d1801d0bc1010602085e108de2272020c8390f82019c3ee87b10cc6309c1d086870d0a010409494b08083019c1d087c10fba1ec43428235085a1a1c4fa825d02ce06342da86630cc205446138225001a0dec06091d7241a129487e84d5017a1da40d9800b1b1636240208b8f0d3205247848221032a3af20d9ca1905ae11146028081062103060338151001a0dec1d087c10fba1ec434389f50cc2286441c85b505ae198c613839f039e320440c80c1036649fa060c0c100ba111a11ac7dd07810896a7d8224845b07d45118a1b2b8a2882112c0670fba00343e08225081a0344213947f1ce20f1c47886670ece1dda112c0670fba1f0482b81eb0f5e21920f5c7dd0f624d840f5422184421b3c6e1807f187908866de807f186d07ce8e7832d011a0e020f4c00d103d01a65dd8b97176a2e845d3958d00d101060208b5e83bf30ec60d891b1829076e0a48d8a83b31fbc9b141d39a8609ec6a941d196ba10e441741cf86f632045c741bfa106494a071c29701c506b63b187610195066681c888716f62e5c5d08baf14622eac5b48bb50b8a14ec201954e832f1cac174417d81c6011481e416d8fb24f0c6f1882d0d7607c424b416b845213ca0b2d03917722dec5cb8bb516d219dc5dd87b51cc9044e7188e2f1856044c5d74067801a0f343d4806682b34d8417c4131a966017442d813102b21b5456b8ba1175e28c42e28baf14622eac0fd905a82b32d5c7148e191bce1a7c55d41539be2370461d87b70a56331a0a4c35d17f504ce2a387c10cc25352098cb7b1a621b54693406580ca379c5ab8e011576042c10141138cb61b5411886b880e71764039410f82f214f419240e78a82116206fc453032d0376122834281af28b45cf8ba90a2e2b4a03bc05d0f66286459c87eb132a266c4cb891f12d6257c42880d722960adc0b68467104e054c9c3967d00ed)))) (q (q (ReplayFast.packedGroup 6 0x1961ce800d00b60024033801b003a019400f82b505ee0dec08387dd102e20641e28141282e049402580430d220ce46028077010f302c73183cf054a2e3a03bc37b01de01dc5c7401d8c4e0072032c009050659d202dc0670012006c00f87c109ea016c042808700d200341bd83cf00c9021e352839c810b046409086fa8037007c00480670fba006c1cd83c50b9e17ba00dc39d0012007c0338085010e174c2da81070fba1f0440683c50b2a05042cd882b024a112c025804324fe301400d807794322ce416b87b3025601da043c5cf001102162da801f0012016c2e785d300d3200c59c8067001a0dec16b810900cb3bec3ef405b8012019c3ee87c10266021200fd4fb003d010610687571412035a00fc06700121f7400687c100820e84032805b116a007c0df839f078a1bbc2d0909b095d007e004800d042a20dc3e082c10e3e1d341a7801e80cb019c02083a100121f7400687c100b622d403280090f8206ac1604065900206fa020c041001200341d0822900ca016c5d88087012e061c1e78068812f20e43139530810f00240068bb1010e2cb443982d7030e01a40d08486810f1a941cf405b8742019c02d800880cb0e841148041001200342da80651762174c034c803030e2ce40e340658742019c032800880b7015c02d859c80cb1f741e2814100ad0106a7d804080b71f743718141031a10bc1e340418012019c9df800d0742087c00982630063013446a40138afe002603387dd0012109c20684e68013004c03387dd001a1f04004803107360124020812509c617bc07e877d0172143c0eb40418092211c41b87dd001a1f0408c938103ba070410d842f278a226c84486310c0e12ec0ba82628063019c00488470026003402082b500620a34028c39d102e0c32018c01300ce00243ee8031219e10bc09d403187ea019c3ee801300820ad40288009001a1f0402d80310392160c21787af04be075a018c01300ce1f74018405b8026019c3ee800d0f821df443240418026019c3e0805b11360104143886a80b7004c3e080670fba00240908847001a010414690cb0aca025a020c0670fba004c08c93808033048408c88370f821c7c18a85d70142159c3d840098026019c3ee800d0f82006402080090736012409284e307aa17bc07e86570cce197ca9280b902c2000c02d873120a21784257405b84521c447e680d300b62d4c0408087143250ac09b80651afe362c6c48069210a1b549b14065820e0174032822d0d72057c549406582b619240ab40098082006400980670fba00343e0800901860a2406d8a5300ca104c39881f280cb1f0403387dd002600640208009018a036c08380ad1672003405985e1185a0dec16b8065185a0b5c02e80c722961e543e383df1a8901965c783e903be0194262823102923f4a056c0c30012010400980190e2200343e088390c1241ec06e80ad0b6a09548ba84ae81bb004c033816704be002430487c10fba006402080db018a030c3888107001a41ec3d881610cae2d4c1ce88170672113c0da884f21b2020450c8c2d05ae04dc06e8b8f1afe362c84286d52885037602e81570576452c3e38a8c818b1cb406240db8e22199ca5f400987ea1f0403387dd0082030c82b8009002658f400c8711020e003483d8c2706f6036c30d8b8f1bea35fc6c58d890daa074a06dc05d001e2d8c1ec8a348013199c00487b081870fd406140c58cbe0eb4348408786de021a061c0670082004c00c82b50fba00341bd80510186178411a883d2a49030e0b3825f2a49014617890a700a20f1a042c661075a05fa020c0670026006415a87dd001a010414692d7018a097c1e140418026003403387dd0f82010407e80f903ad01061b0806680331f040338013010a226c00c841301ba0102042c0130232019c3ee800d0f82036c061808481f71f049b0815910160f4206dc0130232019c3ee800d0f821594042c04106c2075c0e08051818a097a020c3f500331f0403380130032226c3ee80410f5e21ac143886480830064009812102321f043f640198082019c00c8051001a0dec009812102321f743e08bb1018602e486680848187048403387dd012f15a40944085ac7a025c0f580c28083019c00981190f82010444d85190026019c0208c270ad2197c06c40418026046403387dd0f8201043d885490a32004c3e080670fba01043d8843f01b1010603380410025006609c80850f82019c00980191136014441c86070fba036c3d7835304d21ccc8ea839b07c221aa06dc12102321f042bd9300810b004c08c87c100ce006444d8c27087e1464ab24019801a004c02888390c0e021403381670c9618a408c81470fba1f044e18019087e12b206cc15d0d21006603387dd001a0062028c013024204643e0856500a22bc421040518bb21f0403387dd002615942da800d06f6048408c8051176202e404b87dd024202e408c87c1073a0d84865829a817300343e09200812f21ccb1e82d70fba025c4188135001e03ec0a540978fba0c6a028c0670f821f7400985650f62010600688cc80331f040eb401380ce0894009840d28e5004ea7d8013003220dc184816c8033003402080190026014403580da80a3014494c801280a30364106800d06f6006402880b3012e2ec472f8fc5200e2e1405982d710062ce418881da812f01043d7801313b6) (q (ReplayFast.packedGroup 6 0x1f7400687c100ae0ea41b080af04be02c2007c01300ce002420a87dd001a1f04007842728fe51cc06882ef030a4da427a869d078e143401f88ba801f019c0048013001e10543ee800d0f82007c08a811b005a184439191e50062091404a87ff0d3a0412018c7dd236a01d441083c0805b004c01682450012007c08d811f022a019c007801b062a009a016c7c100ce0024009800f003e047c3ee80f302360454006801b116a505413191b5017200c410f83c1078a136c016842f085a5044916859b0b424e5425695eb2c5100c600980670fba1784060402780ce1f743e080b50bc208e4094401fa61e002200ec0e30556011404d400f803610543ee800d0f82366c12c82490e421984007850b0f621674012811502020f1c08180c9085e417c3088460803710543ee800d0f82182cb3b83290e4a1c8410a801b023646d405c83c5270216445e3401b8c161f743b880e28033003410a860b082a047c155877102f9004e9228008801f1c840754009801205bc03340098026003c28780670012004c00c801b003a0034aba801300a2003a00dc0131146003e00c87c100ce00240098287001e007c12b87a10036000c1148413003a1f740068031026e138c09283d50bde1ebc32b92bd2a72009c30a85b5041a04c459c8a1902ae07d453c86390d721d5c3214031850e1f04018401f87ea003e03380090026006400d801d001a55d41ce801b00b6010c40b88190f8200240338013074e006482b801f0096141400e8c2d05ae00ec09b8a19007a2ce44c78957001a1264098800f18160f3c6bf8b8f10b6044cb248152801f003401d803d00ce002400980190036007402d80430f820e9c82b801f093204c450c8b39185a0b5c09b89a9124a0dec083800900261f041d3801920ae007c50c800d001e010202dc0670012004c00c801b003a1f041d39057003e30b416b803b026e286401e8b39131e255c4d48925041a206440b800d06f6041c3ee84e3024a195c35881412a7204c42da8041001e027c427833902ae113c15d867b1525010616b8bfb0d460f64034403b80ce006400d8013050e1f040048031874e21aa00ec7dd0f82197c18e84e3075a097406c401ba9f6006c033801d0012004c00c800d074246d40228215031e0834001837b05120e7c40682dd01da051200fc66709b616ba00ec3a10032003400d91b5009a000c00983030011006e03380130012309c2d383a08033006c209801300ce00642f79524803300240098019003609143e083a710d653ec00dc0090026006c00c80130012003400f8031042a5a24033805b006200340048013003a30b400c801f026e0b5c3ee8a191672263c428803b093204c402087352bbe1ebc055968f1afd010660583cf171e55e442d403b80b600240098019003e019c59c8031026e003400e8c2d05ae28644d489250fba54941bd8229093204c4020829f167204dc61682d7143226a44928b8f00760cec06b4041967200342c880b9015600fc020405b8062003400480130032085400f9691007b1ab4004403180120554009401f80ce1f7418e854701720484018401987ea004c004801900371d4c463401980360e8415a800d0012004c00c801d05ee30b4033837b020e28641ce9525102e20640a09417024a010c02585050102007c24c8131010e0dec16b817700d2066200fc0090d5a0e7200ec6670eba577a00dc0670012004c9df866b0f820e9c43583a0803300240338013063a197c3ee87c107420eb406c40138012019c3ee800d0032004c00d821b13063eb44fc880d003a07a400f871102f5007e00680190036086c03389831f5a27e4406839e803b015c0a083c28037019c00980190fba00341d082b525ae3eb41f5882c8027003400c93690012019c3ee93bf0a8e088c0a8828d25ae02ec1a4882d1012202c406801b00264854165401380ce00249df8223001a004c8da8121259d004e0338009277e198c43580128037019c3ee8009277e088c2a38151001a4b5c416880d10160e8c2e783d08033002403387dd0f82007c00d8059106e14d400e839b07820f140a085ef277e151c100821f003200f40ba872b04b215ac33892490a5e4b444148784807b00343e083a8803b007c02d82b50e22007403380090fba1f0403b80a30ce200f402595c1091901de02d801f0036019c00487dd078a0504092804b191d01a65bf81a92295016e00e801b106e007c00480670fba1f042a3812102b2016c209872b0a0e026202dc39d00b6019c16b801d003600242a38535277e34849e5884700b2007c083800d10321bbc436915f0982173c2b6844f0456059402e89fb05ae286403b806916c501de1ec8a7f14f648642f640698f660b5c5c2875f100a224c10981a51595019641b878880b71b5c00d401d80ce002400d8535108e016400f87dd001a1f0427a871f0196021415a838506ea457c8ad82c124420e7440c85052a260f140a085ca8037007c00480670fba1f0400d8413003a01241228259078a05042f793bf062a19c492491ab116500761fa801b803e002403387dd001a1f0400d839b078a05042f785470751006e00d800d00ce0dec00f80090fba1f0402d801d00ca2ec403b82b5014601a417b8043001e302a03bc009242a003400f80670036016c004801d00ca1f742a380fb1762116c61682d70f82110c1ce82bf0501) (ReplayFast.packedGroup 6 0x299c2a2831302f256240f183f1002a01543a881f703fa5b3c39d86a8813702048a54087a99e316a042ca470b92316a02bc37d00ae01d400993cb0fca0f4c303871900161ecc04185b50a361e043fc86290ef60ae49bf844f00a1020e3f283d30e32002c3bd831101031fe42ab407d82ce1f740d6882b13f218a445240578fca004c03a826f0ca61f941e9871900161ecc03385c70ef6291c02b82b880f7109c86788f511a2062a03cc4270fba545c03c92dd1016074203cc7bf084e1f742a39517101620643ea40778cce4c6a03ad4e30fca00341d84069846e570a02bc65901be044402b406788a6006a02ec237225e1ae4227879f2a9a03c202dc75d22f5015e3cd818880a3181c3df800d259a15d43d6854b1386048c03784a880971ff410240458cda0352020c7f7029d00fe38a93ac807b1b24384402d8b761632010c0b923e10076392823b0bfa0784295835b0e6a0cbc337807d011e122427885110966113c37f9621022e0c52007c00f00420026007800900261f941e980199b9a3be41429511059a03a4193400f801e006400e802f0d1d0096a418c60803b11bc007c0130fca0074007955f07a5003e007801d02fe002400987e50f6654141378c530572323c2e386010d26205ca8f8a19177e263c4b7802518c228cc6318291148900963c78a6714fe0a4451a400f803a05fc00480130fca0f4c1378c53191e00fcaaf801305721f14007860102fe1a4c40b951f14322efc8a5401d8012004c3f2801d0e5e00942da83d308e6069cb1b82470f5e11dc0a0953905b64b8424a84a103e21eec1684025803a113c00c80090026003c3f2826f18a60ae4a2086010f8a009401f87eb0036265448f855f26ba0e5462c4025848e009200ec44f0026510400e803d0e8e0f3c009800f005900f600c860b007a496423b403d803a113c009800f007a2efc016403da8820064aa08008803b004ca209505089e00643de87272aba28645df801d1b3a0f3c00780130e4e002401e801b0856230c638401d80320074004402d8fca00b201ec31f0fd500b61378c53007a180400d4025a386096ca2084170e5e20dc42393ed0906065c0c1818106d9007639388390efe1f740b38a0501ee06bc37c8829005900660048013001e1f9400c83d30ca6314c302801d0082009401f82b90f8a555c8a5804387fe0f6c57a40418fba1ef40bf866108f605c42a587b0807b1f94629801f0e2a1e3a012c6d700330024009800f007a5104012801908ee00fc215803b15ea53ccaab914a8077103c1ed401980260094215944129e600f4004800f0fca53c42ac949300761fdc423828d00322bd48a5870f297100963f28013001200f4a208041006a00941e94041806a0f6a012c72f2abe11cc0128098807f23e438a870b1a7d006e3d9801b132a1fac3c893e08037247c00d40198fba109c00c403d807a1f9445080130fca314c1378653288231e400785e7008100f6a20801318f2003c3f2803d180a09bc329803f079e010630180410fee287c10240418c06452c0af87c5054d00fea2080ff007b004c00487e50e4e230c1e9403b98e216e492f40318bb21952017c7af040e5882016c727238653c43d582e1078100965299637048e447c01740218e5e4d6200fc01f179a1c74637401f8e2a1c5c5e0401d8b6a02da00dc07b12e500663788b5c80271f94001400fa8820172004d4410041000e004800f0006004c3e083a70ffd004e0018019001e019c00487dd0026091400d85e1003e0aa413887c10d81006eadf80088007019c3e0800f00060e9c004801f055209c414395008007019c3ee80092b7e00642f0800f001a1f0400f811502360aa43f682f506ae1544924801304c60d8400195b3284500660338009082a20e400c842728fe13dc0c281dc8033002400c800f05be019c06781670b01006600e800f05be019c0678167001210540068019002608540c890ad0195006620a87c12cee182c3ee800d248a006c45a821500321ccc65285510ee20a5c05c401d801e002420a87c12cee182c03387dd1b3656fc32f872f039a01e400982490d12007442f83610cbe189443a400f80ce002420a87dd001a003c213947326d20f02007c01300ce00243ee87c1001e007c08a8025048a09c434e84b513d900960128013003e002408d8115005a003c3088067082a1f7400691b5078210bc0c8803123ae57ac0e1403180ce1f7401680130012007c08d80b9022a00348da9381014a0f12012c013003e002408d8115005a003c3088067001a20e426f9259236a0d82007c00f0026019c00487dd001a009441b88470382007c08a83c1270210bc29a8031048a05d417c81bb0a5e56d2018c7c1003e002408f80670fba00b40798013001a009442381c1022a4e041e2811b017216442d084a6804f1f7409f4025801e004c0338009082a1f7400687c1005a007c08f80f300620914012881510160be40d98271249212aa012c009003e047c0128013006209143e0802d00ce1f74079811b001a09c401392490f5e075c0f3889f082a003445681c2806300b4004801f023e041c012800d1762003c0098229037236742c28082804b00b4007801300ce002420a87dd001a1f0441c860b2cee1ccc1228321004a045492c836125ae0772012c60b038a1dc40128103037d00b600980670012007c08a824904b2))) (q (ReplayFast.packedGroup 6 0x18c011826f0a521c6c00a80270c12011200ac71b04de1f943298c790ce6005462982292372464c03f84531c9e421a013c7e500ce039462940238a624e4c091802304ce009a031c7e50ca61814301805d98a64854137404b8fca00f4329800718f2001400585290e3601d402e826f114202dc5238c570216012c016405d800e14a438d8c7900161ed403485570ff22634464895500ba018a034c0070a521c6c63c800b00d2315c3e3809a80eb1f9401e86530bf2155a024c00b22961fe452640458b6a2f1a01ec03d141a001201ec0070a52002c3f2803d009222840224049807a00143f283d3009216d405584710105018e52385c118ad01260038529001601160348a4718ae55244ca884300d6312201ec03d04de17d42ab403d800a1f941e980ab08d2314c2fb8556800b001c00587e5010e00f40028c790ca617fc294871b008a09bc1e780b71196291a022c007010e1f8c33987bf0a8e01142da9215002a0084238804925b9011600385290e361f9432985ff18f2002cae18229004d001604387e507a6001c005807504de0f3c24585fb18a602041ff8bbf0e8e018ca399643084e107c0c182ef0aae0ae429d93c10d5e022c00280450195020600385290e361f941e9800b2b8608a43bd82b901020f9203ac097007a001c046860f0a8e1efc1ff8bbf0e8e51cc9df842728fe13d485592e100ea326418b843280d31c6c2038068812f00f404387e5012b17f490a8c52811b183c00592fb259e113c22f8471022e17b437d8024807b021c003800b0fca02fc0468c79041a194c2ff85290e36570c11b8a47007a07ec72c408d800e01ac5df80bf010e002c294871b11ba155c2f995c3046e00f2035c7dd082213a2027d5430149001e0098006804f485400a401d8a9e1b82003c7e507a6001c00e80270077174c35a4027803a001c2e980970572009c137801d0fca0f4c07a87510e26001c32c8c53013e180400a8229014d009e00e93cb000d007600387e507a60074142907f10c655dc0a086b70db6241a00ec08700161f9415c801d04de122c2e185fb18a600ec3a880bb004d00ee0498006804f1f94329800b278226541378007006a1c4c33c80b707b6312200ec2b9010e001c3f283d30b9e4854013801d009e0dcc057827d2259009e3f28007242a314c38c85cf0a8e1f141e9829505f6002c3298015045208fc126930705b625644ab89530c2a243c4a5899b12fe1fac2e480270ea21cac1b98064804f17f4295928f04760784322873b0e7a07dc4db9112800f1f941e9803b0fc202c41428027001603d43a8806b04de11dc04684170c16028c6298007012a02a4a928e7101f20712051c7130c02028a046c06b08ee09bc01387e507a603d43a887130076002c329860301861f9406083d280d71f941e9803b0fc202c401385d900d6013c057406b8076009c3f283d320fe1f8405882850bb201ac00a824d0db61444a9280f9285100ee21580270fca0f4c00580f50ea21c4c01d826f08ee02e41d7808d18a500ee15c803b004e17643f283d3009e020e057802304fa0d8201dc0270fca0f4c07a86590ca601ac62980150c0a08a43a88713001600ec056402781061f941e9828520fe21bc433877b108a1b6c01387ba8187570c114877a8183590c57a4083810e002c3f283d3010609bc2458c530186021c13785fb017e1f942f08e5f08561d4405c8713041a194c093914b1f8a068c7924083817e1f941e9808306e60304061c8372cc5030615c800b017e4f044cd895f0cb210ac3f283d318a61c641a88229059209aca9786a88107021c15c800b278226544a986590fca0f4c3da87510e264d14a218229089e0304398860d246a090c32980250bfe0a8c04191be8183007400a40bfaaaa021a049c73100b214d441b88be800f024c236800681771c4c2fd85c32782265494a92ea813f2834006800b0fca027a05cc7e5085609bc3a882b908ee0ebc3f58c53132a254c34140b785fe1024453408d8c1210ac398800b0fca20e413786530ea20ae423b86030fd62654975844f000e090c046807d004902d621383c0814f002c27b80ac813f09bc629848b010d007620b800d00161f9426187510572314c32c87c5010e14ac04f85b50b9e1fac1a88995133608a44858851003a04f4012409f809e183c006800b015e09f411f8163004a1cdc05a80a7013e02c205ac7ad0f5615b4113844f05a61212027c08f049a01bc238811d009d02c6011827d270102be462863e80a7032c2178052815b2bd446e86b881574b3407887ad0f5e152c2a4811d0eda5912035c5d9001a11a4866806b042e001a048c611012251d2052cd470be63522051c4a300cd028605f824a813f113c97d40858ff610044b9407580ea143202ac0552659020e391840f05ce083c04683f729c210a40d684c90e0501d617783f6802b003c00a8075001a2e1c1ec8a7a80eb003c00a81b080af00d420c40438e9a45ea00ac01507fe0e7400a804300e9005600a8057001a207202bc015079501561c686b8802b015c27c8014807b316c1f38c56802b004c02b8087002a555400a808300e900563f2807507a6002c02b80870ef60ae432c87c5091609bc14a86530e320e943d985cf013602142e489bb136e29dc3fc81cb100a4dfc35c803d12ba2384227845708a208dc1c6822f2a2e01e451a932d1032) (q (ReplayFast.packedGroup 6 0x1f8483f9299050a197c01780088067005c013c0050361005eaca80270fba211c41b801700631c9c1a281a70906014a013d413004e3e643dc80130a4a23a40088f990096374c6c58bfb1b0a362467c87370cba0b5434d85f12cea0182013cf9918ca005c3de87dd004e00c2008c7dd002100c67cc80171d9a1ee46c58bfb1b0a1c5c01880070bfe17f403080238ca6314c2378022806315e4227846f0166354c97f8d6c800f1c5c6c480070e6e19743208cf8805f454c1e088e502020eea016c7e1004f0a1432f8864804700bca5d4021850a126ca9a88e4802f3e64009c0051afd0046213951f083e2034407400d90464b4a002c0051f32000a002cf9907a600140068011002604b41ff949b1d9a008467c800d025a005c6c48007084e51cca3f823d06ce0b4c0b98d6d01261cd430a864718a5005e1b9872b0dee4a5c96482e70112109400b819e80270014006801500223b340108cf900263624011800d0042590c67c4023800a00340108cf91b160ffc6c2804d0e6e51cc16981d907263192010c40118c9005e3368185062a1b6c047820e802b20d4a8440119f3200540108011000a003400b80150042008c915842d22f6053400a803b0041008e6a9805b0086361402686591ada14ec2fa9259141a182401f4021800a003400b8d53002a3584010883f004636143e587dd02ce211c50286f901961e746c4800719f235b44d6807118a613bc2da80408047008400a816705be033c3a9812e8043001400680171aa600546c580211b0a01340118d891ada17d439b87f70f6a13fc2f68e6701be2fec22784b30066314a011c005001a35840108d85009a362c00b8d53002a20e403e8d6d0bea1fe43e587130a721ed406680df008a113c6298a5711b600b40458652804300140068d61002e354c00a86730fc202c41de907f02ce590c16f80cf10ce1dec0658845284a0dc4aec8d6d09ae17d427e8020802f00549e587bf002a005c3ee883902ce109c003929713f20f0c738823321560ff200bc01500461f7400b8847140a0cdc2ec8812802f001400a8023001a35846c2865919f2362c0268d6d002e362439b802700e6314a013c00d006e043c22780ab0ca5005e0028d61002a005c0118d6d1b1620e46c28cf900fa009c05e853d1072181c006865302f2176432580510c2a113c2f589e501c1009e30382090061008e00b80051ac20ef40028015019e0b7c0b38073004300346b6853d1b1233e43da8c5300420b8c32940219ada12e467c858109a22fea00bc015001a00146b685f90bee194c629846901550056002800d002e361400a802700721f8c03086591aee1ed421383c3028600846c487f70e1a00f44d188370a6a25a437c876b0f11008621387e3000a00346c286730026072442c8bfb1b1601340118020807f56ec0c48c528043354c32c86b9046e328c0108d6c8073001c2f080b3000a00346b08d5300c219cc3ee842700d6004c0e481272b7621647298202804f001400680391b12009c67c87fb002a354c0308017007a20dc42380590a6a1be406589ad00e2314c0b582d0807b1c343da897312fe268c4b4898f1b0a362c02680cd09ba1cdc01f8bfb18a600d43a24039800a003467c801500c2005c6bb83630ff6354c6c28d8b009a35b401085c5150500866a9853b0e2619640104027800a33e43fd801500c2005c6c280b3004e36243868005001a354c6b087cb0cb21ed401e8c64804f001400b80150166358467c8d5300c214e40068d850ff6196449a8c530356362c02687130043009c63240158ce61efc01c80210fba20dc213801503ca07240cd807b000d008601c87bf0ce601543f1854700b2211c29a80cb0df2173c038806505a21e9c395802080ab00e4002805500c6427c0d5923d09660d946c44063800a003401c8d6100aa35dc3da8c530e320d8c6c483e9134624cc9cc8d6c807300e403185cf00f2109c00a845f08e24b8413e81410051018e01c8005001a005c0268d8b0e261ed40318c6519f236143fd8659019a201435c844f11260e5c97d8653119e43146b64063800a003404a8d7680731efc01c87dd084e001c94b83c31ce20fe41fe880d298a27e40f790ab046500e6002800d002e01346c587130aa635dc14a87b500aa2a0c4f789f318ca358467c8d850b7e514c04287fb0cb2033442889490d7200e411b841d28aa08ec0f081ff03f2187471b4055800a31ca026c45d1b15005e00b82852a4a050424c863500de12ac02682cc802f590c3f08285002e01541e0915303da106c002800d00c204341f48d890e1a1ed40334055800a015400b810d07d200346c4870d0fc20a143da89a311ae0f048a9841b03da018a00bd643000a00346328005002e01846c587131506354c6b08cf90ff6514200bc005001a362c38987e101620a143da87bf00aa005c28880770782454c1f4841b03da019e4d188d700c731941428cf91b120e1c1f682d517f621bc43387bb059d015683f87e1016217c400b8511005201542b984692071005e14287e1002e4e0202ac0f922a5012e0258bcf08063142025c40708022f9a022c65900a900e636386590f961c4c35c8039045e0e34350853f01cd00f629c93ab0405009e35c839707bd008e3fc8d6c802b1f7405a4013884e4a5a002c0130009001e3ee842711110016003800b0ce6001401e8c790096) (ReplayFast.packedGroup 5 0x1f32000c1d88001002a000a000c00d000200142ac8005025a002a002c001000e00d400487bd001e00143979676801f003c00080090e5e093c0038005006a23f4aaf81a7024e11cc0a0801d25c20a2c04c400f80020ecc004c007000a17540054005800200140078027000b000400380050056004427685252abe362c6bb800918a63624783844f0bfa14ac6b684eb097231b4484401180020ecc002c0051afe13b4003c00700020044007c24f001d004601380078022001c00096390cca557c395837302d2093c19780470cc600a4a2082c90902294c31084272a550046003812d0025003eb11800e800f000400387f500221ef4127872f11fa0eccaaf959d001e113c6b08d530a72005c20b9676802f314c6a986011b121fdc7838c7d2b76526ca634011800e1fd4005c0050c45002615c8d84800f0004003824f00560054004800f2abe567423796390cae37d46298d611b1635dc6c28d891ada1cdc30b8668801300041d98007800a3e64311400180021f94004800507a606c421b800b000e1494489400b800214a4004800503621f941e984370ea21c5c005801911fa005c008826f0856314c300801f00d6165c00d8311089e15e450c401f80161fac4ca826f0fca31e432980b703aa012200cc7e507a623f423b4001800200243eb83d2800f008400c4001800e1f8c004801f0fae4f2c91584f7085a008c50680008047189c41c87bd0c121cb40e680570e861b2c10481b701424e5a003c01f001210dc00f87bd000e1f8414280190cbe01b2003c00700121f5c63240078012007c3eb8d610046354c6c287cb17f6362c38b8c7d1d9a20e40088c530c020004305806b19f21fec003807d0e42082412a838e8003314c5fd8653024e56ec0004011907210d4396846b0022073419985a9012215e48f390812771008e00f88fd0011007e00480050fea35fa008d2990021005e3de802c800301fc000884f013a464c1684011886a1cb423586d104210026004800d9f320f4a004c017010e002441b88470fba00c40194009802e002c7cc801f0066008c004852500221d1c50c87b30ea20ae400680250f8a25cc39b821d12fe078402e4023803e00dc019401f802e00cc0048f990066007c2ff85fd0046013a00fcf99002e00cc215800b005e007c01c805f0016178472f914b177e01ac63c4039803e10ac23780bf0af232241a0402f8066005c0058f990072017c01785e11cbd00e6005846f005e15e40088a18806f005c2f885fb2cea09ba00fc01f08d615e4006402f87ae1e3c2948a75080e1c5c1f340098f7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42487 : (runProg 6 (evenMask 217) (s42487,get4 s42487 0) p42487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h89 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42487 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 Z3192 62),(R Z7721 u116 116),(R u1 Z4 1)⟩,⟨(R Z779 u32 32),(R Z4639 u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u62 Z1507 62),Z5261,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2365 62),Z5805,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨Z268,Z3430,Z268,Z268⟩,⟨Z948,(R (R (R Z4835 u32 32) u76 76) u96 96),Z948,Z948⟩,⟨Z1779,Z5388,Z1779,Z1779⟩,⟨Z2586,Z6802,Z2586,Z2586⟩⟩,⟨⟨(R u65 Z428 65),Z3651,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1079,Z4960,Z1079,Z1079⟩,⟨(R Z1974 u104 104),Z5538,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2767 u125 125),Z7078,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z626,Z3828,Z626,Z626⟩,⟨(R Z1233 u96 96),(R (R Z5118 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2204,(R (R Z5643 u32 32) u96 96),Z2204,Z2204⟩,⟨(R Z2926 u116 116),(R Z7305 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3246 127),Z7822,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4748 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5289 u109 109),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2425 u63 63),(R Z5832 u109 109),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z3489,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z976,(R Z4871 u76 76),Z976,Z976⟩,⟨(R u100 Z1848 100),Z5410,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2629,Z6892,Z2629,Z2629⟩⟩,⟨⟨Z486,Z3710,Z486,Z486⟩,⟨Z1119,(R (R Z4986 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u71 Z2019 71),Z5572,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2803 126),(R (R Z7165 u104 104) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z663,Z3868,Z663,Z663⟩,⟨(R (R Z1338 u89 89) u92 92),Z5155,(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,⟨Z2230,(R Z5727 u109 109),Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z7438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z892,(R Z4781 u76 76),Z892,Z892⟩,⟨(R u65 Z1695 65),Z5318,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z5866,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3548,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z999,(R Z4898 u76 76),Z999,Z999⟩,⟨Z1894,Z5457,Z1894,Z1894⟩,⟨(R Z2663 u116 116),(R Z6927 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z535,Z3755,Z535,Z535⟩,⟨(R u7 Z1146 7),Z5018,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),(R (R Z5605 u32 32) u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2847 u63 63),Z7211,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z701,(R Z4030 u76 76),Z701,Z701⟩,⟨(R (R Z1389 u89 89) u92 92),Z5197,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2252,Z5748,Z2252,Z2252⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7481 u104 104) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨Z912,(R Z4807 u76 76),Z912,Z912⟩,⟨(R u100 Z1741 100),(R (R Z5348 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3596,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1051,(R Z4929 u109 109),Z1051,Z1051⟩,⟨Z1930,Z5500,Z1930,Z1930⟩,⟨(R Z2691 u36 36),Z7016,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z557,Z3793,Z557,Z557⟩,⟨(R Z1204 u32 32),Z5059,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2163,(R (R Z5623 u32 32) u96 96),Z2163,Z2163⟩,⟨(R u127 Z2865 127),(R Z7273 u104 104),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4441 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1450,Z5230,Z1450,Z1450⟩,⟨(R Z2291 u76 76),Z5772,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u121 Z3059 121),Z7636,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3201 126),(R Z7780 u116 116),(R u1 Z12 1)⟩,⟨Z799,Z4710,Z799,Z799⟩,⟨(R u62 Z1519 62),Z5266,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2388 126),(R Z5817 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z287,Z3446,Z287,Z287⟩,⟨Z961,(R Z4856 u76 76),Z961,Z961⟩,⟨(R Z1789 u36 36),(R Z5393 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2605,(R Z6816 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z452,Z3671,Z452,Z452⟩,⟨Z1087,Z4972,Z1087,Z1087⟩,⟨(R u7 Z1981 7),Z5544,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2772,Z7107,Z2772,Z2772⟩⟩,⟨⟨(R Z646 u69 69),Z3835,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u57 Z1248 57),(R (R Z5122 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R (R Z5648 u32 32) u96 96),Z2210,Z2210⟩,⟨(R (R Z2930 u104 104) u116 116),Z7349,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u127 Z3257 127),(R Z7830 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z864,(R Z4759 u76 76),Z864,Z864⟩,⟨(R u127 Z1594 127),Z5295,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2435 127),Z5841,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3501,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z980,(R (R Z4880 u76 76) u109 109),Z980,Z980⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5418 u32 32) u96 96),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2635,(R Z6896 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R Z490 u76 76),Z3716,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1125,Z5002,Z1125,Z1125⟩,⟨(R Z2024 u104 104),Z5577,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2812 126),Z7177,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z677,Z3876,Z677,Z677⟩,⟨(R u28 Z1346 28),(R Z5166 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2236,Z5732,Z2236,Z2236⟩,⟨(R u121 Z2952 121),Z7443,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z899,(R Z4789 u76 76),Z899,Z899⟩,⟨(R u65 Z1703 65),(R (R Z5327 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,Z6031,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z332 71),Z3566,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4907,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1900,Z5466,Z1900,Z1900⟩,⟨Z2668,Z6939,Z2668,Z2668⟩⟩,⟨⟨(R Z543 u76 76),Z3759,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u71 Z1161 71),(R Z5034 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R (R Z5610 u32 32) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2851 u63 63),Z7241,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z705,Z4242,Z705,Z705⟩,⟨(R u28 Z1397 28),Z5202,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2261,Z5758,Z2261,Z2261⟩,⟨(R u57 Z3022 57),Z7490,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3382,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z916,(R Z4816 u76 76),Z916,Z916⟩,⟨(R u100 Z1749 100),Z5367,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2547 121),Z6731,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3611,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,Z4934,Z1060,Z1060⟩,⟨Z1937,(R (R Z5511 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2735,Z7026,Z2735,Z2735⟩⟩,⟨⟨(R u28 Z562 28),Z3801,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1208 u32 32),Z5071,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2171,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2171,Z2171⟩,⟨Z2874,(R Z7283 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4454 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1461,(R (R Z5236 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2316,Z5779,Z2316,Z2316⟩,⟨(R u28 Z3091 28),Z7672,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3205 126),Z7802,(R u1 Z16 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4738 u32 32) u76 76) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u126 Z1536 126),Z5273,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2394 126),(R Z5821 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z291,Z3456,Z291,Z291⟩,⟨Z968,(R Z4861 u76 76),Z968,Z968⟩,⟨(R u100 Z1793 100),Z5399,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2611,(R Z6879 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,⟨Z1101,Z4976,Z1101,Z1101⟩,⟨(R u7 Z1990 7),Z5553,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2781 62),(R Z7126 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z3854,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1293,Z5138,Z1293,Z1293⟩,⟨Z2219,Z5711,Z2219,Z2219⟩,⟨(R u57 Z2938 57),(R (R Z7390 u104 104) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7844 u104 104) u116 116),(R u1 Z39 1)⟩,⟨Z877,(R Z4766 u76 76),Z877,Z877⟩,⟨(R Z1600 u96 96),Z5301,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2449 u109 109),Z5850,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u7 Z315 7),Z3519,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z984 28),(R Z4885 u76 76),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R Z5435 u32 32) u96 96) u109 109),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2655,Z6900,Z2655,Z2655⟩⟩,⟨⟨Z500,Z3732,Z500,Z500⟩,⟨Z1129,Z5008,Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z5584,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2818 126),Z7187,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z683,Z3881,Z683,Z683⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨Z2240,Z5736,Z2240,Z2240⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7468,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3335,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z904,(R Z4794 u76 76),Z904,Z904⟩,⟨Z1718,Z5338,Z1718,Z1718⟩,⟨(R Z2504 u104 104),(R Z6095 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u7 Z337 7),Z3583,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z4913 u109 109),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1920 u69 69),Z5476,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2675,Z6955,Z2675,Z2675⟩⟩,⟨⟨(R u28 Z549 28),Z3775,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u71 Z1169 71),Z5040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u109 109),(R (R Z5614 u32 32) u96 96),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2855,Z7245,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4317 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1404 28),(R (R Z5209 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2271,(R Z5763 u109 109),Z2271,Z2271⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7510 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3388,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z935,(R (R (R Z4827 u32 32) u76 76) u96 96),Z935,Z935⟩,⟨(R u100 Z1753 100),Z5371,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2556,Z6760,Z2556,Z2556⟩⟩,⟨⟨(R u1 Z389 1),Z3632,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u69 69),(R Z4944 u109 109),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1950,(R (R Z5515 u32 32) u96 96),Z1950,Z1950⟩,⟨Z2743,Z7042,Z2743,Z2743⟩⟩,⟨⟨(R u28 Z566 28),Z3808,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1220,Z5084,Z1220,Z1220⟩,⟨Z2186,(R (R Z5633 u32 32) u96 96),Z2186,Z2186⟩,⟨Z2888,Z7289,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4462 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1472,(R (R Z5240 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2348,Z5784,Z2348,Z2348⟩,⟨(R Z3120 u92 92),(R Z7707 u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3209 126),Z7812,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4744 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1547 u96 96),Z5279,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2403,(R Z5826 u109 109),Z2403,Z2403⟩⟩,⟨⟨(R Z295 u69 69),Z3471,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z972 28),(R Z4865 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1799 100),Z5405,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2619,Z6887,Z2619,Z2619⟩⟩,⟨⟨Z476,Z3694,Z476,Z476⟩,⟨Z1107,(R (R Z4982 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u7 Z1996 7),(R Z5562 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2789 62),(R Z7156 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z655,Z3861,Z655,Z655⟩,⟨Z1313,Z5148,Z1313,Z1313⟩,⟨Z2224,Z5715,Z2224,Z2224⟩,⟨(R u57 Z2942 57),(R Z7421 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R u126 Z3293 126) 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R Z4775 u76 76),Z883,Z883⟩,⟨(R u1 Z1672 1),Z5307,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z5858,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z320 71),Z3534,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z988 28),(R Z4891 u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1879,(R (R Z5439 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2659,(R Z6912 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z517,Z3738,Z517,Z517⟩,⟨(R u7 Z1139 7),Z5014,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R (R Z5601 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2829,Z7198,Z2829,Z2829⟩⟩,⟨⟨Z693,(R (R (R Z3998 u32 32) u76 76) u96 96),Z693,Z693⟩,⟨Z1385,Z5185,Z1385,Z1385⟩,⟨Z2245,Z5743,Z2245,Z2245⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7474 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3353,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,(R (R (R Z4800 u32 32) u76 76) u96 96),Z908,Z908⟩,⟨(R Z1734 u36 36),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2509 57),(R Z6343 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3591,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1041,Z4921,Z1041,Z1041⟩,⟨Z1924,Z5490,Z1924,Z1924⟩,⟨Z2684,Z6985,Z2684,Z2684⟩⟩,⟨⟨Z553,Z3782,Z553,Z553⟩,⟨(R u71 Z1175 71),Z5048,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,(R (R Z5619 u32 32) u96 96),Z2157,Z2157⟩,⟨(R u127 Z2859 127),(R Z7263 u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4429 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1414 28),Z5220,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2279 100),Z5768,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7586 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3424,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,(R (R (R Z4831 u32 32) u76 76) u96 96),Z942,Z942⟩,⟨Z1757,Z5378,Z1757,Z1757⟩,⟨Z2579,(R Z6791 u116 116),Z2579,Z2579⟩⟩,⟨⟨(R u65 Z415 65),Z3644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1075 u69 69),Z4948,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1959,(R (R Z5519 u32 32) u96 96),Z1959,Z1959⟩,⟨Z2758,Z7064,Z2758,Z2758⟩⟩,⟨⟨Z609,Z3823,Z609,Z609⟩,⟨(R Z1229 u96 96),Z5111,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2194,(R (R Z5638 u32 32) u96 96),Z2194,Z2194⟩,⟨(R Z2900 u64 64),Z7300,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z765,Z4578,Z765,Z765⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5244 u32 32) u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u62 Z2358 62),Z5799,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7716 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 Z3193 62),(R (R Z7725 u104 104) u116 116),(R u1 Z5 1)⟩,⟨Z780,Z4667,Z780,Z780⟩,⟨(R u62 Z1509 62),Z5262,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2367 62),Z5809,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨Z269,Z3441,Z269,Z269⟩,⟨Z950,(R (R (R Z4836 u32 32) u76 76) u96 96),Z950,Z950⟩,⟨Z1782,(R Z5390 u109 109),Z1782,Z1782⟩,⟨Z2592,(R Z6804 u116 116),Z2592,Z2592⟩⟩,⟨⟨(R u65 Z431 65),Z3661,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1081,(R (R Z4966 u32 32) u96 96),Z1081,Z1081⟩,⟨Z1975,Z5539,Z1975,Z1975⟩,⟨(R Z2769 u125 125),Z7079,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z628,Z3829,Z628,Z628⟩,⟨(R Z1234 u96 96),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2206,(R (R Z5644 u32 32) u96 96),Z2206,Z2206⟩,⟨(R (R Z2927 u104 104) u116 116),Z7306,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3247 127),(R (R Z7825 u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z4749 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1579 u63 63),(R Z5290 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2426 u63 63),(R Z5833 u109 109),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),Z3491,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z977,(R Z4872 u76 76),Z977,Z977⟩,⟨(R u100 Z1853 100),Z5412,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩⟩,⟨⟨(R Z487 u76 76),Z3712,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1121,(R (R Z4987 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z5573,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2806 126),Z7167,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z664,Z3873,Z664,Z664⟩,⟨(R Z1340 u92 92),Z5158,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2232,(R Z5728 u109 109),Z2232,Z2232⟩,⟨(R u57 Z2948 57),(R Z7439 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z894,(R Z4782 u76 76),Z894,Z894⟩,⟨(R u65 Z1698 65),Z5320,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),Z5869,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3550,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1002,(R Z4899 u76 76),Z1002,Z1002⟩,⟨Z1895,Z5459,Z1895,Z1895⟩,⟨(R Z2664 u116 116),Z6928,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z538,Z3756,Z538,Z538⟩,⟨(R u7 Z1148 7),Z5019,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R (R Z5606 u32 32) u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2848,Z7223,Z2848,Z2848⟩⟩,⟨⟨Z702,(R (R Z4138 u32 32) u96 96),Z702,Z702⟩,⟨(R (R Z1390 u89 89) u92 92),Z5198,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2254,Z5750,Z2254,Z2254⟩,⟨Z3018,(R Z7482 u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z162,Z3373,Z162,Z162⟩,⟨Z913,(R Z4809 u76 76),Z913,Z913⟩,⟨Z1743,(R (R Z5349 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6717,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3606,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1054,Z4931,Z1054,Z1054⟩,⟨Z1931,Z5503,Z1931,Z1931⟩,⟨(R Z2692 u36 36),(R Z7017 u104 104),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u28 Z558 28),Z3795,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1205,(R (R Z5060 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2164,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2164,Z2164⟩,⟨(R u127 Z2866 127),Z7274,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4442 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1455,Z5231,Z1455,Z1455⟩,⟨Z2304,Z5775,Z2304,Z2304⟩,⟨(R u121 Z3060 121),Z7639,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u126 Z3202 126),(R (R Z7789 u104 104) u116 116),(R u1 Z13 1)⟩,⟨(R (R Z805 u76 76) u96 96),Z4714,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u62 Z1520 62),Z5270,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2390 126),(R Z5818 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z288,Z3449,Z288,Z288⟩,⟨Z964,(R Z4857 u76 76),Z964,Z964⟩,⟨(R Z1790 u36 36),(R Z5394 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2607 u116 116),Z6818,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z453,Z3672,Z453,Z453⟩,⟨Z1088,Z4973,Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5547,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2774 62),Z7114,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z3837,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1288,(R (R Z5123 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2212,(R (R Z5650 u32 32) u96 96),Z2212,Z2212⟩,⟨(R u57 Z2933 57),(R Z7381 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R Z3258 u125 125) 127),(R Z7832 u116 116),Z35⟩,⟨Z869,(R Z4761 u76 76),Z869,Z869⟩,⟨(R u127 Z1595 127),Z5296,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2437 127),Z5844,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3503,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u28 Z981 28),(R (R Z4881 u76 76) u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5432 u32 32) u96 96),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2637,Z6897,Z2637,Z2637⟩⟩,⟨⟨Z491,Z3718,Z491,Z491⟩,⟨Z1126,(R Z5004 u109 109),Z1126,Z1126⟩,⟨Z2044,Z5578,Z2044,Z2044⟩,⟨(R u126 Z2813 126),(R Z7183 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z678,Z3877,Z678,Z678⟩,⟨(R u28 Z1347 28),(R Z5170 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2237,Z5733,Z2237,Z2237⟩,⟨(R u121 Z2955 121),(R Z7463 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z901,(R Z4790 u76 76),Z901,Z901⟩,⟨(R u65 Z1704 65),Z5330,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u104 104),Z6041,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3568,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1019 u116 116),(R (R Z4908 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1903,Z5467,Z1903,Z1903⟩,⟨Z2670,(R Z6941 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R Z544 u76 76),Z3762,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u71 Z1163 71),Z5036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z5611 u32 32) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2852,Z7242,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z707 7),Z4246,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1398 28),Z5204,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2267 u36 36),Z5759,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u57 Z3032 57),Z7497,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3384,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z917,(R (R Z4818 u76 76) u109 109),Z917,Z917⟩,⟨(R u100 Z1750 100),Z5368,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2548 121),Z6733,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3612,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1062,Z4935,Z1062,Z1062⟩,⟨Z1945,(R (R Z5512 u32 32) u96 96),Z1945,Z1945⟩,⟨Z2738,(R (R Z7029 u104 104) u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u28 Z563 28),Z3803,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1209,(R (R Z5075 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2175,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2175,Z2175⟩,⟨Z2878,(R (R Z7285 u104 104) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4457 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1464,(R (R Z5237 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2318,Z5780,Z2318,Z2318⟩,⟨(R Z3092 u64 64),(R (R Z7680 u104 104) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 Z3206 126),Z7807,(R u1 Z17 1)⟩,⟨Z811,(R Z4740 u76 76),Z811,Z811⟩,⟨(R u126 Z1544 126),Z5274,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2396 u109 109),(R Z5823 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨Z292,Z3458,Z292,Z292⟩,⟨Z969,(R Z4862 u76 76),Z969,Z969⟩,⟨(R u100 Z1794 100),Z5401,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2612 u116 116),Z6884,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z461,Z3690,Z461,Z461⟩,⟨Z1103,Z4977,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5555,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2783 62),Z7127,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z652,Z3858,Z652,Z652⟩,⟨(R u28 Z1299 28),Z5141,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2220,Z5712,Z2220,Z2220⟩,⟨(R u57 Z2939 57),(R Z7393 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R Z3263 u125 125) 127),(R (R Z7848 u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z879,(R Z4768 u76 76),Z879,Z879⟩,⟨Z1659,Z5303,Z1659,Z1659⟩,⟨Z2454,Z5854,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z316 7),Z3521,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z985 28),(R Z4886 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1871,(R (R Z5436 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2656,Z6906,Z2656,Z2656⟩⟩,⟨⟨Z503,Z3733,Z503,Z503⟩,⟨(R u7 Z1132 7),Z5009,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u36 36),(R (R Z5598 u32 32) u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2821,Z7191,Z2821,Z2821⟩⟩,⟨⟨Z685,(R Z3979 u76 76),Z685,Z685⟩,⟨Z1358,Z5180,Z1358,Z1358⟩,⟨Z2241,Z5739,Z2241,Z2241⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7469 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,(R Z4795 u76 76),Z905,Z905⟩,⟨Z1729,(R (R Z5341 u32 32) u96 96),Z1729,Z1729⟩,⟨(R Z2505 u104 104),Z6155,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u7 Z338 7),Z3585,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1023,Z4915,Z1023,Z1023⟩,⟨(R (R Z1921 u69 69) u109 109),Z5479,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2677,(R Z6957 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z550,Z3776,Z550,Z550⟩,⟨(R u71 Z1171 71),Z5042,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R (R Z5615 u32 32) u96 96),Z2136,Z2136⟩,⟨(R u127 Z2856 127),(R Z7246 u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4318 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1408 28),Z5216,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2273 100),(R Z5764 u109 109),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3046 121),Z7518,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3390,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z938,(R (R (R Z4828 u32 32) u76 76) u96 96),Z938,Z938⟩,⟨(R u100 Z1754 100),(R Z5374 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2560,(R Z6762 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z392 1),Z3633,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1072 u69 69),Z4945,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1955,(R (R Z5516 u32 32) u96 96),Z1955,Z1955⟩,⟨Z2744,Z7049,Z2744,Z2744⟩⟩,⟨⟨Z599,Z3818,Z599,Z599⟩,⟨Z1221,Z5085,Z1221,Z1221⟩,⟨Z2187,(R (R Z5634 u32 32) u96 96),Z2187,Z2187⟩,⟨Z2890,(R Z7290 u116 116),Z2890,Z2890⟩⟩,⟨⟨Z754,(R (R Z4463 u32 32) u96 96),Z754,Z754⟩,⟨Z1475,(R (R Z5241 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u62 Z2351 62),Z5786,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3121 u92 92) u116 116),Z7712,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 (R Z3210 u125 125) 126),(R Z7818 u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4745 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨Z2405,(R Z5828 u109 109),Z2405,Z2405⟩⟩,⟨⟨(R Z296 u69 69),Z3472,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z973,(R Z4866 u76 76),Z973,Z973⟩,⟨Z1805,Z5406,Z1805,Z1805⟩,⟨Z2620,Z6888,Z2620,Z2620⟩⟩,⟨⟨Z483,Z3696,Z483,Z483⟩,⟨Z1108,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5563 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2790 62),(R Z7158 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z656,Z3862,Z656,Z656⟩,⟨Z1331,(R Z5149 u109 109),Z1331,Z1331⟩,⟨Z2225,Z5718,Z2225,Z2225⟩,⟨(R u57 Z2943 57),Z7430,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z3301 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R (R Z4776 u76 76) u109 109),Z887,Z887⟩,⟨(R u65 Z1689 65),Z5308,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2465,Z5860,Z2465,Z2465⟩⟩,⟨⟨(R u71 Z321 71),Z3545,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z989,(R Z4892 u76 76),Z989,Z989⟩,⟨Z1885,(R (R Z5440 u32 32) u96 96),Z1885,Z1885⟩,⟨(R Z2660 u116 116),(R Z6915 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z518,Z3739,Z518,Z518⟩,⟨(R u7 Z1141 7),Z5015,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R (R Z5602 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2831,Z7199,Z2831,Z2831⟩⟩,⟨⟨Z696,(R (R (R Z3999 u32 32) u76 76) u96 96),Z696,Z696⟩,⟨Z1386,Z5188,Z1386,Z1386⟩,⟨Z2246,Z5744,Z2246,Z2246⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7475,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3355,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R Z4802 u76 76),Z909,Z909⟩,⟨(R Z1735 u36 36),(R (R Z5345 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2512 57),Z6477,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3593,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,(R (R Z4924 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1925,Z5494,Z1925,Z1925⟩,⟨(R Z2687 u36 36),(R Z6987 u104 104),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u28 Z554 28),Z3784,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1182,Z5049,Z1182,Z1182⟩,⟨Z2159,(R (R Z5620 u32 32) u96 96),Z2159,Z2159⟩,⟨(R u127 Z2860 127),Z7266,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4430 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5222 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2280,Z5769,Z2280,Z2280⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7601,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3425,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R (R (R Z4832 u32 32) u76 76) u96 96),Z943,Z943⟩,⟨Z1758,Z5379,Z1758,Z1758⟩,⟨Z2581,Z6793,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z418 65),Z3645,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1076,(R (R Z4953 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1971 u104 104),Z5532,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2761,Z7075,Z2761,Z2761⟩⟩,⟨⟨Z620,Z3824,Z620,Z620⟩,⟨(R Z1230 u96 96),Z5113,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2196,(R (R Z5639 u32 32) u96 96),Z2196,Z2196⟩,⟨(R Z2902 u64 64),(R Z7302 u104 104),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z771,Z4614,Z771,Z771⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5245 u32 32) u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u62 Z2360 62),Z5800,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7717,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u62 Z3194 62) u64 64),Z7727,(R u1 Z6 1)⟩,⟨(R Z783 u32 32),Z4698,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u62 Z1510 62),Z5264,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2368 62),Z5812,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z270,Z3443,Z270,Z270⟩,⟨Z952,(R Z4850 u76 76),Z952,Z952⟩,⟨(R Z1787 u36 36),(R Z5391 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2593,Z6807,Z2593,Z2593⟩⟩,⟨⟨(R Z436 u89 89),Z3663,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1082,Z4969,Z1082,Z1082⟩,⟨(R Z1976 u104 104),Z5542,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2770 u125 125),(R Z7080 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z631,Z3830,Z631,Z631⟩,⟨(R u57 Z1239 57),(R (R Z5120 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5645 u32 32) u96 96),Z2207,Z2207⟩,⟨(R Z2928 u104 104),(R Z7341 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3254 127),(R Z7826 u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z4753 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1591,Z5292,Z1591,Z1591⟩,⟨(R Z2427 u63 63),(R Z5835 u109 109),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z3498,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z978 28),(R Z4873 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z1859 100),Z5413,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2633,Z6894,Z2633,Z2633⟩⟩,⟨⟨(R Z488 u76 76),Z3713,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1123,(R (R Z4988 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z5574,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2807 126),(R Z7168 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z675,Z3874,Z675,Z675⟩,⟨Z1341,Z5159,Z1341,Z1341⟩,⟨Z2233,(R Z5729 u109 109),Z2233,Z2233⟩,⟨(R u121 Z2949 121),Z7440,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z895,(R Z4785 u76 76),Z895,Z895⟩,⟨(R u65 Z1700 65),Z5323,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2478 u64 64),Z6029,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3551,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1008,(R Z4901 u76 76),Z1008,Z1008⟩,⟨Z1897,Z5462,Z1897,Z1897⟩,⟨Z2665,(R Z6930 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R Z540 u76 76),Z3757,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u7 Z1149 7),(R Z5032 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),(R (R Z5608 u32 32) u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2849 u63 63),(R Z7236 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z703,Z4177,Z703,Z703⟩,⟨(R (R Z1391 u89 89) u92 92),Z5199,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2255,Z5754,Z2255,Z2255⟩,⟨(R u57 Z3020 57),(R Z7484 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3376,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z914,(R Z4811 u76 76),Z914,Z914⟩,⟨Z1744,(R (R Z5350 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6719,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3609,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1056,Z4932,Z1056,Z1056⟩,⟨Z1934,Z5504,Z1934,Z1934⟩,⟨Z2719,(R Z7020 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z559,Z3799,Z559,Z559⟩,⟨(R Z1206 u32 32),Z5067,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2166,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2166,Z2166⟩,⟨(R u127 Z2868 127),(R Z7276 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4450 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1458,Z5232,Z1458,Z1458⟩,⟨Z2310,Z5776,Z2310,Z2310⟩,⟨Z3071,(R Z7641 u116 116),Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 Z3203 126),(R Z7792 u116 116),(R u1 Z14 1)⟩,⟨(R (R Z807 u76 76) u96 96),Z4722,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u126 Z1533 126),Z5271,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2391 126),(R Z5819 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z289,Z3451,Z289,Z289⟩,⟨Z966,(R Z4859 u76 76),Z966,Z966⟩,⟨Z1791,(R Z5395 u109 109),Z1791,Z1791⟩,⟨(R Z2608 u116 116),Z6835,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z456,Z3675,Z456,Z456⟩,⟨Z1093,Z4974,Z1093,Z1093⟩,⟨(R u7 Z1986 7),Z5549,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2777 62),Z7122,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z3839,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u28 Z1290 28),(R (R Z5124 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2214,(R Z5709 u109 109),Z2214,Z2214⟩,⟨(R u57 Z2935 57),Z7382,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7835 u104 104) u116 116),(R u1 Z37 1)⟩,⟨Z871,(R Z4762 u76 76),Z871,Z871⟩,⟨(R u127 Z1597 127),Z5299,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2444 127),Z5845,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3505,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z982,(R Z4883 u76 76),Z982,Z982⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5433 u32 32) u96 96),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2651,Z6898,Z2651,Z2651⟩⟩,⟨⟨(R Z492 u76 76),Z3719,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1127,Z5005,Z1127,Z1127⟩,⟨Z2050,Z5581,Z2050,Z2050⟩,⟨(R u126 Z2815 126),Z7184,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z679,Z3878,Z679,Z679⟩,⟨(R u28 Z1349 28),Z5172,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2238,Z5734,Z2238,Z2238⟩,⟨(R u121 Z2956 121),Z7464,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z902,(R (R Z4791 u76 76) u109 109),Z902,Z902⟩,⟨Z1706,Z5334,Z1706,Z1706⟩,⟨(R Z2502 u104 104),Z6043,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z334,Z3570,Z334,Z334⟩,⟨(R (R Z1020 u92 92) u116 116),Z4910,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1909,Z5468,Z1909,Z1909⟩,⟨Z2671,Z6942,Z2671,Z2671⟩⟩,⟨⟨Z545,Z3763,Z545,Z545⟩,⟨(R u71 Z1165 71),Z5038,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),(R (R Z5612 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z2853 127),(R Z7243 u104 104),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4261 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1402 28),Z5205,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2269,(R Z5761 u109 109),Z2269,Z2269⟩,⟨(R u57 Z3033 57),(R Z7499 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3385,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z924,(R Z4822 u76 76),Z924,Z924⟩,⟨(R u100 Z1751 100),Z5369,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2550 121),Z6744,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z386 u104 104),Z3613,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1064,(R (R Z4939 u32 32) u96 96),Z1064,Z1064⟩,⟨Z1948,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1948,Z1948⟩,⟨Z2740,(R Z7032 u116 116),Z2740,Z2740⟩⟩,⟨⟨Z564,Z3805,Z564,Z564⟩,⟨Z1212,Z5082,Z1212,Z1212⟩,⟨Z2183,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2183,Z2183⟩,⟨Z2884,(R Z7286 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4458 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1469,(R (R Z5238 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2319,Z5781,Z2319,Z2319⟩,⟨(R Z3118 u116 116),(R Z7683 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3207 126),(R Z7809 u104 104),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4741 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1545 126),Z5275,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2401,(R Z5824 u109 109),Z2401,Z2401⟩⟩,⟨⟨Z293,Z3469,Z293,Z293⟩,⟨Z970,(R Z4863 u76 76),Z970,Z970⟩,⟨(R u100 Z1796 100),Z5403,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2613,Z6885,Z2613,Z2613⟩⟩,⟨⟨Z472,Z3691,Z472,Z472⟩,⟨Z1105,(R (R Z4980 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5559 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2786 62),(R Z7143 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z653,Z3859,Z653,Z653⟩,⟨(R u28 Z1300 28),Z5145,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2222,Z5713,Z2222,Z2222⟩,⟨(R u57 Z2940 57),Z7407,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R u126 Z3291 126) 127),(R Z7849 u116 116),(R u1 Z41 1)⟩,⟨Z881,(R (R (R Z4771 u32 32) u76 76) u96 96),Z881,Z881⟩,⟨(R u1 Z1663 1),Z5304,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z5855,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z317 7),Z3524,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z986,(R Z4887 u76 76),Z986,Z986⟩,⟨Z1874,(R (R Z5437 u32 32) u96 96),Z1874,Z1874⟩,⟨Z2657,Z6909,Z2657,Z2657⟩⟩,⟨⟨Z514,Z3735,Z514,Z514⟩,⟨(R u7 Z1135 7),Z5010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u36 36),(R (R Z5599 u32 32) u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2825,Z7195,Z2825,Z2825⟩⟩,⟨⟨Z689,(R Z3990 u76 76),Z689,Z689⟩,⟨Z1359,Z5181,Z1359,Z1359⟩,⟨Z2242,Z5740,Z2242,Z2242⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7472 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3351,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z906,(R Z4796 u76 76),Z906,Z906⟩,⟨Z1730,(R (R Z5342 u32 32) u96 96),Z1730,Z1730⟩,⟨(R Z2506 u104 104),Z6209,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u7 Z339 7),Z3586,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1032,Z4918,Z1032,Z1032⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5481 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2679,Z6978,Z2679,Z2679⟩⟩,⟨⟨Z551,Z3778,Z551,Z551⟩,⟨(R u71 Z1172 71),Z5044,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2151,Z2151⟩,⟨Z2857,Z7247,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4319 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1409 28),Z5218,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2274,(R Z5765 u109 109),Z2274,Z2274⟩,⟨(R u121 Z3047 121),(R Z7520 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3413,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z940,(R (R (R Z4829 u32 32) u76 76) u96 96),Z940,Z940⟩,⟨Z1755,Z5376,Z1755,Z1755⟩,⟨Z2564,Z6780,Z2564,Z2564⟩⟩,⟨⟨(R u1 Z398 1),Z3635,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1073 u69 69),Z4946,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1956,(R (R Z5517 u32 32) u96 96),Z1956,Z1956⟩,⟨Z2752,(R Z7051 u116 116),Z2752,Z2752⟩⟩,⟨⟨Z602,Z3821,Z602,Z602⟩,⟨Z1224,(R (R Z5089 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2188,(R (R Z5635 u32 32) u96 96),Z2188,Z2188⟩,⟨Z2897,(R Z7292 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z758,Z4541,Z758,Z758⟩,⟨Z1487,(R (R Z5242 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u62 Z2354 62),(R Z5794 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7713 u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3242 127),Z7819,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4746 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1574 u32 32),(R Z5286 u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2406,(R Z5829 u109 109),Z2406,Z2406⟩⟩,⟨⟨(R Z297 u69 69),Z3473,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z974,(R Z4869 u76 76),Z974,Z974⟩,⟨Z1817,Z5408,Z1817,Z1817⟩,⟨Z2621,Z6889,Z2621,Z2621⟩⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,⟨Z1109,(R (R Z4984 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R Z5564 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2792 62),(R Z7163 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z657,Z3863,Z657,Z657⟩,⟨(R (R Z1336 u89 89) u92 92),Z5150,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨Z2226,(R Z5725 u109 109),Z2226,Z2226⟩,⟨(R u57 Z2945 57),(R Z7432 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z3302 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z888,(R Z4777 u76 76),Z888,Z888⟩,⟨(R u65 Z1692 65),Z5310,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2469,Z5863,Z2469,Z2469⟩⟩,⟨⟨(R u71 Z322 71),Z3546,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z990 28),(R Z4895 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1888,(R (R Z5441 u32 32) u96 96),Z1888,Z1888⟩,⟨(R Z2661 u116 116),Z6921,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z519,Z3750,Z519,Z519⟩,⟨(R u7 Z1143 7),Z5016,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R Z5603 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2832,(R Z7200 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z699,(R Z4021 u76 76),Z699,Z699⟩,⟨Z1387,Z5190,Z1387,Z1387⟩,⟨Z2248,Z5745,Z2248,Z2248⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7478,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3357,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z4803 u76 76),Z910,Z910⟩,⟨(R u100 Z1739 100),(R (R Z5346 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2518 57),Z6517,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3594,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,Z4926,Z1046,Z1046⟩,⟨Z1927,Z5495,Z1927,Z1927⟩,⟨(R Z2689 u36 36),Z6988,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z555,Z3787,Z555,Z555⟩,⟨Z1195,Z5051,Z1195,Z1195⟩,⟨Z2161,(R (R Z5621 u32 32) u96 96),Z2161,Z2161⟩,⟨(R u127 Z2862 127),(R Z7267 u104 104),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4431 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5225,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u100 Z2282 100),Z5770,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7628 u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨Z247,Z3427,Z247,Z247⟩,⟨Z945,(R (R (R Z4833 u32 32) u76 76) u96 96),Z945,Z945⟩,⟨Z1763,Z5380,Z1763,Z1763⟩,⟨Z2582,Z6794,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),Z3647,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1077,Z4955,Z1077,Z1077⟩,⟨(R Z1972 u104 104),(R Z5534 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2764,Z7076,Z2764,Z2764⟩⟩,⟨⟨Z621,Z3825,Z621,Z621⟩,⟨Z1231,(R (R Z5116 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2198,(R (R Z5640 u32 32) u96 96),Z2198,Z2198⟩,⟨(R Z2904 u64 64),Z7303,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z773,(R Z4637 u109 109),Z773,Z773⟩,⟨(R (R Z1499 u89 89) u125 125),Z5258,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u62 Z2362 62),Z5803,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 Z3182 62),(R Z7718 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z3200 126),(R Z7728 u116 116),(R u1 Z7 1)⟩,⟨Z788,Z4702,Z788,Z788⟩,⟨(R u62 Z1518 62),Z5265,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2386 126),Z5814,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z286,Z3445,Z286,Z286⟩,⟨Z958,(R (R Z4851 u76 76) u109 109),Z958,Z958⟩,⟨(R Z1788 u36 36),(R Z5392 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2596,Z6814,Z2596,Z2596⟩⟩,⟨⟨Z440,Z3670,Z440,Z440⟩,⟨Z1084,(R Z4971 u109 109),Z1084,Z1084⟩,⟨Z1977,(R Z5543 u109 109),Z1977,Z1977⟩,⟨(R Z2771 u125 125),Z7091,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z637,Z3833,Z637,Z637⟩,⟨(R u57 Z1242 57),(R (R Z5121 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,(R (R Z5647 u32 32) u96 96),Z2209,Z2209⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7348 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u127 Z3255 127),(R Z7828 u116 116),(R u65 Z33 65)⟩,⟨(R Z859 u89 89),(R (R (R Z4755 u32 32) u76 76) u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u127 Z1592 127),Z5294,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2433 127),Z5840,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3500,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z979 28),(R Z4874 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5415,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2634,Z6895,Z2634,Z2634⟩⟩,⟨⟨(R Z489 u76 76),Z3715,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1124,(R (R Z4989 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u71 Z2023 71),Z5575,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2809 126),(R Z7170 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z676,Z3875,Z676,Z676⟩,⟨(R u28 Z1344 28),Z5163,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2235,(R Z5730 u109 109),Z2235,Z2235⟩,⟨(R u121 Z2951 121),(R Z7442 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R (R (R Z4786 u32 32) u76 76) u96 96),Z897,Z897⟩,⟨(R u65 Z1701 65),Z5324,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2480 u64 64),Z6030,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3563,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1017 u92 92),Z4904,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1898,(R Z5465 u109 109),Z1898,Z1898⟩,⟨Z2667,Z6935,Z2667,Z2667⟩⟩,⟨⟨(R Z541 u76 76),Z3758,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u71 Z1158 71),(R Z5033 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2850 u63 63),Z7240,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z704,Z4179,Z704,Z704⟩,⟨(R Z1393 u89 89),(R Z5200 u109 109),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2258,Z5756,Z2258,Z2258⟩,⟨(R u57 Z3021 57),(R Z7488 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3380,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z915,(R (R (R Z4813 u32 32) u76 76) u96 96),Z915,Z915⟩,⟨Z1746,(R Z5365 u109 109),Z1746,Z1746⟩,⟨(R u121 Z2544 121),Z6720,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3610,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1058,Z4933,Z1058,Z1058⟩,⟨Z1936,(R (R Z5510 u32 32) u96 96),Z1936,Z1936⟩,⟨Z2729,Z7021,Z2729,Z2729⟩⟩,⟨⟨(R u28 Z560 28),Z3800,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1207 u32 32),Z5070,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2169,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2169,Z2169⟩,⟨(R u127 Z2869 127),(R Z7281 u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4451 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1459,Z5233,Z1459,Z1459⟩,⟨Z2313,Z5777,Z2313,Z2313⟩,⟨(R u28 Z3081 28),(R Z7671 u116 116),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3204 126),(R Z7798 u104 104),(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z4734 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u126 Z1535 126),Z5272,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2393 126),(R Z5820 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z290,Z3454,Z290,Z290⟩,⟨Z967,(R (R Z4860 u76 76) u109 109),Z967,Z967⟩,⟨(R u100 Z1792 100),Z5397,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2610 u116 116),(R Z6837 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z458,Z3677,Z458,Z458⟩,⟨Z1098,Z4975,Z1098,Z1098⟩,⟨(R u7 Z1987 7),(R Z5551 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2780 62),Z7124,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z3840,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u28 Z1291 28),(R (R Z5125 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2217,Z5710,Z2217,Z2217⟩,⟨(R u57 Z2936 57),Z7387,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R Z3260 u125 125) 127),(R Z7838 u116 116),(R u1 Z38 1)⟩,⟨Z873,(R Z4765 u76 76),Z873,Z873⟩,⟨(R u127 Z1598 127),Z5300,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2446 127),Z5848,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z314 7),Z3506,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z983,(R Z4884 u76 76),Z983,Z983⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5434 u32 32) u96 96),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2652,(R Z6899 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z493,Z3722,Z493,Z493⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨(R Z2052 u36 36),Z5582,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2816 126),(R Z7186 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z680,Z3879,Z680,Z680⟩,⟨Z1352,Z5176,Z1352,Z1352⟩,⟨Z2239,Z5735,Z2239,Z2239⟩,⟨(R u121 Z2961 121),Z7465,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨Z87,Z3328,Z87,Z87⟩,⟨Z903,(R Z4792 u76 76),Z903,Z903⟩,⟨Z1712,Z5336,Z1712,Z1712⟩,⟨Z2503,Z6071,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z336 7),Z3581,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4911,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R Z1919 u69 69) u109 109),Z5471,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2673,(R Z6944 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z547,Z3764,Z547,Z547⟩,⟨(R u71 Z1167 71),Z5039,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R (R Z5613 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2854,Z7244,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4262 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1403 28),Z5206,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u100 Z2270 100),(R Z5762 u109 109),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z3034 57),Z7508,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3386,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z926,(R Z4824 u76 76),Z926,Z926⟩,⟨(R u100 Z1752 100),Z5370,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2551 121),Z6749,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z387,Z3620,Z387,Z387⟩,⟨Z1067,Z4942,Z1067,Z1067⟩,⟨Z1949,(R (R Z5514 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2741,Z7038,Z2741,Z2741⟩⟩,⟨⟨(R u28 Z565 28),Z3806,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1215,Z5083,Z1215,Z1215⟩,⟨Z2185,(R (R Z5632 u32 32) u96 96),Z2185,Z2185⟩,⟨Z2885,(R Z7288 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4461 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1470,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1470,Z1470⟩,⟨Z2320,Z5783,Z2320,Z2320⟩,⟨(R (R Z3119 u92 92) u116 116),Z7705,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3208 126),(R Z7811 u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4742 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 Z1546 126),Z5278,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2402,(R Z5825 u109 109),Z2402,Z2402⟩⟩,⟨⟨(R Z294 u69 69),Z3470,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z971,(R Z4864 u76 76),Z971,Z971⟩,⟨(R u100 Z1797 100),Z5404,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2616,Z6886,Z2616,Z2616⟩⟩,⟨⟨Z473,Z3692,Z473,Z473⟩,⟨Z1106,(R (R Z4981 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u7 Z1995 7),(R Z5560 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2787 62),Z7152,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z654,Z3860,Z654,Z654⟩,⟨(R u28 Z1302 28),Z5146,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2223,Z5714,Z2223,Z2223⟩,⟨(R u57 Z2941 57),Z7412,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u126 Z3292 126) 127),(R Z7851 u116 116),(R u1 Z42 1)⟩,⟨Z882,(R Z4774 u76 76),Z882,Z882⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z5857,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z319 71),Z3531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z987 28),(R Z4890 u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1877,(R (R Z5438 u32 32) u96 96),Z1877,Z1877⟩,⟨Z2658,Z6911,Z2658,Z2658⟩⟩,⟨⟨Z515,Z3737,Z515,Z515⟩,⟨(R u7 Z1137 7),(R Z5013 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2083,Z2083⟩,⟨Z2826,(R Z7197 u104 104),Z2826,Z2826⟩⟩,⟨⟨Z692,(R (R (R Z3997 u32 32) u76 76) u96 96),Z692,Z692⟩,⟨Z1384,Z5184,Z1384,Z1384⟩,⟨Z2243,Z5741,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7473,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3352,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,(R Z4797 u76 76),Z907,Z907⟩,⟨Z1731,(R (R Z5343 u32 32) u96 96),Z1731,Z1731⟩,⟨Z2507,(R Z6341 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z340 7),Z3589,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1038,Z4919,Z1038,Z1038⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z5486 u109 109),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2681,(R Z6980 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u28 Z552 28),Z3780,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u71 Z1174 71),Z5045,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2154,(R (R Z5618 u32 32) u96 96),Z2154,Z2154⟩,⟨Z2858,Z7261,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z720 7),Z4359,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1410 28),Z5219,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2276 100),(R Z5766 u109 109),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3048 121),Z7584,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3422,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z941,(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),Z941,Z941⟩,⟨Z1756,Z5377,Z1756,Z1756⟩,⟨Z2576,Z6782,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z401 1),Z3642,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1074 u69 69),Z4947,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1957,(R (R Z5518 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2757,Z7061,Z2757,Z2757⟩⟩,⟨⟨Z605,Z3822,Z605,Z605⟩,⟨Z1227,(R (R Z5102 u32 32) u96 96),Z1227,Z1227⟩,⟨Z2189,(R (R Z5636 u32 32) u96 96),Z2189,Z2189⟩,⟨(R Z2899 u64 64),Z7296,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z762,Z4542,Z762,Z762⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5243 u32 32) u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u62 Z2356 62),Z5796,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7714,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3244 127),(R Z7821 u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4747 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z5288 u109 109),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2423,(R Z5830 u109 109),Z2423,Z2423⟩⟩,⟨⟨(R Z298 u69 69),Z3475,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z975 28),(R Z4870 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1846 100),Z5409,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2623,Z6890,Z2623,Z2623⟩⟩,⟨⟨Z485,Z3708,Z485,Z485⟩,⟨Z1114,(R (R Z4985 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5568,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2800 126),(R Z7164 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z658,Z3866,Z658,Z658⟩,⟨(R (R Z1337 u89 89) u92 92),Z5151,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2228,(R Z5726 u109 109),Z2228,Z2228⟩,⟨(R u57 Z2946 57),Z7436,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 Z3304 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z891,(R Z4778 u76 76),Z891,Z891⟩,⟨(R u65 Z1694 65),(R (R Z5314 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z5864,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z327 71),Z3547,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z997,(R Z4896 u76 76),Z997,Z997⟩,⟨Z1893,Z5454,Z1893,Z1893⟩,⟨(R Z2662 u116 116),Z6925,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z531,Z3754,Z531,Z531⟩,⟨(R u7 Z1145 7),Z5017,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),(R (R Z5604 u32 32) u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2846 u63 63),Z7201,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z700,(R Z4023 u76 76),Z700,Z700⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5195 u32 32) u96 96),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2249,Z5747,Z2249,Z2249⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7479 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3359,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,(R Z4806 u76 76),Z911,Z911⟩,⟨(R u100 Z1740 100),(R (R Z5347 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2535 121),(R Z6695 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3595,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1049,Z4927,Z1049,Z1049⟩,⟨Z1928,Z5496,Z1928,Z1928⟩,⟨(R Z2690 u36 36),(R Z6990 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u28 Z556 28),Z3789,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1203 u32 32),Z5054,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2162,(R (R Z5622 u32 32) u96 96),Z2162,Z2162⟩,⟨Z2864,(R Z7270 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1447,Z5229,Z1447,Z1447⟩,⟨(R u100 Z2285 100),Z5771,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u121 Z3058 121),(R Z7632 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨Z267,Z3428,Z267,Z267⟩,⟨Z947,(R (R (R Z4834 u32 32) u76 76) u96 96),Z947,Z947⟩,⟨Z1765,Z5384,Z1765,Z1765⟩,⟨Z2585,Z6795,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z424 65),Z3649,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1078,Z4959,Z1078,Z1078⟩,⟨(R Z1973 u104 104),Z5535,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2766 u125 125),(R Z7077 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z625,Z3827,Z625,Z625⟩,⟨(R Z1232 u96 96),(R (R Z5117 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2200,(R (R Z5641 u32 32) u96 96),Z2200,Z2200⟩,⟨(R (R Z2925 u104 104) u116 116),Z7304,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z776,(R Z4638 u109 109),Z776,Z776⟩,⟨Z1500,(R Z5260 u109 109),Z1500,Z1500⟩,⟨(R u62 Z2364 62),Z5804,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3191 62),Z7719,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42487 ok42487)
