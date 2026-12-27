import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s15676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125352379449416) (lf 90117) (lf 90117)) (lf 11216124835161333678096) (lf 15638249700) (lf 128652189565034)) (node (node (lf 1400971) (lf 7305793433487435923464) (lf 1400971) (lf 1400971)) (lf 11511308769138242404404) (lf 2023615) (lf 737352)) (node (node (lf 99516339626117) (lf 6493992588950267789338) (lf 99516339626117) (lf 99516339626117)) (lf 125358017388738) (lf 3440955) (lf 864790090273521716)) (node (lf 810742502000967812) (lf 190221619118106) (lf 3449251) (lf 102262635135034))) (node (node (node (lf 1335431) (lf 8053801044) (lf 1335431) (lf 1335431)) (lf 12550840499) (lf 1974501) (lf 864776898415689756)) (node (node (lf 7527046286980775231620) (lf 7231790286609372577804) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 104466155454634) (lf 3293449) (lf 983126)) (node (node (lf 50031738724379) (lf 7231871364596804927524) (lf 50031738724379) (lf 50031738724379)) (lf 7047028807) (lf 3244363) (lf 1080962874132316212)) (node (lf 58827831877675) (lf 57731139018789) (lf 12080734260) (lf 918839882737614912))) (node (node (node (lf 4630618117) (lf 1080992561483350122) (lf 4630618117) (lf 4630618117)) (lf 101167217918116) (lf 925807) (lf 11543707692)) (node (node (lf 2214731785) (lf 765688905285763084) (lf 2214731785) (lf 2214731785)) (lf 12819292335) (lf 3178785) (lf 819749698234925100)) (node (node (lf 2214846491) (lf 8560172060188781084734) (lf 2214846491) (lf 2214846491)) (lf 1679437) (lf 3391835) (lf 8486367065097252634678)) (node (lf 1351106279510458404) (lf 61029942616135) (lf 15436144742) (lf 1026926274868363328))) (node (node (node (lf 1122439) (lf 7231799291609604079624) (lf 1122439) (lf 1122439)) (lf 105015642841239) (lf 1859795) (lf 131953610063926)) (node (node (lf 14161191059) (lf 8560181044298291658772) (lf 14161191059) (lf 14161191059)) (lf 13624713411) (lf 3440941) (lf 94566053740588)) (node (lf 12013838499) (lf 1513271052682723344) (lf 3457387) (lf 100063611928630)) (node (lf 4228243499) (lf 1108012517094375590) (lf 112159514902604) (lf 1053954470104891464)))) (node (node (node (node (lf 155659) (lf 1080992560946430024) (lf 155659) (lf 155659)) (lf 132504104607917) (lf 61030076604459) (lf 10469965852)) (node (node (lf 80999653353768227677749252) (lf 8560181037701221892104) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12953526455) (lf 925761) (lf 16107044936)) (node (node (lf 10256777031044682629126) (lf 6789167515727921758234) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1026932878448541828) (lf 3162431) (lf 8633941016587685855284)) (node (lf 8412526040113556504708) (lf 7181475939) (lf 3219847) (lf 8634103149472806371386))) (node (node (node (lf 1597579) (lf 131949449314388) (lf 1597579) (lf 1597579)) (lf 12282388643) (lf 1876141) (lf 85769960718364)) (node (node (lf 385035) (lf 666609718046916620) (lf 385035) (lf 385035)) (lf 1564735) (lf 3244301) (lf 131956697071716)) (node (node (lf 837755303000948874) (lf 7231952429390097743908) (lf 837755303000948874) (lf 837755303000948874)) (lf 4899512329) (lf 3244369) (lf 98964100300852)) (node (lf 102815948431523) (lf 1603338648727093284) (lf 12483387450) (lf 8855355995265201438784))) (node (node (node (lf 11074084997) (lf 6124949611188743929864) (lf 11074084997) (lf 11074084997)) (lf 1499191) (lf 16175145137) (lf 112162266251316)) (node (node (lf 270353) (lf 6272631652368769122316) (lf 270353) (lf 270353)) (lf 35738356228129) (lf 3195173) (lf 864785692227010604)) (node (node (lf 4228112407) (lf 8560199086184591867974) (lf 4228112407) (lf 4228112407)) (lf 1495237412451287052) (lf 3318163) (lf 918834384642572342)) (node (lf 97318390292621) (lf 108203214782563847118798918) (lf 16107233392) (lf 8855464081656258527296))) (node (node (node (lf 1188959098322862084) (lf 747672307484590088) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7010591510958326464662) (lf 2023543) (lf 12483231802)) (node (node (lf 12013756563) (lf 891795194289324054) (lf 12013756563) (lf 12013756563)) (lf 14161600707) (lf 3375413) (lf 8855491092258906521644)) (node (lf 15235080355) (lf 6107619411) (lf 3309935) (lf 1080963974181027894)) (node (lf 7449600047) (lf 57731273498697) (lf 126452897726550) (lf 6040485960)))) (node (node (node (node (lf 548899) (lf 112158239785036) (lf 548899) (lf 548899)) (lf 1080961229026328720) (lf 1630361895557480490) (lf 7084360458003596869660)) (node (node (lf 95118293082253) (lf 5682263784414951669772) (lf 95118293082253) (lf 95118293082253)) (lf 34638576050203) (lf 3285391) (lf 131955086458956)) (node (node (lf 1237129) (lf 891803990382395424) (lf 1237129) (lf 1237129)) (lf 56630687899719) (lf 3547567) (lf 1080962874132201524)) (node (lf 10847144912192639614982) (lf 15369789603) (lf 10470121500) (lf 918839882200711232))) (node (node (node (lf 7158066364012550996100) (lf 126451891093590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 6863008549520194945170) (lf 62129856929871) (lf 1026906485001322524)) (node (node (lf 1187975) (lf 6051225687487578062860) (lf 1187975) (lf 1187975)) (lf 11732417495893935570974) (lf 3293455) (lf 131957099724906)) (node (node (lf 18143888236557) (lf 8560172046994641551398) (lf 18143888236557) (lf 18143888236557)) (lf 50033081294923) (lf 3424597) (lf 1080962874669400116)) (node (lf 8633859947400709554314) (lf 125909316706469) (lf 1105992) (lf 1026926274868314176))) (node (node (node (lf 11074183301) (lf 5534689829625983565832) (lf 11074183301) (lf 11074183301)) (lf 30239992635415) (lf 974899) (lf 128654940913716)) (node (node (lf 11879456905) (lf 7305793435686459179020) (lf 11879456905) (lf 11879456905)) (lf 106115691389105) (lf 3260711) (lf 864785694508711980)) (node (lf 1297071879269629968) (lf 647239) (lf 3424613) (lf 8855355989767643299894)) (node (lf 11879686285) (lf 128108608413863) (lf 1138808) (lf 8855491103254022799424))) (node (node (node (lf 1188989885118226438) (lf 7231871349203642138632) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 9076653869361651826838) (lf 7986798679) (lf 12885606464)) (node (node (lf 46732801187861) (lf 7305703369191469744150) (lf 46732801187861) (lf 46732801187861)) (lf 1613893) (lf 3506485) (lf 8412535051706494795828)) (node (lf 1351717) (lf 1531270608053633044) (lf 3391859) (lf 102260353335354)) (node (lf 11745452199) (lf 66528037642341) (lf 131950724382810) (lf 8053751880)))) (node (node (node (node (lf 1204357) (lf 1053954471044661324) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 1974507) (lf 837755300651417628)) (node (node (lf 112711552966797) (lf 6272559594774731063308) (lf 112711552966797) (lf 112711552966797)) (lf 1414162721943142426) (lf 3178761) (lf 983124)) (node (node (lf 1515669) (lf 891817184522125344) (lf 1515669) (lf 1515669)) (lf 15436669062) (lf 3293511) (lf 918833288083767348)) (node (lf 1035927981061849222) (lf 15772442819) (lf 1080949681804935196) (lf 1026926274868215872))) (node (node (node (lf 2483101701) (lf 128650914381914) (lf 2483101701) (lf 2483101701)) (lf 1387137825643986964) (lf 13503521126143398363182) (lf 105564659515436)) (node (node (lf 95667176423558) (lf 6789095450437302304780) (lf 95667176423558) (lf 95667176423558)) (lf 12953575607) (lf 3227927) (lf 810742498980167724)) (node (node (lf 86322065875085) (lf 8560181056392919564330) (lf 86322065875085) (lf 86322065875085)) (lf 112163810721930) (lf 3359063) (lf 864791189650931766)) (node (lf 1417261) (lf 15369543845) (lf 1106004) (lf 105559156768832))) (node (node (node (lf 73735) (lf 8559955857719852957704) (lf 73735) (lf 73735)) (lf 105015777091751) (lf 1666396739890462770) (lf 12214517814)) (node (node (lf 1812111379) (lf 765693303332274196) (lf 1812111379) (lf 1812111379)) (lf 4765294659) (lf 3195179) (lf 94566053642284)) (node (lf 2886000675) (lf 7449731143) (lf 3457383) (lf 1026920777310191670)) (node (lf 3288719403) (lf 1108013067185963174) (lf 1053942377691824182) (lf 112155958018120))) (node (node (node (lf 352267) (lf 7231916385199915925512) (lf 352267) (lf 352267)) (lf 66524279136309) (lf 2023607) (lf 131954281152576)) (node (node (lf 99516339626131) (lf 765696601867157530) (lf 99516339626131) (lf 99516339626131)) (lf 55530505183301) (lf 3277113) (lf 8412553066105004310580)) (node (lf 125906229436579) (lf 65426780905495) (lf 3539315) (lf 1053944574500208698)) (node (lf 62126769446957) (lf 13282196226605860044872) (lf 1080990361923141643) (lf 126450683035720))))) (node (node (node (node (node (lf 155653) (lf 1053968763756265544) (lf 155653) (lf 155653)) (lf 106114751783085) (lf 16108036326) (lf 131950456012912)) (node (node (lf 1663115) (lf 7453367386077380771848) (lf 1663115) (lf 1663115)) (lf 1405189058732695604) (lf 2015422) (lf 15301640264)) (node (node (lf 810733704834072708) (lf 738675008666370074) (lf 810733704834072708) (lf 810733704834072708)) (lf 112163408068740) (lf 3473723) (lf 864790090541957172)) (node (lf 1026919682631049378) (lf 1558295504352788506) (lf 3506553) (lf 1026922976333447226))) (node (node (node (lf 1597575) (lf 125352379449428) (lf 1597575) (lf 1597575)) (lf 12148170915) (lf 1974477) (lf 1080949679992668188)) (node (node (lf 253969) (lf 7305577262904345001996) (lf 253969) (lf 253969)) (lf 104466155454618) (lf 3326217) (lf 16107044954)) (node (node (lf 102814874558611) (lf 747687705479266340) (lf 102814874558611) (lf 102814874558611)) (lf 4899528713) (lf 3457357) (lf 98964100268084)) (node (lf 90067113590792198824411146) (lf 1603338648727339076) (lf 12214919222) (lf 918839883140268096))) (node (node (node (lf 4630683653) (lf 5460866824533992112136) (lf 4630683653) (lf 4630683653)) (lf 101167217918100) (lf 7584210993) (lf 100067638165556)) (node (node (lf 3288473609) (lf 828739301008474124) (lf 3288473609) (lf 3288473609)) (lf 864796144299327662) (lf 3211553) (lf 7084387488397454164012)) (node (node (lf 2214846487) (lf 8560181070686570725444) (lf 2214846487) (lf 2214846487)) (lf 5167996997) (lf 3440987) (lf 8633941017687197483062)) (node (lf 1351104630041640972) (lf 61029942616103) (lf 15436177510) (lf 1053947873035239488))) (node (node (node (lf 1237127) (lf 7305586267904576503816) (lf 1237127) (lf 1237127)) (lf 105015642742935) (lf 1859763) (lf 12214796342)) (node (node (lf 10403111059) (lf 6125012669280108625942) (lf 10403111059) (lf 10403111059)) (lf 14161584323) (lf 3457325) (lf 94566053756972)) (node (lf 15235063971) (lf 1728595) (lf 3162479) (lf 1026920778652483638)) (node (lf 7449468971) (lf 1908841) (lf 1080976070084001868) (lf 1080976068271767624)))) (node (node (node (node (lf 286731) (lf 128650914381896) (lf 286731) (lf 286731)) (lf 132504104607889) (lf 1630363545429098570) (lf 7084324429206577840156)) (node (node (lf 81000833945388945089052676) (lf 8560199052099731406856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12953526453) (lf 3187075) (lf 983112)) (node (node (lf 12282159251) (lf 7305793443383040573466) (lf 12282159251) (lf 12282159251)) (lf 125358017388676) (lf 3277119) (lf 8855301945472603127860)) (node (lf 1026919682631049348) (lf 7181492323) (lf 3416479) (lf 1026922977675739194))) (node (node (node (lf 1335443) (lf 131948912263254) (lf 1335443) (lf 1335443)) (lf 12282388627) (lf 1679533) (lf 85769960734748)) (node (node (lf 385055) (lf 5682272791614206427148) (lf 385055) (lf 385055)) (lf 35738356244535) (lf 3162383) (lf 15301804132)) (node (node (lf 102264984453258) (lf 7305739405685070168100) (lf 102264984453258) (lf 102264984453258)) (lf 57729259970569) (lf 3342673) (lf 1026919679140855860)) (node (lf 129205167038635) (lf 15638241507) (lf 12886007872) (lf 918839885153534016))) (node (node (node (lf 13221568645) (lf 7231754255613330292744) (lf 13221568645) (lf 13221568645)) (lf 34638441930791) (lf 16175136944) (lf 12080283700)) (node (node (lf 401425) (lf 738667312084975628) (lf 401425) (lf 401425)) (lf 35738356162593) (lf 3162407) (lf 864785692495446060)) (node (node (lf 10625612834976808796176) (lf 1044943972583931974) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 13758931085) (lf 3514795) (lf 100061195862070)) (node (lf 95119232770189) (lf 128108608643271) (lf 16107044875) (lf 1026926276210622528))) (node (node (node (lf 9740205138888510980100) (lf 882780298318970888) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653869361651925158) (lf 8121147495) (lf 12885491776)) (node (node (lf 14161240211) (lf 7231862349700968775702) (lf 14161240211) (lf 14161240211)) (lf 15235342531) (lf 3391797) (lf 1053936878858616876)) (node (lf 12013887651) (lf 14161559698) (lf 3342703) (lf 8855301948771138011194)) (node (lf 11879702699) (lf 66528037642343) (lf 9329115222) (lf 126450682986568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112158239801420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1080969475564880016) (lf 15772246187) (lf 8855256896282189807644)) (node (node (lf 112710479126669) (lf 666609712812425228) (lf 112710479126669) (lf 112710479126669)) (lf 32439015923739) (lf 3318163) (lf 13691191372)) (node (node (lf 1515671) (lf 891806189405683744) (lf 1515671) (lf 1515671)) (lf 98531217785703672605851654) (lf 3227973) (lf 98964100153396)) (node (lf 10847144912193109417990) (lf 15772475619) (lf 819740903416971292) (lf 105558754000960))) (node (node (node (lf 1089541) (lf 131949449314390) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 62129856929839) (lf 1035913684256079900)) (node (node (lf 1433745) (lf 6125012663782550487052) (lf 1433745) (lf 1433745)) (lf 11732417495893935505438) (lf 3326223) (lf 15704457322)) (node (node (lf 15944730714125) (lf 8560118005998136262698) (lf 15944730714125) (lf 15944730714125)) (lf 50032947060803) (lf 3473749) (lf 8855274924974350483510)) (node (lf 8633913991695816810634) (lf 15638241477) (lf 1138760) (lf 1053947873035190336))) (node (node (node (lf 13221666949) (lf 6124985639985762959368) (lf 13221666949) (lf 13221666949)) (lf 34638307581975) (lf 811091) (lf 131953475846196)) (node (node (lf 96766755176584) (lf 8560172032700990390284) (lf 96766755176584) (lf 96766755176584)) (lf 12953567416) (lf 3309863) (lf 918828887084433452)) (node (lf 1297071879269613584) (lf 909391) (lf 3457381) (lf 918834387595395126)) (node (lf 11611185293) (lf 127008828350631) (lf 94567329103916) (lf 1053947873974894656))) (node (node (node (lf 79174032212100) (lf 7305658325498614562824) (lf 79174032212100) (lf 79174032212100)) (lf 9076653868811560468630) (lf 7986798647) (lf 12885639232)) (node (node (lf 10182836931262867980292) (lf 7305739397988488773654) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 42336097181763) (lf 3522869) (lf 8855256909476329340980)) (node (lf 55528894341157) (lf 1531270608053633044) (lf 3424627) (lf 102260621770810)) (node (lf 12819226795) (lf 62129454227529) (lf 9329115226) (lf 6040502344)))) (node (node (node (node (lf 1335429) (lf 131948912230484) (lf 1335429) (lf 1335429)) (lf 3959857203) (lf 1925349) (lf 7527136358968959959068)) (node (node (lf 6346382602072256233604) (lf 6493920523659648335884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105015911276715) (lf 3211529) (lf 15301640278)) (node (node (lf 1515657) (lf 891820483057057824) (lf 1515657) (lf 1515657)) (lf 126457193447558) (lf 3342663) (lf 1080962874132299828)) (node (lf 1035927981531652230) (lf 15772442787) (lf 85771236081692) (lf 1053947873035092032))) (node (node (node (lf 4630585349) (lf 131949449314394) (lf 4630585349) (lf 4630585349)) (lf 1387139475112755220) (lf 13503516619794991923246) (lf 112161729380396)) (node (node (lf 1187857) (lf 7305604284502109274124) (lf 1187857) (lf 1187857)) (lf 12953575599) (lf 3277079) (lf 7084369473998944649260)) (node (node (lf 10537353364) (lf 8560172052492199690288) (lf 10537353364) (lf 10537353364)) (lf 1053954476615417994) (lf 3408215) (lf 864791189785149494)) (node (lf 26941055131685) (lf 1044961022799544484) (lf 1106006) (lf 1026926274868330560))) (node (node (node (lf 188423) (lf 666607519023661064) (lf 188423) (lf 188423)) (lf 101717107859607) (lf 2023651) (lf 125356540198966)) (node (node (lf 1812127763) (lf 828743699054985236) (lf 1812127763) (lf 1812127763)) (lf 5033730115) (lf 3244331) (lf 918828890037256236)) (node (lf 6644097059) (lf 7583932489) (lf 3228009) (lf 1080963973643943990)) (node (lf 3288719399) (lf 1044962122311188646) (lf 1080963975456096310) (lf 112156226453576))) (node (node (node (lf 614411) (lf 7231952413996934955016) (lf 614411) (lf 614411)) (lf 66524816023607) (lf 16577781943) (lf 12885884992)) (node (node (lf 10537312389) (lf 828746997589868570) (lf 10537312389) (lf 10537312389)) (lf 55531042054213) (lf 3309881) (lf 8855274923874838855732)) (node (lf 99517413499013) (lf 1540295949585891398) (lf 3252619) (lf 1080966172667084858)) (node (lf 62125695672337) (lf 131957033582820) (lf 126452897874022) (lf 131948912263240))))) (node (node (node (node (node (lf 286725) (lf 1080990361923141704) (lf 286725) (lf 286725)) (lf 132504104607919) (lf 16108036324) (lf 125354795368476)) (node (node (lf 1155085) (lf 8560172030501967134728) (lf 1155085) (lf 1155085)) (lf 106115288719541) (lf 991345) (lf 15435874376)) (node (node (lf 47832447049751) (lf 6272640667264605274138) (lf 47832447049751) (lf 47832447049751)) (lf 1026932878448541828) (lf 3506491) (lf 8412580087702768582708)) (node (lf 1026915284114751620) (lf 1859683) (lf 3539321) (lf 102262635151418))) (node (node (node (lf 1204363) (lf 1080992560946430036) (lf 1204363) (lf 1204363)) (lf 12148170899) (lf 1974445) (lf 85769960620060)) (node (node (lf 385041) (lf 7453151215494289850380) (lf 385041) (lf 385041)) (lf 104466155389082) (lf 3178765) (lf 983130)) (node (node (lf 85772310036618) (lf 6789167521225479897124) (lf 85772310036618) (lf 85772310036618)) (lf 57729259986953) (lf 3178833) (lf 1026919677798596660)) (node (lf 90068884478223274941366282) (lf 1603338648727339044) (lf 12214255627) (lf 8412634137495366893632))) (node (node (node (lf 9463472261) (lf 5534653800828964536328) (lf 9463472261) (lf 9463472261)) (lf 99517749035156) (lf 925801) (lf 105565196386356)) (node (node (lf 139273) (lf 891789696731185164) (lf 139273) (lf 139273)) (lf 1581121) (lf 3244321) (lf 864785691287486508)) (node (node (lf 4228128799) (lf 8560199085085080240196) (lf 4228128799) (lf 4228128799)) (lf 5167996941) (lf 3473755) (lf 8855301946572114755638)) (node (lf 1351106279510409228) (lf 65428391780423) (lf 15704580202) (lf 1080969471202115648))) (node (node (node (lf 1368199) (lf 693629111553441800) (lf 1368199) (lf 1368199)) (lf 135802505322663) (lf 1728691) (lf 125356808634426)) (node (node (lf 12013723795) (lf 6272586621870053474326) (lf 12013723795) (lf 12013723795)) (lf 15235326147) (lf 3178801) (lf 94566053789740)) (node (lf 11476983971) (lf 5839167571) (lf 3244399) (lf 1035927977907241014)) (node (lf 4228243495) (lf 62129454243941) (lf 112159515148364) (lf 112158239719496)))) (node (node (node (node (lf 548875) (lf 131949449314376) (lf 548875) (lf 548875)) (lf 864788446912544912) (lf 1630363545429098538) (lf 8633850931400998748188)) (node (node (lf 81000834017446539126980612) (lf 1044909887723470856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1531963) (lf 3195139) (lf 13690896460)) (node (node (lf 100065692762246) (lf 8560172040397571784730) (lf 100065692762246) (lf 100065692762246)) (lf 1630279) (lf 3309887) (lf 864790092555223092)) (node (lf 10846928735012479320070) (lf 15504023779) (lf 3383707) (lf 1035930176930496570))) (node (node (node (lf 1597587) (lf 8053801046) (lf 1597587) (lf 1597587)) (lf 12550824099) (lf 1080992568731861164) (lf 1080949679992815644)) (node (node (lf 81605370723245044590002182) (lf 675616912067182604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 35738356244511) (lf 3244303) (lf 131956831289446)) (node (node (lf 1286173) (lf 8560172045895129923620) (lf 1286173) (lf 1286173)) (lf 7047028745) (lf 3375445) (lf 8855491096656953032756)) (node (lf 102816082649251) (lf 128108474425541) (lf 12885426187) (lf 105558888316992))) (node (node (node (lf 11074117765) (lf 7305541231908302716936) (lf 11074117765) (lf 11074117765)) (lf 34638441930775) (lf 974947) (lf 12080300084)) (node (node (lf 9731940489) (lf 6789167508031340363788) (lf 9731940489) (lf 9731940489)) (lf 35737953509409) (lf 3211559) (lf 8633941012189639344172)) (node (lf 1297054836638056464) (lf 112713499443340) (lf 3375461) (lf 1080963973643829302)) (node (lf 97318390243469) (lf 128108608643239) (lf 16107266160) (lf 8855473088855513284672))) (node (node (node (lf 9740205138888510980100) (lf 891787497707929608) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076653869361651925142) (lf 8121147479) (lf 112163071557696)) (node (node (lf 7748434236364146507923) (lf 738672809643114518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14161633475) (lf 3424565) (lf 1080958476622889004)) (node (lf 15235113123) (lf 186922681647172) (lf 3482023) (lf 918836583665827898)) (node (lf 11879702695) (lf 62129454243913) (lf 126450683035659) (lf 128649974677576)))) (node (node (node (node (lf 1106053) (lf 112158239834188) (lf 1106053) (lf 1106053)) (lf 1080969475564863632) (lf 129207851638955) (lf 819740902141902876)) (node (node (lf 95118293049477) (lf 6051198665889813790732) (lf 95118293049477) (lf 95118293049477)) (lf 1414164371814629418) (lf 3514795) (lf 15301640276)) (node (node (lf 12416360585) (lf 891809487940616224) (lf 12416360585) (lf 12416360585)) (lf 13356253318) (lf 3162439) (lf 8412634130898297126964)) (node (lf 819750800901554310) (lf 15504007363) (lf 85771235835932) (lf 105558888218688))) (node (node (node (lf 872488965) (lf 125352379449434) (lf 872488965) (lf 872488965)) (lf 1387139475112869924) (lf 13503521126143666995246) (lf 1053928082765594652)) (node (node (lf 1433739) (lf 6272586616372495335436) (lf 1433739) (lf 1433739)) (lf 106115691405495) (lf 3227925) (lf 16107110512)) (node (node (lf 18143888187405) (lf 7453367404769078444074) (lf 18143888187405) (lf 18143888187405)) (lf 58829979623499) (lf 3490133) (lf 837769594302578742)) (node (lf 8633913990596238000266) (lf 15638241445) (lf 13691314252) (lf 1080969471202066496))) (node (node (node (lf 13221798021) (lf 7231790284410349322248) (lf 13221798021) (lf 13221798021)) (lf 65424633159703) (lf 811059) (lf 12080578612)) (node (node (lf 1204243) (lf 6272586620770541846548) (lf 1204243) (lf 1204243)) (lf 12953567408) (lf 3326247) (lf 94563637723180)) (node (lf 2617548835) (lf 5302214727) (lf 3506533) (lf 1080963973643927606)) (node (lf 792728653582860428) (lf 135805189808295) (lf 918834388870463542) (lf 1080969471739166784))) (node (node (node (lf 106507) (lf 7231889363602151653384) (lf 106507) (lf 106507)) (lf 1515577) (lf 7986667575) (lf 125357211287616)) (node (node (lf 10182981046450943836164) (lf 8560181045397803286550) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 46734143692867) (lf 3178809) (lf 819754096281436212)) (node (lf 10773348923200854310916) (lf 186922681532436) (lf 3473779) (lf 1026922976333332538)) (node (lf 12819226791) (lf 66527500738633) (lf 1035953265466703883) (lf 128649974693960)))) (node (node (node (node (lf 1597573) (lf 8053768276) (lf 1597573) (lf 1597573)) (lf 3959873587) (lf 1925325) (lf 8412580074508629049372)) (node (node (lf 7526974222789667537028) (lf 6789068428839538032652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 105015911276699) (lf 3227913) (lf 15435874390)) (node (node (lf 101165137297544) (lf 1044942872669356064) (lf 101165137297544) (lf 101165137297544)) (lf 4899528773) (lf 3162443) (lf 98964100251700)) (node (lf 8486322024707295297670) (lf 1876069) (lf 11543830572) (lf 1080969471201968192))) (node (node (node (lf 1409392645) (lf 1053967665184194660) (lf 1409392645) (lf 1409392645)) (lf 101716973740197) (lf 1974385) (lf 11543412780)) (node (node (lf 1140957193) (lf 738667307118886924) (lf 1140957193) (lf 1140957193)) (lf 12819325111) (lf 3293463) (lf 819749695013699628)) (node (node (lf 10537353356) (lf 7305793459875714990136) (lf 10537353356) (lf 10537353356)) (lf 128656552321162) (lf 3490135) (lf 864791190053584950)) (node (lf 26941055131661) (lf 1892455) (lf 1138778) (lf 1080969471202082880))) (node (node (node (lf 319495) (lf 5682272789415183171592) (lf 319495) (lf 319495)) (lf 135802102669479) (lf 2023635) (lf 126456051843126)) (node (node (lf 10403094675) (lf 7305793440084505690132) (lf 10403094675) (lf 10403094675)) (lf 5033746499) (lf 3309867) (lf 1053936877918912556)) (node (lf 11208532131) (lf 1513252360850833424) (lf 3359083) (lf 100063611895862)) (node (lf 7449485359) (lf 9076843046387410583718) (lf 100064887242806) (lf 1026932871938015304))) (node (node (node (lf 1155211) (lf 7305739390291907379208) (lf 1155211) (lf 1155211)) (lf 66524816023605) (lf 8121032761) (lf 13690830920)) (node (node (lf 12147990677) (lf 891797393312579610) (lf 12147990677) (lf 12147990677)) (lf 55531042086981) (lf 3359035) (lf 7527136372163099492404)) (node (lf 125906229502117) (lf 190221619183690) (lf 3375481) (lf 102262635036730)) (node (lf 11215908654132681342992) (lf 131957033582820) (lf 126451891093515) (lf 8053801032))))) (node (node (node (node (node (lf 548869) (lf 126451891093576) (lf 548869) (lf 548869)) (lf 106114751766673) (lf 1925227) (lf 131951865233436)) (node (node (lf 42334217805837) (lf 882780301137838088) (lf 42334217805837) (lf 42334217805837)) (lf 12416639157) (lf 991297) (lf 15704342600)) (node (node (lf 10256632915856606773254) (lf 6494019610548032061466) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 125357547602052) (lf 3522875) (lf 8486367063997741006900)) (node (lf 1026919682161262724) (lf 6913040483) (lf 3187075) (lf 1026922976333479994))) (node (node (node (lf 1335435) (lf 128650914381908) (lf 1335435) (lf 1335435)) (lf 12550856883) (lf 1876173) (lf 918820093944234012)) (node (node (lf 253963) (lf 8559955859918876213260) (lf 253963) (lf 253963)) (lf 102816283967642) (lf 3195149) (lf 126459138850916)) (node (node (lf 102265051635850) (lf 8560081973902582349860) (lf 102265051635850) (lf 102265051635850)) (lf 7047028805) (lf 3211601) (lf 1080962874132348980)) (node (lf 90068884532267569981440010) (lf 1603336999258325028) (lf 12483354682) (lf 8486421113790339317824))) (node (node (node (lf 10000343173) (lf 5682227753418909384712) (lf 10000343173) (lf 10000343173)) (lf 101167217803412) (lf 7584161841) (lf 12080185396)) (node (node (lf 3288604689) (lf 6125057699778824273932) (lf 3288604689) (lf 3288604689)) (lf 35738356228145) (lf 3277089) (lf 864785692092792876)) (node (node (lf 2080595991) (lf 1044942873072304196) (lf 2080595991) (lf 2080595991)) (lf 5167947789) (lf 3490139) (lf 864791192066850870)) (node (lf 97318390292645) (lf 61029808136231) (lf 15704612970) (lf 105561170067520))) (node (node (node (lf 1630343) (lf 7231817306008113594376) (lf 1630343) (lf 1630343)) (lf 135802505322647) (lf 135255098540210) (lf 131953878499386)) (node (node (lf 14161207443) (lf 747680004065984534) (lf 14161207443) (lf 14161207443)) (lf 13624729795) (lf 3309873) (lf 1035922480349102124)) (node (lf 12013854883) (lf 6107603027) (lf 3285391) (lf 1053942376416755766)) (node (lf 7449468967) (lf 66527500755045) (lf 126452897726548) (lf 5772050504)))) (node (node (node (node (lf 286739) (lf 1080976068271833164) (lf 286739) (lf 286739)) (lf 1080969475564880044) (lf 1630363545428901930) (lf 8855211860285916020764)) (node (node (lf 86321394720901) (lf 5534689831825006821388) (lf 86321394720901) (lf 86321394720901)) (lf 34638576115739) (lf 3227907) (lf 125358016593996)) (node (node (lf 1237141) (lf 891802890870751264) (lf 1237141) (lf 1237141)) (lf 47834058006599) (lf 3350935) (lf 918833285130944564)) (node (lf 10847144907794593103878) (lf 15369789635) (lf 9060679691) (lf 1080966173204283450))) (node (node (node (lf 1597603) (lf 125352379449430) (lf 1597603) (lf 1597603)) (lf 12550824083) (lf 62129856929895) (lf 85769960767516)) (node (node (lf 1187979) (lf 6051207673089068548108) (lf 1187979) (lf 1187979)) (lf 96111964126363120197550110) (lf 3260687) (lf 15436021862)) (node (node (lf 18143888236565) (lf 7305739406784581795878) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 3391829) (lf 1053941276905127988)) (node (lf 6862972516324592599178) (lf 15369789605) (lf 12886040640) (lf 105559156752448))) (node (node (node (lf 13221601413) (lf 7453115184498247565320) (lf 13221601413) (lf 13221601413)) (lf 31339772698647) (lf 974931) (lf 125356405981236)) (node (node (lf 11879456909) (lf 7453250294686092181516) (lf 11879456909) (lf 11879456909)) (lf 4362477601) (lf 3227943) (lf 8855301941074556616748)) (node (lf 1297071879269629980) (lf 647243) (lf 3391845) (lf 100063611781174)) (node (lf 11879686309) (lf 135805324288199) (lf 1106040) (lf 1035933475465379904))) (node (node (node (lf 1188989884648439812) (lf 7231862342004387381256) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 9076626847213796245654) (lf 8121147447) (lf 12885590080)) (node (node (lf 1220629) (lf 7305658333195195957270) (lf 1220629) (lf 1220629)) (lf 15235375299) (lf 3473717) (lf 7084369478396991160372)) (node (lf 8338730055520019054755) (lf 186922681647124) (lf 3359091) (lf 102260219117626)) (node (lf 12819243183) (lf 66527500755017) (lf 128652189450330) (lf 131948912214088)))) (node (node (node (node (lf 1138821) (lf 1026932873280389196) (lf 1138821) (lf 1138821)) (lf 1466419) (lf 129207784521898) (lf 7084387479601361141788)) (node (node (lf 112710479093893) (lf 6124985642184786214924) (lf 112710479093893) (lf 112710479093893)) (lf 1414164371814629402) (lf 3383707) (lf 16107044948)) (node (node (lf 1220745) (lf 891813885987192864) (lf 1220745) (lf 1220745)) (lf 126457193447558) (lf 3227975) (lf 8855355988668131672116)) (node (lf 1035923583015338118) (lf 15504007331) (lf 1053928084040663068) (lf 105559156654144))) (node (node (node (lf 1409359877) (lf 1080992560946430042) (lf 1409359877) (lf 1409359877)) (lf 1387139475112869908) (lf 110620845065368920025317422) (lf 1080949680529866780)) (node (node (lf 1433735) (lf 6493947545257412608012) (lf 1433735) (lf 1433735)) (lf 12953575611) (lf 3162391) (lf 8412526040109193527340)) (node (node (lf 1279038238836817932) (lf 8560172049193664806954) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 99740291179273090748661770) (lf 3539285) (lf 7527136373262611120182)) (node (lf 8633913991695749628042) (lf 128108474179749) (lf 13691347020) (lf 105561170018368))) (node (node (node (lf 1105927) (lf 7305577260705321746440) (lf 1105927) (lf 1105927)) (lf 101717107957927) (lf 679987) (lf 105565330604086)) (node (node (lf 1543675923) (lf 6789095454835348815892) (lf 1543675923) (lf 1543675923)) (lf 12953518256) (lf 3162411) (lf 1080958476085690412)) (node (lf 2885984291) (lf 7449731147) (lf 3539301) (lf 100063611879478)) (node (lf 1433647) (lf 1108013067185963206) (lf 100064886997046) (lf 112155823800392))) (node (node (node (lf 221195) (lf 8560054936911655288840) (lf 221195) (lf 221195)) (lf 35737953558581) (lf 2023655) (lf 128655746220096)) (node (node (lf 12147925139) (lf 747682203089240090) (lf 12147925139) (lf 12147925139)) (lf 46734412161093) (lf 3227961) (lf 7084387492795500675124)) (node (lf 10773348927598900822020) (lf 47834326425623) (lf 3506547) (lf 1035930175722291258)) (node (lf 1450033) (lf 66528037642313) (lf 1053968763756265483) (lf 8053768264)))) (node (node (node (node (lf 1204359) (lf 131948912263252) (lf 1204359) (lf 1204359)) (lf 12282405043) (lf 1925293) (lf 8855301932278463594524)) (node (node (lf 7527046280383705464964) (lf 7010429357724455305228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105015911211163) (lf 3260681) (lf 16107044950)) (node (node (lf 1269787) (lf 1044943972181000224) (lf 1269787) (lf 1269787)) (lf 40136939708425) (lf 3195211) (lf 1026919677798563892)) (node (lf 1400875) (lf 57731139264581) (lf 11543863340) (lf 105561169920064))) (node (node (node (lf 2483134469) (lf 1080989262948466788) (lf 2483134469) (lf 2483134469)) (lf 99517816152213) (lf 62129856913457) (lf 131952938975276)) (node (node (lf 2214731789) (lf 747674506507845644) (lf 2214731789) (lf 2214731789)) (lf 12819325103) (lf 3375389) (lf 8855256905078282829868)) (node (node (lf 10537304204) (lf 8560181064089500958776) (lf 10537304204) (lf 10537304204)) (lf 128656485138570) (lf 3359067) (lf 8412580088802280210486)) (node (lf 24741897609229) (lf 65428391796839) (lf 15301959780) (lf 105561170034752))) (node (node (node (lf 581639) (lf 675614713043927048) (lf 581639) (lf 581639)) (lf 105015642841255) (lf 2023603) (lf 128655075131446)) (node (node (lf 12013707411) (lf 8560172037099036901396) (lf 12013707411) (lf 12013707411)) (lf 13356277955) (lf 3375405) (lf 1080958476085788716)) (node (lf 11476967587) (lf 12396716463577138528272) (lf 3441003) (lf 1080963973643976758)) (node (lf 3154468903) (lf 1108013067185733798) (lf 105562176946240) (lf 1035940071326974024))) (node (node (node (lf 1269899) (lf 7231979435594699227144) (lf 1269899) (lf 1269899)) (lf 1405158271937331252) (lf 1693419988264484920) (lf 688200)) (node (node (lf 12147925125) (lf 6272631660065350516762) (lf 12147925125) (lf 12147925125)) (lf 97926681079912863791333380) (lf 3391803) (lf 864790090139303988)) (node (lf 125906229436549) (lf 190221619183642) (lf 3408249) (lf 8412634134196832010298)) (node (lf 11216124826914795126800) (lf 131957033582820) (lf 1080992562758418538) (lf 1080989262411497544))))))
set_option maxRecDepth 524288 in
private def p15676 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c22fbc4850bf917d603d8079084210642fa85f713fb0e2420849fb86ce0e0a4fcc05d0a32145c4cf89c50016063a4bac975017201f409e45158626145403549f7808a02724fac07f0172007c09249f383de108c10849f181a2012c4ae49ef8292094c4de49dd83060614111824287370e6c4ee42eb85d60ba423349a39346063a4f6c53f0a860df24f5c4e3038127a610f824093b7276c0e049e780c602e22bbc57700d1279601a81311361278e12780da84cf099c130846681e7022407984b5095126a612780db1352064a4cec99d06b9278616f8314939f086c14a43ff887a0ffa4dac03500d115de2bb849e8a0f05840c244598a0e11622c6c12d0205162e1de831a8b1312740354587891e13a2138c24f04e116061db83068af714f42ba4579898e05422bbc4c7029915b60ff848903f90b9617282e308cd15ae03489a501b5136e2b384da8ad30d9c17b836c8acf12740344271933613441e780da84d309a422f8270895b0194256456380ba162a249c05d09250c5e0338316800f017c003455b828626d2083c143020d01ce033807289b3077c26c406980b201a2037c05900dd01ae02c806a831b01740c6408d80ea02320d2c07903490c4e02f8312811301d4044433780f60cda0c8c05d0321063e02e818e832701740c9410980b60422045c0750115069e03c81a68a7f160429f45518b021542009c57b0025152e2bd855a89ef15ec27b44b58af612d2255c587095514762c385628a23161c28e45078a22141a279c51109e5151e2a585468a7b152c29e45358a9614d22b0c56d0ac115662b685588a4715b429145538ada154a247c58d091d15762c6855c8a1f143c2b5452b8a1e14aa2a4c5490ad113ee2a484fa89f3159c27c44c78ace131a246c589091913262c484c888b315e422c45758aee11622b7c57508b1123e2b784588027123c009448d891a004a4d8c0c100b2273a4cdc05d1335036e06d805b1361273603289cc92e302044b84973810225ca050c07d0141027e03e809e832b01940ca433b81060cea0cec065033906660328198832f01940cb419b80ca066a0dbc081036d06be04081ae836302040d841b3810206ca4abc08112ad06d604081b4821b018c086409d80fa027204dc07d0135254603f8950824b01fc092412980fe04a218cc0670631277e173831492bf01244af49cf939e01a24eec3990061276e27784e38ada138a4d7c0c3135d276602280cd12b90c6e033831a8a1b152428649d7849e003a083c0d7020d26ce0168308895f05740c240ad895e02b225cc021003601ca256c059015a0164256857b097226ca28ac515093101c602c80708927124c056499b83be266a28fc5890a3d275604081eb01710cf6041833c937302b44dc810893a701940f680b8937f094c00749a7869e016416e8323062501b605684ad093a01b2259c4b30159267624e8528895712ac056458b933a063a2b8c58b0ae21162269c059007201a2007c059137e1524269818d001e00144d349bf80b2128425e89be8927124c0c9450b8ace142a4e8c1b9041913762a484dc8a2715ec289451b8a1e146a4e7c9c7029512ee0ae84ba932701944c941a380f2068a27fc58b09fd26de03e80cf039a26da4e6c1ed0329125624a8534932707b44c945418b161502258c4b1015914be2c5852e9397086c11b49c984360a5a26bc58709ad133e2bd84ce938f131424ec57b093926be02e89ae9387139410044fd8b1a13f2253c589094d268622c89a10a9926de026809a89b301e402e81591386069426684cb8b121362249c9b7099d122e02e89c2800f132c269848b0926126428c8006938b12b40564007800e01b228bc57b0a2d270e0ac818e8923016c24849c18d62068433349bf80d2000c08349bd80b6041a248c491015926ee2bd84b8937312e44dbc57b0959124624884ae89cf124c2734007800e0c4a25bc587096d26d602d80390182265e03480ad132e126225dc1f500ca09640ca4491892212ec08349b3832a092408349a39346132a4d8c147020d26be01b8068935b161c26545158b0e14524d5c14b015a265c260412780fe049a4d4c4bb0ace13424d3c10700d2269625b89a38b0e12624d0c58d0add062e040818a867f020c19f499f8926134a4cec4d3015a124c258418b83e606ca0c1c1830036062a4cdc159031926660fe80ad09ca265e2c384aa932b01940fa899382ba06524c8c01d005e0602095c07f025526264c484fc82d3059c0b48466892b12542c144eb8b1613aa4c7c47106220dea4c6c21f0485262e026818493131634274457386ce0dba29fc57308b114c62c08530892f125c29f837c930f0dfc14b89858a8e152c282498386da0df44c0c52d12ff163429f497d86fe25ee22c85430b0215ca4bcc37b0a5a14e62c6853889db160427649778416081405c4975812604f24b9c1f3035d25c60f881b092df0d941b6496d803200b4181496b8102057c0f981b092d30b9c19c496781060b9c19f49658996161c27245098b0e14221e7c56709750c5e18b83cb079e119a4b1c221048105860b0816308cd0c56033831492c303841b5495f80c20344039495d80c201ca4adc47707f50ce6041833892b3019c16f831692af05940d7440f866a103a2a7c58b0a9d255619a838292a703ac09d495181d604924a7c46108ba0f5a4a6c27b0cc1) (q (ReplayFast.packedGroup 6 0x5dc0098329024a04bc09680670162005445d890b06960272009c06700c205dc009886d00c2019c03188630286035c08489bb098a02c400a80c900860532009c17700c2019c43685b50162005443c85fb07c622040098043825a04d4426809d0856026a009c1770086018403380c900c6218c0a180d700ca21cc02b814d098a12d44dd80f5020e0d9417a825104aa0dec29d853d0ae2160c0ad85990b1e004a2dac42300c2019c0118015060622042da82f70b7121e603380611112173c1fb85c890d7019c030886b063a21b2430c06700c22184440832711112186190885b863a221242cc31d1095215e18e887890ab018c030831d10c1214e29b84f3047516662f8847e8b1b030c0ed84ab137212640018068894b1264034448b82b2158a1d9c17304760ea62cc83a886e3077c245433b828605420fdc0b70162084a0bbc37102ee0ecc030831d023217ec43d408d86a2018402b858d10ea01e40ef84ab094a2144046840511b21124443888303f621e2046c0b100c2008c00a842708520ed404f833b10de212c44181bf068a02322c6c0b7004216340d888518832179e20d84048b1b10a42128404876705dc1d9837082ef0dc403385e7023223540118015060e0e74060806700ca018c00f8323065a23cc49f892f02861604495803902aa134c24d849f0992131c0bb814d046616322fdc023002a17a618384270605179e03381190646245a24ac32312350ece0338061023221f21b8c37100ce018442b832d11c20ecc42a437186460dc21d6c47f06f3123c2be437180c20194429806310a2019c011801510aa2164190831d060e0eb442d83c706e20dde23b83e086e317ec2f385e906ee0de41b8849508fd239605b80b108921014214821087bf07944df43db87be116c1ed48dd9126050c44748db828623da2c0c023002a160245dc8bb11fa04cc46248bb826a04bc45d48d98046108c20c833a90b3019c03088590642215a28ac011000a145246bc3870745082610482d691ab0c8c194893c90ab019c42a83230652237242ac06700c2215c18e88548767008c00a83b3060d0d76295835c919f161c11a48b38b2228322c4c2b705a915ee238857b131d09a60328063057209a2003c007031d14a60f3818e8a43162429445138a261482455c145059226aa3adc479090518060b4819489b30bbc2334437816202bc1708053006107ee1e3807b081205642b1818f09b213540fd850f086d17fe09e813f01ba04aa2f9c5610a8917c6236846f08d21214243875b0f7a0ae4241439f89d213cc2478585073e11fa2f2c065032e009c05c45e3843a04844be45dd85f6176e1c483a2889f113c2288a468bb30a1c4c645d785f617e2185c3890616102a2e9c42f0716102a2dec0191365166e02780a08b2328142ab419d934601aa014c5a9146e164401481bd146a174c2cd819d0be6174c51b859b016a0204013807f0242107430081a11212239412781951209067651a80b5010601f4040802700fe179404385bd034218042f98121115606742eac393082d16f603e808100fe22d409085f28b6f11dc2414597925223ac12789208b2705044f245918bba00a62cf8a370052164c2eb812100fa020403f84850bb610642ec81a1116a021c21185d48053167c51b8591037a28d4014848508461732014c485016a01f40148081004e01fc2cb85e30be2021c09088b5115606840ce85ff0726287a2cbc4190b6e22cc2cb81a10b7922ce05a807d004e01fc0438195115516f6041807d0102021c46783350b7922ae45c88ab049e22ca460c2fd116f15d42f7c53506d904c646d88d7026222720dec5d1037a167c24284250b9917861d285998aa613ba2cac219046d06f62d48a37149a16542c888b70342171c0dc80b5015e005c013841b083210740c28211037a16da2caca37149a16642ca85ef034222da2ccc5d1146e06e405a80af002e009c20d8419083a061410885990bc122de04088d5116e04c409988d8916f235403e8081113204bc46045998b7a06f42428598837b01f4040807f0242021c0de88b7037622d22cbca3f0b2d293e19a837c949b009400b828b0205292e1c481a114930cd42084a4786de240611b88ff89e614da0dec07d010201fc45888ff037a2402522c28b0301290e51c82469483158428148f98aa60e8a46ac07d010201fc45a88f9026a235251fc1210bdd28f613a82d694770fc42e64a3992be0b5a51bc07d00fe04f251ac025021928ce0f88165032d28c64d289bc945f07b4515468d8d2a1a3417c867e82d705ac0b68466945b01e40ec84b0945705740cb4a29819e072404f4a27853e04a2512c1eb038e288e0af81ae874f0e241d34a21868a0d0c4504a1f882e107419c4a1d810207cc05c4a1b81d204aa4dcc05b137128660de8159034506960ec81570376069225cc4b9032d08062218200942f038c0864a15853e07cc1614a13853e25ca508c1d1042b033c04f420f842a02cc1074a0f856a089c1504099813204fa506c3870749282e07e8242941303740944a0785ce0c6a185c3a30aa2157a180c301003a0c2a502c4f30469280e11082a68bf314bc2a783a308a60db22fbc17d048917d61458246872314c4280438f87220e3c01845ed8bda17dc2fc45ed8bda15142b085f48bdb17b403b807b0701280608c813a93ff086c14c45fd82be) (ReplayFast.packedGroup 6 0x24140b0893e8273119c1c28483057e047c21189110faa177c3e9870d05de294c04b89050f9e05841f2842f048a176c4d78139136529663db8489105123c61a088158f8e122440a427384e60af408988f08dcb1d844e886e494af0adc42cc11905a50e5e17d87da812f0e5c482809710b204fc0298a4c94ab0d9c1b4881c85df0b941778a4c94a704044e7402388ba0dac01182e505da2934528c2bf090529361a680930171262e0af898a948f25dc16b4a4586d2233a084c3950211282e2378a0a947f00bc0c249db833e0a7c16982d504ea07dc4ed8234946b1cc443c8768861f0bf41878a2d90a6015a50cc40507b9205641d84231029282e10c8279091e22dc1cf857d046a0e8423f48cf843209e44674a05856e11e414488f093fb11d445b49fb91fe0dca4d5c9ab074d27de49784e893df0bf417d87e293cb14d402b454d90a60e9a24bc4970a9923c611388f109b5048e015812293a311d42c3c2190b0d273e04b813e937f0bec45b49b9823e04ea4d9c2f1065e0d324d8c389081926be4fd85f38be6102a462c02f06d5163e19a82fd00ae163c299811f0ac22314153498f91de0a9c015898e935725fc2a649a385d60c6a4c7c02f06d605aa4bdc2fd0bb525c6110893c92af08641b38a46927f03f4122493d8516282a497c97f06fd24ae080817f048924a61c582f7116d0a8e15b82a292430bdc4b7491f92f6255248dc38d077524663cb82f70f45245e321827b0c89245633182770cf5244e13e82790cad08be13e866e835b08bc150416f804205bc0d680b8922301fc01388ee921f0e2c217840c921707ac06782109213194c1fb8646854b01fc04082a4920b08bc0188123824623ba117c22d045e00c2151c2a31203117c26448fd856e0b4a139c227057a11e4478827291ef089c15e82a291eb089c15e82a08b0316043e946e58dca1f1c43c876091e70e5c23348f1820e0a82477c2a7054607cc0d848eb84f2196a2f7c0ef0b29176e2f785da91d30d9417d85dd0bdf17bc2aa48e586ca20b2470c2fd0d2518e60b986388a33152428c48d980aa0c1a2fcc2fd0bf1235613e8674918b067c4fe437592020dd222bc0f108ae0e9a438c8710aa922ee00d89cc910f086411a487f88f609ba43ec47d074921ee1fa85dc90f3086413b887582e608d2050c04d0141164613c8591061d21ce10c82790469136617684d888af15542ab84f30a6a115c11c456d84fa15b222bc45706e521c629a837490db09f433b486b85fa25ba433c3ef0d4d218e13c866090c3261414c47d1890e1f4242cc2ef067d215e4c489ce90ab0dcc429c5350aa9213613680e3024917ee2bf84eb0a5e08dc2dac45706dd163e1b389fb13020db22c0c27d0d650f2618883c8882314fc2af84108aef0bec4b745718a7e157a2b6c2790e85159e42983748acb05940f881b68403032c100453d87ca2832039c0d100e514ee11082a08a5303f42ec451583e2255a26ec3c7000d136e113826a89930adc24144b585721d6a0cdc1ed033512a60ae81988937093c24644958a2a0642003c515000d12360aa818c861f0bf41d3420d87e6083217ac323006d0bce23d838d07ad095634583eb0d09084e068821284a31a0c106c3f70d5505de17e82fb0cf905d606689f682b7057c0c2414d88ce0b94084c3970061041e0b2897081af07941258492816f03ac095408d818201a2045c1ed032d00561e385288027005400985fb0646215202bc36706d900562fd8013011602dc030815b10ae076c43580c710c2050c0bb80d700ae005418e815102120004046401580260d44030808b02b6004c42b886b05960b140ba8859016e076c063814302ee02c402b801f002a0c7443f8107029a04b4097809b10ce06e40948a27051a21d40ac81a309ba28b2083c14301ae018402b84c5021226ec03c8077020e21d443381fb849228520bac013011602dc030815b10ae076c43580c7028605dc06b805700ea04d40a68109898a13044dd84ab061e04220adc08b11ca218207ac565087102de0328061063a21c2045c3230025010e1b58466806f0ca419689428027004c0bb80670086245c0ad8915006e074403380b701620cb448f8449042100de033806311d2035c0328911006e015c0118015118a01d405e817503f612a4044808b03720d0407a890f09a6055424d848d05e60c0c48d40f5816e02c400a802101e907ee03388c5017a00dc2b3417580ce231405e806311d201944888037025a22ec0ba891902920f7a0bac01f02520a3405b80b100ce0b44513891313a20194033891102b2077c05e84db0345056e0bb806700c6010c47480d700ca2444009801f135e076c24c84d7096e27bc48c815b025a05d446288bb144e04a4489828d143105d60bb80130086019c0ad812d00ca24444d784a109ce076c06180b1002a026c0dc856c82b7019c03188e901ae03bc0328911135e126425b89ef1232126c26484a7006e01940338911018602c4011801500420ca41968495123e16041818307121e0d041ce8155011605d446281b90376026c4898a130275010e0bb801300ce019403180c10086056c0fd814311de23c44d7849f098e0b3c0a941fb802605dc06080370aed056e0bb801300860cb4128815b058a02dc05881fb084a0832128c06700c6239447a415b806e050c4d840f5948a0832021c01f025a))) (q (q (ReplayFast.packedGroup 6 0xc8c42d40278b66108426f859f105a16cc2e885bf09be005c04080270b4208cc0b981890b5e10642e381bd0b9a283c2d481a108fa24922e6c82b056e00a20dec289037a0adc41545a1905a16bc2d08017004e137c2f945b38b6617441fb85cc9073021c466483786ca0dba2f9c5f3030a0a12416c4870ba117ce413802909bf109421485bf14761742206c3350be60df20eac45f08c60f5a0e0c1c10342103426f403787c60c9401b407d80fa005c04080270852061c0ea40b5816a00a416143a1912a0e84450482b854a2072413c08100fe280a412c47707260f5a118c02f005a08c240fc47711e50276067809c903b1094014481b88aa08d240cc387102b26841d147d18fde12143f847c3818a1b923dcc0f10c490a6610d81a10531097e1f087b304be119a0b3c1f5132a06540b382408f6707d430047a3861a1e8a326c47707b10f261f683c88a27051c0a0885e85ff0b6c19b851305fd0116022864c892f0d9c1c482fd07460cd424b47a392de0d944bc476786d2293a097c767025e04cc47d4767826a04ba26ec35909b91d7e17c83a2825f230c09788b88e7b0fac39e47438032257239ec6ab0d6a0f9435746a78d56008c32a43f1890a1aa21f5c3f10d520fac3534739890a19821f8c3e707e21ab2397c03900d506be0b581ae86ab0b741aa8312852f087414b472d80f201dc45a4729805e00b411882e48e3b01e40ec81bb13310606024818708520602008c16503e20652006c9f90626003400885628e3303c42ca435f869e0d7a384c56d006203dc12146ff850e0ae41694285850a27a2170c05505c11bd64c2837e80db016403646ef87a22562375c1810bbe25ca1bdc36506f51ba6060814b138e01aa373c5d9030d08060ee82008dcb0ca401d806a840f134424f8069000a063a101c207040602e2368c39506291b3e07889ca8d9b014c18146cb857602e235dc2bb090519ce085826e88bb117422f80ec8c9b033404f41c1834207022c2c4f30b0a11fa170c08305c1191e0d082948bbf088412142e185c200c2176c2ed067116c60fa81968b230684373458f94aa2394410422988f608a4233455d8cd609f4323440d8aba10322c6c2df0ad916062c0872e87530ea4338422f845e192a07cc0f9006115b61118225006108a6114822b0061004e00985b089db01742c643a984fa1932070c0fd048d037e06f80e108cd0e7e05c830f812217fa139c16f122a19520b7c913122d04e61d48234820f12143e8409793562552011c1730c8100861fa83f10d11006e13981070046025c0b7813904e60a8c15b811f05a609d400d821700420d9c1bf854309da121439688750dd10086242883680370adc16a82a103d606c400d8021005e177c51b833f060e29320b7c97104e5025e1398107012d05b62bf847e820f24041874097804612141c48273054617c4502811f012e085c1108107073e25f433941078dbe1d5438d881f103605cc522409784e60adc16a82a3140a008c2428a370542041c0f581b1004200bc2b68591073e19cc2c780970d9e1d4419f86bf149a05cc178854c812f0adc150815f02da0b4c51b8717012e05ba339c7270d9e1d7a2c8c6df0eaa1c6c10c817313b515b649e8272873f0d9c1b2882a861f28dc15b82a105aa08140d8802112ed09ce01186730442089c1398487073e1eca139c673044e088410b8023071209cc24386cd084615b42c883670d9e1aec39b8173061d1646365873d0f4605cc2c846cd890e12143a2870b0d9e0d9c3e2456d8e061bbc37e836708de2302139c3890ce608841398022873f1c243e186cd0e8605cc2b6821906ce11bc11a84f1073e2792367c389141519ce01186730d9d09ce24382728d8f0af42db42738dfe1ebc36381730f5a11b41b488cf04e61ce2339c4870cde19dc339858f084619b2139c47904e51b3e2ed80228c07121c24286ce8bb71214243867885df0d9c1b287b8827312144124123890a121c3da40238046117c09c84c90846089c110821705de176c09186eb103220e43b387d305fa1b42091c3890dca0d9c09186e30db62054360412386ce0e240b9854d05fa1d4c3d581231025176e38c872f0dea1ca417e838906ce22dc23a872285df0bbc38e41398046117c2648227044204e442084890fa504e62ed82ef07121b9452a81390c051b9641683650dc90bbe40e86e1104e1d5c3db882106d20bba40ac2fd13f91b4643c88ff00ad0f2621783c88a9b153402b46038f8e1f543cf83670b0d176e38684890e61161e17d83f30bb5008e4888023056e0b4c16a82a103d606c400d80210b0e177e5148a57027d161e05c80978126046409f40238046025c35286990d66163c34941398466122409c453d934214f204bc341102a29542118a5908ee161c24480970fa5161e21186b4812f1f543e783e5012e176a011c0230d4a295434c898f023e177c17e85868bbf0dfc2a1853100ae0bec3f2458786da24bc296439785fa0e5a177c389024504e642086ed106628d43b4838913a1048e23a858710f1025e17d879e804723c452a81231222108c011848308ce0af415f8385027208cc04b84890dda1da441989d11469025e1c2842312221b443ea87470bbe1efc0b9847504320bbc2b780970aa614f43e74139884629644888123131e008c24182bf08ce23c452a81390912180c39882ef14a6) (ReplayFast.packedGroup 6 0x56015805d002a10fc045889a802b017406b802b002a038a06bc18904c9017606483bd01ae229c1e6805d0312228c45480e786b2038e006888f00ee051c06a80ab092101760c488a311520d64006888f028e01dc02d80ab005a092402e889b087e004425888990a92287c19f82e71149035e0068189023e0f8c22e81d507ae118407640ad8016124a02ec1ed005609fa00ac24903310036454800d002a226c0f581ed1132225c02e84cd015a0ef41b840ad80ba13340068015113607b444b81eb113205642d4802d063501760718891001a005444d81ef113e07ac44c829103da225c0ac80ab005a132c0d3840708120cfc452401581ce03940168015112e017445181e9063501760718891001a005444b81f5113e07c444c8291033a10fc03b80ab00ba210c02c8359015a142c089889d058e0aca02ec00d01661d0a00ac35300ba10fc0ce800d01c6224403b80e701ca02ac01684b1133e005444f819d01c6224403b802d062a228c1e380d70226227200ac0b303e622640ac80150216228a0cec0e30339042e1268317114d003644988a906a6038c4488141001a0d8445288a9004a007c05c80bb0216225c02e8077015600b425885490876101c19f400d801a228c016858a801b22a4012801f017202ec085889701c6224405583c706b200321b0c8a9004a007c05c80bb0216225c071889101560d5c0c488a3078e003644981410b5e0032060c0c1108509961a888a28217042c29241e987a60f542334189805a0c52055c1e90056230c44f80ab1152078c44c841f12e502ae0558843004a10d445440ab815614ac27d8263111e092406a8259137a0f3c24f85df04ca08ac45481e909f6006401581e3083622640d5850d03120d82295c4fb03ae1496015819483d313ec0eb802b032a13ec45481e3113215940f482bd113d13ee0a5889689a3052402d80c909f6143424c849d096e26f400484d08a1b032437288a105ca01ac191832d11461ba445344fb8292016c0648001000626f44dd84d1915212fe1a981e9138912f644f8145112512e61e38312869f225c4518155002a13441e784cf06b2079c02e88930192046c08885bf113a223c4e2824f11750b9e204843a818f07b42f24073862a12e4453801d00e6226c17388a500f60d3c2928893018e0c642df83d11152225c08d844300ba227425582cd138512e618a82e705be22841a68521064e19f221ac1d703ba0abe157889a8193032444941b182be071c0d843f9823622720dbc16b036d030e06184d287430f440cb436180722252158c01100f2226213fc249032909360338027017228740fa81ef1132225c21a889a8323050c449413781a207b40cb804b92ba229c024804b1236012c450804907420c9c34140c586a200e4196806f094614ac062844506c101fe09b889f06a201fc44b81f5077a12e41de807f112e224c064814300be034444d82cd0e3a0fe203fc5cd02aa224c0648143032213442bc807f0297079c454413780be224c0a1835101920934164857911ca12f44dd850d09f613140f0827f029604dc03b88ce826f04dc25f84fd13fe0ac2472c8930286017c4de8009119f02b4461c1e9115115e644980c9028615e2460c4d1099e0f3c4e288bb801226f245cc32b116f0c6c16f88a0916b0f0c454487982860514397c88f04c6227a0efc55b01a2210c44981df112e02cc39788a310eb20b40cb472f91260344421814300f2016405d83230e5e1264255885b83c622a2416c02f0635156e1a78351114a281c45141df80f2077c2f9855a8dd30f4418d42af80c2034405c40a980ee02a40008891055e1ba41468129825a04a2415c0bb00e118e605d88a114421b94194899c83c301e40f089c48be70d441a788a30a3b277c452432f858e052444e825b111d0b7602f834f00f6032416e831d114227c444d85250b7e147216ec0c900be0d3c03d832f1136149416e89c50b7f050c088888e865f0cbc4f8834d144219f216ec34f05ba145c18985bf028a050c0a0889f111e224450b8263112e17361e388a88b7f14941a780c900be01ec28ec4ab0a3914960ee88a88a3b13040ffc11b113a0b340a840cb9136032c0ee8443146607fc0dd88988a1f00bc18a44a5837607fa125c0cb0a3a14941ac832306c1020645d895c80ff122c44c80810496210c166889b03de034403f889100ee124c12789e7111d01fe06881ef00c201fc05c448b80f2122a125c05d0a1e092c252807900ee0b1412485b391322854448424b840e131c4eb814b111e04b4252824b113e143c03c8077113222440718a268a1f12ac2b18499000a0232252c193092626b400084a489bb137442181e7078e046c0888893113a223c166824f040225940c944dd8196079c26ac32309b910fe0638892886b0f0c1b884d50a1e10d4203840912ce229221ac43f0786076c21a419d91220504449400b8002002c0ce454b80e2210a272c01111310fe6519889881eb1394100844303ba0f041a880f508860f04190854b090e0fe2272c3c103ba110c1a884e50a3a10e22d7c3230222210a060c0c1112516a600a88a28263024409f412f825e04c2290c347068622921afc0c50a420d7a293c01d0635015602a83088a3f0d0c1af84090a4e147c19b410380a6040a1afc34306bd16863cc84871001167e074812889bf191431c8674837b)) (q (ReplayFast.packedGroup 6 0x228419189e11145002600380bb0096210c005888f113e052400483df112d0026004804b1086005401c8895004b0574003801f8166065200ac00b111e227c0a4804b1086016400380bb132e0024005888f113e005444b82530b4900561588009913e005444b801f004a228400680791132059403d88a5000e02c4170889500120924005888f029202ec0258843137a26942694025803e002400082490016223c0a480070176012c4218329146201aa00fc04b000e034c00380bb0096210c02c800b111e05244e289bb04920034012889308f6007c06d84d1113a2244113812911550056005888f113e052400380bb00960f7c421400b8016228c006810d0be6092400380bb0096210c1918015113e098c44b8071093226b42e68494802b002c451800d021a17cc1248015112e173400380bb0096210c0f28893028a0c8c0564015800e224c0a2800b1146012c4218323001a043412480bb00b2096c44e82c91056126424e88a90a1202a425f400b8be6001c025884313c218e428e400780ba228c003805b112e002c02f888f0292227c03388a9143a226400a8499094226b4273899b06e2080408283bd140e256424388a5069a2884409405f8be60174451800700b6225c0ed804b108600340868249002a12644d6818d032600141de8a0712b2229445080811151005602e88a30096210c3e180c4801717cc02e88a3000e016c44b81db0096210c21f805f114200ec194806d001601ec1de801480bf017445182df00ba0c54451405d800e02ac02dc0070096210c02d81d711520d4c22180651146092c02e83bd087101760258843000e10fc02d81d7115207c444c81f5113e0194451832300be225407a88a700f2022c25488a10076012c421832306a610fc02e406580b607c444c88a9000e10fc025884301061bbc1e888a1140e0194452405d80de01b4250832f00b9017e03c8059007206ec0ab806b0932128426b84e7034a068c02f81fd055a10c4255408b876e100202dc05b0107012c42188a7065a001c22381f708961a2202dc0070096210c02d88a306a2020c1de88a903ba110c12584388107016c451800703ee012c4218a2b112a00e403784a109ce032c454405f83b2129202dc3d10115001e44d8007114e030402d805f112d016e44d80c100ce275444d80c100ce016c00388a711320dc426780c90172226404185c3018e2292064c89900f20324025884300b207bc454889f097a12fa063c3cb082e22a420485c68183228c02d80c1114a012c42189a70a36128c19180c900e1030604189d3112e228c45481e70096210c06484d480df0c8c0374081865214841af82db00de10bc24c8511066d016e454805b112e0f1c451806713aa032400388a71152016c44b83c711460ef450388a50096210c44c88b700cb10241ab803b0652148416d82ff0a3e0e741ff405b877a031a003c007077a016c45a8007800e1704003806700ca0f8c1ed400787c6012c42180070102225c1ed89d5113203041b889ad093201c40258843065603164f088a08103009c4e94007800e016e44b8a2f112a016c03fc319114501ce0b4819680b7012c0628842800f22a4025884303ce275444c80c106e226b424c805b11460d64003405b8096210c45c805a800f0c94003405b8a96012e454805b114e012c1e088a30786225c1de8073016621d2039c05b114e012c1de83c11146149c4ae404b80e6228c02d88a706421a1403988a300b6229c07a889b01a2012a02dc8a900b6226c03980d480bf0f4418c405d89ce080202dc89301920444447814300b6034445483530236257c4ae889d112a007402e88a30dd2225c12781e71182123202ec30d069e0c34088811b111e227402e851700be035444d405f86a227c4068895f0102228444a8249063a0b6403f831280bb0444447889305ba2294041805f00ba0abc26288930222223c0a180c903fd0356451889305ba2294041844303ba01841a8805f0192035427381110236223c44e8143059a12c42e58a470b5903564498201059a0fe2055c89709ba22a2045c82d0741017606481f503e2227c44c88a9029201e425f4025833628bc44a80391126016405d887900d21274519855b113207840ef872e803f092412d825904ba095c44784d1113d005650388a4801b06244518351019200344478191002a00944544015803e225c02e82490116227c0c488a30b9a007c44b801511220034447805b015600ac24585631132055414f8a13142a225451281b9058a266444d408b801a223c00f889704a60176454800d111e02ac06a8491004b0624451801f112e0f1c016807900f617b444c88a5067e10541bb401f9126007c0f8889900f202ac0f6889b087e0034447805b03ea227c0a484ab09820b2c0a48150803f017442188a9002a22440758189114600b400c801f004a00ac0ca819704520f34453813701ea226a02ec00d111e032405580d5005601740c884ac80bb06244518323005a01ec00088a500d60ce4251834106b900564548015112e062445180d70116005444b800d111e07bc44f825301920172045c0c90312228c00a88970116035e26e889a811700344478015112e0174127889d04a6227c0c488a306b2051c055807700b612cc28d84b10a920f1c01682d1087210ec21e84070426210c19f89a7114901760c480e71145) (ReplayFast.packedGroup 6 0x202c19a819c83370d9c17e85b7057612d421281b30d0e0cd41c4837d126a150c0d086bd043a11bc29f407b8d06066c3f487fd072e1fe403d87f283371a0c20c819b0fda1fc43f5846b096a1d2c10e8169071214fc2af8a4b084a1b520cdc3670336202c4038389092e068c1df84b5084a1d3c36c821d0ae2292a0d1c3890819066e0ca836712f60bf4401807b0fe906561f386848327064c3fe84870f2d064e0c780650b42064c0ca836703361e6c19a837d0a8a15842128a4b0d89066e1b3819b066a121c0cec37d0a8a15842128a4b0db1066e243880a83330cd418541958fe2121c3c94193883201920c7c0650eea1dbc3b982fd06ce10643bc8335130505a61b487e680cb064c3e88065031205a43fd88090042125a0b4c18f00ca062422282fd02d20cd4220830a82d31214405406580ca05a41c98477016e286c233416983261f4439e818902d20bf43fd8805145a235a0b4c1a505fa05a4516818e805700ac462406580ca1014038419183321dea038c825015625a4038406583261f44032873d07f606441b1830103120bf44868155032a2034402819b08d60e1c4a08815057208743a64195834a24340b484850aaa1ff429a812106e61894077813a83231dd40d1876e80cb064c0ca896900ca10144124065832a25a40c887d108260fec39e830106ce06743bd880d100a1ffc032846b070e243449b8293102906761b3841307f61cf4180818905fa24344a1893703460a4c0ce81a5890a201a0cec387102a0f144a34195832a064c2ea830103221cf41fd81890fa2101c1b382fd126e24344a2833103460a4c20b8947070a0e640f188150636250c1e2819d06a9068e17e877d0eee01ec3b841958326065420f81910b6e0c0439e83fb03121f4428a840705fa25044a2893106620ccc0f289470632250c1e384b9033b146421d419b8ef62034402828f08d620620ccc4850ef9065e2428622832b07cc20f8481035d064e3f284850fc506463fd818f890a1ff20c6c4850fdd062640084850ffd061e3f888e110010606009839a82a71ee43f840f98026040407c403b8076212a0a7c38b0791028e14582d281170a2c47e406382a6028c0a7406185f60e1c04540138b9e06040098275030e08240308063023a03bc47e81890b7216ec2ce85a7106e0874169852d055213f414a8419034217120c4c18104ea09a42d14187890a17220c0c5ab090e173a0bbc2fd00f505a61c383e50745059623a87f682bb1a2c35583e90d5d0566235846f0cb903260f980c8818b0bd4062888882af28cc26d402182ae008412886a882af1ad4106868a82531c4c024c4850e21007e024815d12ba007c0598a2b025211ec05780610302087c175807282ab05543ce84850f3d0556243814b89122032094c061009225740598a2b015e057400f8129022e0ed437341498f96122441f4147890a1f220a2c6590ce209ec3504143890a19e20a0c21f050e09b209cc3690f5d04de32d86ab04f619d2099c7690faa0aac3c7412988f6057417983d7030e0e5403941138d6a19040fc867a821b0e2c217840c8217042c0a0814711cd042e46d88e2820b144c432814310b9040e14e859e81eb0adc15040f3928e24dc2048944803f007c4ae40d981b204cc07940ed85fa21c400440eb88be118c1ec40e787d20e1c3af40e58b0a272a071c2ab01b5037633a83f50cd5036e090836701af1bd414b40d592da040a05ec0bd1369034e1558296819709f432440c988be11940db40c781ca0432038c39300e1031619081bc80370e7400d40c184c60062058c1c9121502b60e5898a81570e4c326407580ea1cb2054c3f510cd029e127856b014a26a203dc38707ce01ec4b7408b80f615da041c54f070a0e8a040c47911ee089c15e884c80ff0d9c2b9837f01de26e203dc8f90a6501e62c0886d0ca101de03b870b0e6209ec379407780ee1d1413e876880ef09dc13c87d480e70a1c38480ff131901c620b841f0a2901be10d823880db09b413781f500e501ae090829680cf05cc2a784eb10360e92032c9ef0fde0be4407405f843604e202ec3e71165016e033858c80770d144414033806600ec3474041806a00fc020886e80970bac18a403b8d1a00cc17b8682806705dc346402581e2159a00cc1f5058500560d0890e801f0374092400d805600640c2400b8ada0912004c2fd0745001e0d08932800b10bc1c581c0800300141248009112e000442d84e4800b012c00380d30002001442d8898800b003c44f8009112e002c447804b1086001c05d800d02ca0014448856b006600e444a84bb038e1baa007c8c3000100260a580018be60002001c22104890006005888f032200240008897001e002c44780070176012c4218059132e000c01c8491112a0924012400f801a01e403b88991122001614f812a8003002c44780070176003c1628001093e131c19d88928003001c05d804b108601a400a80010009003e004800b111e003c0c88004802b002c46e4005802a226c005888f000e02ec025884300b212ac4e2899709da1264267800500e2063c18883bd00fd003e005888f000e02ec025884300f201dc0538899112207ec00740158012002c44780070176012c42188930286275c007889d04920b4400a807900ee16ca00ac00b111e001c44981430176012c42180590956265c24c803b00e2)))) (q (q (ReplayFast.packedGroup 6 0xa2c16b80a3028a022c37f8007084e051c1ad8812828f0a2c16b80a3028a022c37f8007084e1bfc04580db06ca051c30a86190c66189c23a821d1251051e1b286ff01160aa4145812f01de0dbc299852d0ab213f40a7878d0eca087414a84290b21036e1ad8810800f036c2f58785105e06941f984050316001c37140db8552051c1b285870c621e2c3b180db1069051e31488230f021d5c410838908ea29542f1414581460aa414582d70c6e20cc414812f06ca03bc1b7852d09fa20a41b2880d01161bfc3c78769043a0a5423a8145034220fc21486ec828b0e244df414387c2097c4c98465048104be2ef8247025226dc09740ed87ca0e1c0764137826e121c32b4137890e19dc24381430842051409b8146828b051c3378145000223a4032413985de04e20d4c22d035205a600782a6828f11bc000866f08fe15fc2a7852f02d2108c032887b028d05a60f985dd02d107ce3d887bb0f3224843d2419985fa06620f8c23508a211fa0f6c7b502ca1ea20f4c995002214ea0aec487090a1d12039c2b700e502a6054815c81930a6c06440c784c2031a0a7c471029d072624281c883cb121c37e41df85ca014e0298308827304e43d640df88ce037c4a941cd839a08520ecc7c907ce1f320eac46f0cb106de4a68678836703c441b41a788da11bc3ac418d88ca117c30080ea8253040c504824281ab1e243bf87830ece1e1a042c21d036d01de2438706800300040ec84210151013e10e81b2809311dc2644037806e0c841938880804f121c382400183d210a40f68001031a00040f683f70d2d0006242800103da1a22000c00103da077a000c00107c607a40f683f7071a037401381710cc211dc024823d08ce012c4a740498c7e0b4c47e82a90cce076c16b821d052a07dc4f58502804f07a4000828b07c6246c0138241048e014c02d81d4800307b40008155000207b40f480dd07ee01dc027804903da00041fb81c880930fdc0f681e901ba0f8c2438745043202140b8888709e214d4024896f03c9021648d82f106ea03bc09d811f0f7a0d944b7852d125e1f12027c1c900ee121c3a2861f043203c41ba804985ee109c3d44001800207b4024848501aa07b4000847703d2037401383e310121d3436b8279009e05c40f086bb110e17f427784e909c613f4042877b056e26440d3408583420a640e1811f010a04f206ac1ed0002037409484850e9a188c13c80f10e3213c429a85730ff500060f68909000211dc0f681e9071a0f8c23e804f02e2078421380d505ee159c077813f14220b5416b84bb07b103561fb8690809f11dc48d8427009e0b7c0ea82e4809f17a4366804f027d00060f68001121100963948302800303740f481ed07ee11f4000817101aa221c2788535084e009417b8690804b009402b862c81ab184c01282f7084e1d42000c3e312360bc421380d50b36000410c837501e2181a000c6bf0c261d4404380f1000107b621081e983d200820f5c6cf01e2063e0c784f083d30f8c211806507ea03740f4869508de16dc23b81cb03ea1a6c01986010f46253a0f4c0dd0cb5079e243876a838f12140e341e58f2a0fdc3de41e3834a0b520f0c04d00a204fa06ec0dd096a077e243867907ee19aa06ec42101b90776160875a83b7270431f41d983b2095434441d987ee0fbc35641d791aa193a0cac02f003a0612054c0a9032a02a434140dd896a121c06e41cb87b61b441ec41c9890e1c2a0e3c4870c3d02d605a89ca83830ad416941bd845619ca0ddc485090e1f220dac21d034206ca0b5c16b036906de0d0841083670cd41b4812110c20e0a05ac12113ed00ee01d8343068e213a039c2b9016a068a037c2310095019633f806500de01cc15b82a5032f064c16a4189824a003c006800282a712143a64073831201cc03281b3032210ac0cb868b090a1fec36b81530e2106ce345818900ca01bc01088fd04ea12142f881650fc5065e0cb862480e70194045806f80de19fa009c01300e5002e009800a8213004c08441ad80260e3a0d3c0130359069600982028347004c365419d80260e7a0cdc013148d0536009814c8327004c4bb40b9802602e2018c013006101be0aa806f0f32108c3c8879502d214b44bf87970ece10643cd41918856107400d418f8a6a20da0b4c79110d61e520b2c5f902d9034e22c80d282a705cc07885730a6614dc2a984f3047208ec22a887c80df121c345406580ca108c03740d787220a5a037c7d102aa01940c4819100f61ff4406836702ca1c4c10d842b0db205cc06b806f0905035e2348477100e0e1c29e406f86ce12d43a781730552035c3128153024201bc4c4829681af004c15d82a901ae047c4ba41658dfe1d3c21586d906ce107440583890342059415480a282cb087414a850102ca14fa03dc4850d110196032807b0fb61f943b687d70fba0d9c0b487910326066c2db8419096a0aa43f08749071211bc4f683890a7e14040ce818e8337064c1b387dd0fca1f7c1c383e708d610643f0853f0aea123c0c785010a6a15f425a87490336120c15489ed033b102414a419b88be1f6441b847f01de09d413c82430e1d064e10e821b0e921bfc387418f8a7e157c4d881a1084a1b4a0b4c4870fc901ee0328301031e064c341807b08320cf434084b503361fb43f8874b066a0e2410e846f02d227b20cdc3670336) (q (ReplayFast.packedGroup 6 0x107c09f8a17008a047413a805880ab0aec2db405380a6015412240298d5e198c33486b30d321a94014864108e60e2c1b380848033006421280190856107c04686690146001403a806a81470064214808d000a052203ac4890e8e087403a86210f7e1f4c3e38475071204841b4891e811b0064002841f026d0066002801880b711b40ea40198032106409b80a28033016c00c813708ee023409380a88033106c00c40a9841e190435986690c12044c35281a10242241a00cc393080a0062053c6930d4a1aac35981990d31016e002805a80c3121434b405b80b604dc030858f026e1acc35786630cd2182433d86a50716087409080d2814b04dc04e405b883e001402d406180c21d74238876480c311cc23a883080b70184211805b014e02a2030c0a500b7029c20c8061014e106402d40af883a04da054c13700c1029e00284270836029204ec09d0d69016e02d8485036d028e051867a814b04dc32086a50d66182435086630cd206d434940a38d4a1a64304866301c619a204ec4890cf5026e1c9826706ee0ba41b5406b8ed220cc420882900d608741b284750712116200cc4770b6e00641ec406b8c6e1e3c099876900d620ea030c0650e7a026c24487cb0f9e1efc03087b6813720a441f82fb0c6e20cc3c7813310521da441d896f0242035a020c041030d025e17e8096811b062c241400986ce002203ac4890f55010e172804280e712140f34059826e01640dd405b8376121c02d84850ed5016e0ac84850e8a1f143e681d90f7a08741b4838706f2166202cc4850be2121c0f683e300e20762007c00f11dd002617e8855001101460a5879e808f04ac09d40418082208c17b82fb102d010617c82fb102100ee180806880731214303402f880a01a2014c0db0d650016002828b148600a2002c0fd000900a600280fd008d001e4ef8416800b00e4002841900520014162828b0bea258c07f800708360084027841d01460c0404e803302520162014c0050836001c0238051000a1074180803b083e061401780288077011c028841f095e02aa003c5e7000b0a2c003804105160014023803b01fe0a14120822308420b1410482d705a6082c4e681030136108c180803300b203ac0544059923a24344698593110900ee01d804785160234169403b800a01041458209008e01442108319007601a2023c005051608240208051008e0f6c210850f0309011e0288421095d010614582d70892001201cc28b000d001600280390d6500ee51f8306807312143584007800e011a002c0050516011c0028007851628e2002c28b000e258c4f4800500720014003803b00ca0a2c12380ff04820004162804f00820c0404e80330146247446988850206164c486404f85160b5a020c28b048e0904111822513d20004051842b019207bc4f9818d063200dc21b8147028900ee145800712c627a400284050073109c21480390e71001e00383b9000e05f4145800505ae028c0f7821102fe023411f80f7015e06b401d84270dfe264c02c8319006e022c01c815280770ed40034039890a076c34f86a30c0e199c0278690800f0014202828b01460234028800700e500a618d8068800f10ac180828b05ae028c0f781b1080a0004032803713be00cc0794005800e09d400282470482118c01480ff007610a41dd84270b36010413a824108be258c232816b04ea0b5c13a8241044627a44e680388077001c002827500ca091c077802100b61a62002c171000e00ec214807504ea0b5c0fb808b0d6a190435780050cd101d6014800704ea00ec21482d7014607bc10880af1472023407b817f035a08fc37f899300b311dc02583dc8077001c13a8a3900b20b5c05181ef011a03bc02881b1136e00840148007007601ce0c2802f060e0c54034c03700c900ee162823308560c0401d880d0fe2201c40080ed0fc90166003827500b20b5a02dc0730d550166014800704ea1bfc4c980a3011a01440e7818502c6193201dc03713be01640a24039858a08cc14184f9093e13dc26282750482258c0518129018e041403480bd007222c446388c904e222ba014c00704ea00a401d8047848e011c020c95d01a20b5a01dc00704ea28e4014c2c5000e09d4052824701fe100c20282410446117c232896313d20e34119810f05ae028c21389cd03de04a4064809d08520844014833d0076016c12f403b817601d420183bd00761ad4020868a807700ec34940a5876a101202cc1cb02cd0106020803900d1010602c88cb11da240c4918041014d0166218843300b20294085405980b209d425584f50652165c14040a5850613e4103408d8486031c08e4037806e0312034c28309ea13e44d6849f011a01a405e80a5117a22b424d88be820b041414184f5096e050c0a780bf02a1072e24f84f90505059e05e8329065a234a0a7c8451092278c4234147865a0c8c0974145911621dc204888c8287217c43489e310c904be4a58949081224e206dc693066a1a92039c2fb10e21772003c0a305160b5c045800700ca18943be8427085204bc3f286d9031603fc0d08087013a2332003c0a30516022c37f814505ae001c213814701b610a40c5807302861b8c06787850c56204c0d0883882870d941c68477055210a40b3814303960c3402583b5042e091c077836f0a5a13f429c837b08ea1cd432386c0828f) (ReplayFast.packedGroup 6 0xbf401d864509be017a01dc6f70d86020430b4031890e007409b8485083219e200ec4b5003900ae475864e803b000c0038037000e09d4043881d033500460368692801728dc0d140078026001c015800b00220adc00e81d10bfd007600980070056002c006807d00220adc18781a28023004c003802b001628dc0f1400b8026002c2168013000e00ac0058011056e17fc022840500e20c6401d40118906014400e85fe801712d40098007005628dc2128419032e004415482b708ee016c0cd8119140200cc23f8047023e286c2bf80df010600340d3800b08fe15fc27f854113920352008ca3703261004225400b8d6e1bc438a871f0e4a1be4328821d03420a5428285470ecd001e06e800108321cf400384770022120c00587b2805712d403a801307e2023424286610d22181c34b802b05fa13bc018855308a60e8a04ac2b7054a078a03ac42500e90236006809480eb12d4046809700b611fc03a80670afd025e046800d0c920034321846f02ca192a04ac4850ca5023600983f10026021c006864f0cca181434a81eb0d35022e1b283ac810f0a8c2c48205041627d2042c2890381020607883b280eb18ec0b2863c80e708c426c40138842004c2ed406d819619b2035c2bd0eb5014e23c82bd02ae23d2021c485038e121c3da803d0e15005e15c82d4802712d40068043085201ac00b841b026e1084006801300a2121432f81370de617c439980e50b3203bc029857e80d710a42428017083604dc009846f08fe15fc2758421001a194c35885ef00a713fc09d811f0c7e0a643338051856e162442c813f0162033c07a821108be1aea026c4850e35005e00b800d0087108401b403d81e2113c2fd847e802f10840068013090a00f43aa86f30c2603c42f8847f0afe13ac2978016807b121434b846f090a0034009803d0e2e1c4423f82f70afe14bc02b8726807b1214303846f0026161438c4037890a007a018c0f113f61c62015c6970e32181a00fc8630ca5005e2ca82370b6a1d52009c41b00010036001852900060a1c040801f084a007c0158421007a0654001821f001a11e41b5881f0a0e005c009402b803e1094015803d000611e410f89a3050e0774515826f032a0444200806511b200da015c421003f00f4018817d0006176423c821f0856077c0158043009a007c032804b006d013600185d9050e087c087887e808700f4018817d080900c6001821f024e00f437f847900861454028804d01ee03fc257841b0062109c02980dd0151014e0aa80a90c06041c243848500e606843da87a905ee24da026c03d0086007c026800280a300f4021801f0006013407f83b5095d013614386ff0eb6030408e404380061bfc143821f024e00f423c826b0582288c015887f037a026c2ed80a8807b000c14389e88057000c01e86ff08f200ac060848280570a1c10f814100da00ac2d8403d80060a1c23c821f04de043c2ec800280630ec4021400b85da1752001c00b0116000a007c6090d26021c320400787c602ac1f54003801e002c1108003127e209c0038425032a00f40058221000624fc0078007084a0654006813f03c20dac05680310309001e001800f000e002c0c8841d026e0522003c00b0006088449f800703a603f409f40078016000c0078221127e209c0ca8007007b040407c896102b600c60b084810541001e0058221000624fc007842d032a003441385df027e078408d8305080a01940568181000e00da007c421084e000c07e800b0006088449f892b02fa177c0f4841b076a0ebc1dc813f023604dc04f80b30bfa0a8424083d9134600dc02840038006108c001841d0149000e02684250016003c026822108ee000c21481a902d2004441380f701fe00c408482eb1431000e02684250016003c026841f026e08842fb800302f606e403a847700a6000c110882714a202e405d858f02e208cc03280210082012c48e88df00d6234c01e813501b2023203ac00b009a08842fb840480a7088441385bd00a60b8c0a6404d801e0134005822102d2004423b882701ee03fc084846712c20bac1f0404d801e002c0018075084216dc026841912d501d600581e900ea01340af8085080a02aa042c221031223ba03ac00b08ee08841c6817908ce106c4a888ee801f003c2128085001e002c1108169035604dc2148074810b003c2128084811b18c431786270c52025c31a40858016088400785f7083e04dc03ac73d0d66029c35a842f0d5d01ae0ba8036801f01ac005822102d201d4007815f0232258a03ac419003101ae00580030142088403586410c121a4c35086af010e1a6403a82a7024a00b44b6831b0d160bdc18888d080eb1a6432086930d4205c40cf81c309c214c4490868a80d7006420c8136809b08840c482a68033176c04e400b8032002c49e80fd0bea00a411189cf0132109c0c2402981fa0a2c2fa82d7027e01340e6401d88b6120416a80b11422007450f400b801600a400c400b88420064005802981fa04fc09d812b044a09140e9800c801700640058477071a03f4023822501bd002e005802907fa006407e813f00b301941a589d9063200da014c4270017016433d802900b2006407e8a37027e04ec035809503a6002c016812a80d71cf41fe820f0602010448e82cf127500a602c8429083600a202cc137003203f420e813b0836))) (q (q (ReplayFast.packedGroup 6 0x114003823904320042005c0250905001e0b985e1006d001601280548007001c002800300d9001e077813f0016024c067808f019a02cc019813b0052013c00b80250b1204ac0038023016e06bc01680e901be0ce4010841b10a201a2005c00b006100860108056806300cc01482d50062084202bc42d006a0eac097814500ae03ca018c0250d7500860188021071a01f2018c0310025017e039833880af0c7c02f4011802201aa019c42300ba10642108001004e0d0401a8389066a01e41be85430a8a154429885230ac229240198349074e06fc212805700c5000600086aa80fb0004357407b80021a9a007c001001d01e6000858e80ef0004089407580022952038c0010e4501be00086da80db0004304406780021c32032c0010ba1018e00086e080c30004334405d80021a4a02cc0010d41013600086b8808f0004320404580021952021c0010cf501060008662807f0004315403d800218a200dc0010036109c355403b8bfe024c216403580021aca014c429085600cc214842b060206e409682c5084a0084202891d00c61314261849d094e00ec09f88d3017e022401f8035125a00a4442403b93b2074c0e88885125a030c49d403782e608ea018c3ed00bd009e00086a480070134000c0450002000c0138061090e19bc2c185350afa25fc09c836d084601fc0008918804f10640384003800201b401b8421000601842bf80dd0062009c000800d0076121c30e860b00ce184201dc487006e000c21080610afe14bc06e80310002003401e87050e0600ec0324037806e000e02180030062003400084870cde1cfc382861d00821f02021c031001a00042108485090e07240ae81c702461f14020c0f112ad00c6000800d0022000c01881d6804f1094013803781ba0044000800d0085009e212800300de0fc2012c04100020094006802708420722013c0410002009423b800d00ee0094020803700020034023802b08d2019401381e500b20ea40b2403787de0192012c04100020094018c4210bb500960208479004a00dc24380010ce90096012841f00ea0104000802b08f211dc006848709be121c000807900621cdc39d81770e8100c62438279043221cc02e84f10f4e00c434e407980021e943e0873f10e613c429a856900c901d6020806f88420112020c0250836009420c86a108ee1abc032895b0e7a0c44023804106020c644a14047883a009623b8479005601c42c7806f008e1abc012846900ca01d417d83e9102a086432f88e90eb901d63b1882f043215ea023c0710d5e0034391872b0ca2011c3894071800204da037c06f08421ad2037c4270d66163c23b86af001a11e42348655071601bc10c856f0ac2036c2e9406f8ec204343a9402b8d3200040364025870e0e2c41e401d801a00aa003c00d004900060038421090a0002003c007003a0112003c00d000d01b6243866e80c301b425a848701ba0044210800d08fe11b43dd8701084a0184364406d81ba00442cc406182e60182035c0070cc5013602686548073003413a82d30071018606e801108fe07c422685e0808b1214009c0010025001e00380448053045451c401f81e20d9c05a40018d6a0034329801f0d2e1ad434f80010c0e06cc01e853701ba13cc38c8660800317c4014800108fe15fc297854100fe1a8a014c6b50052106c3544029896a00a202fc68b00f61084032405b866a04844e584e912fe0e0202cc57710a6039a00fc011003d014e2ed811303061a9c02940558346120a015c27511fa00e2003c011000e00aa028c85713950116008816e80730044139402380de0c52008c00d0021004e2ed86b48023008c25a801103ae004c01184b50022109c0eb4011896a1a8434c80450022014420c80390d4a01e449089810ecd0116213804480a312d4022842700221ad41ad8038808b008c35540398aba1a2a011c00d0072174401c865500b209d401181dd00a20672011c4b5073a019401c802300aa1a6435282fb0a9a011202cc0390caa00e43048059084a00e435a8489007212d433d4059807212d41ce80650046015434c82fb08ae0112029c20f00a501561ce81830046083c08980538042101449340518d8e014a026c0f10d31011e1f488e8807312d400685db073a019406e83a9045e23a40224037815e00a6001800700520e74001800701fa0a2c070803901322772003c00704ea000c51b819b006e001a01cc0fb139d001e003801d0856000c51b839d083a006c2ff8093017201541fe8058803b108c00340038006011c01b801d007202ba023c423003900e601c83f5073a019201cc00300720adc15281e3003a108c02f801d0846014201cc01d008e00e4211803d00c100e600e84230071011e00e8047071201ac211804d08de121437d805b0e4101ae00e8423090a1bca02dc21d0115011e00e842b008e016c02fc05f090a1b7c01e860e80bf019c2bf859880b7011c028c39d090a166438d857f0bae0192023c0470832197c028860d007a1b72028c46f00ce05b2023c4190ca100ee17d8056806314d4435401d890e00740098675001a0074018806d007500c6243803b0062007400680dd045e176c09c897b008b106403c403b807600c406e801d090e186c3d0800d007a1bf201dc00d007601ac018403b890e007401d8485084a19e201dc01d0cde00c406e801d0026) (ReplayFast.packedGroup 4 0xcc213841d146e00ec0024007800200cc0248427000d00060198013001a003c00b8045000200d40048027000600a402e806d00ca016c0d28a3c801f005c000800d001e011401380350012086c02e8047007211040d082a9081e2904323400f800200d40078035002200240d080031396014427782a90ac200542db807c801f000c0138009001a0134037844113960cd427784e90ac225fc205845306f900060048033001a106c20f8053008a011c000805c8013006c030805d0066004c019800d091200240338071004e0da4024807d000e04340104009808e1224007801d001a002403d804300b2009c042800300821654274897f0ece008620d8034801f00cc0fb858900ed0026244801d008601640138003047613bc27484e312fe07143b3800f001200d200dc061012a0066019801880030d0410d84b50006009c019800d051a0004003817308ee16dc11c82a909de13a42b084fd14960a5401a819f00be1752004c41b0011005e244804280130034004803300a600cc02480068017002420e801a801310ac0058481057e10a451b80b9012204c409e829d03be04c4019804b022e00ba003c0090856001a008c00d00890026000873d00fa0e1c001805d004e00240154007801a000c000807d070e1cf403d8a0d0aae13cc03d8001008e)) (q (ReplayFast.packedGroup 1 0x261c090806c8007000c0008019004e003c00440038002006401e8003004e01d405a4001803200040058004801f000c0c789ca8013007c01f40058856) (ReplayFast.packedGroup 0 0x340228019000e0184001821b0002009c03a80390552)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15676 : (runProg 6 (evenMask 217) (s15676,get4 s15676 0) p15676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h100 h104 h112 h118 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u111 := (R (R u112 (R (R (R Z2504 u80 80) u104 104) u110 110) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2506 u80 80) u104 104) u110 110) 112) u128 128)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have good : Claims4 f s15676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5696 u100 100) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1207 u20 20),(R (R (R Z2716 u84 84) u100 100) u124 124),(R Z4716 u124 124)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6856,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1417 u12 12),(R u127 (R u111 Z3256 111) 127),(R (R (R (R Z5130 u20 20) u84 84) u100 100) u109 109)⟩,⟨⟨Z483,Z7309,Z483,Z483⟩,(R (R Z1759 u100 100) u106 106),Z3593,(R Z5343 u107 107)⟩,⟨(R Z911 u84 84),(R (R (R Z2319 u46 46) u47 47) u61 61),Z3861,(R (R Z5549 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5766 u106 106) u109 109) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1268 121),(R u126 (R u118 Z2809 118) 126),(R Z4989 u124 124)⟩,⟨⟨Z298,Z6893,Z298,Z298⟩,(R (R Z1495 u94 94) u125 125),Z3357,(R (R (R (R Z5163 u20 20) u84 84) u107 107) u124 124)⟩,⟨⟨Z609,Z7493,Z609,Z609⟩,(R u40 Z1824 40),Z3665,(R Z5387 u107 107)⟩,⟨Z1032,Z2576,(R (R Z4128 u20 20) u84 84),(R Z5598 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5869 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1336 u94 94) u122 122),(R u64 (R u40 Z2886 40) 64),(R (R (R Z5071 u20 20) u84 84) u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z6934 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u127 Z1597 127),Z3469,(R Z5220 u124 124)⟩,⟨⟨(R u7 Z707 7),Z7774,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1924,Z3735,Z5438⟩,⟨(R (R Z1098 u30 30) u54 54),Z2619,(R (R Z4170 u20 20) u84 84),(R Z5626 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1379,(R u121 Z2961 121),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),Z7156,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1692 65),Z3530,(R (R Z5275 u106 106) u124 124)⟩,⟨(R u65 Z845 65),(R (R u40 Z2055 40) u48 48),Z3806,(R (R Z5486 u109 109) u124 124)⟩,⟨(R u7 Z1143 7),(R Z2665 u119 119),(R Z4524 u109 109),(R Z5659 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5702 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1223,Z2735,(R (R (R Z4919 u20 20) u84 84) u124 124)⟩,⟨⟨Z268,Z6867,Z268,Z268⟩,(R u76 Z1426 76),(R u64 (R u62 Z3279 62) 64),(R (R (R Z5135 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z515 u12 12),Z7333,(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1763 u106 106),Z3606,Z5348⟩,⟨Z915,(R u57 Z2512 57),Z3868,Z5573⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5786 u106 106) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 Z1276 121),(R u126 (R u118 Z2816 118) 126),(R (R Z5019 u106 106) u124 124)⟩,⟨⟨(R u7 Z309 7),(R Z6900 u119 119),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1553,Z3375,(R (R Z5180 u20 20) u84 84)⟩,⟨⟨(R Z650 u109 109),Z7523,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u40 Z1831 40),Z3691,(R (R Z5395 u109 109) u124 124)⟩,⟨Z1054,(R (R Z2586 u54 54) u58 58),(R (R Z4136 u20 20) u84 84),Z5605⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6718,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1341,(R u118 Z2917 118),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z6947,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,Z1612,Z3489,(R Z5238 u107 107)⟩,⟨⟨(R u7 Z722 7),Z7821,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1949 u46 46) u54 54),Z3756,(R Z5443 u100 100)⟩,⟨Z1105,Z2634,(R (R Z4178 u20 20) u84 84),Z5640⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6780 u80 80),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1388,Z3018,(R (R (R Z5113 u20 20) u84 84) u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z7195 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1700 65),Z3563,Z5307⟩,⟨(R u65 Z853 65),(R u57 Z2095 57),Z3824,(R Z5506 u124 124)⟩,⟨(R u7 Z1149 7),Z2669,(R Z4602 u107 107),(R (R (R Z5664 u100 100) u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5715 u106 106) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1231 u84 84),(R (R Z2744 u54 54) u61 61),Z4939⟩,⟨⟨Z287,Z6885,Z287,Z287⟩,Z1461,Z3324,(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z7416 u80 80),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,Z1773,Z3620,(R Z5360 u100 100)⟩,⟨(R Z941 u20 20),(R u121 Z2542 121),(R (R Z4052 u20 20) u84 84),(R Z5587 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5809 u107 107) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1282,Z2828,(R Z5045 u124 124)⟩,⟨⟨(R u71 Z319 71),Z6918,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1576 u63 63),Z3388,(R (R Z5187 u20 20) u84 84)⟩,⟨⟨Z654,Z7610,Z654,Z654⟩,Z1873,Z3710,(R Z5415 u124 124)⟩,⟨Z1072,Z2596,(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z5611 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6731,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1355,(R u57 Z2941 57),(R (R Z5084 u20 20) u84 84)⟩,⟨⟨(R u71 Z366 71),Z7009,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1637,Z3503,(R Z5245 u124 124)⟩,⟨(R (R Z783 u12 12) u48 48),(R u40 (R u7 Z1984 7) 40),Z3778,Z5461⟩,⟨(R u118 Z1118 118),Z2649,(R (R (R Z4184 u20 20) u84 84) u124 124),Z5647⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z6810,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1392,(R u57 Z3032 57),(R (R (R Z5118 u20 20) u84 84) u107 107)⟩,⟨⟨Z459,Z7241,Z459,Z459⟩,Z1712,Z3569,Z5321⟩,⟨Z864,(R (R Z2160 u44 44) u58 58),Z3835,(R (R Z5523 u100 100) u107 107)⟩,⟨(R u71 Z1167 71),Z2677,(R Z4640 u109 109),(R (R (R Z5670 u100 100) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5748 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1239 57),(R u126 (R u118 Z2800 118) 126),(R Z4977 u124 124)⟩,⟨⟨Z293,Z6889,Z293,Z293⟩,(R (R Z1472 u30 30) u61 61),Z3351,(R (R (R (R Z5155 u20 20) u84 84) u106 106) u124 124)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z7454 u80 80),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,(R (R (R Z1816 u100 100) u103 103) u107 107),Z3649,(R Z5371 u124 124)⟩,⟨(R Z967 u84 84),(R u121 Z2550 121),Z4112,(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5833 u109 109) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1313 u30 30) u58 58),(R Z2850 u63 63),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z6922,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,(R u127 Z1586 127),Z3425,(R Z5206 u124 124)⟩,⟨⟨Z683,Z7671,Z683,Z683⟩,(R (R Z1919 u103 103) u109 109),Z3716,(R Z5433 u106 106)⟩,⟨Z1076,(R u118 Z2605 118),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z5617 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6746,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1372,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5093 u20 20) u84 84) u107 107)⟩,⟨⟨(R u1 Z392 1),(R Z7070 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1663 1),Z3519,(R (R Z5256 u100 100) u124 124)⟩,⟨(R u1 Z823 1),(R u7 Z1996 7),Z3789,(R Z5475 u107 107)⟩,⟨(R u7 Z1132 7),(R Z2661 u119 119),Z4356,(R (R Z5654 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6831,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1398,(R u127 (R u121 Z3057 121) 127),(R (R Z5124 u20 20) u84 84)⟩,⟨⟨Z472,(R Z7295 u80 80),Z472,Z472⟩,Z1724,Z3585,Z5334⟩,⟨Z899,Z2209,Z3841,(R Z5528 u100 100)⟩,⟨Z1197,(R Z2691 u20 20),Z4699,(R (R Z5682 u100 100) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5698 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1210,(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z4722 u124 124)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6857,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1420 u12 12) u20 20),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R (R Z5132 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z491 u106 106),(R Z7319 u119 119),(R Z491 u106 106),(R Z491 u106 106)⟩,(R (R Z1760 u100 100) u106 106),Z3594,(R Z5344 u109 109)⟩,⟨(R Z912 u84 84),(R (R Z2320 u46 46) u61 61),Z3863,(R Z5553 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5777 u106 106) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1270 121),(R u126 (R u118 Z2812 118) 126),(R Z4999 u100 100)⟩,⟨⟨(R u7 Z304 7),Z6894,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1496 u94 94) u125 125),Z3359,(R (R (R Z5169 u20 20) u84 84) u109 109)⟩,⟨⟨Z631,(R Z7500 u119 119),Z631,Z631⟩,(R u40 Z1825 40),Z3675,(R (R Z5388 u107 107) u124 124)⟩,⟨Z1044,(R (R Z2581 u54 54) u58 58),(R (R Z4130 u20 20) u84 84),(R Z5600 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6713,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1337 u94 94) u122 122),(R u40 Z2888 40),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R u7 Z340 7),(R Z6936 u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1600 u79 79),Z3470,Z5222⟩,⟨⟨(R u7 Z710 7),Z7801,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u40 Z1925 40),Z3737,Z5439⟩,⟨(R (R Z1101 u30 30) u54 54),Z2620,(R (R Z4172 u20 20) u84 84),(R Z5628 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1384,(R u121 Z2962 121),(R (R (R Z5100 u20 20) u84 84) u124 124)⟩,⟨⟨(R u65 Z424 65),Z7175,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1694 65),Z3531,(R (R Z5283 u107 107) u124 124)⟩,⟨(R u65 Z847 65),Z2083,Z3818,(R Z5497 u124 124)⟩,⟨(R u7 Z1145 7),Z2666,Z4544,(R Z5660 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5703 u100 100) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1228,(R (R Z2740 u54 54) u61 61),Z4924⟩,⟨⟨Z269,Z6872,Z269,Z269⟩,(R u76 Z1432 76),Z3318,(R (R (R (R Z5136 u20 20) u84 84) u100 100) u124 124)⟩,⟨⟨(R u76 Z522 76),Z7370,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R Z1764 u100 100) u106 106),Z3610,Z5349⟩,⟨(R Z916 u84 84),(R u57 Z2518 57),Z3875,(R Z5575 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5793 u107 107) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1277 121),(R u126 (R u118 Z2818 118) 126),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u7 Z314 7),Z6901,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1554,Z3382,(R (R (R Z5181 u20 20) u84 84) u124 124)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z7524,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,Z1834,Z3696,(R Z5406 u124 124)⟩,⟨Z1058,(R u118 Z2587 118),(R (R Z4138 u20 20) u84 84),(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6723,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1346,(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z5078 u20 20) u84 84) u106 106)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z6958 u119 119),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,Z1614,Z3498,(R Z5239 u109 109)⟩,⟨⟨(R Z779 u12 12),(R Z7832 u119 119),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u118 Z1969 118),Z3763,(R (R Z5444 u100 100) u106 106)⟩,⟨Z1108,Z2642,(R (R Z4179 u20 20) u84 84),(R Z5641 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6785 u80 80),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1389,(R u57 Z3020 57),(R (R (R Z5115 u20 20) u84 84) u100 100)⟩,⟨⟨(R u65 Z431 65),Z7207,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1701 65),Z3564,(R Z5308 u124 124)⟩,⟨(R u65 Z854 65),(R (R (R Z2131 u106 106) u107 107) u109 109),Z3825,Z5518⟩,⟨(R u71 Z1158 71),Z2671,(R (R Z4616 u107 107) u124 124),(R (R Z5667 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5723 u107 107) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1233 u84 84),(R u118 Z2755 118),Z4963⟩,⟨⟨Z288,(R Z6886 u80 80),Z288,Z288⟩,Z1464,Z3326,(R (R (R Z5146 u20 20) u84 84) u124 124)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z7427 u80 80),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,Z1788,Z3635,(R (R Z5361 u100 100) u124 124)⟩,⟨(R Z942 u20 20),(R u121 Z2544 121),Z4064,(R (R Z5588 u100 100) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z5814 u107 107) u124 124),Z35,Z35⟩,Z1288,Z2829,(R Z5049 u124 124)⟩,⟨⟨(R u71 Z321 71),Z6919,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1577 u63 63),Z3390,(R (R (R Z5188 u20 20) u84 84) u124 124)⟩,⟨⟨Z657,Z7650,Z657,Z657⟩,Z1876,Z3712,Z5428⟩,⟨Z1073,(R u118 Z2598 118),(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z5613 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6735,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1358,(R u57 Z2945 57),(R (R Z5085 u20 20) u84 84)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z7014,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z3505,(R Z5247 u100 100)⟩,⟨(R (R Z784 u12 12) u48 48),(R u40 (R u7 Z1987 7) 40),Z3780,(R Z5462 u124 124)⟩,⟨(R u118 Z1121 118),Z2655,(R Z4248 u124 124),(R Z5648 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6811,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1393,(R u57 Z3033 57),(R (R (R Z5119 u20 20) u84 84) u109 109)⟩,⟨⟨(R Z461 u12 12),Z7250,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1713,Z3570,Z5324⟩,⟨Z882,(R (R Z2161 u46 46) u58 58),Z3837,(R (R Z5524 u100 100) u109 109)⟩,⟨(R u71 Z1169 71),Z2678,(R (R Z4644 u109 109) u124 124),(R (R (R Z5672 u100 100) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5758 u106 106) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1242 57),(R u126 (R u118 Z2803 118) 126),Z4980⟩,⟨⟨Z294,Z6890,Z294,Z294⟩,Z1484,Z3352,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z7461 u80 80),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,(R (R Z1817 u103 103) u107 107),Z3651,(R Z5379 u106 106)⟩,⟨(R Z968 u84 84),(R u121 Z2551 121),(R Z4116 u124 124),(R Z5594 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5835 u109 109) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1314 u30 30) u58 58),(R Z2851 u63 63),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z334,Z6925,Z334,Z334⟩,(R u127 Z1588 127),Z3427,Z5209⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z7710,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R Z1920 u103 103),Z3718,(R Z5434 u107 107)⟩,⟨Z1077,(R Z2610 u122 122),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6747 u119 119),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1375,(R u121 Z2955 121),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z7072 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u1 Z1666 1),Z3521,(R Z5266 u124 124)⟩,⟨(R u1 Z827 1),(R u40 Z2042 40),Z3795,(R Z5478 u107 107)⟩,⟨(R u7 Z1135 7),(R Z2662 u119 119),Z4360,(R (R Z5655 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6840,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1401,(R u121 Z3059 121),(R (R (R Z5125 u20 20) u84 84) u124 124)⟩,⟨⟨(R u76 Z477 76),(R Z7297 u80 80),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1726,Z3586,Z5337⟩,⟨Z907,(R (R Z2210 u44 44) u47 47),Z3854,(R Z5529 u100 100)⟩,⟨Z1198,(R (R Z2713 u100 100) u124 124),(R Z4702 u124 124),(R (R Z5684 u100 100) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5699 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1217,(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z247,Z6861,Z247,Z247⟩,Z1421,(R u64 (R u62 Z3275 62) 64),(R (R (R Z5133 u20 20) u84 84) u100 100)⟩,⟨⟨Z512,Z7320,Z512,Z512⟩,(R Z1761 u100 100),Z3595,Z5346⟩,⟨(R Z913 u84 84),Z2507,Z3864,(R (R Z5557 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5783 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u121 Z1271 121),(R u126 (R u118 Z2813 118) 126),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u7 Z305 7),Z6895,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1497 u94 94) u125 125),Z3372,(R (R (R (R Z5170 u20 20) u84 84) u109 109) u124 124)⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z7502,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,Z1828,Z3689,(R Z5391 u109 109)⟩,⟨Z1046,(R (R Z2582 u54 54) u58 58),(R (R Z4131 u20 20) u84 84),Z5602⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6714,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1339 u94 94) u122 122),(R u64 (R u40 Z2895 40) 64),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z6939 u80 80),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,Z1606,Z3471,(R Z5235 u100 100)⟩,⟨⟨(R u7 Z713 7),Z7806,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u40 Z1928 40),Z3738,Z5440⟩,⟨(R (R Z1102 u30 30) u54 54),Z2630,(R (R Z4174 u20 20) u84 84),(R Z5629 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6764 u80 80),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1385,(R u121 Z2963 121),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u65 Z427 65),Z7176,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1695 65),Z3545,(R (R Z5290 u109 109) u124 124)⟩,⟨(R u65 Z849 65),(R u57 Z2086 57),Z3821,(R Z5501 u124 124)⟩,⟨(R u7 Z1146 7),Z2667,(R Z4548 u124 124),(R (R Z5661 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5705 u100 100) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1229 u84 84),(R (R Z2741 u54 54) u61 61),Z4933⟩,⟨⟨Z270,(R Z6883 u119 119),Z270,Z270⟩,Z1447,Z3319,(R (R (R Z5138 u20 20) u84 84) u106 106)⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z7375,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,Z1765,Z3611,(R Z5350 u124 124)⟩,⟨(R Z938 u20 20),(R u121 Z2535 121),Z3881,(R Z5579 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5794 u107 107) u109 109) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1279 121),(R u118 Z2821 118),(R Z5033 u109 109)⟩,⟨⟨(R u7 Z317 7),(R Z6902 u80 80),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1556,Z3385,(R (R Z5184 u20 20) u84 84)⟩,⟨⟨Z652,Z7544,Z652,Z652⟩,(R u40 Z1837 40),Z3707,Z5412⟩,⟨Z1060,Z2589,(R (R Z4139 u20 20) u84 84),(R (R Z5608 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6724,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1347,(R u57 Z2939 57),(R (R (R Z5079 u20 20) u84 84) u107 107)⟩,⟨⟨(R u71 Z361 71),Z6972,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1623,Z3500,Z5243⟩,⟨(R (R Z780 u12 12) u48 48),(R (R Z1972 u104 104) u110 110),Z3775,(R Z5451 u100 100)⟩,⟨Z1114,Z2643,(R (R Z4180 u20 20) u84 84),Z5644⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6786 u80 80),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1390,(R u57 Z3021 57),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨Z436,(R Z7214 u119 119),Z436,Z436⟩,(R u65 Z1703 65),Z3566,(R Z5310 u124 124)⟩,⟨(R u65 Z856 65),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3830,(R Z5521 u100 100)⟩,⟨(R u71 Z1161 71),Z2672,(R Z4631 u109 109),(R (R Z5668 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5730 u109 109) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1234 u84 84),Z2764,(R Z4964 u124 124)⟩,⟨⟨Z290,Z6887,Z290,Z290⟩,(R (R Z1469 u30 30) u61 61),Z3337,(R (R (R Z5151 u20 20) u84 84) u106 106)⟩,⟨⟨(R u76 Z586 76),(R Z7437 u80 80),(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3642,Z5367⟩,⟨(R Z964 u84 84),(R u121 Z2547 121),(R Z4092 u109 109),(R (R Z5589 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5826 u109 109) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1310 u30 30) u58 58),(R Z2847 u63 63),(R Z5052 u124 124)⟩,⟨⟨(R u71 Z325 71),Z6920,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1580,Z3415,(R (R (R Z5190 u20 20) u84 84) u124 124)⟩,⟨⟨Z663,Z7661,Z663,Z663⟩,Z1879,Z3713,(R Z5429 u124 124)⟩,⟨Z1074,(R u118 Z2599 118),(R (R Z4146 u20 20) u84 84),(R Z5614 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6740,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1361,(R u57 Z2946 57),(R (R (R Z5086 u20 20) u84 84) u124 124)⟩,⟨⟨Z387,Z7056,Z387,Z387⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z3506,(R (R Z5248 u100 100) u106 106)⟩,⟨(R u1 Z814 1),(R u7 Z1990 7),Z3782,(R Z5470 u106 106)⟩,⟨(R Z1123 u94 94),Z2659,Z4328,(R Z5650 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6821,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1394,(R u57 Z3034 57),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R Z462 u12 12),Z7276,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1714,Z3581,(R Z5325 u124 124)⟩,⟨(R Z887 u20 20),(R (R (R Z2162 u44 44) u46 46) u58 58),Z3839,(R Z5526 u100 100)⟩,⟨(R u71 Z1172 71),Z2680,Z4675,(R (R Z5676 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1248 57),(R u126 (R u118 Z2806 118) 126),Z4985⟩,⟨⟨Z295,Z6891,Z295,Z295⟩,Z1485,Z3353,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z7466 u80 80),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R u40 Z1819 40),Z3661,(R (R Z5380 u106 106) u124 124)⟩,⟨Z969,Z2560,(R (R Z4122 u20 20) u84 84),(R Z5595 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5858 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1316,Z2878,(R (R (R Z5063 u20 20) u84 84) u106 106)⟩,⟨⟨(R u7 Z335 7),(R Z6932 u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u127 Z1592 127),Z3428,(R Z5210 u100 100)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z7741,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R (R Z1921 u103 103) u109 109),Z3722,(R Z5435 u109 109)⟩,⟨Z1079,Z2613,(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z5622 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6748,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1376,(R u121 Z2956 121),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),Z7145,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u1 Z1672 1),Z3524,(R Z5273 u106 106)⟩,⟨(R u65 Z840 65),(R (R u40 Z2052 40) u48 48),Z3801,(R (R Z5479 u107 107) u124 124)⟩,⟨(R u7 Z1139 7),Z2663,(R Z4364 u124 124),(R Z5657 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6841,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1407,(R u64 Z3089 64),(R (R (R Z5127 u20 20) u84 84) u100 100)⟩,⟨⟨(R u76 Z478 76),(R Z7300 u80 80),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1729,Z3589,Z5341⟩,⟨Z908,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3858,(R (R Z5530 u100 100) u124 124)⟩,⟨(R Z1203 u20 20),(R (R Z2714 u84 84) u124 124),(R Z4703 u124 124),(R (R (R Z5685 u100 100) u109 109) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5700 u100 100) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1222,Z2719,(R (R Z4918 u20 20) u84 84)⟩,⟨⟨Z267,(R Z6862 u119 119),Z267,Z267⟩,(R u76 Z1423 76),(R u64 (R u62 Z3277 62) 64),(R (R (R Z5134 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z514 u12 12),Z7332,(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R Z1762 u100 100) u106 106),Z3596,Z5347⟩,⟨(R Z914 u84 84),(R u57 Z2509 57),Z3866,(R Z5560 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5784 u106 106) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1274 121),(R u126 (R u118 Z2815 118) 126),(R Z5010 u124 124)⟩,⟨⟨(R u7 Z308 7),Z6899,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R Z1498 u94 94) u125 125),Z3373,(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z7520,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,(R u40 Z1830 40),Z3690,(R Z5394 u109 109)⟩,⟨Z1049,(R (R Z2585 u54 54) u58 58),(R (R Z4134 u20 20) u84 84),Z5603⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6715,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1340 u94 94) u122 122),(R u40 Z2897 40),(R (R (R Z5076 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z342 7),Z6946,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1611,Z3472,(R Z5237 u106 106)⟩,⟨⟨(R u7 Z716 7),(R Z7817 u119 119),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u40 Z1937 40),Z3739,(R Z5441 u124 124)⟩,⟨Z1103,Z2632,(R (R Z4176 u20 20) u84 84),(R (R Z5630 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6771,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1386,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5112 u20 20) u84 84)⟩,⟨⟨(R u65 Z428 65),(R Z7189 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1698 65),Z3550,(R Z5305 u124 124)⟩,⟨(R u65 Z851 65),(R u57 Z2089 57),Z3823,(R Z5504 u124 124)⟩,⟨(R u7 Z1148 7),Z2668,(R Z4570 u106 106),(R (R (R Z5663 u100 100) u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5714 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1230 u84 84),(R (R Z2743 u54 54) u61 61),Z4934⟩,⟨⟨Z284,Z6884,Z284,Z284⟩,Z1459,Z3321,(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z7404 u80 80),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,Z1770,Z3613,(R Z5352 u100 100)⟩,⟨(R Z940 u20 20),(R u121 Z2541 121),(R Z3967 u124 124),(R Z5584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5805 u107 107) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1280 121),Z2826,(R (R Z5034 u109 109) u124 124)⟩,⟨⟨(R u71 Z318 71),Z6903,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1574,Z3386,(R (R (R Z5185 u20 20) u84 84) u124 124)⟩,⟨⟨Z653,Z7590,Z653,Z653⟩,Z1871,Z3708,(R Z5413 u124 124)⟩,⟨Z1070,(R u118 Z2593 118),(R (R Z4140 u20 20) u84 84),(R (R Z5609 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6725,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1349,(R u57 Z2940 57),(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u71 Z363 71),Z6976,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u64 Z1626 64),Z3501,Z5244⟩,⟨(R (R Z781 u12 12) u48 48),(R u40 (R u7 Z1981 7) 40),Z3776,(R (R Z5452 u100 100) u124 124)⟩,⟨(R u118 Z1115 118),Z2647,(R (R (R Z4182 u20 20) u84 84) u124 124),(R Z5645 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z6798,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1391,(R u57 Z3022 57),(R (R (R Z5117 u20 20) u84 84) u106 106)⟩,⟨⟨Z440,Z7220,Z440,Z440⟩,(R u65 Z1704 65),Z3568,Z5314⟩,⟨Z859,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3833,(R (R Z5522 u100 100) u106 106)⟩,⟨(R u71 Z1163 71),Z2674,(R Z4636 u109 109),(R (R Z5669 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5741 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1235,(R (R Z2771 u119 119) u125 125),Z4966⟩,⟨⟨Z291,Z6888,Z291,Z291⟩,(R (R Z1470 u30 30) u61 61),Z3341,(R (R (R Z5154 u20 20) u84 84) u106 106)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z7446 u80 80),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R (R Z1814 u100 100) u103 103),Z3645,Z5370⟩,⟨(R Z966 u84 84),(R u121 Z2548 121),Z4108,(R (R Z5590 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5832 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1311 u30 30) u58 58),Z2848,(R Z5054 u124 124)⟩,⟨⟨(R u71 Z328 71),Z6921,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u127 Z1583 127),Z3422,Z5202⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7665,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1894,Z3715,Z5432⟩,⟨Z1075,Z2602,(R (R Z4148 u20 20) u84 84),(R (R Z5615 u106 106) u124 124)⟩⟩,⟨⟨⟨Z88,Z6741,Z88,Z88⟩,Z1369,(R u57 Z2947 57),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u1 Z389 1),Z7058,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),Z3517,(R Z5255 u100 100)⟩,⟨(R u1 Z817 1),(R u7 Z1993 7),Z3783,(R (R Z5471 u106 106) u124 124)⟩,⟨Z1129,(R Z2660 u119 119),(R Z4340 u109 109),(R (R Z5653 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6827,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1395,(R u127 (R u121 Z3055 121) 127),(R (R Z5123 u20 20) u84 84)⟩,⟨⟨(R u76 Z469 76),(R Z7294 u80 80),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1723,Z3583,Z5327⟩,⟨(R Z888 u20 20),Z2204,Z3840,(R Z5527 u100 100)⟩,⟨Z1182,Z2683,Z4695,(R (R (R Z5678 u100 100) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5765 u106 106) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1265 121),(R u126 (R u118 Z2807 118) 126),Z4988⟩,⟨⟨Z296,Z6892,Z296,Z296⟩,Z1487,Z3355,(R (R (R Z5162 u20 20) u84 84) u107 107)⟩,⟨⟨Z599,(R Z7472 u80 80),Z599,Z599⟩,Z1822,Z3663,(R Z5384 u107 107)⟩,⟨Z1023,Z2563,(R (R Z4124 u20 20) u84 84),(R (R Z5596 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5860 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1322,Z2885,(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R u7 Z336 7),(R Z6933 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u127 Z1594 127),Z3451,Z5219⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z7752,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R (R Z1923 u103 103) u109 109),Z3733,Z5437⟩,⟨Z1082,Z2618,(R (R Z4168 u20 20) u84 84),(R (R Z5623 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6749 u80 80),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1378,(R u121 Z2957 121),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),Z7150,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1689 65),Z3527,(R Z5274 u106 106)⟩,⟨(R u65 Z843 65),(R u40 Z2053 40),Z3805,(R Z5485 u109 109)⟩,⟨(R u7 Z1141 7),(R Z2664 u119 119),(R Z4462 u124 124),(R Z5658 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6848,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1415 u12 12) u20 20),(R (R Z3095 u44 44) u58 58),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106)⟩,⟨⟨(R u76 Z480 76),Z7308,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1735,Z3591,(R Z5342 u106 106)⟩,⟨Z910,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3859,Z5536⟩,⟨(R Z1205 u20 20),(R (R Z2715 u84 84) u100 100),Z4712,(R Z5695 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15676 ok15676)
