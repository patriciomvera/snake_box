import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s36632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 3422855203) (lf 8633895965198249279512) (lf 3422855203) (lf 3422855203)) (node (lf 15503777987) (lf 1026943872825852000) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 936849886958714892) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 614411) (lf 3285391) (lf 614411) (lf 614411)) (node (lf 15637815433) (lf 1035927981396901942) (lf 15637815433) (lf 15637815433)) (node (lf 8707854109071898083468) (lf 9150666041026793046100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1062978719843958954) (lf 12349374500) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1243006692703223812) (lf 100067638165515) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1080961229026328720) (lf 1026920782679015478) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 134702523580428) (lf 1744981) (lf 1744981)) (lf 1666396739890462770)) (node (node (lf 1269787) (lf 1008923973335646294) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1035930181091246134) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 1103512762401538096) (lf 123710025195727) (lf 123710025195727)) (lf 135255903944894))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 8633995044390051610648) (lf 15369281699) (lf 15369281699)) (node (lf 127557309087940) (lf 8634031101774372962380) (lf 127557309087940) (lf 127557309087940)) (node (lf 131407143297191) (lf 127553281785876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 981896880496263244) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 8855491115348650704982) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897103) (lf 8560081977201117233194) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295670933) (lf 126455917895782) (lf 14295670933) (lf 14295670933)) (node (lf 1098979476296319140) (lf 963882482523619404) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104422856248672326) (lf 1103473178237517846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2023543)) (node (node (lf 14832328853) (lf 1117012563415990362) (lf 14832328853) (lf 14832328853)) (node (lf 175926021586976) (lf 8855392018564662329398) (lf 175926021586976) (lf 175926021586976)) (node (lf 53332689952801) (lf 1103509465343000646) (lf 53332689952801) (lf 53332689952801)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 8855419023669752184856) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206375243971) (lf 8855464088253328293964) (lf 129206375243971) (lf 129206375243971)) (node (lf 15638257893) (lf 7453367393773962166294) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731785) (lf 981868290710913048) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 1026938374328189014) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206735) (lf 8855473106447699329120) (lf 15101206735) (lf 15101206735)) (node (lf 16040943791) (lf 936857586492899398) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171548823) (lf 1080963975187660854) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091735) (lf 981902378591273046) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 1103509462792863776) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 16577650871)) (node (node (lf 6375596059) (lf 1080990363466727526) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 8634103147273783115830) (lf 55530505150531) (lf 55530505150531)) (node (lf 9445746397716005126304) (lf 8559955857719852957704) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178773))) (node (node (node (lf 1237127) (lf 3490145) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 116560313548884) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920104516) (lf 8855419056655101018196) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1925227) (lf 127553684439066) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 117659288002646) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 1035953270164340836) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1103472077786349576) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856721) (lf 122058944790596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261025489527685140) (lf 1080976068271767559) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416639129) (lf 1080987067951743072) (lf 12416639129) (lf 12416639129)) (node (lf 1810651) (lf 1103490771497566246) (lf 1810651) (lf 1810651)) (lf 1941725)) (node (node (lf 2214846489) (lf 1080958478770372632) (lf 2214846489) (lf 2214846489)) (node (lf 15369674949) (lf 981901279482298452) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 111059801817096) (lf 15504007363) (lf 15504007363)) (lf 3326235)))) (node (node (node (node (lf 286731) (lf 3522871) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 954865385785163800) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1035953271103864932) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041038983332) (lf 130851279847436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044931881714614408) (lf 112162669690956) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6376005711) (lf 8634058128869695373398) (lf 6376005711) (lf 6376005711)) (node (lf 15906726093) (lf 127554355527716) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108257235091) (lf 112162266734668) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 1116992775226589238) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1103464382010146836) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007219)) (node (node (lf 12550660251) (lf 1053959969609433174) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 7822338321638029361206) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321431) (lf 134704134553680) (lf 15101321431) (lf 15101321431)) (lf 17249018097))) (node (node (node (lf 873787397950718084) (lf 3375437) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148121765) (lf 8043735262827291246616) (lf 12148121765) (lf 12148121765)) (node (lf 127557309087880) (lf 8486466156383682871372) (lf 127557309087880) (lf 127557309087880)) (node (lf 9076843046387410583718) (lf 87970996813846) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 1053954474534322252) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040845519) (lf 8486529214475047567450) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090855) (lf 8560199070791429079082) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 30238247673875) (lf 128654940913675) (lf 30238247673875) (lf 30238247673875)) (node (lf 1098979476296204436) (lf 1035940076561678412) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631447) (lf 1103503964563554326) (lf 122609976631447) (lf 122609976631447)) (lf 7986798679)) (node (node (lf 14832279693) (lf 1053965465221333003) (lf 14832279693) (lf 14832279693)) (node (lf 5033746499) (lf 8412679167994082541622) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 16443375696) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293449))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 8486529178191163850776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 9150621000632472748108) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016103) (lf 114359276273686) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436219409) (lf 1035911484024225803) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 1117010366875762774) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 9150621013826612281444) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 1071965575314260038) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 126456320548966) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 1053959972629332054) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 1103478676735262756) (lf 122610379350219) (lf 122610379350219)) (lf 25233924214)) (node (node (lf 10805829787) (lf 1080992562489983082) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 9150620988537844842550) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 82472499068936) (lf 6913040483) (lf 6913040483)) (lf 3162391))) (node (node (node (lf 9739988966106397196292) (lf 3424613) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 125356406571108) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082885) (lf 8634085149367948017748) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 7674638256163890004000) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812127763) (lf 123156846141536) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 1053968768185483366) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 1103486371437723656) (lf 5839151171) (lf 5839151171)) (node (lf 9445818464107210014928) (lf 122059347443786) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88520954929301) (lf 963886874261880843) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614280857) (lf 1080989266974998628) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832804045) (lf 1103503965637296166) (lf 14832804045) (lf 14832804045)) (lf 17249001663)) (node (node (lf 6509830161) (lf 954862087250280472) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311429) (lf 1053958873520357460) (lf 125907840311429) (lf 125907840311429)) (node (lf 8634112179769926238370) (lf 81373255860236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3522881) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1026922979823222808) (lf 15235113123) (lf 15235113123)) (node (lf 13356277897) (lf 1053968769125007462) (lf 13356277897) (lf 13356277897)) (node (lf 57731273252903) (lf 82473304375316) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11611021453) (lf 3424627) (lf 11611021453) (lf 11611021453)) (node (lf 1400875) (lf 123157785968736) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 8634085150467459645526) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 1071957877524906022) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268876933) (lf 117659824873558) (lf 10268876933) (lf 10268876933)) (node (lf 12550856883) (lf 119859251150938) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364932) (lf 1103478675661520916) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1859795)) (node (node (lf 14698373275) (lf 1008926172358901850) (lf 14698373275) (lf 14698373275)) (node (lf 12819325087) (lf 8633995060882726027318) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 134706147819630) (lf 14967070935) (lf 14967070935)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 8634031073187070640152) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 8486484170782192386124) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 91269531746326) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433759) (lf 126452897726475) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 981901278542774356) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 9150621008329054142554) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 104465416306736) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447000599) (lf 136351522422795) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579116744491030) (lf 963886880570130516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568553951382) (lf 1103473178505953306) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712130791)) (node (node (lf 120956615032972) (lf 1035953265466703883) (lf 120956615032972) (lf 120956615032972)) (node (lf 15235326147) (lf 9150548930943806783542) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490641) (lf 16443572328) (lf 141302345490641) (lf 141302345490641)) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 8634112137980363456536) (lf 12282290339) (lf 12282290339)) (node (lf 1053962173398221003) (lf 8265105231896812109908) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175145189) (lf 8781695096670051434518) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026940557) (lf 12081004551) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 1053962171115716698) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579089) (lf 9150639029324633423974) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 14899675230) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026202252887867526) (lf 136351925198968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 1026940573888315482) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1103490771363348516) (lf 120410684874907) (lf 120410684874907)) (lf 1153058410315284664)) (node (node (lf 10671579287) (lf 98967590469656) (lf 10671579287) (lf 10671579287)) (node (lf 14295802051) (lf 954875283671515212) (lf 14295802051) (lf 14295802051)) (node (lf 7181492323) (lf 87970057289736) (lf 7181492323) (lf 7181492323)) (lf 3326231))) (node (node (node (lf 1188963496839159814) (lf 3359079) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416589989) (lf 136351522848888) (lf 12416589989) (lf 12416589989)) (node (lf 130306155323589) (lf 8634103163766457532500) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407546245291) (lf 12349341728) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013707411) (lf 126455380754443) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660497424) (lf 1117021361992040554) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14295916739) (lf 1103496267042521096) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464106941382832) (lf 130857453863016) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 88520954912905) (lf 1026937272333533268) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 1117019163505655910) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 16443064362) (lf 53332690034775) (lf 53332690034775)) (lf 16577847519)) (node (node (lf 10805780625) (lf 1026919681288339480) (lf 10805780625) (lf 10805780625)) (node (lf 56630687948871) (lf 1008923976758198358) (lf 56630687948871) (lf 56630687948871)) (node (lf 1603338648727339076) (lf 7305604284502109274124) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 160535408844834) (lf 1116994972370796568) (lf 160535408844834) (lf 160535408844834)) (node (lf 15638077637) (lf 1117021362931564650) (lf 15638077637) (lf 15638077637)) (node (lf 108203214782563847118798886) (lf 87970862596116) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472325) (lf 3408249) (lf 13758472325) (lf 13758472325)) (node (lf 129204361732267) (lf 131953878990960) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 9150611998930776129622) (lf 14027448519) (lf 14027448519)) (node (lf 8855504637150434525356) (lf 111061815083046) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108257235077) (lf 123157383012448) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824083) (lf 128655344173162) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653250196) (lf 16442884116) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2040053)) (node (node (lf 981886983952621714) (lf 1035947767908483083) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516145) (lf 8265096208204882935862) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 16443277380) (lf 14967038159) (lf 14967038159)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 8634040080386325397528) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 8855446073854818779212) (lf 113813212455107) (lf 113813212455107)) (node (lf 1621357445551800420) (lf 12349259798) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1187857) (lf 102264783036440) (lf 1187857) (lf 1187857)) (node (lf 130303739125901) (lf 1053958872580833364) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716473473078771728) (lf 8486529217773582450784) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194287) (lf 12752191550) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546408279781031942) (lf 1008906381149601846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 1035944474608189524) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 1103473178908606496) (lf 1794139) (lf 1794139)) (lf 2023639)) (node (node (lf 2214846487) (lf 1080989262411497483) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 8412724203990356328502) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 6493920521460625080328) (lf 141302345375905) (lf 141302345375905)) (lf 3211535))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 9150666008041444212760) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 8855401042256591503444) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081641) (lf 7453277323980437848090) (lf 16712081641) (lf 16712081641))) (node (node (lf 11879587985) (lf 112161729863756) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1035951071141085280) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 1103463281693196296) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792259289136) (lf 1071984267011932264) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 18143619768341) (lf 1035940073541779532) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 1117012566435889242) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990912328639266970) (lf 1103503965503078436) (lf 990912328639266970) (lf 990912328639266970)) (lf 2105581)) (node (node (lf 14966579351) (lf 963864888458526744) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 1053954475473846348) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 12349145096) (lf 15772459235) (lf 15772459235)) (lf 3522841))) (node (node (node (lf 1253513) (lf 3391851) (lf 1253513) (lf 1253513)) (node (lf 15637880997) (lf 963870387358842934) (lf 15637880997) (lf 15637880997)) (node (lf 8117504253868195217548) (lf 8855473099850629562452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 129207851638955) (lf 111061412429856) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161207443) (lf 131952939163760) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 954863188640956470) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1103512759717183496) (lf 14430134419) (lf 14430134419)) (lf 974899)) (node (node (lf 828750302635278484) (lf 1053958868151468043) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 104466155454618) (lf 918836590779400246) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001951) (lf 1103492971191943216) (lf 53332690001951) (lf 53332690001951)) (lf 140753999085790)) (node (node (lf 1008894837821472912) (lf 1116991673835913240) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736550504854511622) (lf 1080981570796257366) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603338648727093284) (lf 7453250294686092181516) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8855256894083166552088) (lf 2886000675) (lf 2886000675)) (node (lf 14430101703) (lf 1053965470590124128) (lf 14430101703) (lf 14430101703)) (node (lf 9003074085041039229092) (lf 12349177868) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 15637880969) (lf 1053942379906416694) (lf 15637880969) (lf 15637880969)) (node (lf 1695823) (lf 8265123247394833252438) (lf 1695823) (lf 1695823)) (node (lf 1071985919098699946) (lf 1044936279626416164) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1243039678052057092) (lf 12483723399) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466419) (lf 1035927981933772854) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1103496267310956556) (lf 46734814781461) (lf 46734814781461)) (lf 2023669)) (node (node (lf 1270031589404983306) (lf 1026938371845161046) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 4228309039) (lf 1053944579600760886) (lf 4228309039) (lf 4228309039)) (node (lf 15101321435) (lf 134702926594110) (lf 15101321435) (lf 15101321435)) (lf 2105593))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 8855355973274968883224) (lf 99517413499043) (lf 99517413499043)) (node (lf 114362498449544) (lf 8855392030659290234956) (lf 114362498449544) (lf 114362498449544)) (node (lf 9076870068535266394310) (lf 130851816718356) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187975) (lf 3539321) (lf 1187975) (lf 1187975)) (node (lf 129205167055019) (lf 1008918478260535372) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 9150639020528540401750) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897071) (lf 12349423658) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283269) (lf 126455917625355) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319124) (lf 981896881033134156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104422856248672278) (lf 134702523662358) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121147495)) (node (node (lf 14832328845) (lf 1026943869403299936) (lf 14832328845) (lf 14832328845)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 1103512763877933126) (lf 193520556818512) (lf 193520556818512)) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 9150566928849641881624) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 9150611993433217990732) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145191) (lf 108861718052886) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473609) (lf 1008889888475185176) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1035945573582946390) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948559) (lf 9150621011627589025888) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 13289062470) (lf 16040911055) (lf 16040911055))) (node (node (lf 118209782161559) (lf 1116992772206690358) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 1008923976355545174) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 1103512761327796256) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 2039929)) (node (node (lf 4228112407) (lf 1080990361923141643) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 8855464076158700388406) (lf 55531042021443) (lf 55531042021443)) (node (lf 1153045214564843680) (lf 6493929528659879837704) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195157))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 117659825176662) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920104460) (lf 9150566961834990714964) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076604459) (lf 90170691190816) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1543675923) (lf 119858310889479) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 1053967668673855588) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 1103473177297993736) (lf 5704933443) (lf 5704933443)) (node (lf 132507057660081) (lf 122059079008326) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261021641035644936) (lf 1080976069815566412) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711622839) (lf 1117015864970772576) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 1103492970520854566) (lf 15101305045) (lf 15101305045)) (lf 140753864851676)) (node (node (lf 6509830175) (lf 1116987275789402136) (lf 6509830175) (lf 6509830175)) (node (lf 14295801989) (lf 1008922877246570580) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 122054918258696) (lf 15504007331) (lf 15504007331)) (lf 3178789)))) (node (node (node (node (lf 548875) (lf 3244351) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 963872585039921176) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 1053967669613379684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 6493929535256949604372) (lf 1892455) (lf 1892455))) (node (node (lf 1207006482650996746) (lf 3506545) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1044936279761125512) (lf 116560716202068) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449747535) (lf 8855419057754612645974) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 130852890460196) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147925139) (lf 112162266251275) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 112162669756492) (lf 12550840499) (lf 12550840499)) (node (lf 1531270608053633044) (lf 1103472078591655956) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023651)) (node (node (lf 14698143899) (lf 1053959967663112203) (lf 14698143899) (lf 14698143899)) (node (lf 105015911309471) (lf 7896125297933001785398) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321423) (lf 2007224) (lf 15101321423) (lf 15101321423)) (lf 17249018081))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 8265096191712208519192) (lf 11611185285) (lf 11611185285)) (node (lf 127557309071496) (lf 8634040108973627719756) (lf 127557309071496) (lf 127557309071496)) (node (lf 9076870068535266164902) (lf 8560009908611962896406) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 1080976072298594380) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8781650092566125297862) (lf 8855464095949909688410) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 127554758180906) (lf 16175194347) (lf 16175194347))) (node (node (lf 47830433718291) (lf 131953476034672) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499191) (lf 1053954475071193164) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1103509462121775126) (lf 122609976533143) (lf 122609976533143)) (lf 7986798647)) (node (node (lf 87971266199692) (lf 1080987064931844192) (lf 87971266199692) (lf 87971266199692)) (node (lf 13356277955) (lf 8486466144289054965814) (lf 13356277955) (lf 13356277955)) (node (lf 193520556703776) (lf 1103509466014089296) (lf 193520556703776) (lf 193520556703776)) (lf 3326217))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 8634103130781108699160) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 8855491109851092566092) (lf 129207314768067) (lf 129207314768067)) (node (lf 1908967) (lf 122055857782806) (lf 1908967) (lf 1908967))) (node (node (lf 9731940489) (lf 1053925884748972056) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 1008926174841929818) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 8855491123045232099428) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913489) (lf 13557497930) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 126456320278539) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 1080981570393604182) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 134702523777060) (lf 122610245066955) (lf 122610245066955)) (lf 25233924200)) (node (node (lf 10805829783) (lf 1080992560946429963) (lf 10805829783) (lf 10805829783)) (node (lf 11953868503918561476612) (lf 8855491097756464660534) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181475939) (lf 8559964864919107715080) (lf 7181475939) (lf 7181475939)) (lf 3227927))) (node (node (node (lf 9739988966106397196292) (lf 3457381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815463) (lf 126455918198886) (lf 15637815463) (lf 15637815463)) (node (lf 130306155323595) (lf 8855446078252865290324) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630361895557480490) (lf 8560081971703559094304) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3422740499) (lf 125355869397092) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 1080990365949755494) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1103489669972656136) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464107210014896) (lf 127556905664586) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84122774184073) (lf 981901276059746388) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 1117018063994028132) (lf 16711622809) (lf 16711622809)) (node (lf 1810645) (lf 1103509463195516966) (lf 1810645) (lf 1810645)) (lf 17248936159)) (node (node (lf 10805829785) (lf 963869286505037848) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182341) (lf 1080980471284629588) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 5682272791614206427148) (lf 1876069) (lf 1876069)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1035930179077980184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077639) (lf 1080990366889279590) (lf 15638077639) (lf 15638077639)) (node (lf 56631493189671) (lf 8559964871516177481748) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 13758505101) (lf 3506547) (lf 13758505101) (lf 13758505101)) (node (lf 1342097980609806346) (lf 125356809224292) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449731143) (lf 8486529212276024311894) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 104464745218086) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147957909) (lf 117659824472075) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 123157786034272) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364884) (lf 1103489670777962516) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1859763)) (node (node (lf 102815008776339) (lf 1026940570868416602) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292335) (lf 9150503894947532996662) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099679) (lf 1103490773108179006) (lf 122610245099679) (lf 122610245099679)) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 8855392002071987912728) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 8560036930209727168534) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695903) (lf 136348502523915) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 1008922876307046484) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192721) (lf 8855491117547673960538) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058063) (lf 8560145030894435418160) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 47832447049751) (lf 954863185621057590) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 981901279079645268) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108003719927611542) (lf 16442933274) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712130775)) (node (node (lf 120957017686156) (lf 1053967666190827620) (lf 120957017686156) (lf 120957017686156)) (node (lf 13624729795) (lf 8412697182392592056374) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 16443621486) (lf 123710025113761) (lf 123710025113761)) (lf 3293453))) (node (node (node (lf 7231862348606289805445) (lf 3162463) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 8855473066865280729112) (lf 15503515811) (lf 15503515811)) (node (lf 1053962173263995074) (lf 8412679184486756958292) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16712016101) (lf 7453205266386399789082) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715081) (lf 12081004679) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 1080983768879988826) (lf 4228243495) (lf 4228243495)) (node (lf 16175079633) (lf 9150666050922397696102) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662138960) (lf 15570763880) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551489900678) (lf 1008918475777507404) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 1035947773143072858) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867210) (lf 1103492970386636836) (lf 999920078253867210) (lf 999920078253867210)) (lf 1121531563521933496)) (node (node (lf 12819095707) (lf 102266125352984) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 963882482926272588) (lf 15369543875) (lf 15369543875)) (node (lf 7181459523) (lf 8560009900915381501960) (lf 7181459523) (lf 7181459523)) (lf 3408153))) (node (node (node (lf 1122437) (lf 3457383) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 102266796605494) (lf 11879620745) (lf 11879620745)) (node (lf 114912724033677) (lf 8855464092651374805076) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962059) (lf 104464342564896) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161191059) (lf 128654404280426) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 1117024660526923888) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 16442785800) (lf 14295916691) (lf 14295916691)) (lf 9445818463007429755056)) (node (node (lf 101715631349909) (lf 1026937269984591883) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911211163) (lf 1080992565509881962) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 1103509463463952426) (lf 53332690034767) (lf 53332690034767)) (lf 16577847487)) (node (node (lf 15100813465) (lf 1035926880543096856) (lf 15100813465) (lf 15100813465)) (node (lf 12027664488512300269574) (lf 1026938375267713110) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603338648727339044) (lf 7453178237092054122508) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 1315106069256880132) (lf 7822338305145354944536) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14027366537) (lf 1117024661466447984) (lf 14027366537) (lf 14027366537)) (node (lf 108203214755541699262988326) (lf 8560009907512451268628) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 136351925502072) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 8634112172065223917654) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 122056931524646) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 123157382692875) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 131953879056496) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1103509461987557396) (lf 1761367) (lf 1761367)) (lf 2007269)) (node (node (lf 10805797013) (lf 1053962168632688730) (lf 10805797013) (lf 10805797013)) (node (lf 516129) (lf 8412670160794827784246) (lf 516129) (lf 516129)) (node (lf 14967038111) (lf 1103496271203270726) (lf 14967038111) (lf 14967038111)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 8855401009271242670104) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 9150593979034708475980) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098150) (lf 1044936278686892054) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1140957193) (lf 918817891967762439) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 1080980470345105492) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448525) (lf 8634103170363527299168) (lf 14027448525) (lf 14027448525)) (node (lf 16040943847) (lf 1044939579503476798) (lf 16040943847) (lf 16040943847))) (node (node (lf 100615582834835) (lf 1026920779659116598) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091763) (lf 1053958873117704276) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905995) (lf 134702523744288) (lf 52232909905995) (lf 52232909905995)) (lf 2023607)) (node (node (lf 6375612447) (lf 1117018060974129252) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 8634085132875273601078) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 828743704423596040) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244303))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 100067639132214) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 9150548947436481200212) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081641) (lf 12349292570) (lf 16712081641) (lf 16712081641))) (node (node (lf 14027071633) (lf 116559775956999) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 1053965469650600032) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906966672) (lf 1103464381204840456) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107241) (lf 108864402407486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 1035940071326973963) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 1026943872423198816) (lf 12416639157) (lf 12416639157)) (node (lf 15101305051) (lf 1103509463061299236) (lf 15101305051) (lf 15101305051)) (lf 2105565)) (node (node (lf 14966841503) (lf 981879286968041496) (lf 14966841503) (lf 14966841503)) (node (lf 14295867589) (lf 1080976073238118476) (lf 14295867589) (lf 14295867589)) (node (lf 15369789635) (lf 1071957875511640072) (lf 15369789635) (lf 15369789635)) (lf 3162395))) (node (node (node (lf 106507) (lf 3441003) (lf 106507) (lf 106507)) (node (lf 15637717129) (lf 981884785868357686) (lf 15637717129) (lf 15637717129)) (node (lf 8707800064226900869260) (lf 9150621005030519259220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458690250) (lf 8781587015776552484896) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14161240211) (lf 131952938975243) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 963870387895713846) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 1103472078054785036) (lf 14698569923) (lf 14698569923)) (lf 811091)) (node (node (lf 828746454143238280) (lf 1080980467862077524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104466155389082) (lf 954865387798429750) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913153249393756454942) (lf 1103496269726875696) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 140753999085758)) (node (node (lf 1335331) (lf 7822239225953552613400) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1117010367815286870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497681093) (lf 8560054939110678544396) (lf 130307497681093) (lf 130307497681093)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 9150404799263056248856) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1080987068354396256) (lf 15503843527) (lf 15503843527)) (node (lf 9003056068993060733092) (lf 1071957875780075532) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1206973497100812292) (lf 3441009) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 828759099600830600) (lf 1080963977670688822) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 8412697199984778100822) (lf 5436465227) (lf 5436465227)) (node (lf 16175177963) (lf 104464611000356) (lf 16175177963) (lf 16175177963))) (node (node (lf 10268876947) (lf 12483723275) (lf 10268876947) (lf 10268876947)) (node (lf 3691405347) (lf 1053942380443287606) (lf 3691405347) (lf 3691405347)) (node (lf 186922681647172) (lf 16442818572) (lf 186922681647172) (lf 186922681647172)) (lf 2007267)) (node (node (lf 10404368998033136959498) (lf 1035945571099918422) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228309023) (lf 1080966177365033014) (lf 4228309023) (lf 4228309023)) (node (lf 123710025195679) (lf 134703463465030) (lf 123710025195679) (lf 123710025195679)) (lf 2105585))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 9150503878454858579992) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476048404616) (lf 9150539935839179931724) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266394278) (lf 6493974572352735019030) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 1026932876770050124) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 9150666042126304673878) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833871) (lf 1044936280029069354) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7822230218758660702340) (lf 128654940913671) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 1008918478797406284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 1103496267982045206) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121147479)) (node (node (lf 10805747853) (lf 1035951068658057312) (lf 10805747853) (lf 10805747853)) (node (lf 4765294659) (lf 8043744286519220420662) (lf 4765294659) (lf 4765294659)) (node (lf 193520556818464) (lf 16443326538) (lf 193520556818464) (lf 193520556818464)) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 8486511163792654336024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 8634112166567665778764) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175145191) (lf 111060741341206) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957257) (lf 1026904286984699928) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 1053959972092461142) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353743) (lf 9150666047623862812768) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 999907981276201030) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 117660227526742) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 1026938374865059926) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 1103473179177041956) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 206716307161192)) (node (node (lf 6375596055) (lf 1117019160485757030) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 8634112154473037873206) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430625952) (lf 828744803935240200) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3227925))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 15637733541) (lf 119858848432218) (lf 15637733541) (lf 15637733541)) (node (lf 1495237412451287052) (lf 8412724220483030745172) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1630363545429098570) (lf 828753601639006240) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812111379) (lf 119858311258202) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1080989266438127716) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 1103478674856214536) (lf 5704933395) (lf 5704933395)) (node (lf 141303419314385) (lf 127556637229126) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1261025489527685128) (lf 1117004866834595916) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416622745) (lf 1035953270701211748) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 1103496269055787046) (lf 15101305037) (lf 15101305037)) (lf 17249001711)) (node (node (lf 2214797329) (lf 102266662223896) (lf 2214797329) (lf 2214797329)) (node (lf 15369543813) (lf 1026937275756085332) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 127552476479496) (lf 15772442819) (lf 15772442819)) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 981886983549435928) (lf 11476983971) (lf 11476983971)) (node (lf 14027382981) (lf 1080989267377651812) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616135) (lf 828744804740546580) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1207006482449645572) (lf 3359091) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1044936280432230536) (lf 117660227829846) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 12349390886) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408787) (lf 116560313245780) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 116560716267604) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 1103473178103300116) (lf 186922681532436) (lf 186922681532436)) (lf 2023635)) (node (node (lf 12550627475) (lf 1080981567373705302) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 8043699250522946633782) (lf 12819325111) (lf 12819325111)) (node (lf 15101321375) (lf 134705074077790) (lf 15101321375) (lf 15101321375)) (lf 17248952545))) (node (node (node (lf 872488965) (lf 3440973) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 8412670144302153367576) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 8855401037858544992332) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 90170020102166) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 83571943604235) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 1117004869317623884) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1712209) (lf 9150612001129799385178) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 936849889374634032) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 30238650343447) (lf 131953475846155) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 1080976072835465292) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 1103512760656707606) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7986667575)) (node (node (lf 120957017735316) (lf 1117015861950873696) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624713411) (lf 8634040096878999814198) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 1103512764549021776) (lf 123710025212113) (lf 123710025212113)) (lf 3178765))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 8855464059666025971736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 9150639015030982262860) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136905372803301) (lf 127553416003606) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715085) (lf 1080947482513244184) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 1026940573351444570) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 9150639028225121796196) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 1044946176573243466) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 128655343566859) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 1117010367412633686) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1103486373316771876) (lf 122610245066907) (lf 122610245066907)) (lf 1153058410315284712)) (node (node (lf 12819112095) (lf 1117021359509012586) (lf 12819112095) (lf 12819112095)) (node (lf 11953940561512599404548) (lf 9150639002936354357302) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778806339) (lf 6493974564656153624584) (lf 6778806339) (lf 6778806339)) (lf 3277079))) (node (node (node (lf 1188959098322862084) (lf 3506533) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508041) (lf 128654941454442) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164155175485482) (lf 8781442900588476366880) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10134659219) (lf 125355869110283) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 1117019162968784998) (lf 7583703087) (lf 7583703087)) (node (lf 14430150867) (lf 1103490769484300296) (lf 14430150867) (lf 14430150867)) (node (lf 8892402629997261095088) (lf 127557308317776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101715094462613) (lf 1008922873824018516) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116994424628740248) (lf 1053968768722354278) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1810637) (lf 1103512761730449446) (lf 1810637) (lf 1810637)) (lf 17248936127)) (node (node (lf 15100813471) (lf 981883685014552600) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 1117009268303659092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264581) (lf 82472767504396) (lf 57731139264581) (lf 57731139264581)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1053944577587494936) (lf 1351717) (lf 1351717)) (node (lf 14027382921) (lf 1117019163908309094) (lf 14027382921) (lf 14027382921)) (node (lf 61029808136231) (lf 6493974571253223391252) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994736874783047434250) (lf 126456320852070) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 8634103164865969160278) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 108862791794726) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295441557) (lf 119858847760395) (lf 14295441557) (lf 14295441557)) (node (lf 12282388627) (lf 125356809289828) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 1103492969312894996) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1728691)) (node (node (lf 120409073901723) (lf 1026940568519524363) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 7896161326730020814902) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 16443228222) (lf 14967070927) (lf 14967070927)) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 9150539907251877609496) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 8412724216084984234060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 828755799991205910) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 98966248153112) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 1026937274816561236) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 9150639022727563657306) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192058031) (lf 8560181059691454447664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84022336846697872777953286) (lf 963870384875814966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 1008922876843917396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553853078) (lf 1103509462390210586) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712130743)) (node (node (lf 1302559) (lf 1053967664244621323) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 8634058111277509328950) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490593) (lf 1103509466953613406) (lf 141302345490593) (lf 141302345490593)) (lf 3326221))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 9150620972045170425880) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173398212802) (lf 8486466160781729382484) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712016101) (lf 7453250302382673575962) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456905) (lf 12081004555) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 1117012565899018330) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 9150666053121420951658) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792662138928) (lf 15973417070) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7896026205551422750854) (lf 1026932871938015239) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1053962171652587610) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253867162) (lf 1103496268921569316) (lf 999920078253867162) (lf 999920078253867162)) (lf 1153058410180968632)) (node (node (lf 14966579355) (lf 918828892184739864) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1026932877709574220) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459491) (lf 91268592222216) (lf 7181459491) (lf 7181459491)) (lf 3424537))) (node (node (node (lf 10268844169) (lf 3309929) (lf 10268844169) (lf 10268844169)) (node (lf 15637815461) (lf 918834391085056054) (lf 15637815461) (lf 15637815461)) (node (lf 130306155323533) (lf 9150611997831264501844) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411962027) (lf 107762877497376) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403111059) (lf 128654404042763) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 102266796671030) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 1103503963624030216) (lf 14698602707) (lf 14698602707)) (lf 974947)) (node (node (lf 6789122479188201341064) (lf 1035944471588290644) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 1117021362528911466) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034719) (lf 134702523875376) (lf 53332690034719) (lf 53332690034719)) (lf 16577716415)) (node (node (lf 15100813457) (lf 1053941279052611608) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 1035945574522470486) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134550210374361710628) (lf 8191048000041778364428) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 8412634115505134338072) (lf 11611185315) (lf 11611185315)) (node (lf 15637979273) (lf 7896161338824648720460) (lf 15637979273) (lf 15637979273)) (node (lf 131407277777063) (lf 12349243412) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13758734477) (lf 3449251) (lf 13758734477) (lf 13758734477)) (node (lf 129204227498147) (lf 954875282731991116) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 8855473100950141190230) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 127554489745446) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12147925125) (lf 125356406268004) (lf 12147925125) (lf 12147925125)) (node (lf 101716973740181) (lf 136351925567608) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 1103469879702585366) (lf 47834326425623) (lf 47834326425623)) (lf 2007253)) (node (node (lf 10805797005) (lf 1053962166686400523) (lf 10805797005) (lf 10805797005)) (node (lf 4228259873) (lf 8486457137089800208438) (lf 4228259873) (lf 4228259873)) (node (lf 8265145767599913156766) (lf 16443293766) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 9150548914451132366872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509478091) (lf 8486529206778466173004) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789404901) (lf 1071957876451164182) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473613) (lf 954846692946640920) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 1117009267364134996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 8855464099248444571744) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411994831) (lf 891820490707484740) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118207768879251) (lf 1035927978913873974) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 1080980470881976404) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1103496268653133856) (lf 52232909840411) (lf 52232909840411)) (lf 16577781975)) (node (node (lf 2080595991) (lf 1053968765702455398) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 8855446061760190873654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 7674512142180183867400) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260687))) (node (node (node (lf 581639) (lf 3440993) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 12483723436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 8265123246295321624660) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974505) (lf 104463939911706) (lf 1974505) (lf 1974505))) (node (node (lf 14027202705) (lf 116559776374868) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1080987067414872160) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1103466580228128776) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 111063425695806) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18143619768329) (lf 1053954470104891399) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 1035951071677956192) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853205) (lf 1103512761596231716) (lf 14832853205) (lf 14832853205)) (lf 2007277)) (node (node (lf 8191210140627843104918) (lf 1026915283241828376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369609413) (lf 1117004870257147980) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 104462731952136) (lf 15369789603) (lf 15369789603)) (lf 3244315))) (node (node (node (lf 221195) (lf 3457387) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 1008906383632629814) (lf 12416589961) (lf 12416589961)) (node (lf 8707854109071898132620) (lf 8855491114249139077204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469458690218) (lf 122056528871456) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7748434236364146507923) (lf 136350985674872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 981884786405228598) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 1103473177566429196) (lf 14698569875) (lf 14698569875)) (lf 811059)) (node (node (lf 828750302635278472) (lf 1080980466318344203) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 102816283967642) (lf 963872587053187126) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913148743045081579550) (lf 16443113520) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 140753998954686)) (node (node (lf 2617548835) (lf 7896026202248525037592) (lf 2617548835) (lf 2617548835)) (node (lf 13893165251) (lf 1080983769819512922) (lf 13893165251) (lf 13893165251)) (node (lf 125909316706469) (lf 828759097855049740) (lf 125909316706469) (lf 125909316706469)) (lf 3309867))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 918836588766134296) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 1117015865373425760) (lf 15503909063) (lf 15503909063)) (node (lf 9003074083391570215076) (lf 127552744914956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044936280432230564) (lf 1116992774689718326) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465223) (lf 8486484176279750525014) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 108862657576996) (lf 15906726117) (lf 15906726117))) (node (node (lf 99516071190675) (lf 112162266251271) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405331) (lf 1080963978207559734) (lf 3691405331) (lf 3691405331)) (node (lf 186922681647124) (lf 1103509461450686476) (lf 186922681647124) (lf 186922681647124)) (lf 2007251)) (node (node (lf 10671579283) (lf 1035945568885194763) (lf 10671579283) (lf 10671579283)) (node (lf 1432179319744348190) (lf 1116994974384062518) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025162959) (lf 134703731900490) (lf 123710025162959) (lf 123710025162959)) (lf 2105569))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 7896161310237346398232) (lf 125906229436579) (lf 125906229436579)) (node (lf 127556637982856) (lf 8412679180088710447180) (lf 127556637982856) (lf 127556637982856)) (node (lf 8781695141208057757862) (lf 828750302432985110) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 1035940076024807500) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714439) (lf 8412724223781565628506) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833839) (lf 111062083518506) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237015) (lf 128654941151338) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 1026932877306921036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631495) (lf 16442900502) (lf 122609976631495) (lf 122609976631495)) (lf 8121147447)) (node (node (lf 14832377997) (lf 1035951066443415563) (lf 14832377997) (lf 14832377997)) (node (lf 5033730115) (lf 8265105215404137693238) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 1103509465611436106) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 9150593950447406153752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461699) (lf 8855473095452583051340) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712016103) (lf 8560199059796312801302) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436088337) (lf 1035911486239457304) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 1080981569856733270) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 8855473108646722584676) (lf 15101206733) (lf 15101206733)) (node (lf 8855513644349823500462) (lf 1044943977549987910) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118208171532435) (lf 125356808634379) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642841239) (lf 1035945574119817302) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287405265141786) (lf 1103475378200330276) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 206716307161192)) (node (node (lf 6375858207) (lf 1117019159478976523) (lf 6375858207) (lf 6375858207)) (node (lf 55530505150469) (lf 8855473083357955145782) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 7674521149379438624776) (lf 1859683) (lf 1859683)) (lf 3277077))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 123157383315552) (lf 12416589991) (lf 12416589991)) (node (lf 1495239061920055308) (lf 8486511196778003169364) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1630363545429098538) (lf 91270202834976) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3422724115) (lf 119858310889483) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 1117018063457157220) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 134702523547656) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 8560226109981379395658) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1261025489527668744) (lf 963886874261880839) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16711622837) (lf 1053967669210726500) (lf 16711622837) (lf 16711622837)) (node (lf 1843421) (lf 16443031590) (lf 1843421) (lf 1843421)) (lf 17249001695)) (node (node (lf 6509830169) (lf 918833290231250968) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289221) (lf 1035944475010842708) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 130851011411976) (lf 15772442787) (lf 15772442787)) (lf 3227941)))) (node (node (node (node (lf 548883) (lf 3473729) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 1008908581313708056) (lf 12013887651) (lf 12013887651)) (node (lf 15637995717) (lf 1117018064396681316) (lf 15637995717) (lf 15637995717)) (node (lf 61029942616103) (lf 7674521155976508391444) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95117487743109) (lf 3391859) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044936280432214152) (lf 119859251085402) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 1044936279760633894) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 116560312827915) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 117660227895382) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1103475377126588436) (lf 117112149942421) (lf 117112149942421)) (lf 2023603)) (node (node (lf 14698111123) (lf 1117010364392734806) (lf 14698111123) (lf 14698111123)) (node (lf 12819325103) (lf 8412634131997808754742) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099727) (lf 134705745166440) (lf 122610245099727) (lf 122610245099727)) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 8486457120597125791768) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 9150548943038434689100) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 8560027923010472411158) (lf 1908841) (lf 1908841))) (node (node (lf 1695879) (lf 12080701451) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 963886880033259604) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192783) (lf 8855473103149164445786) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090799) (lf 12349472816) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836387863) (lf 136351522545784) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 1117004869854494796) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917328870719638) (lf 1103472078994309146) (lf 999917328870719638) (lf 999917328870719638)) (lf 2040055)) (node (node (lf 120957017735308) (lf 1035953267681312868) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161584323) (lf 8855401025763917086774) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 16443490398) (lf 123710025212065) (lf 123710025212065)) (lf 3195149))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 9150611964845915668504) (lf 11745419427) (lf 11745419427)) (node (lf 1053955576194228418) (lf 9150666036628746534988) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16175145189) (lf 130851950936086) (lf 16175145189) (lf 16175145189))) (node (node (lf 11879456909) (lf 1116976279532273688) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1035947772606201946) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 9150666049822886068324) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856716849) (lf 13960151120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7895918115861830975622) (lf 131953878687856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 1008926175378800730) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1103489671851704356) (lf 122610245001371) (lf 122610245001371)) (lf 9445854497302812360888)) (node (node (lf 14966595743) (lf 1117024658043895920) (lf 14966595743) (lf 14966595743)) (node (lf 13758931139) (lf 9150666024534118629430) (lf 13758931139) (lf 13758931139)) (node (lf 6778806307) (lf 828750301493461000) (lf 6778806307) (lf 6778806307)) (lf 3293463))) (node (node (node (lf 1188963496369373188) (lf 3539301) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637880999) (lf 131953476337776) (lf 15637880999) (lf 15637880999)) (node (lf 112713566560397) (lf 8486529211176512684116) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407546245323) (lf 891813892027105312) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10403094675) (lf 126455381024870) (lf 10403094675) (lf 10403094675)) (node (lf 7583703057) (lf 1080992564973011050) (lf 7583703057) (lf 7583703057)) (node (lf 14698586323) (lf 1103492968507588616) (lf 14698586323) (lf 14698586323)) (node (lf 9445818464107209818288) (lf 127558247841886) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101715631349911) (lf 1026937269984591879) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276715) (lf 1080990366486626406) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 134702523826218) (lf 1826911) (lf 1826911)) (lf 17248805055)) (node (node (lf 123705863954585) (lf 1008905282778824728) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 981902378993926230) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 6272586616372495335436) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 160531180961796) (lf 1080966175351767064) (lf 160531180961796) (lf 160531180961796)) (node (lf 15637995657) (lf 1080992565912535146) (lf 15637995657) (lf 15637995657)) (node (lf 108203214782563847118798918) (lf 828750302298767380) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11610988677) (lf 3375481) (lf 11610988677) (lf 11610988677)) (node (lf 102816082665643) (lf 128655344107626) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 8855464093750886432854) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 8560181054193896308774) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190661) (lf 123157382692871) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824099) (lf 126456320917606) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 1103496267847827476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1108019663920054450)) (node (node (lf 120409073868947) (lf 1035947770123173978) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 8043735279319965663286) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070879) (lf 1103509464806129726) (lf 14967070879) (lf 14967070879)) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 8412679151501408124952) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 8634085144969901506636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 96767089967126) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 927837191354318982) (lf 819738704125280280) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739125925) (lf 1035944474071318612) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716465226540220432) (lf 9150666044325327929434) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194319) (lf 127555160834096) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517438318590189256710) (lf 981884783385329718) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 1026937275353432148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 1103472079396962336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023655)) (node (node (lf 2214846491) (lf 1080989263955099748) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 8855419040162426601526) (lf 15235342531) (lf 15235342531)) (node (lf 123709890896033) (lf 1103512766159634536) (lf 123709890896033) (lf 123709890896033)) (lf 3162383))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 9150638986443679940632) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 8634040113371674230868) (lf 1679437) (lf 1679437)) (node (lf 1908965) (lf 8560054946807259938842) (lf 1908965) (lf 1908965))) (node (node (lf 14026940553) (lf 12483657735) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1026943871886327904) (lf 11879702699) (lf 11879702699)) (node (lf 16174948497) (lf 1103458883646619656) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792661942320) (lf 1071978769453793374) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1253401) (lf 1026932874287022156) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1080983769416859738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253801626) (lf 16443015204) (lf 999920078253801626) (lf 999920078253801626)) (lf 2105589)) (node (node (lf 12819095703) (lf 954857689203769368) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 1035940076964331596) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 96766150443016) (lf 15504023779) (lf 15504023779)) (lf 3490073))) (node (node (node (lf 1187977) (lf 3359083) (lf 1187977) (lf 1187977)) (node (lf 12416491657) (lf 954863188104085558) (lf 12416491657) (lf 12416491657)) (node (lf 8707854109071898132676) (lf 8634112170965712289876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411765419) (lf 108862389141536) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013723795) (lf 131952938975239) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 918834391621926966) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 1103509461182251016) (lf 14430134467) (lf 14430134467)) (lf 974931)) (node (node (lf 720660063086346376) (lf 1035944469373550603) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155454634) (lf 1117024661063794800) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690001999) (lf 1103490772168654896) (lf 53332690001999) (lf 53332690001999)) (lf 16040845503)) (node (node (lf 123705863905425) (lf 1080962876816883736) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736550504384708614) (lf 1053959973031985238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1603336999258325028) (lf 8560009903114404757516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 8486421091800106762264) (lf 12148056227) (lf 12148056227)) (node (lf 15638077577) (lf 8486457149184428113996) (lf 15638077577) (lf 15638077577)) (node (lf 128108608413863) (lf 104463537258516) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891648401540) (lf 3473785) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167038635) (lf 963882481986748492) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 9150621006130030886998) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929839) (lf 130853024677926) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408773) (lf 125356405981195) (lf 14295408773) (lf 14295408773)) (node (lf 101716973625493) (lf 954875283268862028) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1103472078725873686) (lf 52232641372183) (lf 52232641372183)) (lf 2007221)) (node (node (lf 10403094669) (lf 1080983766396960858) (lf 10403094669) (lf 10403094669)) (node (lf 401441) (lf 8634031089679745056822) (lf 401441) (lf 401441)) (node (lf 1843297) (lf 1103503967784779846) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8486484142194890063896) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8634103159368411021388) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638257893) (lf 104463671476246) (lf 15638257893) (lf 15638257893))) (node (node (lf 5435957261) (lf 963853892201398296) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 981902378054402134) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595533) (lf 9150612004428334268512) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040943823) (lf 13154844740) (lf 16040943823) (lf 16040943823))) (node (node (lf 100615985504407) (lf 1053942377423388726) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 1117009267901005908) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 16442982432) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 16577781943)) (node (node (lf 4228112411) (lf 1053968763756265483) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 8486529194683838267446) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 81372987424776) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293455))) (node (node (node (lf 1122439) (lf 3473761) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 112162267037772) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 8486484175180238897236) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040041) (lf 111061009776666) (lf 2040041) (lf 2040041))) (node (node (lf 7674638256168252833928) (lf 116559775957003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 1117015864433901664) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1103469878763061256) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 127556100358206) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143619751945) (lf 1053954470104891403) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 1053965470187470944) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 1103489671985922086) (lf 14832853197) (lf 14832853197)) (lf 2007261)) (node (node (lf 1318945) (lf 1035922482496585752) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 963886880972783700) (lf 13758931077) (lf 13758931077)) (node (lf 15772475619) (lf 108860778528776) (lf 15772475619) (lf 15772475619)) (lf 3277083))) (node (node (node (lf 352267) (lf 3506539) (lf 352267) (lf 352267)) (node (lf 15637881009) (lf 1026920782142144566) (lf 15637881009) (lf 15637881009)) (node (lf 8707854107422429315212) (lf 9150639019429028773972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1071986469458493610) (lf 127554087092256) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 100067638829110) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 1008906384169500726) (lf 16174686353) (lf 16174686353)) (node (lf 8043744303020015894674) (lf 1103478675124649996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 679987)) (node (node (lf 828750302635262088) (lf 1117009264881107028) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 855786745484361882) (lf 1026922981836488758) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195735) (lf 1103509463866605616) (lf 123710025195735) (lf 123710025195735)) (lf 140753462083774)) (node (node (lf 2885984291) (lf 8412535036313332006936) (lf 2885984291) (lf 2885984291)) (node (lf 14430036163) (lf 1117012566838542426) (lf 14430036163) (lf 14430036163)) (node (lf 130307497435301) (lf 891813890684928012) (lf 130307497435301) (lf 130307497435301)) (lf 3326251))))))
set_option maxRecDepth 524288 in
private def p36632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fa418c863106121d6444887c90e72224439482f911220ba435c88910d51e66455879890e322ac43b4835915621c2406c80d1069215e42b88748fd3215c3f44855910221523c9c8a70f25205645388148fcb229c3f2470191261c023ccc88d0e01004e3cc80128f2f1e5c00947958f2a004a3c9c79300251e3e3c780129fdb016c7f64f9d81d201647ce4f6d8ad63db27bfc7311efd404e3c48f5c9e3f1c6478f46038e36180a192c71f06490c9e38f832684bb018c12e474d8e321d32289c71d0a250536030814c82a701840a9415580c205520a8c06102a1053e030814e8c031c6c30046098e361822302c71b0c09181e38d86068a331c7428c45158e3a1452288c71d0a21145e38e851686471c7c19143298e3e0ca2190c71f06411d3e38c874e8ea31c643a84fd382da3f4a79bc71f1e6d3bd60318ef4a023192c312500f8f0e1d8a806c2e91f6d402e03081cb02de05323f8c1cb00c205a43f850098bca00a2803c697057d3e26399874c9e4716cc7914071818601c2205c0650815202e34582c08fdf1aac1c3c7850efd06fe16981bf1f120e1c3f7889510151eb63d687db914a1f6a802c07b017a00d4042413581c6056409a5003804a0fb2800c1cb016d1ef601383ec848f016c12340a18f7a02827ffc0dd093202da7fec0dd0fd7126c05b40898fd602227fdc2f7016d3fe606a80b68f8f22043e34ff78cba1bca7fac0d103653fce17c80b69fe320643d14fef8c9618a23dcc0a1104a1ee27f6c2cf1f113fae40d8825914e20927ebc2d7016d1ede02b80a10f6e22943d1806d000a3e3217ec2fd016d3e8606e8fe6903b02847d081368f7702843db87bb114a22543d1881d1fae0fca7f4c64b0c453f9e03182d9016d0036197800c9fcb132c05b4fa9890a015c7d44fe380ae0fd27f0c2e3055d3f6602b8fd89fbf190c3114fdd8f4e20ca7edc7b701413f6605087b7114a1e8c0364f8d9f1a091a7ebc00700d9223e454888f0e01200e3d388029fab05747cbc0c10fe7015c03847cf898e17122d0c15d01820b2400640698b4212e2006c05700d2215c3f98245001a00147cb406980ae1ea43e780688f971f2c3ee4f99802602847cc87928ffb215c3fe4817912a205a7e9c0ed1f69208640688208fd71fac0504fd18f7202827e7c2dd0dd11f0e0178057018201ac3e181009f9b1e9c3d84fcb89ce15c42a0429380fe0a4a7e4c2c505863f1e16b82ae8f6b20d440687b49f8b083416f82ae9f87101c29b4fc189c23df23cfc79f107d3efe7a385a4909722a4425489b913a226a3dfc7bf014120e645488389f7b13343774fbb8c663c12239c473013d1f0e3e188a70f493ee632286289f6f127405b4fb580c2075c1a0814c8ff30a540508f990ff11fde45287f69f67076c05b47a7912a1e9a3d7c8a70f5d200640082f09f5719743754f9f80b63eaa3f5c7b7114a1eb23cdc04b013d1e463f587f30f221e6c3d1881f1f3d3ec63dd80a09f3f3e7c0364faf912a20727d6c7f310ae207a7d5c203048d3ea61d483f49f4f0b84157406980d2000c09a4fa5892e02da3e5c8950f953e8e32186ea9f431f2c44a87ba900b1e6c4024f9f800e0fd23e4c8a50f91221e03480a1110e1e8a3efc8810fbd3e4e7c987ea9f3b06f409a4f9b914a1faa40cc8a510313e6645387b88fe303b40a647cd8f9a22043f84f97826a01a47cac7c91f2722943d14f91914e1f0a7c7c79b0fe521e645488789f1b1fcc050879b0f7d3e2e17082aa9f13080c1224f8781ea0662400c0a11002221e45287b68f3b1e744434f85895a11da7c1c4c70dd13e063c286b10ef5202638e83db0ad214423d0c7a110113dfe38c86470e993df62838f7b907e1d243cfc79f11413de60a183549eef024c2404f758e3e0c241914f339e6600a27b9c5a51ee3137c42e883b0a0d201e45588069edb07c47b64f6f83be3db608a81ac9ed7139c2a04f698e3a13b42b581150a253d9e03c84289ecb04c419a489191221c0241dc89d10753d8e397877a8faf1e7c3eb4f61906e212645588489ebf212445588969ebb1c6432c874c9eb720dc421c8ab10853d661bc837b062e0aa27abc56d012607d40d74f5584220b8c1544f538e5a04c42914f5185c20a9a7a7c2df05513d36344855f088611da7a5c7451e93168c7a3c89b113a21727a2c71b0c021d842884f4389be1412104c209040e0df27a0c37906fa081c79fc2e10551149e295852701f914d61d985349e7b127c1d984549e773cec79e86310c6e312279ecc4f0c66311a79dcc43188218d461e4f3997aa2f7431b8bda8ea71cbc3a94f3786160c8279ac0af00513cce104820b0e2d3cc625084549e5f01943a687310e66102a796c6e90de60b74795c4a9016d3ca607984fe9e4f159423e4f258e161c442984f2389363c860e7859c9e3f1cc43a94853914a214a78ec56509013c6e34b87628eab1c643aa45b98e321cbc3a845b781b20c0229ac49f089914be29a870d0a5d16c62dc85b70ec516b62d885ad0ec53c6638f82310c113c5e206852e9e2b0eb42348f13892e1132788c23b044e00a2787c6970e0e3c362b687629e170b8c1554f09841a0a9a783c42f0cd13c163a385f31e072264433c8a910cd3c062b287629dff10bc2a24efd8982135405b4efb8e4a1d2277cc7270e913bde27884f300513bd610682df04b93bce2b884e70a7d) (ReplayFast.packedGroup 6 0x6cc2408deb83be12b42d549bf89de154a4ccc70d0aa511ae4cc90c108d6213c43a90ae85fb0bd417e4999a152159c4d349878e061d8a235c07d010242e426e846b0a8a2662235c46b2152269c4df90b90e1a1de435586b70d721df485f88b100fa01ec27d84f509fa102c4c390cf0aae113c26685c1039a424405b8df51be207dc28f814f1bd5433e38687790efa074c86950b980fa02048678977212a266423590a9134e26fc85f88b10aaa062c86987790e0642e2869c6b90d6e02dc86584d90b81434635c80b6a19f1c7485c50cb83ea07b405b50b988d642a44d390bf21721d8a864c121064d42c608a8512937f01f4040856f0b0616244cc898709ce151a4d8c2e90d8d11ae85489a7217e43244cc858308d6155c2a9870d0efa1de417490cf03a60ba485489a71162020403d807f0d7e02dc86086711bf2034484885c088d711ac4ad90cb12ee42a44d38583137e26c43bc866f218126c6040807b0e061c8439789c70e9222644158465078a26c43438762937f020403f89bf21621a6c25186690d8e21ec174889b0efa1c843978749138d42c63bc87030e421cbc4e38749113221e485689b121621d8a7f1c231064111ae85489a70b063f8c2a990d108d61de2868d0a9134e160c7f18553088610ec36382e90efa11ae381846a9fc742a44d385830e1a1df43bc82e91fc6433e36390cd893a16ea7f1c7071fc5432e85489a70b06270c38e84ef0aa6432c390872f138e433c3a3889910564334235895aa19f18dc4d883e10a2111ae85489a70b061d8c23585baa19b020403d8463095a16ea865d0a9134e160c27785530e3a1df43bc82e909461b1c3378762a19342a44d390bf00fa020484a85430a8a25dc2b784dd09ce261c39c852d0b76431e2068510a17f01f4040855b0ac6266484a8976a17b0a7c33e50a9a152430403e8081217a21fc4288561133242542b58976a17b42fc4df90a9010201fc33590ad0b8e26c44788923046e42f4301864f138543162ec8602a17f42fc85490c0a1870a7c1bb50c18ec61c7c49150bfa15201f4040807b0ad615842b690bd12ee26644ad89c3212a1aac427882f08c6119425683c50dd2193c4d850bd80fa02042b585610ada25dc4cc895b212a42cc417884ea1770c2c1bb50a9a152270c85cc69111e142de17190b5840e0aa2854d0a9215d42ce040807b214d42be85789b121631a5447850afa15a26fc34588f0a15b020403f9098a153020403d887f106242a434b88f0a157226c43d50a992b6429e2588462a14b1dd41bc50a39f964286426909f91361d2284ec49b2137136405b50998b9619aa84bc1210a2542562708544a1271ce43c04faf80b6207c7d78f8f1f6200241235091819a02da847c55f0ab142362288455075a3c72845c3a921130fd4843cff100d942160e780db0fd5420e0199081818601b283fc5df0cf541f605e845d006e021a83dc5670365163e2c7907989ea154a2e1c69708fd16f62e1875b0b7941de0bf814ca07b1a1c81e50758dbe0c02804c5e7201141ce2b58762a0e3102c212506f8e761de21dbc5890b750ed61db83b50e2d004e3f48012a0db3e4c123506b89da1442834c6b70ef1419e270853ea0cb0c241905063894a102a830c4891045417e03081d7016d41762d981f8a0b71ce43c385890ef941660358fcd010d415e0ec814ca0ab1a2434050538d7e1de2828c7e3042d413e2ec8600a09b1a14355867ea003018480046e78dce1b8c3b1504b83b60e5a824c7850ec5411e16d81db1ff93cae0ed8f2aa08b13b44045043874a0fca820c6ad016d40fe0768154a01b075c030900c869b0d341a387169e570ba4795503d8bb21a0281dc45f010d1b963d1806c8dc31b943708762a073008c11e5037821640d610f8028a0671dbc3b15025a04a0e5a818c7c70f2d40be1d5840aa05b00c4036502b8e3e1c641b650298e5e1d32813c3970e72409617487789e5f0d047975023874a0fd2810c4990815407e39c8778a03b1a2c15f501b83ae4066076814ca02f134c37950158eda19fa7ffc4c90de53f8e34487629f3b008c07b832304791f367f687cd1f393f6e424853e88e7034423943b187620ebc38b4f958382208a7c6c06b1f2a3e722dcc7830b713e263c38f009e5f3ed40a980f706fa22ae1cb82e911531e1c39c85890ef1229e06182c7006207fc14a88910ff522963d78084913b021444887b0912b05747ce43579f1e1ea4036434f869e1c3c1ab48939f5a0fd2448c7a700d901c602b8070811301ec044488d80b63e323c8c05d0f2106fe02d81be80d3122403447c381ca1f0a3a9c7191e5d06e638c8752826b06e409a488980ca3ffa2d0c1b90b4122062438fe280db015c036406f80ae01ba035c05700d5060e03e8182848b016c122408d80f6023214ac07f0529061603e818487ef01741fb43f580ba0fd2042c07b010910d6040843487e701741f943fb80ba0fea1fcc05d07f1092602d8248849b016c126424b80b6092a09cc059027104de02c813688670204219408780f6021a045c07b011521f62588460886f020421b48778e323e22434c89d1121211e44e88468fab22743ea4863913a21a2415c8a910551e5644a87948fcf22543f347c5912a1f12411c8a51fb51e3e452878e902722944114811902620423ecc8130fb12186431886090a3218c428483f90c6)) (q (ReplayFast.packedGroup 6 0x1f32006c2d30019189e315870b0c4d4836221867aa3f71a5c04e8480a3db07f48f647b98e6e47ea219c7b90865482e1d48432a4131ce470b519f86c606e2844c72d09be467c28440058022001484452078d1a1802902c3cd102a1e92901c5c90be1480634a8762a3ff191c2144de780ca017c6f386151bbd200e40182f0a27f018c030805f1baa38c40ae8e669c2f019403084ed0a653836397913e9b8b05646e24dc79b8e05740af8e0c9b8f385c0ad8e269b7b371c0ac8dbca3fb15840c881ac90b321647a94e0f82ba057c70751fb80ca018c358862aa3f315843b151f780c601841c6831106b147d6031806106120d528f9c383066547c6032806323df175c3144859908621628f6c2c911191e463c88246a3d71c4438a8212a3d30abc8f3c31106f147960fe91e385aa091a8f0c56b0a21224625a88911065209e00d8021004e3bdc28a43cb890a116421983cb102f205c41350698f0a41a28efc6bd0bbe188a8eec46f075a11328edc73b0ef504e60de80e90271476627b91d787761c5a378c169029d0936167824c8ddb1bb43ac86f0a3ab0134303508d8ace42328e9c71f1e35423684691d1a0b622a417485890f0e16fc0e691cf8b760fe477e51cd835e41ec8e5c0ef0331431e2c487870b7613b4863852ca11b1e1c39287270e422ebc8468c8b0b06472c3be508d8e4a1c9c5d7908d23970e345fc51c9a19646da846c7250dee1c843938723193a2ebc3c3877d0ef616342c5869b0d8a1aec5fc8311194214e44c6837706f20a440c0908d185a3bfc78391c790ea213a846c0b7099e423415480950d2e3c9a846c0b70046096c1ac83512196024c83d816d029d3c9e8468f26a38b018405b4e499132219c2f84ded826237b4724845b1c89470e2e585d118791b6e3978f630db61d328e0c6b1237f1cdc3bc51bd8e461d128ddc4ed0e821c5a810c427204210aa8dcc5cb0be146de2b385c086bb0d747ba45f7839a44c2281c6fb0a0617da8dac44308fd46762eb919ca3671d0429650f58b9643d433251b1861e043c19351af8b9621944388664a35b1a742e88664a3571a5c04e82c0a3530f4c1f28028a007005c80151a790c622128d2c2290579468e1148328a3430f84213506da0da01b28cfc8371086148a8cec63f0c013e0639b8f80a33703fc283519987523e628cbc3c50e031c048cac83f0a09464e2178ef288fb15b423e519180f2192c2038426a31f1aa4375518da18216928c5c761058146262e585f2a30f1c4c19351858e4e3f028c1c42f0cc94606217853ea2ff13842834f658e5a3d928bec42f0cd545ee2778558a2f31d840d751778ade15028bac86b0be1422e246908a8f431c9c19a87490f42228a8b9c83f0a0d45c641f88a11df145be2c485bea2db00b482c47518e661d428b5c6ab0ddd083e10782110e2d45a63ab831722cf1c5c108837ca2cb3bcc2b8884b10b616923dfc07f058e1efa8b1c0dd09b5458602d81fd0f1d457e040848f104545760fe8216a2b7011c06782b3013d456606c912ca2af03648aac1cf016d0ac616b82b122a7081c1535133839a44ca778cef11d3a1854772515189c21502894c6370bf222ae78187468df31be41b69129039a07e42c481cd1156159c8a884c10f0e16ea8a8c3f9039a44c41be819b031a0c9c805822f043e14bc1ff802887f301841fc514f89ea232284bc56709da425a8a6c5cb0bed452e36a91498f3a227a8a3c8991072141a8a2c83b10f544a6387830b2251450e2e485d117811be60e681f90f1645021fcc0650a5d0ce6243908707f10cc619886f9067145063999136a27f1e0c89b47cb82b61f2a89ec04d024944ee310825ca25307341cb9129014e07e289cc78b226f197c3a65135837a03a40c1513385b60e5a452c0bb005a2292898c2e1016d44be344867c8f271e4c3d2512d839a02da452c06b114a1e9240ec05910391f2e07181bd03061f2c09b47ad8f5a0212895c051005144a61cb82e90b12449e3c38778a24b1784891c73f0e2d4486249860d07e9447e0e880f502a944760e9837305c20e5a15dc2bb019e027a88dc56d013a06ca88cc03f013d445e2e485f2a22b137c28351138b921e62888c5670b7d443e1b38322a21b08a4190510b82260d9419151098ac61d8a883c5630a2144163c4874ea20713d42aa510187ba180287fc3db0a3143f62778808a1f713bc28850f98d0a1d8a87bc0d109b543d62f8886310f543ce3c48762a1e31a3437950ef81a2027a876c55d09de144a875c83910ce17c437d8504a1d30f1423250e789de145a872c237064d438e3278600a1c30c2c19350df8abe027486ec1910361436e3a08536a1b31d041a950d787c2146286ac78d0ec5433e03c817ea17f1e3426985c4938f13b428949c38e3e1d8a4d3c29f06f925de2ec867a92b7157c221855292971584464492390b6168a478c741028614c2464c1910aa922c644c874888d722c423587590eb61e1c3c189a7138e252c47889230616270c4ad809d217e0c9c16180ff0242042c089811d053625dc01488c903ce43042d584ad079e1202860c85b10ba20e444d85070dee1d2285fc8f10452248a4e1c94b12460c2c47889c304520c9a4e1c46b0f0e269c3c289c3216620bc42f84b11246044c46490b983ce16aa857c3bf0be142a608f85169beb17742ed80289be3141c28280ff077e) (q (ReplayFast.packedGroup 6 0x41a43c28986a5a343ac44c52cf8e5e1c5c1b7877ca59b0e449554f5f9ebe1d12879c71921e54afe3c685c0a5571e149554f7d89be3df2787cf7b0a191bc621f843b0abe02743788f0f036206bc2aa84fd259a0b14103804d257d4b3696682d701b20abc7eb801903d60492787c6f1087610fc0c7818b1e1d40fe81f817c9e1f027478782c5259a0be47eb52cd803e02b41574f0f840e08ac95f46f1813a157c21d843f03220a6c86f914f035e155407f80f30de21c3438a8f0f06f24b3400a8063024a05cc1aa8783121a24bc48888ff22e24452966c02922b2013416252cb816207e2964c5ab258f3d1c3a552c58ba21e62961cf7b22294b061038606a57f0abc95ec0ad00514aee1ee8606a57319043014f7d8e4a3df295bc05109014ad61ef8480a5670fa4958c2390c0d21a6434887aa55f072405b52ad8ca2180a955c9870ef94aa61168606a54f08b430452a5845a180a951c8990e894a8637d866aa53f08b4162529d85c61bb294dc64b0c4d4a6603c8176a52f1dfc3be873724c14a56397877ca527104414452918cba3ffa947c2f905894a3643a91ac9123031444851cd8ace473283bc1d920ed40de11790369f3b03b47ce4e498c6639221e5c3a707950ce60628338a4ab1c9492a523f8d1648fa36dc7890db546d62af91b4a3771c748dd528b83e644428aec03122b940ee05f903aa2b30b6c8ac516f8f0e45ba80bc78d202d3ffe3478ffe80d3031c03447c382be1f0a93ac56124e9246e2ae891aa3f715b48fd46f183961bc2863c739218d4a263189116a2770b9c89d514f8ac2453a09ac059026925de3438976a0531e0c81447518f161d421aec11306b947063c291c09eab19d47aa4f638f063d8a784c2df1e114a1e783927f013d4a16024823ca507114422784ef075a145a464c451089e009c1dc88c905594a0613e82830dd949fe00c801b24fb0aa405a844ea4f71d843ac87790efe1c341b98554a4f318543c852758322155a939c76123670644850c5551e2f1c541be4f07814e02a41548027089d3b9e25482e3016d3a8625885a29bf71c3c1bb479f8f3e3bea476cdfb11da1a1c47a4dfb8d2a1a2c4da492d91361d1a48dc191249922be18883508ea719240dc4669a4fe19a493d891f010201ec231882910e222ba398c6370e9519a6398892d24fa242c258891b095a19a43b087590b0616ea334c731125a19a4040807b00fe2454750890b0ea6213c41784630d9e3b9c43a8dfa9dcf3b9c43f88afa15a49e44944753922a1d4c48d88af121e1d843ac807d010215142a184dd09ce15bc8839253122616ec2df840d1e2e46cc3f84ee79d42242c3b0808100f620c442892749d431d4c48d8915115e243c3b0875900fa020434986891012131c48f892909ba16ec856856f10fe21442a348af80fa020484a884f10ea22bc03e8081212a213c43a882f0e6224b4334807b00fe119423183c50d9e37ee48f8f070d0e24a23a9c91500fa02046fd884f0ea642544874753922a01f40408dfb109e3bcc48987390a8615bc3ac87790a8a1374398892d0ec22024288890b07a214b4258840f094e101c29a8753081a11ac49886351dcd37ee398892d105e21d485988af92161a4c344891f215a24a2445d0a11de519a6334892d0e631a4446a4669915e1d64040807b00fe49e4494873124e611ac4458669215a19ac34d891f0b8e1cdc8df86950c821894311877b04ae083425281db016e3a840678dfa911749cc23587310eb201f4040887f10f2214444186d50d3646fc2b78543122a160c48d888b24ff242c93ec69711a949ce39892791252020434e927323591cc6398891f24f71a5446a47318c5e1d64318863708d624c4398874ca4f31a2c46a488b896242cc36c8831111549d6232807d01020efc1e2890f24ea144293bc5110e1a1d3293ac4dd09de151448a527390f2220c36a5271a1561d22937c7130c5149b62ec86870c0549ae37f8504a4d31b64933d1490e9549960618790a4c70c2c1bc503f82a640fc0bf526189460b8c33b86c68f2300143c8424d8406093292fc73909ea1644296525d8b22440a92dc7870ef9496631b863518113b367668ed90cc63a9292bc3c52299495626f8524a4a7158c2894a23949a288c1e28a32a4a3037406c85bca49f31ec1e28c48a49b13bc2aa4089817e122c044524b8e2e0ec47a7c5e30051161e0f990cb0b0e053a106c20d1e9d41be8378396a49303d47da52478d121794220867aa48b159c921c78d24314906102825ca47f0a7c15f4e498e4617247248746a47b02bc051806500be008400a86570cba0fb426d8422a3c718548f1523b8f161d8a91cc56d036548de2b48516a46b1c1c3818536a4671a4c38d8f88a463138428247e78fce2282917c4dd0a091ff63c287788f7f0a4c3fe87bea45b13fc38b47e790c216aa09bc1c50a3e04da3d8c0850f621f9c8ae522b84f20c9a006c1c300191f762b589c68f8b1f143ee52298e22145a913c7b91349489603280630e7a18a2911d1490da5488619785a0a43f227c3a5521d83fa091240ec79f0e9501ae03280610e221c2c29b400381860b24411881d0f46000c035521b840622327cfc2cf1f3d48663488762a42f007400a871f0e3a04928f3c19123cd47de39d91f6a42b1d14909c799112d48462eb8602a41f1c4438585328f9b1c7c786462b82ba) (ReplayFast.packedGroup 6 0x46e48ca886ca6431384969c4df191937ee346932082d337ec0b452cd894611426fdc1710d1a1e14990416982e24c940b4868f0f0a4b7c9698455004e0eb496686b9055237ec1c880b709a23dde2b68f76a59b4c943478785259a1de2969d3250d1e1e1483492cd8e063c320b4c68f02e24b7c2b68169259a4b4c17e53258f0a47040b8845125ae4c929bcc3c525a94c9622893250d224de297ad2f50e893f7e3878fdea6fb17749605341892e4d029bdc5670b754de617d933ea6ef06049bac29106f94dce1e290eaa69f09649a7416982d246aa9a0c4cd08a14c869a0932108a94dc638187050c454dbe34d86eca4f7134c376417182e21a3c34892738ec249cc46484a324f54c969928a70a6db0a4484c5345a68a21b29b5c19507221554386877c906b20d444b417182e2157c3c293549f7717243918fbaa6d31c8c5814fcf9f9e1bca9b3c55f267610ec0c891b30aaa1c4438a8f4106f2181c170846f07d20aa40d7932b003e17da9b2c7131e814d8e39f8354a6c3175c39f9346a6bf0bfc05b532b812606bc99581b0a6bb0b8c1bb535b90821f640b04ffb85fe3fea9acc73d080e14b21b1c3630e9d4cd63978778a64b29a452f933514d505c60b891b38ac246ca8ebc3b923ad4c8624b84a30ca21ba293ec4d30dd11116383876282e34c8493e932524fe4a1c9948561119206440d78445092e06c41f6812502e2108a9abc2eb095a1bca9aac1910ec61c1c2aa53539eaa18a29a8c4a3016d4d3e39f88aea69b1374283527d8046009493e5325a4fe4d042278f350422081c9565321a6424c929a5c63323794d2624b85baa68f0964314531f85f64c7a9a2c83f0a1949ae9358332a687175c31e8602a6830eec1d690e2a67f125c25186eea67b46a4300533b89fa065c2aa53398e92226443388390a06141299bc497089d4cd61e28e48a6670e3439d877ca6630bec379532f878a3d0a996c73d0c454ca61d9849f089d4c9e38a8378808b10840228428a64b15840c8855521421c1c27e83b905361d8c227878d015202cc79a8097036206bc08881f8a643157c0b491b2a63f08b415f52a9875a4aa26fdcdfb0ef94c7627084df19094c661dc80fb1e6a1152988c7390e2d4bd644c884b1de54bae77b85110a260eb408680289f8f115424b84809e8f16947a387449be315a41f390a8925b21ec43191b88de31e0c94a41698de23cf42b6809d125a4bac97a9311033206c40d781df1f8e07cc0b4852f1be210b459a8b3322ca2cc27e3d13d024a0b1400c8fc6a623008c01282af016a115297ac0b101664bd2491c84b124537c698093111be14c0e012801b02494bf627092f7813a4aae98d874a9be337c497e862f25ee4c047e2809d1e7a4c1c58884e116264c6c8de8b169be34bdc3a193011f8a3cf4148842d16322c446f8873b0f020b8415792ab0422426433592ff0ba22d9297bd2f716394bae3789303125b1bc44964fe98e723fa296fc021264948ee38c923aa59f1c4431152a189ee00a25a7c2fb058924b614d892d0e360a5c04e8291259e4c647c48b4f121a4c7c8fd849708aa0eec9544b4f885a027498e871b1f124c245a78f3d09c24aac33585c70dea17449758b71265e2d725a7cb3316b22d3c57e8ef911324c6c43c92a0a557138404e856d085a21ec43f883b10a242540c081b101fe142c1df91fb092e1154010802500364ca294bc4ad23f524b69558291085a4b3c96f929726124cb49888df1166e2cf459f892d15f137c604e932709c237c4580932116b54cbe98d87489be315b42e5866b10f621fc44d883b10c237c45b08aff0c6e1c9c3a3532789c202742b68b6b0b9619ac43d887f10762144993532d96a22d645ab8afd125b172c31b8727125a19aa94bc297013a15b4251926108aa1cdc010802500360ee41dd83ad23f64ca41ba83730e2e1d5c94b5329836206bc09280db262707ac05b52dfa5564b3c04e8b6716aa2cec5b98b7509c218dc96f9309160a1c9c3a3931b26254b7e5aa84e116e602742b6842d0d36128c22a83ad23f612b4369932911054aae04e856d25564b4c966837308aa4b7c0d881af004a006c995c1f102494ca641c884b264f141c84a80ff030206c2992c0af08a94c8e1dd8454a6434c6c77c5309871a4c2298dc56d26354c7e2b683d707d2115401480a9016606340d881af020a07e298ec56d0e361d8c3c28f89013a3cf45aa8b3b16ea2d7c5b984e107ba47ec24b845507764bac5b692f326372264450883910c237c298cc56d0e361d8c3c292f124c14c5e3c391bea62b0efc8fd531396be4c463c38f890e061de2987c2fd0ddd4c3625686d2a6171cf429652158ba21c8c90a53098e761e02983c7370bae18b2982c83f10d94c0e9808785070e0b84157802708aa02cc837530189460b8c97a52ff8e6e18b297ed2f9055e02d422a92fb87760eb430052f98422081c30152f78e5e1e0c94a877905c2128c97ac2af004e1152938c72324e246b2979c63523794bc61ee919ca5d3175c97452ef877e4672976c62f0e953d867798f6122294bae39b92e98c82188a973c6370da924b6496887aa5cb22643a552e3a28a141a970d1d908a94b7e22a802122614b7643c88830da51f2e28f87caa59f1c6439787830ef2128c22a83b907764b3a96dc02906324b6627c8716a5af1cbc83452d589c242547b08504a5a7)))) (q (q (ReplayFast.packedGroup 6 0x50e607f8326a86f195ca134923924614faa1ac30b286150ce2508450a8630d9c7f1542f84621812a16c4f70e2d50ae24b8450a853067c193542786161a4c9ff818d04764f94300860307ae3c42a12c1811dfd08ee08e823b064d508e426883b2461508632a8f16a83f500c9dfc04b03614df627385711ea549fe1308628a33b0f943025169a6ce181278bca710ca6118c0c89169233a4d9c2b08a6724ba4e649f48a611e2e15bc5378a5f09624efc2d1862f14c6216c26f88390a0e141407f83bf280606c402486049e2f06449b385610aaa42842ab84dd09f62324939927f015e3c5ca0f937d01fe18bc9b2c3bf103946760c8856123394b16250844ea33b4d9c346864f21c64ffc1f283d30e2a0c5c18c8f35089e156278bd403036201240258606909f15bc8a7446394ca29c48b48a670ca629b453084e114be10bc9628f17109a213c425883b105e216c283923114de03fc1df84b124e2118c2d58a6b0106077c8ce876103653c5e21792c509c24254779853f030215bc537927114d63c5c53152c58d1a1e1432792c5109a213c425883b10ea216c91883bf21c6171c38586650d361ba43bc84ad0ade168a962c68d09c2425429f81810ade4d949ff91c1077e0c0c9188a6b106e1c8c962539d83024e72818c307060a40c4080541fa7fe4d9418b83192351507635b84c30dd1502639e9408a837101c214541984a618a2a0bc143277150560ff87950ff60a4aa09c263084d50462eb8604a81f101c9964f17a6ce18fc203873d0c5214b41068f16a81b1cfca0453438d1a4d0aa05c68d0c1150262038628a80f20bc41e4f7b8e4e3deaa02c18103553dee7bd92308fbf1f7c3cb4f499e921d22a01c1ad0362033404f4eff89c23bfaa00c73b071a0c443c2933323b61adc7aa859d0a521c5a9ffd3671e82180a891c71b0bae448a9fec2330c114f962ee85db27a545a68b493e527f716448a753e58d260f749f293a122d24eb49be939300d71c4c2ee837727a61dbc03553f987ae181a9fbc7270e462e729d6c56d0d26006c04c83e91f8d207640e8508a6cf1c4c2ee8170a3ab0de41bd831727cd45a69d0856d0d26194c9d6819126ce1dbc1bc87150e260c642ac916901320fa48ea81b0a6cf1a4c9b39274a75b0f749d653f5a7920dda9f9c01f04260a8405b53e7a7ce4f4a9f8c0db1eed4eb6349865327ca4eb4349805f27ca4bc432b9020a7df38e47468dd91d5e39c49108eb8a7db447c0aa80b11eb14eb69d0856d0d263f1c9d680990e1e1da49be8376a7cb176c9c953ad8ada1a4c7e393e501324eb49e9537da6fa02b415093d2a7cb1c4438a84ff0c0e4b060c68f408ca70f843294f6d8ad604547b6879b0361194e96087830ad6194a9efc45127bb12842519334a5834b04185812127b308c419352c18ad643ec96053bf8e8a228443085a3096229ba960c56b20d647842b5904927ba4b0453393d916ea2d645bb8b2f277e2d329ecc7150e2213749f493d90c5e4f949ef8604a7b31d1444c8a6f14da21e49ec81811e820df430282910c7e29ac9f5c5d10d3a199a9f4c7270e4a2bea9f2c05f00ca028c05793e4a7cf02b415453e589b610929efc22127bd4f8e9e0837927c307340d653df84663bda9eec56b0d264f6c32b86010c121c4c2ed8f41033e3f1a9edc56b0a314f664258a6d14be3bfc53253d7a7920de29eac4ed26214f4e9e4802927a306340b853cfa73206349cc93b90312053a9e6c0a90b394f2e56a8fcb15914f2618b831900514f1e0f881b3019605da9e2cf5906f6029c94393c383f206ba9e0c1ad036203340fc53bf89624e3a9dbc1150ad606c40b88f6d0032027a9c7c42f27554e2e34993929f8f3f1c23f52c18ad61c6c188838d0e760ddc9db82a90bba083c960938b271d4ede1c6831106ee0b8c98493b70a214ef611986048cab195481453b789da4eda9ddc2e30ef54af63928727174d45a60c893a1087e1d9c3b79169257a3d629dcc311071a1cec96f8358a76f1c54386837706f207542ce80b509524df49dac7590ef54ece05a859ca71f13cc38a870d0ad60e349cc837703aa08341ac938f029d4ec61bb8f550e2d4b0638a871126660e343ac92c106ed412638d868d2091438e34690e2a75f0eb422753ad8e360c5c2ee8716a4ef13b48f046538ca649da9d5c57112463bca9d4c56b271d4e9e39f82590bae190431253a583023bfa9b2c60126ca18229d1c0b103b63d62978c69325e14e8638d86931e194e7e0c08544a73b077c0d6539b83024e66188838d06f14e5e188838d06ed492e39b924aa72b211c42653358f064cd29c9c6570c014e460a68536a71f045428c50f38d1e43ca9c6c69b0dd54e2634787851e194bae39f85e30e2d4b7e10683769fbf1c4438693889e7f3f7c0b8c37d1e7e0de20b4c17125be05a49c68453004e006c2b592eaa71b05a438e868f0ad241229c5c31123754e2612d862ca70f1c4c1bb53859f7e1d229c1c3bf11554d3e2ee82210c054b5e39e87169bf70d849a74171923605a60b48b3b02e21a3c6fd87190f123c320b8c17108a24b5c6fd537da6fa0aa29c0c4e7155d4dfe37693418c4e09a421452cfa59e14b2455c8ab237137ee0b88dfb26824dee3c6937a9bf705a459f8171166610b459a878523822ce49bf8dfb166d4dfe2e8934b1132212c43c8ef30cca2cc434d901ea64b) (ReplayFast.packedGroup 6 0x4f3c2d38e0d0c9b2af453b8ef91142218495d8ab08b4f0c2c38f8e0d00d606449318f4106fa05c41c8838f1e6e0c9c00c801f01fe044ca3b84dd0b4e08342b0896b11921dbc2ca864d0eee1d8c89894790d3125ae10682910ac2511c8988093035e036c06980d9051218bc5598adb15be20743a583bf113211e443c94728b4f06441858f411e6e05c400f801906fa0834931838f0722158438f85a70f0a1d8c347896b0b2a19343bb913128f34a0417f90338cba0a222d3ce0d061606447a0832702260df493185610e3e01ac2d38699206623222d3d47709ba06449cc830b1e820c9c07f8171003e0df4106829124c60e442b094472262024c0d780db01a60364144862f0b4e29dca3a8a828b4f0c2c0c88f41064e0df4106828901fe169c55c8507107e228477c8af08b4f18bc185819106fa0a442b0947503220c2c1be829124c60e042d354778322498c185871f22ce1dd44a55475a786141c1df883d08f221d4a39c42d2131169e31781910ac206bc0ef9457213210b493a84790ade0efc2d3545790f6226c77c8abca72b04c49ca8540a89315ac0c884ef289215646f894569fb73f6c43242278e5a089aa38c42f284d4b7e18892df115d51be41c9114a7a3008c9e8546d95962a8c4f08ab2a89f1e0c94a944f0b3951ae04c9238a1130c2c533487782624222323c64710ed51a61e29230a8cf447c0a88023063205c281cc04d207121a64349458a8cb079c2d2546381fe518610a8326a8bf1ccc8094f599eb20df48b380ff05221374a2ed2e328b1516e1858a689eb306b49e080b1039a3d62a2cc5cb0ccd459e8b38170a8af10fc9e45455823a17849e954538ada048487f545186ce16e2a27c7831ec612a494a486f831215b47f2886f016d51360b6816f0359512e1ed93a8a89315b4a23817106fa0de400c801f00460b841078391016e13bc99554478b2a10ec2ab5395a72a148a437c09308f1169e2e591b910ca21b4437887110c2204433385a715761b3c1d0543b8b32100c297543789421672a1ac4a323ae11527f2c4bb1fc9509e84a9423a38e1992a10c02709fd4ffe3179028a7cb0e3c7b182e321754f0e285930523714e86a119150a6db196c814517b8ad606448bd5367885e11829b2c19127c54d6e4ee81311581278621783c524624b5432cc83d030221d49b6837c8373278432c836703714aee4eb8aaf03ce4a1e2b885a4a45705c41be8023245509ce37982730849495e1da840aa457009c27f820e93c30c2c38c87830d321d8c4f081a1221d45a61e2923122034c142fc4f5f878a495c436883f0a0a137c55f4f07878a4c924f0c30b1e820d9c79b49d5877e438a380c1ad035e194e0238124844f137c380406b844e194c0358a608c9b43bc84281ae844f089c533806b80d606449b3830b1e823d7c32648c98ac2155c46492871e0e02cc9e1464d80d6195c0c892630722158492e830b286a0df4170820d02e2009c00f8f4126ce180c4b585950eea1ddc05b862500ee102c14491630851089ea10822700d606449b3871b06163d0419380ff02261934a1a856103224e6492e89d5150e2b244f18131222a079c9ad49d58ac21cbc3c187170ec613744b585070ade20e442d85a30b4a079c4ea84b113c13c5e2b7852292d715840c892730aad1936035819106163d049b38f5e844f01ac0c893670ac21d0c78b830b1e820c9c07f822688c712c485c4227a732497432b8605077e143441f88a11df21d243928a7880d719349d0878308c6194c0359101044e25aca1b51018ca601ac559422780d619349d0878308c6194c1134f5f8d264aea113d3a10f064eb455e88dd0d26509c9f2862f25760c2c9f2871b1e82089c0c093d328862abc3928f5f1f9501ae32693a10f06118c035830b27421e0c34993ad0e36239456a942727ca18bc118910109ba137ca1d406b8c9a4e843c18463275a01ac4748adf284e4f9431784e10d2608c4880c30b064e181c07f936480d719349d0878308c60c2c34993ad22d2509c9ff801f004223f40c093e7214623840359100a2d3138432693a10f06118c18586930c5e45a400f88fd02e24aac0cf922b064545a632693a10f06118c9d693e50d2608c495d50a38e4a428a326d4471e2e45a43269028a88f45a49ecd049061650d40d093d8a8774c4455f54358d1a193c9ff5169a84245a43298ab322d22b2ca1a9169061608c479b832706b603fc8c28a7ca2d350d4329916915de2ae4a23830b04623cdc193835b01fe46145415169a86a194ca1d91691562511e550830b096208c479b832706ca03fc86085ab03ce276a8b4d43b286a194c8b48a9d0ca612c41188f3706b60d9453b89d703ce1f9e3f38ef8a2d350eca1a830b22d208c479b832706b603fc8c28a74a2d31384185842f04620c9c07f8507107a20dc41f882f1092228443e8eff0e960efc0c0862f22d150ee5698653157650d418582311e6e0c9c1ad80ff230a2a12a1ad435061650c456f5435a87650d456a543ba87650d4578485990b2168aa22c7370ef550ee1858653287650c455e543b861650ec32a9441a216278aa1dd441061608eca1a8aad11fa079c21784b127ca16ac9d5885b159220e443c943b235a2bb2a21c4f726215106a1a8af29f0b10b47c2543f89ee0ffc1de543b8e3650eaa1ec30b221550ee39e871709ba13e427b85071e22)) (q (ReplayFast.packedGroup 6 0x49c14881810e3e1ce421984e10dea4ce431988991df232345428f81150110ce56987851f024e243bd8acf125a2a82093d3fb21760a4418586370dea2b4421994172772276c09381e70e96226445088670fae4624a3181608867172c47188e70c6e29ec9f987271df20e0c1c28399113222ac9348879078a0f0c25984af086619aa496c69b0c660f1432646f5a4c6060485d84e12426085410382a905c6424c2b79151109a218c84f86f50be521be38f93fb071a45a44378ad115062bbc77c938911322aa441c946890df4fec1c6916907020c2c38f873927e618bc319926b13c221bc5558a75154e1c9c35891c1213e4f2c2b7884d03024542437c38d071e0e4438f8739271223e45428aeb0e4e3be42038fe5213e2264496884d1072060484a9151246210b42b783bf10dd49ae319862f27f629ec5698acf0e4e3be49c486b1080e226444b8aa10c4e20e440383c5047e49aa8b4c38d071e0e441c0830b27f618dc9f98ad1150623cc27087271df2484c84f8899042a3d04426886721d645a49448181212a15041df8aa915d210b42b78fe525c14fce9f984e12426085429d521f90d6487a9f9ca7b11ce1c9c77c8847112e22ac10a880707860f2490986ff09ca0ccc8b081fd20a14f2e185871f22ce0df4388820d0c494d4e1858f4106fa0c9c14880ff28b94b86203886f90de1b0c255521386160c9c07f91470e953d66185871f27f61ce47068f5924c642ec0c08af115aa172c9708af30f0a4e243bd921315594b8639c829103022b542708af12672220c106871f26a64f2c849877b0ade16643ac875b22a24b844268863237246241df83c5042a2ab4193819f08fd4f2e57885cb15aa0a440c0871f0d3650d417194270c9a1b4c154842f077e12b41038aad064e15b40cf8478a6a718bc3188aed080e4d4c313539d90a245da909c69b28e13d66185871f27f638345788ad51eb22bcc9c4903593c22ab27acce0d061651047068af127f62b54270939d0b9623f41c7839106161c7c39c815713c24c9455683bf0ada3f9481a921315da1a747ac8181284e10b423b886f0eb24e862cc8778a427192c909503586160e441c78fe50ada0e349e8814d0e3e4fec39c869b0eee50d47ac886f08f2100c0cf80990a6e0c9c27b9034a73b0c2c317863115da5104909c739080e24b447e93fb15aa2bc41c6839106164f4438f815713c20534556939d0c46484c2f19454a73b101c1c793fb0e721ddca1a86c30a6e21bc38884f707be18a41298028a4270c8c193826104f2189a65ac11d045e0c9a496c30b0e3e459c1be8711041a18a219ac33514c119364969458866b484c2d387391c1a32d419a453b8c9a1d2a19ac30b27f61ce419a9263217606041488ab9156229dc88589d703ce3be444c88a110f24ce443090990a76169299cc84b10f21504a2c88db8ade1a6c3c0433586161c7c9fd838115622ae446d8a770b961c9c88589d703ce3be4a2b88971142228c4038861102216ac2d283a10ae6032499c86ff066a0ccc096853b0cd6080c3df53398e4e172c46d81e71df2515c44c88a11146223c4308811060a16ac2d283a10aea15cc06487bf2132516421786cf153a4e2455d47bf858e1efa400c0c90d9e0b3440052139c1a2af265ac38d191b0d6c96f488b85221a6c33345a78b4e222c53349d9a4263be2445c5a7196a4ce495d8a6d27d227645328a5b14c63be44458571191a2264450842f01fe212c4308a5f1f9616942b6939c93b329b40c8939927d2172c52d8a631df2137c44c88970f3220e4181850513b20f1452f53398b4e4cae7068a70a5770e3439d93cf06c24b7a7afc2ff09ae1bb2781c6b70b3932d62d38a6093b306442b0944727a23d041be837902e208341c8801904224cac9f948478e8a193678191888b4f169c326871f108e1e144b5830b28da2b6a423c30b22160c2c2d3864d108e27649e792bd15962e2e56d8add0b9618dc7e094631e09290631b8745113228fe43388392312518c28349d98c9a23267068ade908f2acc326c5a706161c7c706864d0f0a25ac464884706ba044c19382151e8206044ec8a3f257615c49d083c5155928fe65a8f5f1865211e18593cf147e211a4ecca4114f6428c5d689e11715211e56a84e113b2079c95d85710b4a21744238f53150d4aee61789e11945276651289e114ad25ae3478f0c8c9b0c2c88585a713b20c2c70693cf12d6193451fca3f030251e4520c727191a03fc193821526720f1455090a3153d28fe185871f24563d04390832701fe32324b5cabd27960c2c7a0832701fe2b544b58b9313c22f324ecc30b221623242b685a7061638349e79467257606040c4947321764f2ca3c87271df2323444c80ff10ce0c8c1938215040e09dc15480a7016a0b8c0fc859d0f021cdca3d89d914824a2451f547b83ce37440ad8e28a79706049e58a86a8e70c2c1c79473150e51e653d90a314f151ce9e58727191a1d2407f889911420c8c19388671072218410a85030a0a09e413b83bf28e6079ca3c89d9a1462762a3cc8c11fca10aaa39c5ab095a10aa9e5cad513c613849e58ac9109a1cb40988571108e148a9cac72d27294aee9e78e0d06161c7c91593e30e4203fc646896b150d32363a488991072445428384e1157d25ae4f181e712d621043ec816102622b224b5d11522fe3232464c30b2216) (q (ReplayFast.packedGroup 6 0x46dc47e84bca33707cc0fa819b0df20c8a3a8c5670ea24a2c2df81f50df1465e0c493a2908b137c3968131272a148c0c08845035a45a641c919a887701ac0c881711eae007c05b843b0b0249d28a6c39103120de221cc78715b612f48db819b21960c9c55183cf0872133a793d09d0b89266e2668cb50b1602dc0498f2684170e3c35c877a8373082c41981b90e5e45a44cd41b9841606e48a69169957a40d4578514d80d6159c91d90130d3139060988e408373082c41981b915a9443e39690f389be465a85bd0cb0b8906e641981b914c932d63c3856721a61de256dc38f06ee0b8c3bf45e989c24e02105cadb041617a43978a708bd32b6c1058a71106601ac3c393d10ace1c64879922b0302062485b91690e2e0e3c2e38a6d14c2234c53784e1221e17a453586310d3a4c94a1383bf085a133a2f4c06b031212f42f193d3013217a42c590cb264648e402784ce8bd31e1c3bc91b70d86432a105c20b0e5e21dc47e85e90312060439b872f00d61e1c38f9389157a2bc45798aed0b9618c434e9325284e0efc21684cf071e0ddc14882e328b21dfc9ce887e90ef13842738c5a8bd31cdc397806b0f0e1c7c9c485671e820de40b8837d064e0e3c1c88775003e0a4407f84bd236e069455e8af115e62bb4270863128e9082e035871f10664f4491590b70bd223f403587870e3e4f44419922b216e45a41c7914d196a1c5c0c484bd221e4f4c105832701fe066c08991b70ade162c99184cf077e2af45438ac910ee278a887c3b10776133a2f4c71f0e2e01ac887801f0042017c03285e9098e47fa56dc83315b629928b4d3b10ef545361ae93ce95b720cc472883315b62b54887c18900d64f9488784bd0f0e159c892c19b0b8942de0c487870e1a13fc01083b10772133c79fc38f27760dda267c7870ace12f423c819d012646dc2c580b6897b133c25e80b695b71c7c915899b8e5e2b52419c06b0f0e159c0c8858306f205c49b5927526aa0e3c00f92731eae511c05b47318ad6144a035c99b10661cc4035899b28b51cc64cd806b14d24f4479f81270ad61cc44cd806b02420c9c7a08181211242dc851898315b542de09083270ad6264c56d508982421f7279fc12709de51dc4cd806b14d11cc6398899b9e7e42244cd4f538cba4dba79fcf3f1336049c18c83170e1e1c542b58e170a26144408f83d100513cfe0938f3f216e266c188830b1ea6299279fc99b0616049c38a8191129616542b08559224a04542cb856f216e0c5c389870f0e1201ac4699449278a4ca43bb876f0ec61a6479f8a6b2696228443085a503ce27422a1c665238e150a892c56b0a2e06c42379282a16f266c185932aa1271cf438b8f4f8bc23d3a7e5c5e328313dbe0c883789717101c2f0862893372e2c4cd812714ce15ac09089c70a320efc724910b02420c9c10a83230ad6266c9e893cf257a2b6c13c91291edd3e661ea85169edf489c4d54b8b933638345b1899b1c1a049c09083270ad626b49e88ada95d318cc88b4adda1462d2a4cdcb8b13362b740938ae91ed227440f384ed0e3a4f4452d8ef9114221842d2856f0e724c448b38189029a3c9256ed2bb15ba2e2c4cd8f53024d3d660c090a29ea715ac5318a5b0ae2139c77c90a3112e22840c0884310c23d4c2d28f6f13a1323690f85f295d347dc8dd84ed1ed215ac38e8741272e2ba4108811f0a220ec49e94add824e266c56e8a64971738344cd8a7095df0e3439d92de95bb06441bc871d09de246c3ba91669337049c09083271e82060456e899b0ad64f444e390a311c22b6a4cdcadd02420c8c1ad8121064e3d040c883230ad64f4410f822f04f22bbc3938b8b13362b6a5c5c1210e92226443383271e82064410a856b108e45343198637077e145c77b899f0f72265a577c93715b52ba62b589c7279d2b7609083270ad64f4470688fd15b708bc10f8aa31dee0f4428b4acb877e4ea2551c21f045e00a2540c73f04b217842008628925b3d040cd832291cf442c4eb46f589ee4492093c1270dea20ce0358ad68deb20cc093806b156a29a4035886f061629fc77c88991072212c5408acd09c21bd42838ac101fe1ce419183271e8206048a8856f125a15bc47588e695030c2c0c893fb1e82169c560492da17642dc3c048e786ca0c2c9e8871f1f6a087c11793d309ee238e1da853691930c9c07f8fc090df0e3439d8c8c9067049c398c06b1c1a2b9a37ac30b222a3f2c07f81811e820c9a2d3c327066b03fc88a4127824e299c37a8335024e169c9fd87390e3e2b6c56584e1106629f41c6939927724e5c0c081890522500499c8add11321cc2419c335024e2b6c2d393fb15960c2c38f86f510662b749c489e1154520ce39386c917151e562428f98896b1ed425a46f5824e2aca19ac8c9024f169c9fd8335024e1bd43ca873914ca29b4270883314b64e649cb818105224ce444c934b0e9629ac31b8f8114dd20ce2e587271df22264447830306f20ddc0c0829126711e561c0838d14ca29b446a88d114b613842e587271df2226445088a31072223c43088112462141c1828307078a0f0c1e487950f2e20cc3e3810103ce0e842d285ab0aea15cc06484b705da3ec237ace0d0b4e0cd40938a7088671e1435891c10dd6411c3744127a7f63d64437812708662b445778f8115d218cc37a4433a7f63d6443790bb24c6) (ReplayFast.packedGroup 6 0x1d0427c83150e2d3d762b58ef7005204342894f578ace4352793c7411ef111f604e847c9d7f044c1944eaf83e616f26f8ceb91d5e0e747384ca38296436a56dc567247503c607880f30e2d2b4605480b303f12b1e18a8350956307c49894a41839e06b24f0c56d0b8527666f288a51c0d25ae2b08552925b432c05b80912399234627e85548fc31764345829f0cfa1f840c8856121421ddc1bd47e18fc21a2c14f809d045a0b0a3f8c09105811f8614f85d90d161a0433e84a3255211323efc92d06411e2e00a802100be01941f684228dcf252c93a858789f6113a1b8c0150042017c03283ed084d03a687e86e681cf039c074837100d6159c38a85110a2604543a188d106220db418b811f07b60c641e88f35089e3b2c2c386c909a642fc767819b034a1fc42428e5b1c0638e489a80bf08b61f8440684b68b0f1c742b3878a88e314cc82b852c86e3039c23880e911a21c74035878d12d61d0c2b390c7229a161c1b8836d0fbe20ce32e8ed28fbf18cc3ef437180d607cc1b847df94d6234c21c479b8c6618dc5b7447181ce1c7403585670f16039c03584710dcf159c1ed84c71012146427887870ace17142dd81a51e6211e236dc2910d3651620dcc2910371198e0c8855888e301ac0c8891b06f205c41be8f57232e160400f913086e301ac2b38115276e14640d9911f278e1e6a0dcc42d0cd503a646880e70e3a01ac2b387870ec606e407483710e2a1c3c18b851304161dec15486dd224a0dea1b8c06b0ace1c743c3876301d21b6c86393d106f20ddc2c393ed041a0dc438685130a2204540cd836d0b8a1b9c20d93ee86e30ddc03587870ace082c3be877b0552162c36e801f216d03a638e806b0f0e25ac2b38763218e0e341c889d901d21c54387831906de0dc4288875108e205547b6858b0eee114433140e980d6159c38e80e90a261f7c1c8838f00d61e1c2b3817122ce007c3ba84c50b7503a6074806b0ace431c1c6839127a20554419871d13b21e1c4b587630e1a13c4287847108a61ddc4f083730cc607cc0bb93c7223206ca331c36d1c723b547658ea30cc62f34651813114ad2786035856702e20064a0149d98f0e1cbc7ae499b83e61712074c06b0ace431c1c6839127a20554419871d0f0e25ac28885190e1a13c408a84531eba0db471c8ecb1d7e02041d380e90fbf066c85f40e980b23d040b88e5b1d0207ec89a80e9007a1f7a238c7870b761b743bc41b980d6159c073871d0f0e1d8c34c89d903721c5428985111be20f54238912523a906e603587870ace45341bb81b905420b8c3bd870d0a2237c41ea93e6837306e44cd49d980d6159c073871d0f0e1d8c34c89d90e2a20224ecc391071e01ac2b3899b003e05c44ec819b21fd27663c387ce93371e1c2b384bd11f716ec2e2858b219523de1de93c8898b131484d48f38b961992468c0e711a201ac1858121064e0c8c1178277043e09e49298ef700ca2396269842891a3039c090806b0e3a159c3c3876321fe1a62399c4e109be322a0dcc01f0551039e073830b14da1ccc073831106160c0c0dc88d10b96299452d84e10e4e2762468c0e70e2a1d44035486f826238e2399c73301cf039c0dc886f11ca29b4437914d106629944f0806b0f1a297c46988d091cb039c0dc886f14c1161e8a6806b0f1a4f442b393b90e7647dc999820b0b0e3c9a468c96b0d1e1c0c105899a90df20cc035878d0e3e21bc4b588d111ca2b445548a83078a3dea472c78d0e3e25ac8a688e509c2278453a88d91df2226451f863308722a9a472c78d0e3e25ac8a688e4912322440b148e5954223941e28e4908722b3a468c06b10de20cc55c878d0e3e25ac4688ab0887347047c0864508720e3c84e48d1953a29dc2178ef91132212c43c9099052240d41be85e9274910e68e086b11f02162c376838f26bd039e21c8a6f106610e40dc8a6114da01ac2e5863711a2235453284e1264a0f241e1903514c61c943a28847113220e444785070402039c4734439837201ac2b3871f106610e43c5c699201d11d6551832088731e2c23a886f229a4f440358ad111e62a0c27087271df2427c42688991072141c07f83271e8206048bb843891cf1e3c828478b8b9621bc8a6847527a201ac473908d15a623e447b88fb150a138477c88991072223c9188507060a0c1c1e483c301fe1e3c81a83270f822b1c7a0810103021e2c21c48e791ce29ec2708a410e4a40d453c48e78e4e290427084df206a2afa3c5c56f272911d623a8ab8899f0efc724447590de453403587870b961c7c9e88ab11576237453b86370e4e3be44738f051156226444b88a1042a0efc43c88430fae0c9c07f84750b1222a439c8adb0d3650d4a2c84cf26e911d653b88dd229a1e1c38f85670bd22abc098852302c215bc0ef843908ea06ba0dcc1b90f16471a23ac5670ec611d48db51c7861629c23c5c06b0e1e44e23a8c58312951cce1858a60837306e43a8873315e206e43a887330f16471a81ac5670f0e16248a68adb239d1e2e035878b206a2b528e3c1b90ea21ccc55e43b78f0e0eda3c5c57f229d1cce035856724761e2c3998f5d0d311d463a881b8a3370a4432646f983e61be23a8c06b0f0e162482d93330ea22bc403585890f0e416c9998751157a29c49fd806b0f0e162482d93330ea2453456d88a90d362b5427093532336))))) (q (q (q (ReplayFast.packedGroup 6 0x260439c8e0d135a4c044d58613134a18d439187471132212c41c83650af62604429893900ca018470b896d1186232429b856f0b22264427092311f8215041df80ff0302290419387610ada1c4c3038953078a268a464c57b1302214c49c83651c1a26b44618613134a1c8c38a84f511922642429c74110a54c062bd898100ca018c02f865d085251542648289123208c4904837095d3164429b48c3842a0cac30989a51c1a26b477c836d113208c44338ae91345049e35581268c2715ec4c0806500c2192c90792248af738344d6806500c6017c392857b0c26269448c864b0c4e1a6c98089390262230c1b2828d05160bac11889a328ba26ac31b92e7229345243a3545d8c26269432587b8a6031cfc429c35b23e9184e48c945d0af6214c49c813111864c0470689ad00ca018c02f8365051608541188e8f1d8e268c3098c8ca8bb15ec42989390262230c9808e0d135a018c02f86331346246411883650515214e429945c9ba7056c0ac8dd2a8bb4c0405680a300c6017c146828b28ba0c041148918a8bb018c02f9301051a515617d88e8a6034c0449c891900c601841ad83090e760d52980c57b0262230c98094551c1a26b4392806300be0a14175862f1c1a26b4032805f0e8e227c32e86570f3a26ac4d18e490db2516e1df9457895a108aa2ac62f1c1a26b439282150e8e226432e865710ce26ac94489a28dcb00c48b086e4a89303140638164a8330c0c3cc485386b624622bdc06500c2390ca0c9301283238344d6872500c2017c4618dc9289237447148dbf0182246418f8e2d1df60784018889700da210c09087a312da214c26f8fc10a4612442bd54498156028c0fc541980c238e29e7c06100be04540bd530186ca24623c9c79300d9467e32f919ea28f451c3a252b38f0a476a94ac86710f2445c914d459042a0a4415f52238d2a48a430350bd8d1642f235ac6450d69082e3c2820a93c302744f046638ac2198a858c56b21612a063258a80a36b1a5c95950fb8cee4c02869c689236928063c18a009b8b156c6e248d18ac22342863c695279d3cbe2ae90fa979b158c86347b181761ec25dac78521a511ee0eb8f2e88f311ec3b084789127185444991e297073d5c035493f927e2ed43c385670b892806397877905d24a5249fc4d317962e0c5008e0d0c5e2f3431b863517822f142eb87370c4a095c49f4b83979612b434d8e0d179a2e0c5e28635226f488c9794b838e6e1b1449fc93f1dfa163492d8391170528065008787226d28063c38a010ef61de42c6893f1dfa0e3c5c14a0194021c3c541910d160928063c38737178a1c0c387870d179612b45e688a9175a1c945008745113e1e7436c82eb02ae0db4541941904521d8c193944783520b1281fc7370d8a1dea500ca01207e0d945825441a3821ac47c0863d208e1baaa1ac4331f0150b6300934f235140fe2b38a01176a1e1c2df916f0b1a01e481f5427861e0c8a89bc72f226d4f962c685c0a19b036c7db4bb5a84e2ed492d87870ef20ba42b3893f219a432a5dad3e5179a16245d68583176a139c2c5856f127e50b444c884b1506432c2a0818117060e3c14b837aa85b3bec5d653e58b1624fc8658b0527ca2e0aa0cc6950d2e2f045c894191c91509e3978bcd0e6e2f1439087030e1a159c3c38763284e2f2c3488a82a84f18d43a386351132219c54186950d2e2f048a18b910be250661df83c5220e2e7a868c6b721a1455e16e9156a77b0c54189873f23e2175c54091a9277a4282a02c0ff28093b4670e8dd902b638e23e5cec31c72376472d8e1d0f963b42a0bc149241d50061a9826106b1459e8509166a7e704ec1aa46b585ee1ad43765381a79200a4082818d09f24e02065c0cb013d0f662ed83d90c014f4e2b093d29b87057c0ac8dc2a7df177411082510626084a9f6c7130e160d4a9f3c25104254f4e4b585590b1e075405b53d18e7e18a284dc3eb21354f3e2ee82250c054f2e07981b0a5f34be415752cb814e4b2a9e3c1c903314f160d981af01de44f29ddc04f02494ee618a8198a76f48ac01453a5839a06aa9d1c5dd25594e76014818d27ad4e5627b83bca70304f407e53758e8250b26e3c2c3058a0bd41574dc58afe440a6ddcdc71b9e37146dd536f822a43b29afc3d909e2145a96cc73d25b14ab634692aca6ab076c1bc5353831a042c0d85339822607e2468c18f11a14cae16b82aaa6470b5c16e867ca6270b5c15352e183a2053a81dc03720754b7e10382aca5a70c2c19152bd83a203d40a652bb83a6066270cc3ad0051384622985db075a181a6dfcdd11c3236fc0ae8e109ba337446e4815f1c5137460ac815b1ba14aa62538536a5170ee4226527386aa0d44935c1d7029d23de38a871311ed48ee2ec868d12ee1a041039124a457158427e818f244e4b142ac52278ac225ac2aa844f031e3cd243bc87725a6318a90fc18b0aa9484e38791f1279147fe0d48326a3ab05bc07e51cf8e7e428438b51cd85b2189283bd07702e9471e1aa917781f21c5a8b3c74125b1449634086af054d446630187130bb6177419390ff821600a286ac30d061e00a284dc3d92135428618990a088e7012c23950b789ea25aa850c3150051000e02d8002a13704848284a4194824f02828d1b1064e0c340144c838a0a48c426f8c82a06b04841944f79830e04140f581aa9edb) (ReplayFast.packedGroup 6 0x2483643fb8c2a0e9424983faaa1f1db479585baaa1b02440d9550b8f0a02dc868906909361bbaa84c2ff0de6035c1474fe38d220beca714835a69620d47f15241a4820a3a7f1c5c91fc5487e2b0921eaa0f139ca1155058ada11daa81c785295512de05f845b090a12dc042524fa49e33227c6c58b20d103060608f8ca2db02ec8b6446f80961c6c38e83ad08dd1ef638d871d00321ef23dbc2d50f6d1ed63da860f0c22368a3dacd6d0c1a358225bc7b5096d003e00783f2aa030df40e9837683df07bc2df54ff8d0a4c8c35786ea864b2a8c19254fd809e03b409254fb8ace07cc85f54f984b20a32a7bc4b10b5553d61ad8f74a9e7159c8075361880e4d82a78c3bf20d553be3c284c90d1e1ba2a11c42f284614faa76c6971e1953ae38787130c4546662469198a9d309b4314526f8e1e49baa59c7370bbe52caa73c6930c0153961148ebe832f1764012829f063242f481e837d0946065c22652b18d2a0fac95854e384520afaa70c591203d537e3688d40a9bb291c2588a24a9af535c59f53478e0a1c0c20393469fef1d5c3ae8ff694a718cc52954db8e361c7ca6cc79b16ca18d45b454d7878a2cba954d2a90ef1535606280c31af53f9e7f38624849307f412454d38d3642f27ffc65d05f63ffa237c46f07d953463628624a99f434445454c38b3241a2796c7570eba1ba47e794c30e061c1c79680b7094e14b2a66c0b30eae1d7424d8f2ca997166c29854c983e645baa63c2f70d721baaa62cc730c6631e2201c7030e0e100c296849b0851530e381870700c253060328532a97f1cd437454bd89ae1bcaa5dc1f70b8952e639f83588a8710bc2a152fb8d16177c33e4ebba5f6113a747ce8f1c760cbc75d547b8d3a51ec8d654b781220b12a5ac2eb245141ce38e9072a54743ac9514fe98bbe101c35d8fe8a9671aec31154b18ec21442a57c64b0515510611691678d2a180a8abd167005118f63c286b10c7a1a34a2086e88e6b12a48ab43638e6a0d8aa56c44324e952ae39c859b0ef952a6143828900f20db29aac1d526a9529e39b86bb0c495296013801f00324fd299fc4ed0e82050c2994f4b8e4a15c47a548178ad64cfa065c3a7086a205c1e6403f807e032aa51c04921dd3f6e27085cb078a17c42178fdaa303139c8c054a18d261822832c35b20c9433617190cca93f1a1c9c9443f887e0ef272bc07f00fa395aa4ec73d1f962e2c0145279892649e2902c033074e1174902949b817601b2a4cc6c709521df2a4bc65124d952562b48518a9271bfc29254918b76036c2df4893892607f41d28892a91f124c449548da2921b623d9c7e90f6538de6ec815d1c71375e6eb815d1c6d522e10782a6a913083c7a854878c221e42705c3a9091a0fd26f7c497275d370e0ec81529b73382c6e18db8985f01fc03e8dee972730bc0988b92a8c74f04970c1cb035903d607a92e080830104092543181a607e27d7c49f0766102a005cfaf07ea002c008888ca76f0eec2ac85550c0a0eb496253498d0e518a95cc5d72571423e02c805b066d3f8e319861a9e3f110c8474aab8ab6160c2aa4a9d82da236607681509007075c0a9479f8b024d242a947898186200c03647558f3e3d0a3a7c05104790d7e52f862f06be2ab41b3874f154a1d543c48aab0c623c7c55347558c5e0d7c55683670ea91d3e1b3823106421c3c389874f0eb2180a1afc35f14ea18bc7f18aa70c6618d45528aab04621a348628f19269e0efc1f283d307c22a7446c8ef9113220e491893b715413f8e31788d91fc62a9431b8aab1f0210cc3428aa501ce2a22a0dd0d50052041c191510580f2506a7f1c35f14ea1c7c31788d90462175c30283bf07ca0f4c1f090d5153a0c9c07f8ef9113220e428484dd09be1c5c39e8a9e86bf3f8c556835f0c5e1cd48328f75009a4414555830911b250c45528631154e2a0412c8aa31f3a0d527f1c30906b63f8ca438aa69fc70d6c18488d90e7e09641aa8fe315020c841178f9d154544161af9104a90f18cc7f18aa4a90b134c215548382423dd2a40d2bd0a6d0eee38885550ab20eec962547f89421132a3ec6d3234f469c2f8547b88b21b4a99fcef70a211ab699f86ad0cf53ece2688fb2a8f3112c2a954778c42109a914c5cb10d621d491485f2a5bb4b74332547580a2386287bc46d21ed42de2c890b6a80f21f4a038f42a8e718543078ec6a4cb0b24932547185460a5c035546d8392036c7d241a7834e1d8a3f5c0d700be076c3f5546985be02da82cc48d07520fca155c45d20b1084615582a7042219ea705c15f02ba382a862c6870cae4312a33c6bb1c2d4a9634586570bb24a92a31c5d90cf9517635586eaa8ab1aac33e524d8aba4932993d32712214d9607f91fca64f47dc1958061116a04c471c8e0d06d94c06430856f0b4947de48188fea14b07e40f38e7d80ca0184714851f1ced240e8fb89028a3b14743cc4e1780ca018c94d4ae98bbe42f24d6c191264d26ae0ae81f91cf92696387870d032242944a549a3826238a24c8cf4328b616aa4c0c06500c214bc49a496d81c613ac2914243848618624a9c56126c924e624981fd1125246633b844e91d302bc056868b0d221b1a464d21900d5230e1f090e28af715ec48c4613842a4a222bdc6130af6260403280610e7214cc38a910d11d1214e39c806500c213d457446138af6)) (q (ReplayFast.packedGroup 6 0x2dd47a28ded16be148459d91bd113220e441588671e8648c42828b4916aa1bec27185f1086e2d9c43e8b2b07ba15f42c88ee0aa7337b45af8e0d16ea3d148de88a110c253dc59585ab095a56d2351c2ed0d461b527a2c6c91c1a568c5ba45218d9238345ba89270a4218bca9c863716ce175c1f09411044208cc77b8f448a4356dc5a485211ed227d2290d5b7169238345ba8ded16be079c3a588a110c253dc29055b79c1a2dd46f68b5f0e4a1d1444f88a10f3a2184adb8b2b096216acadec39f0db156de7068b750e4a38345ba8745114221846f68b5f2b6e16ac53681df03ce446c08a89f4ab6f12b4adb55bb85d656ce25686d8aa8b15bc48d53058b924cbc31893052a9523262b088c8a97b1a44839545fa9da01aa8f9c1312a89408e346864f29793efe7df8efa92db081c7f047c1a8be2dd4348862f0c862db48de85c91132219c88b85f1042a0efc162809d16564dcc93b8b3a8f1f56cc5a44521a08a2caa09acb3b1692137c3928ded16be24944948749270a226444b88a103ce07a40f18839100e210c43091151e86148c290896d0b4600ec1d28101090e1f0440c87c90f1e208c811813504820c148f955b98f0a4864536502f885640bc21455b787b656d68fd8a6cab5712947b3513987c614526f6cded16ea44e46f6872f16e95676181888eab33195c9fe514984aa09643634deda29215bc2c18b550b122d2427387252b3229b4ace87471132212c2a081812b562cec38e8563201e162cada8451165616344938b1927322c14adb81af036216cc0f990191bda27d2adbc091057202dc1c7837aab5756d459591490b122d2439287872b322dcc3a4889910724cbc5b3871b0ace56ac80755b5a292160c5aa85891692139c392959916e615bc2b295b50eba1c7438d8b3b16ce18dc3a48899109643ac29f83bf085a131c23b55b58aca56b4807514ba2961d1aacecb732a7218dcace52cf8e7a101c96755b396aa453e8a78b18a2931e1c8a455b187ba4a9e32b92a6ab5f4bc459555ad8d2e29b2ad5c7610eba29b4ad5869516562d9c31b9372ab573c6c53655a9880e1cf4276852cab4f3cbc00489beab4b158c2dd52018e364802ad1cb730c6e54e45b3959faa5229b28a4c5670b7612b4acc91490ace16ec2df9491124e5684acf933516e9567e4938567292216fc2dd959f2b431274896559f8e86159c2df81cd0ef222a439d8b49160a07cc4fa836d02a621ba8a4cb730de21df43bf956916ea1c8434d953922915676a948b66ab33134cacc937aa2131c74884559989a65662acdc39323b556662b3878d0b8a1e3449395970cba52faacbc69114d95656abf8ef506ed4f4e9e98449016e164e2c9921eab271aec83f86830d163c22ac8c73b24e5563e2b08191280556363289440a1c70f7487154bfa97e1bcaac5c5690a211fe603f87f8ab1303640fc55878a6603b42385585854a084aac1c68d0c0556060988e3eaaff0b9412e557d8b92552aabdc2151f753c363448f0ca19f044c86755218d0e5482abcc59109ea256a8a4d1490da555dea958624824f1e1439c8779024e4092abac4df0e4a451a903c713062a0c4c8d49206aae7412c31355718e6e162cab7c6c30ef155b61ee94a0a0970b94825556b823a042c7a74649863e44f21b1c64906c555a639b877ca04b40943be5567809a01240d85087a10e41628ccc0812331221e02b82c9110d3c9e1288f26a7870f149e152a181e64a82192c3650ac6046c289871509e213cc19255659bea08dca9a55638f1a43e2ab0c71f21aa1c5aaafc6ab2abb1ce43c2877aa3bb1a0416184a323b916162c2921ea41b1a2490642ad804e0a9c15682e3248d556e1b28ebeaab3076c7c055579bea1812aaac68b053e0b0aaa9c4b10da53c06347878d1e0144263c69108aa770474a9d4b4f8d2208ac5a75551823a4382a63c6ab0ef550b63c294c6a7fb50b49a78df523524ff2aa7c6a915d141063579040aa9b43541935187a30e1812aa5c3c50be146762eb863f2339552617c8288aa8f101c94dc259253555163a581610fae2282aa1c5e10812188a80bc2fb0d22405aaa0c40723dd54fe1149064aa7b1a5c162553b846a4382651c59b19454d4603182e726a145562509154a86f0754a1b53b986224ee2a3ec6310b9251f2a9ccb6d0c6a2dca3dbc2cf0f6d38de71b8e70aa6f0c3c08590e4a92b0f6ca4a55358d2a181a9dbd26d276d54ce0908a66aa63005c0859402aa5f1a2c14f8680aa5b1a2434b806a88fb1a5c23e552b8e261c2c1a855298d2a08b495c55278912071c411512d85d244b29d2c1d3274941d616e9074a0c3031c830404b80963862a92c4551f89548e01881ff00da1e8c3fb829285e30b1c17843578fd21ea2124c24900620d5a811c487204554862ec860688ab1a2c16242d581ba0b52227c455089e157c2aa52eb86f20aba7efc7790e1619ea7dbc3131fbe4baa16ac2dd1f6d000616a8000aa3f083c157551d8bbe19dc312551b8ec21bcaa8cc0c509123f62a8bc0c51fb15456310840b894e102aa89c1d702a91f4640687d0aa23018c1a48717076203e477b84fea4370b9c8f2c4a70d8d45de07b91769ff3017c7fc424b9f26092a895c3b1225541b60ec814e9f1f00c46f743fb87f6185440f8f8f23c937be062806c827f04fc1a947b780fe486a004c4691bdd000630787b70002) (q (ReplayFast.packedGroup 6 0x6b2a2ac4fb005150de3c3877aa86b12c49ff86d8a83b17140e785baa7fb174434e9422a7cf1e1c92d85bf20ba16ea445c759071a4e5c445877a83ef54bc25190bc80eb01d40fb80dea6d71364377429584060b3c14a5357856a52a29a3c68b0bce0a7433e480b853e202a48cc4a312313e5603e8f94a5e7116433250aba5e642ac9f54e3380b2016c7195345820a06aa99ec34b2afd4c7e5768af30c622b9a39ac77b0e6a1df276ac07f058e3ec2003ced51d023b0c0038e8c9fd71d843ac899a9f3b3e747f59058a6331c3c38a94c0a62b1e14a2e51c78d2a193c8e390c723514bbe38a84f109e62a8c86452d1878a4d14aa552c9813a1a5c7e352c7845a54d2951c29d0bce4f9a934c393207d1fe60ff87f8a31f19148c7524189c2451a915c4b10db1486e3228432a4171aec83f51e3894611328e3c6011bea08e43044e7ba18e4cf2736c21d045600a2715c4ed220d386e70d8dd31c5539a67368e690d9a39ea736c6d10d9639b28dec713062a4cf28a7c4cd0de53fce1798ff2a24b1aaca7050f78e1e1c2438a951e82331c4c3878715041e3f147f086248213042408c8028a16b177cac950758aba569a82ec0db2b41413e786945e9ff3192c9a34fd1839e41723cfc55b0f3d1ab634286ac924f008c49340e78bd6039a219c4331f013e76246920a9f331a5cad84f87890e410a7afc785298d3d1639e95429e67188490d4ded81ba41d26e3c5691f3130be1b294e4976b177ca534b8b8bb2527a5bac02d29352dce39e8b8a96db125c87b4b678cba3d7a5afc68528a92d56031946896931e1cab849bf8aba26fa59dc687209d2cae39c94c2963301ec61741d183a23e1a4fac5671769275618a91c692531a1489248018d22371a245c48b100111ee924847a924f005c91546f983ea1be23efc30b0fbd10ce3dc843291e3030c8454855802e3e723e7c5650f9d20963c2941c8feb165c9b547c18d2a4c7a2a8c55126310a36920828c8a9f153ca1b43f5809a3cca003c1fd23c61fd441087ed0fca185424983f5000e085a3c7c2e30cee42d22b9c11f021a3d3a290c3dd08ed138e20f841d23f507a68e0904b1f0104d6a3085f881430f14951408b81162dcc09a862f014238345ba8ded16be249c0f48b491df62284430928716aa138c8e08b6d0c662d9c34688d127f9138e6f68b5f1c1a2dd40f48b4901423bec98088a083d338345ba8ded16be04d431780a101162dcc49381e90ade169442e889b0e921c8c5b69597286907a66f68b5f0e7238345ba808b16e61e1409a862f014247043be8b6d07021c8c319874916ce2284451868d10c220442d59357074104d66f68b5f1c1a2dd409a8b4901421c943a288a110c24a1c5aa808b16e63d1c58c856f02d249d209ac13501162dcc39c94c30f0a02847068b751bda2d7c493874b14da22843488b1910c2082c1c885ab016e0bf425690230de61f045b3413581162dcc39c8785014238345ba8ded16be3e043be8b6d0ade1c8c7a340a183d202845b38ded01162dcc7068b75124e138c317863316da4704a1a86b11f0215bc348813500d6551c203957289c707a459d80a116ce022c5b98e0d16ea10dc1df83c516561324ada41e981162dcc38e856b2b7102866f68b5f03ce27d40508b3b03c715ac08a90d6814302845a4808b16e61a346f68b5f1c1a2dd44938501026a15bc2b88b5511a2193c9fe41278b4614fc256842d2a0902860458b730e72530c3c2959f16da028445088611bda2d7c0f389f51ed22cec0f188390d1a249c32781e9024e15bc2cd85910b462d54256923121e23f3c1df8ff90855049e39c94c30f0a3da43be877911e214c435c814120be049c17e902283d3137438889d50a09078e0458b73124e2264050863d16d902867068b750e461d22045c1e90ae6078c29084e303be028404545219e8a38345ba92e51bda2d7c29084b1165612b442a41e39bda2d7c0f184e30a4212b42588b2b0f1e1694536882510b51e3e6f68b5f0ade15d42bc878e89c7138c7e845739bda2d7c25784e30b4615bc2bb85730f1d14867a28e0d16ea37b45af8a6d0a4224961cf92c883d337b45af84b303d2138c2d540a185da028453685219e8a38345ba8ded16be1d2c9348899095a12c44128b2a8143148459d8a6d0142137c2708b4916aa16448a740a19c1a2dd42908b3b1e8a02845b6874b113220e434a92ef0a09138e7a28e0d258e2dd2045cf451c1a2dd449289291f62138c04592c71fa302845b68ded16be53dcad7408b925224947d88fd10f5e138c7a28e0d16ea37b45af8b67011612b42588b2b0e96226442aca6d104b2d9c7a2852116764c54875408b81422db47a28ded16be148459d85ab14da216c9b9808b0c962cac04e8df689c737b45af81e713ea1e9c0508b6d1e8a1fcc32580791bc910de968874a814337b45af843709c6078c41281e9014120967068b751e8a46f444f879d0d45138e6f68b5f1c1a2dd42908b3b1e8a10dc2718b2b237a2284430889f10e61c8c25786a12b5a168c5368491013a185c2bec6fb263510de7068b751e8a37b45af8521167646f44508861113253dc5959539077e0f748758b668143249449480a110aa3f44412857d086d3b8626f931a8afb0efc7068b751e8a37b45af91bd113e1e74a9c84e3165629b41cf95b323f5138e8de889f0f3a12c4ade44379c1a) (ReplayFast.packedGroup 6 0x45740088201106a14741f9480f80c6017c6f38dd48fa7019403180612a8638c22dcc72312050ade0018361056d0da6391836886d71a7404543698d3a452a15bc5b900060d9448688b700ca0da4001827900be109c15b821506ca0dac2dc88ad077e203c3e990b0901f24bc39388d3101e44a448e48d3938244a44d748b7802a000c1b28369003e16e4456823d0d221e14839890c915b000c1b28279121a019402f91a090a718dc31889c4901f39244db47d38e221c3403280631fdd0da61b488d305f6214a1b4c7d30b72000c407836902260c9c4bf87152161203e3e988b70b72000c407836b12fd203e05780ab00c2017c08a936f1ed2512c0bb81df03e615ec2ce88ad101e1e74497892b286a2422456c3a107021bc449747d38b7202bc051806500c2017c456890d022a512c2b590d702ee07cc26d84290c961f4a469c5b911ba42c438a90c911a522de001836512220bac2dc806300be0a2432586570fa7248448e890d159639222dcc2b700c6017c2dc82eb116e1c9c3e988ad051218bc32b874711320bac48e937311a61f9c484485380c6017c81947d3856e22dc39387430b720bac280893329f615ec45687490f0a2284948886110a6077c2d584ad0fa524ce0018365116e0adc10a8ef91132219c393892b11a608b448e8637108e4a24045946712412306031805f051248f43f3c09d2a7916e615b800300ca017c46085b906ca197449981df03e610a42bd84ad0fce24ba499c00306ca23042dc8853056d24462dc892e90a71974032806100be05dc21380ff077e214c49748c180060d9446048ff87ba2e2a460c2b7118223fc2bd800306d6137c032806100be24bc77d8899114220e443091150a0a03fc1df81771bd6108a0bec83d0c6205f247fc00306d6018402f81f302ee03fc47f892f09be019402f8efb113220e42848921077e192c21348ff80be01840bb80ff00060dac26f872d125e24ac31a9146918322dc15b87271182263448888ff1309244615b87270c6a1d1c44f879d1206260cad9806500be195c21449038c6a019402f8e4928b6523247fc06500c6017ca33873713122384a46914b095a1a6c2119307077e22ac4c148e18c5e18dc8f8898291830194030852f0ade1c9c032806100be162439c857b0a664e1426e8ef903be22648b481769173018c0308e67065e38a245bc5b900060d9449748b58f0e5112456c3650005214e8b8850c8fa7019402f84290c9e1e2a2dcc36b00050ade15b805f00c207cc2dc42b7856e018402f85b982ee044c47f42b78af6019403081df056e24d44c0920f0ade38344a193850e46169449e885d244a226c97642b7800605cc0ef857b056e38344a142b780ca017c77d8899114220e44309287126e43b44c8893280070adc00185b9117a48242dc82b7000622f49938121117116e69e78003298e044c486417d8b9245d2001c5b9000624bc15b88cf02264b4c4a84003856e000c0be88b50af6569c45f88c11ef905f600187d30af5000e15b800310a6077c0be91f51169214e2cf80ab0146214c0fc8e7090a7000c1ae8902800723844298003115a244408992d3128922b603280610a5e531c2b780ff2319000e42988e10b3e0adc05580a300ca018c030805f115a07e445b8e271cde39946e787271df20cbc9c288a30922071440880030741214e47082b703be26840be88b5116e3be444c883910a6230607f88b9a5a622e2429c2b722fe214c460417d80c2017c0be49a180c2017c45f8911022605d2470c2b7015a02ac030805f1df6137c44c88390a0e03fc47081df02ea22d445b92d31c720e5c75c48e19df6226441c8f43077e2284430806500be515c2d547d380c2017c0f9817c856f018402f801d002a055c15b87d30a02049476847d3856e243415b8061241247dc4378910856f018402f82b71c6d16d61858f6e856f568438f81570b7202ac051806500c2017c0fc85672b4603fc0cd82b712fe1f4c4c793191b8a0fe419089a11fa216d410a84e1084610a43b183bf0bfe18bc285910113751f4e2dc95a1056e25fcad180ff0fa604c48fa89428fa7077c0b0946f0fa50ade05580a302ae568c0cd80ff03f2159c0ef871f25861c9cad6900f0e9256bc450830b1e6e0df43eb82b702c204c447055af8e4e1d2445087d702c204c44a255ad8156028c0ab95a703f14b0e05580a302ae07e496195a78b120fe2961d5a301fe568496191f58e7647d2961d4e1126a4b0c49955a380c2017c76855a180c2017c0908ed0ab3f048428a871506453ae675c8063065e3a32acbc0ff22fd564e34889c29de301940318ef0aae71a74369557187c22e2aaa1c6151c8554e62e486310be1549638a84fd2a230a941be53bf809e4efaa72c68b053e269c1bd87090e261d8c3b690bca9c31c943938934a49b165492654c780be01840bd548b8cf61a04171948aa9870b8487b54c1885a3bcaa53c3dd29cd03ee07d9402a93f1a74a4dd2f30da551a61ca9502a8c30e347af4ead804a0074a7a903720c938060ed91be8f8b549415e41838f8a060a6fec75d0eae1ba26f9cfc5057d02f605e8e01019237f205ec0bd017e3ab21a4c6932421050e1a4814328aa54422a5c07b010237ca250c54b09424a2a9bcc42f26f1517e77b8516a2af4dd48ab5437a86e167281fc787207d515638b84fd89fa5152a2ec1f30ace)))) (q (q (ReplayFast.packedGroup 6 0x385c47789bd247e252200ac0090e4a0fcc317806500be108c1df88ab0c9626ba004c06500be10a4056806500c2018c00e851d0e6e18a490785c70e22519c8f886270d36017c25680af0012005400f89891306238421386d3077e220c43391b8803f0adc032805f0e4a007c46588c5084e18dc9c1401f895a019402f8efb1132227c41c88790f3a1b4c31b89b30afe109c33283db20ea255c2178992802b0adc05580a30042005400f898d13920dc477d8e7d113207e443c84c7244e19944b1842f133d002605780ad00ca0184031801d07e6147439b8629241e171ca3391f10c4e1a6c15b805f0b660fec4c689c9084e3bec00488991c963a6c7718ee910f204c470586671f5a3fb21fdc0af003a1cdc032806100c618a490780ad1dde238400e83f30e6e47c403280630c5202b405784ad0b8e519c313869b00be3bbc77d86371132227c6f18e9b1dc626cc43c879d0cca0fec36b45b3919a231431b8eee86e3077c15b88cd03ce15ec3c39110815f12b4056806500c2018c00e851d0e6e18a4907946723e2189c34d926f056e028c02f8fd10eee52e42d980af084e0efc0048370815f53844e480af131116ce031806100ca49bca5c8629241e47c415b85b31cfe39cc31b88b9127516ce03088cd1282268c4c6437180ca0184031801d07e6147439b8629241e02b493794b9056e017c1b888cd128226340f28131227e38fc7228dc91c860e0c246879086e3019403080630c52483c93794b929c247c4313869b015e260c47088aa815f0adc0308749113e1e7436986d70c6e0e744629581127502b6032806100c600741f987370c52483c388946723e240a4313926f056e000c051805f119e22cc4c784270852002405780ad1fa21ddc6df913f29720db44a1831f026238b471f8e451c8638a40fe8385070612340f2888c815b40a415b88cf0156028c030805f1c9602b44d58de2815f40a415b88cf0156028c05690a50af502b6814805f00ca10a4263837124a60484497401d8a3a0fcc02f9029015e1e1c4e282b7118e018400e81df1b7e37442b3916f0b7e26142c18725132e3f044ba81211241007681480af0f0e017c0328429098e271421383bf138200742d983f9130a1c9447780ad135e0dc431b907311561a2c4de40ad8e361a542d8401da05202bc032805f0006109c4e082b7118e02b4051806300c2007473f8dbf1a7e214c4d783e10c92159c80782890d2a0c02057c05f00ca10a421389c1056e231c05780ab014615ec0fc84db03ce0f7473f8853135d14761f982b70156028c032806100be19743dc9029118e271421488b7095a15ec0fc81e71ba216ac42e90c1113625d477d920913090fee246926487e71474814851d07f60fcc4dd88fd00be019421484ad084e0efc2e4860b00c61b641448229125d1b6617582fb139e214c8d386d88a3b0fcc32f88fd07e6197c32e800304f209fc1fd89bb0c5e1f9c28e80ab056e028c0fc856712ca273c2e488cf0c161e2c40787b10d3a1f4c4e6815b0d161e1c968907312fd1ec603180611d16393c74f815b00621ec471181a51c111e2e030805f11d20b1480781a519e634640ad8d268a3b1f9c4b285c9056e233c030805f1b7e3744968897f0242482499343fb8cae0fcc032806120520fec4c7920f288223f21fdc2b7119e000c1fd813112860d6c49743fb80ca018c0308e311c86184472643f387e60adc45683fb0cae23121fdc8ad0cae1c8c1f9851d07f6000c456827f11d6000c13c87230c6a1d1c44f879d113220e44588971118222f43f3878b095a16cc36983f90d361f4c4c1880f02b6445245ec78712e2018402f8dd11f82159c4c985830b7d22c631a82b7000602ac051806100be48244c188b10af607e499381e71ba20d6c8f9893a91631c8c31a8747113e1e7444c884b1162019402f8423117a0f6c4ab48bd8f0e4824ad289830ade160c4c9907323021a2c4d948b18ac61c7431a84ad0da61a744d9868b201d22b639183f30a3a0fec31a8747113e1e74032805f085212b4369869b1de115fe032805f084e0efc214897106e2131c2bf451d8e4622c441c88ad07e60efc39182b700ca017c32e88dd118a10a445b83e1095a15ec45e8f431e92147445f48dd856e02ac0518065116e15ec0fc81e7227e39dc3088e7e916f019402f88e48aff0adc05580a300c2017c0fc8dd10a190fee05780a300ca017c4db8657084e10a41df83e107ba25ec26d8749113220e49188f43133e26342bf83f887e7000c032805f0c6617249a5889910ce0fcc45b84cf07f622b4213842304fe09e446e8759129e1c7c481897b2a96258c263904e91bb18cc9a58899116e237447c49038616432246ed4e3252a253c14f89c8916f4d2c44c88670b9218cc2f883bf125622b6032805f0b731974213451d8ade0fe21fdc6330b92000c9a5889910ce0fcc28e88a110c20adc05580a300ca017c26785b9084e108c32e8279095a258c263857b03f2079c2d4913f1cc639dc73a8e7d07f516e6001835b2696226443385c90c66115caa585b8906b04849ed45b9815e028c032805f084e108c32e894109b625ec715898d02621f4a28ec2b700ca017c466865d215e109a1f9d34b1132219c2e4863300ca017c94485f1007a0efc2dc82ef084612b489b86a10d364d2c44b85c90e461f4c407806d0f461e9440c87e5042e) (ReplayFast.packedGroup 6 0x227f7c393207d3f963978ee926693f5e78190249f67079c4954fad84a647aa7d2cf0b1f161e020aac17f02f607ac0aa4f5d83ae14da7a7c6c70f013cae95e94629e370484a7a4f119c9e263405b80d120f53c0e0e993e08873159c47d4143a382163421c40038006050a77ec0032a493bde001945e9dcf000c7734ef180064aba777c00328a913f600184fc9dd3000c9f34ee38006455a1fac00307e93ae600192ee8e6b000c39a4e6d800639b274fc0031fe5042600181089d37000c8e34e7b800639ea74ac003237915ce00185729d17000c9e94e878006417273ec003297d39de0018ffa864b000c1924e758006555a739c003240d39be001954c9ccf000cab24e6580064552731c0032541393e00191c89c97000c7a74e438006424a718c0032ad538b600195609c57000c8204e2780063e92025c0030095388e001912a9c33000ca3a42d580060b5270bc00322593826001950e9bf7000ca854df58006473a6f5c0031be9379e00192da9bc7000ca66463d800618f240bc003102d377e001949c9bab000c8664dd180064fd26e7c003299d3726001946c9b8b000ca0d4cb580064342558c0032b312a8e001939c93eb000c9c049cf80062ac247bc00311ed273600191189393000c70c49c580063d7221cc003087127060018cb4937b000c86a49bb8006426a25ec0030979131600184c4936f000c82849b380064282496c003125926be0018fe4935b000c55149ab80064f224d1c00327ad2686001924a933f000c8d445f7800617da4cbc0031fad264e00191309323000c8ac42fd80060bf24c7c0032121263600190ca9313000c4fa4985800642724c1c00321092606001903692ff000c795497b8006411a4bac0031ff925c60018f10816f000c05b496580063bf2014c0030051258e0018ef6929f1aac14f894e8a9f1aac3c290bd053e1c4c385904d06fa153c3bc49598d2210ca4abc7850e760e3499991e71e061dea4a8c2750ddd253e2d987789293159c922956301cd25161c6905a9287000c2b387850b0626943fa8cb492831a5c7c4493d83224e6249dc5e5288524de2c187b8926b4e6407a835292671e2c85e492f81fe007a495c5711f7d2486392909e91f7000c3c388fa923b3c6c78680e68b0f160c55585870aad244635587850fde1de4386870b0e76155488e8b5e921b1c7c87c46738d56160c32f86730fde1c3439d8b5f223a2aaa484c2152311240e1a0880291fb027498d48f985220bac8d548ef8c6e22ca475c113223523a61df92970b5523963878713061a3d7c7a88b5e91c31e14a76870305f61f9c8d582070d5a0abc7f082e10ef51ab6001878529da0bec8d587050e061a3c3558f5f0d5a0a643778fb30ef1237604e89e1036210b49cf48d38d2e027416148cf8f3a52d436a48cd84b22ed2465c0030f0a3e3484e930e84230b8410884a12911231e06781ae8b6741342d98b5e918b10bc87a48c180061a1435587850dd216b47ef867b208e1c2c7af48bf85f616b245ec0030e76476c82387789173000c39b8787262e2d2492d869b05d24c348e448b780465082459d37325c922c6a598bb50a6a42d2250c70d2516128482948ad8e6e1aec9da920a911b0a7c9c3952e910326b4331485d8e2a198a429c85306e63c7a429c68908861ddc33f47b98ac21ee240ec0ff21c11ee600181910f72252c08e9524901f0f14a3e47d3800613f4a3c80288f7343841858191295a559c4d394028ce7156c2c187110e16154c339865e8f6319c43bf47a1871a37ea3c8c7170f17000c80446d98006160c9f3865e8daf1aec574465f8b06449a2e7d53b0a3911d600184748b9b153c33d45c3871e1b043bd45b38bca51fa2d6c685262916a635d91be8aff160c3c385be8af71a2c3b14533831a4d12290c29b0ada027429083af0772170a290c003273a00a41b993ca8a3b000c8d9894b053613f21fdc5df0d7619f43ac91be87f34f1c0d943d587aa562a1f9c003023a43fa1b8c78d24f90da68bb814e856f0c14447401d803a0c9a097c12121921c5428a412b824206b2057c121015b432438a8512815704b40e387a0814743e403540658d1619f2031c6930a41018638e8563201d017e2ae90e680ab3e6c3d19080804318d41b4401f8452438200ec7150a2d005604f81aa801308a4864400380060fcc28e8009003a18bc15b865f04f2192c46389c5002a12b400f89850e4a3beca468899113e228417682ef10961e7443088ef0da6017c010805480bf0194030805f00c6377c28f8dc880c70194031806101463a547218e8702620922051c06300c249e428f8e3080ab0194031805f1bc63a6c93c8ee2804312b415b88c70146018402f856f1fa236fc90b80210af6160c26385ad132e25643459181137900860f385a8803f0adc46380a300c2017c1fc856f1fa248242c489750af6079c2d28dd12181007632589c0802b0fcc00486570c5e0054325806500be261421183bf07f20adc46380ab01460194030805f0e7248242c4853312ea07e426e8dd11039005600a800900ca017c21183bf0c96002431787250e8e227c3ce889910ce14741f982b700ca018c030805f118e11ac4d788d30be24b9c36985cf0b9a032400e8ddf1baa3724243812f23d90076032806100aa00c46f787930f4604ac40c88811c85005600a869b0012000c13f83f304f2)) (q (ReplayFast.packedGroup 6 0xa3c19f8288a3cb1cec3bc91e521b50fd670c873b0c5e4a840a48ab10eb21a4c3be88710a560fd421052a19c321cec31792a104660884a0087131d2a26cca73875907fe1df49ca92a78b2250ca950c6050c121c4c3ac9294a53b01143c29469165649f405b929b85fe408a91ed23d00894a5639d835904aa21c2941ce7709b243c293ec3930d724aca2e0c5890b8141e62c89078a4cb18d4535451187c2158c28852178462485a288c62f244a49942885279a20e4894932c4f109e6489a928c695254d49363178713062a267c302524b965a022c2178b569c331d0438d862f0bb21a1c9368b3b23da51049a783afa44e386471183af0622522a91ec62f26c1489e1198221005103ce07993baa44b181430487112961485e317920f8c0a461c2ed85dd210939ee34a8e7a9d0f1c4c3858e871bd50d161a2814506d13a1e076835887eb029c05a84da84c7098c30243eb802e0fac1fa8e86a41303bc1bc43f58c5e0f6438d86010e221c2c1fa5207821a14528fbc62f05120a3c19f8aa31f8947d603c8361051d47c61f994f4a3db1c6c2ec8f6ca3cf08c483250a985520b5c94e4ead8c5e267c6f586009d0f18bc304860307d637aa268cdd91c3a057c73844bf89a212fc05b4dcf9d0e05da022c62f008a42a4756878d0e763e346e784d3239239dc3768cb500ee40ba8e9c5d12845472639d83950b1a1df26e7cead008a18bca348dcf0b124552756c0452392474c8f88b150e7618bc38f835b06120d74756906508ea564410f8e23076a504a8e9d1c9008a2cac39d94691cee479ca9f91d31525479e3c28a6923ce2c528e4c045215218cc8f691c923e31e141c6933320de255a5a3cb29168e4cbc59c51ed8c6601148548b2b28d21cec8f6953f23a62a528f6c785162e29ac10591a1238d479e34891c70416479a8f4c69b2565479e26b8dfaa3bf126c37451d386221c7c1ad8f3725a654fc117821f130201ac2f28ee2a39f0f444e251c9962e54fc54a51c78c5e1a4417e86f28b2713d42c951bd872a0e4c8d051a98e3a13bc38b51a78e3a258c6fa426384c610928d0c4c309ae02da8c6c3bf1e8545de1c980b687130e241c580b6a2eb03d4931517186120d040a780ed064545a64bd86e8a10b048c84245738ad615ca8acc093016d3e0e3c6868f1f0545563c6925109b2546ca48514f8ec21d6c37543f587ea145a854d0a9008943fe2b3898d217d435635990d1880a189a854c2590c5e1ac48e08f81072a0e4c31384a516ce02da721c1db016d011602290ff0c6e18cc3cd953f15d509361e88028808b093431790cb0e220964203926f2a8e3fe4a0b90d10d8a328c72180b700e6011421380dd22a93e4e5a48fef03dd093687f86330c6e093464e90ff0c6e18cc77d889910721e6ca7a80ff0242445463c47a187c642a22b9c7110ae6144a126c24d0f412dce12c862f21aa0a2a3d0d0ff0c6e2dcc12c873f22322c6a126d0ff0e7e09641b0913f150218bc03c828b1cda53e48a781570c660cac18080b9119a1e8496f8dd91d463a343f98f93049944de3a09158a1ff44dc3a090ff22b3159c8abc5891dd145560288288a10b043c014437f8f0e0c441c6933306b2163407a814f06fe008c8f441ef8f0e07bc4b290848db3156c36c514f8e7e0b6c16e9576a27f0c549f95137a1fe44dc846913f19562da4a7a835b290603fc7e08c729dd31e1c774513f8f0e160c9998c0ca26f44dc31a8c930e4a43fc89f8ca916ca53d41ad948301fe3f04637513f8f0e160c9999258a26f43fc5a48fef22632634896c7870ace10e42df858d12c944ae3c38567087207bc4b25127823e2712888c31122220de288cc31127320e34888c0f506b143fe87f91110e3e0c2488c8cc729ea419439180ff1302048463991270e823f0465591d9216d449e87f911129ea048463980ff1efa325a88ccb732221096e12d93d096e71cfc1ae83090c5e53d4756835b20ca09644c0835106aa2dcc9355111a1fe2da2873c56b0c5e439a87fd0ff0c6a53d4a9f906513022a0457050ffa1fe2c52880c10d1ded43fe31a8b65062218bc12c88cd21a24e5c9cc914d150243fa873d0e7219543fe0359471031a39b405b90ed80ee5522873c573138d43568688a8104b21cfc039807713660d441aa839320bd434620286c3253543364ea9272a1970964a0650b59cc64b5a27bc4f71c8541de1879076a15f1a3c8a750a5889619ea83bc56703e641ec9228f01294600fc83b92bea143048475c9252a13b02742b681ae8f9b1a3c3e64fcd8aca474a46ec56d11b902365ba8fcd01191af60ee80b6893f1af48ef849f20fd41be18881d506f108463c286ab0d0a08447af47efa38241bc7c045cd8d561a14aaf8f5f0fde1c3c38585cd06f1426eaaf854e9cfb260c73e40a3a97a1c742b580a283df16340f75093885e45924a7c785129d424635586e8842308442d94871a9321dea432c86510e25162842d4bb016d3ba67748778a0eb1cdc7258716a0df076c9d98396a0bb145c00e84f309e208d41118028a0a71dfc0e6906ea0a3031484550478e6e1aec3c050418396054a445c73b111540de2cc80b6a0674aec0cc858d24b540a639c85992add0fe61fc81b09feb02dc4c68ff5087111ce08a856b0f0e07cc0d985c508e64f6a804c56b032245ec92694e525053ff609092d29ff756ec8fd4ff38616) (q (ReplayFast.packedGroup 6 0xb3e3c6862f1f06133485786b71c9e163473b40af8ad604849af80af0a2613cc4b842bb8462556a139d0330316160c81241b780d62a620bcc231069105169188b5681e70d9438f910b022641dcaad40d78c5e2562022ceff1599010672586248007000c02283e124a2011400180d7044208cc07983e1242e0fd4020926481e7175c54091a681af011400183e1242e0fd4020862f28224992020c3e10e7618bc346863d0f0a49f445e8e7328160f642058273237a4684a0081d90ef9000e39d80450e3618bc00185d90d0e49b459d9441269e08cc0208025062a1c5c77780f928020e347a89349207a1afc1ee844c80831a1c2ec871b075d000e02291e701e6011400181791c320102063d3b906b1030607a94008083000c0208045000605e43c380f30e761dec43882e305ba030434a82be8183000c02281790b6d01061c9878723921cec317856708723ba43f589752541000e0228003045a03cc93280450d1a1e1445e86b700820e541d58cb480830114001927d0f0a1cec317877d008209c48788e7323420764a0040418f0a1cec3be804524fa18bc739940106a2076412f91a121e1000e00180450c5e05141c9838d01820cec1a08041068a1a54a2092f90e222ac407e82bf058609f40ce8dbf13c9010607980d70b3a05140608341067e0e341c98003008a0cac31793030082182497c93bb01de249c70885b7057e0b0c13e81a521b23a6473c8e5f1c8a3a9c3158de0818305141ca839301ae000c07983f5008a18bc06087610d261a5402080c728620da2020c0f301ae01143498695028a0e541c983f5000618bc02080c785764a82020c041286200fc0779178818305141c6839507260fd400180450c5e180c30492f90bb616740608345057e0b0c17c809703f237ac07089271c2210ac07a834b0516106c2088ea31d0238747468ecb1ce2396c7678ec303fe0b3c01c805b036e031c8cc442b808a18bc3018713071a1cec1aa82691b762792060c0450c5e18243018713028a0e341c992f900061cec19593bb01de03b41aa8345057e0b0c13481a51c6e38e47408e5b1ce2376401880c0868b03cc06b926485770aec180414581ae000c079873b008a18bc0a283450eb21d84349869510e21dec05380b104aa0b740fc828906d300fc0d94345828a0fd4001873b008a18bc3018713068a0da43ad842b06b203d4a31442b81ae011431786090c06176c9a7826d04ce0f9421585b781e649922cec0450c5e55b21b4c0d7008a18bc30185db0e260fd400180f30e7621c43be9295016202d4836859d2ada249a1a2c0450c5e180c0a280d707ea000c079873b27da54ac07a825510e21d6ca3142bb81520374817414581ae000c07983f50e7601143179303028a1d6434988710efa1dec05880b504aa0b742ce8289124e01020a2c62f008a03cc00180d7028a180c30487132776013c9048e871f8a099c15f9264828b1cec0a2875910e21dec12a82dd050d0516301860929fa4fb206bc0450c5e1a343c288bd0d6e05141ca8cb51cee43c406b92a0828b011434688bd0d6e18bcac187130e2249f43c282bb15620d141b48145238a0eae73b902286d31a3455887850e761df41ac80fd04ce07548118cb4868b0114317868d156255b4ac1927d117a1e1439d877d0ade0fd42ed869b0e26171c904892725f21f041af8a6d14ca541c53142bb8f0a1cec3be88bd0c5e54249f681d9196905e63c391c90e7618bc93e8f8d250602da09fc40b20c61de209dcb43222a2cd2001c04501e60d8400182330442386439d862f0d1a1e147398ead027644fc1a9825f237a43c2001c0450c5e1cec1fa813f00061c44079807923ea0d84145825504a2176c1a2924d02764fb438d838d2a3e0aec2fd8369020a05e407e819d05850da62db810502f10aee92882ba868b18bc558899f0d2a0aee18080a901ba41c2001c62f00f20d841458251249a09548fa871b2882181438b83e500060ec427e8f290b6e05e209fc68d117a1adc93e878506c21cec31795832a121c4c05b8395027d03ce02291e7008a4e9c36186c50c5e1cec12c85d707ea1c6c079878723920aec1b493bd12ca52e43bb8e4e81e70114317873b04b254a42eb83f50e3603cc119822105760eac2ff8e9515623bbc866834528020e3453389e514ca3ecc53143ab87ea0114a9480f3044208cc2eb873b0e3618bc30094e70ec24ef454091231dde489c79480fa857703cc022873b04b2175c38d836113aa2a0491340f3808a4e9c362862f0e7609648f795290c7a175c38d921128221d8434983ab08222dcc8ce8df505120d8415d830101b203cc0d9524b809201340d9523d939e06ca0f7c1ef0b163ba245ec7850c5e1ba445e86eaa3ef1adc37451e583b20d6289bc0291bd64dd286cc08b249618d4594842f16a50fd6022929d247a0fd41188e19845a49921fac04523ce011470c862f07ea0e4c1ca838d21b21a5455892f902920afc8fb82f9206d436694e923d24c90fd694e80451c3248f489b83f507a60f944d9873b23ca4a541ac90d90eb209441368267085649969328a6e8a5314a41ac51f78c5e3c9430151e58e761c6c0a48ab11bd61d6498885290ef910ae8fb82be87eb0fd4317842b02920d041a58e7500e60a2a215c3f5072a0e4c70c862f0c0a528430487110eb247942cc80b700ee4a848b1842aa543) (ReplayFast.packedGroup 6 0x417e203873d16c227dc59e94650ade16dc5ab917f09c248c407f83bf078a2374596504181ae0f645ea8b1b00061c9c2fd8749114221847dfcb6113ee2d2c0f385a5125615bc48d8b5697ab0f6400186371f062d6c5ea8fbf13e21d0c1b681e7168a39c6738904110dd3efe31b89f11df2000c203873d180b228443081e7166e53dc2d28b270ade1a5c04e85b7263613845a84bd593e217ec51dcb5b162a079c5a28fbf125615bc48d8b5087b31c7c39380d70c5e2f5430481b704520f6418590e12a7603fc71887491132228441c87d710c2301481e905f1466445451d505f83ce16940b0856f0262173c62c917f191540f6203873d1f9642d280fca4d18e6408c8bf93fb1955301639b8c6b142f4d3438b43d981ae2f540db8609181a30141ec87431df222644508beb142e2fe441c886103ce3d0c99785ab077e4a5c79c43d98452035c001862f080e1cf41ec8fcb1fc2234c77c889911422fac50b8bdb10722184a3283c50ade48c42db8bfc9f5b087c4e24bd58e4e18dc7c18229049a1d2444c88a110721f5c4308fad203e2f5487080ff204628b488a8a36a047079c2d281610ade04c42e78c5322fe32125eac7270e922284430889910722f945088bf303ce3d0c2d594f7077e12b48fd8bd4a03f31946479115103a30027d6c6370e4e1d0c7c182290e922284430871f01ae18bc203873d07b23f2c80f8fad04523f844698a1108c63ce280fc6371f061c7c6008fad86164384a9d8e3121690936004812f23620c341f1824c9f0701ac5494f458bae50ac22882630946189a794c567076d10fe2f08401079e13ec21f46e78f0e2d2439b85830dce161c0c590249e470d940f990ce9d5b1cdc38b4ea79cb608c41938e010bae1c6c1a5825321693a8e39b94d09cbf2d242c34de18c5e39d41e9871b1bc2268472f84fe9b8b431ca9b899f1ccd11d66e2802308e93a660f9856722dd3a5694c911f28b905fe03c856703e64a640bf8e87a23e513273cc1b115a23bc2739c003160d397e2c18b4f96921e1c98b86c51c9d0ede5a783b69cb71c4c186830f133e50ba722c3e1242d38de0a888d909e6494a70ecc970c663272529ca531499386614d821283d307a44b14e01846646726fac7370db1330665e8633198137ce2c89481220537862eb87370c5e4ae4a088761081a3ba4311858d0d8a25925a7c4c1169e26c25e3c003178618cc5e34ddf8ade46026ddc79b16d12eae1e2875496e71c3477449b1a0b626c44544b4f89aa101c82d8589115240342974b4787c249424ead02109e2441a0f4c29b1f5904ee0018ba10c6e2e6a06bc1e90276035c4d1c56b024241741f183d1045226da4a1c78520e5230e4bd877881af07a417d80d702761a4400187430c5e250c4618974902f205c4e248c3843a258c398810d1cda205e1e88816827707a409d81eb8f0a3ffa09dc1e90c5e04ec34882fb03d504ee26184d709a604ec0f486910c5e0bec1148fe3058a230c3c2942d138643dc8ff48c38f6e0e444c94801880e377a3dbd26321760624a3880b681fb20040d487110e261c2c07e81d903ae1df2359c59b203d04ee0f480030e8618bc16788c302750b3e17d86912a5208b44ba413b83d218bc17d8691027607ae3c286f283271edca2c413b81ae04ec58a8633162d04ee09d81e9098622f4167413b83d2000c06b84c30fd61d2444c813b03d61584317874300061a4417d89751286147416781db032504ee06b80030fd61d2444c813b03d720e458a8633168d04ee0f480d709860b3c00187eb0e92226441c862f0e8607a417d84ad202e06243c2914d07221c3c1bd877d0d6615bc79181ab1e9203fc09d41938312000c3a1862f03260dec35981b1035e07ac89e4975a9523bd415f40d781ae07a24a1c097169d230e05280a909ae1e148e346b39dea4d5a1f5cdf30511064e01280171ba2268c14b8193016d0b3e3c286910c5e0bf465a86ea846b08d408b90e0828f0c6427c8147032603f20f4c1e9059e0fac4ea856b0c5e134c47d86b905ee1bb2315c60d0e7202dc82f94ca859f0b3c3468ab1002e1acc38d862a8c1b1e14a558cb52ab90b3e0f48b7329f6230c26982cf12ea039c570894300061fac00187491132225c566887910860d7c53f89dd15c62b042f481310ba210bc292860d0cc90b3e3c2862f0d1e3f3c1674b7383d227560358975952618cc54a49598b26164481248c389a618bc2c48b2b0b7b22a482d91551c2e16f245ec3912a051fbe39393688fd71c8c19d46b38c5e1aca1f5c68d0ad6230c1f083eb0e22481c6f546b38462273231ec71b0d1a18ae5c18a5c8c13048475c87308bf715ac7b485fa86470484acf83230bff0f8c1e889bc8bf71cf420384ed2b0e271a1fac329045e087c1fa45b78b2613d4468939083d307a4269862f0d6a43fc359840526fd0ebe52e80e714d107a6001862f00d60ebc3c286b11f0247040f48e01072e15bc86a86271cee1ad42038401082a12b43f78289124e26b453393e91e9116761b290ce8a27556c2198327023a398cac344338e2a0c3c238432986420ca408e89bc87b318bc39e84071f960f6431382610c5e10ae7a294eb07e60c9a1fac3f3137a0c8a1ecc62f1e8a53ac1f98322875f18bc3478432875701ac52e43698ade4b3a1a5c73d2a810d26346834584622734ac1871304750cee39287271755)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10920f4c365137a11d20c9c2530326084a07dc3e307a242144b1925281af1d8438b80f101f5000600080d7000618bc3a181e904c629bc58d822d218e5104a948f9924a21a5438887130bb6267c4ba9595124e0634708837d05660cec03c81050a664754145433b8e860db4145841b1d023b3c7658e03006a12da131c1e90002000c317863504c6078c19d8a6b218e51047cc92510bb60efc4cf892716722c0c7bd8b528677175ca948a5d0756159c0f98e9902fe041455887591fd616fc26a84c1232e02dc12b8ea284c718d40f480010e36035c001862f0e860db419d85110ace098c5358695201d098e97895291c0229741318319242604941e984012b1e3d1447b4263aa524bc42eb83d928223d041db8189032210047a283bd0e1a18a412b896504c50f66a9485d707a60edc1ec8171031a267a1ecc253050e0a2c10982d700ee0c021dbd2c1244d0cee00181e90e860db400080d70c5e0eac11690c7288254a47cc92510d2a176c4cf89271c22436476541e98002035c3178e450462396c19380ff03d208ec0858dc51cea06dc55d83bf211a3c3a0f4c001046218bc72d832701fe391406b80030c6a08ec0858dc5139a39d43b083bf03d22a5403583b706761d2444c88390a1a2ada0f4c62f0002396c1188327021608ec73a899f1bd637147228ea704a6084c0c98de100d5064e785932b2526189a06fcc130c663032000c0d70002037c3a183d91b764284a62856729b642343a4889910720edc3c38e1d14a6280c48e932f1e7500061ec80d701be42340008a6f16361d440f481f3167a3ca40c98b4b0e92226441c884b222a4d94831475181ae037c0008b1b14de0f6484688fd0ea22cf40c98749113220e44258b4b20c6445499780ff21be2cb23a8c003160e27dc3a1836d13fe2d2a0c9c0d701be2da2000c3d91e46000c1ec90a101ae037c794860b211a280c52980e7045243843a480ff1132225c450883910f2201c42187d70ea244545d08a3318fa04c40b0816302620e6c0f281e11eca0cc437f85230a4a124400081928ea342343a48899107231647e08507191613743a84a5381ae037c5018a990452035c06f800307b242345c28c1717d62fe477c85cb09be226444788390606169a501cc73192e3bec44c8ae5181a20e4114813b903a445206fc0df01ae536409d80df0c6e0f640018a6911fa2d143928a0303d207cc59b8749113220e488a80ff1d29280e001863701be2c045a2872507b2159c3a189f106da3bec44c88971072210c09889ff166e137c88a852301fe15bc98b8737169e1b1492d8f0312c927fe71b886e91fb0f642b380d7076d04ee31b8b1501bf0f642b386350c6e035c00180df177e1c9c92c90a118de1d2444c883915c208a41db90e1066a324a06fc63707b2035c001862f11fa30bc11490a113fe280c18590e101fe037c09d8f7d1751037e501863707b21c9c3a48899114220e43eb8a53222a28b4098816102c61cdc3c38b491e7e45340ef8067016e259404882f901bd294e3938749113220e462985071f8213743a88c84940718dc0018b7f0c6e0f642b380030e4e1d2444c88971072210c5088be517e604c426f91150a4603fc39b87870ade3f5cab449ff880e1cf4289cfcb0a2523f606b83d90c6e000c549830b22163ca453f863707b24284549830b0e4e1d245608899112e20e442187270c6e0f6455a935b09be445429180ff0e6e1e1c5a4914d1e7e15bc788460984a638621ecc0d700060f6447e8b0707b2000c06b88fd177a42bc501871f178e18bc0db8609045204ec5c2830b2a76438407f8e31218240f4a328baf0ade15c42e78bb691fb0f6400186371602000c31b83d90c6a2efc52989ff0e3e2ee406b862f1f06079c1148b7f049a4384aa8830b027603fc71890c1207a53dc5d48b8f1df6137c34b88fc87b3035c1ec8bd519825364857cc2f036d33061ec80d717aa49640358c2f29b12f561ec8bd51982035c85781b6a16b0efc46e50af8e4e18bc6178b1b03d22d8459e87491132228441c884b10c239c4831907701fe44545a550778ac247f486e81df012e1694838c56f0a39418e39985070a0a03fc1df83c5165a23745ab4e718e92226441c8079080e441421384ad077e3d242b7922f261507a69d490b107c60f442798e6d03d133065ea80d716d22f5406b83d9287a30325eace71198218dc5ea83d90c5e2d6c427863701162d1477d8899114220e4425886120be2cdc26f8f43222a0efc07f906316a247f486f81df29ee2c9a831c57111ba3a84593505fa8964dbc820cb2723262d42427cb5b00f23da42039105084e12b41df8727166e3dec7a4884f16a139c66608637162933061ec8a538c6e24be6178f8287b3035c1ec8e711df22264450883910c224bca6c863301ae294c6608c13061601ac0048229298a4384a3280ff0ade45fc2e78cae925f035c1ec94d901ae39c41ec8c0d19823be445088610fae226441c830b00d60024497901e9ce3035c1ec94d90c6a18dc1ec8a491df2225c4218cb91ce2324c9be8ca924b2228443087d7113220e4185806b12a6002407f90229ce30f6406b8ef9113220e4a6c92590c6e18d4185806b27f600241148ca918de565c8704bd580d62c521ecc3d90e4e035c001874306da2f540db90410e9222644508839109621845b48b6113ee079c82f8e711695) (ReplayFast.packedGroup 6 0x27fc5e38be180d62a5a5e3c9a3011527fe1aa874321420db400080e90fd61d1444c8867011600045e389ff17c20efc8dc89f097c3441c79784f108a63b2c4f3842f13d92f1e5e38bd5877e46e45a24bc7a20e3cbc27884531d962c842178b40977b27541d58231241d27561f089d5244a09dc7694ba7826247cc0b181e103ca3f62353c5d10d4a0fc430b42438ba21a9c12147938e8a22843eb8897108604c48f9852502c607941d28792974b1e14a5e48f9a15623e40104b97a1c22f6201bc0bb006d2df632b8e5a8b831e1c2e040f386ba03ca1c5c38b20dd28de32590ca923b15b448e4a2b8f1a4daa08cc70902310d2e31f834a944f197480b4a0b8ac243724fec785224926ee0548de2936f036c7e84927804a249a4b3c7872391152e03e854a86df0dbca6147bb89e2371a02ec05d0f7524868ee867c8f27015c3c948e980ba4662443c0c3110d0aae1639522806f00dc15548b989ea3a2a442c1bb20c11a7e3a1836d0b9f0004769459d91b23caa2bccb2108c62d0a2bbc0e714b906e646981b913c111660738a968857192c769435582aa0004325874306da3b4a131caaf14ee21bc4eb419391b2509c0a8415583260d941ae910b02260c3c03c859d02a9064e22c8355000201ac54b85131516064c1ad91e720ca3dd4549821501fe4624423886d0dee45ca0c9c35508b201ac54b80450002192c203819314e61c9c3a2889910f2211c45582150e7a3f2c28d860b04c61a6c21545139e36048475c8a730a2a1c9c1df88ab152608c44dd4459808a159c39e91568327064c54943ef8dea41921dcc64128210d56022873d045254fc32584070a25098e01e945911e607fc1d382170fc61fdc40c8f9b05260fdc7cf82c71d8e3a5c1338eb4849b03fc0b34045800209341aa824d008a01aa126c0452a5208a4a9f83b9049a00045be87451142218444b8843113220e422c8c0117ca28445bf8bf31e86445426f81e702620efc07f85250b56468c19383ef095a1cdc389826288b300045be8745114221843eb88971086226443c886708b213548dc9189215a00f425b8be314122dec0f3813126fa3d1c2d581650ade15dc2bc83cb2a2e4704479869f17d512de2e584b689ab00046018be9142a22cc87581e711d22f6222cc86717ee282c5ef8bf12372079c9b983bf0b564a5c5e943b9861654fc004800104521d2c45088610fae226441c90e101fe54a402283b9087e44545168c6509aa2e6a21fca37191e408c5d443b9845243841858e310c120fcc022953f001254ec0008f370e96228443088991072219c46c80ff0e3e10fc39291150dca46e41dc8b9913f6079c7a392870ade173c5cb43b9877e1d2c44c8839222a212c4428a2b0e6e3bbc38b8a2907723d2c77989e108b2286a442c74b11421f5c09891f302c639341cf806704fe375a372c00118d22e7c26a8a30887f08a4870830b1c6218241f9953f001254ec000874b1142218444c883901fe011421f86e5174e2e544fe917f28ca41c45d246e584521d2c44c8867237221e4856918921c20c2c718860907e60e8c00480ff0e3e04a451f84dd1d5904a6393803d0e96228443087d7112e201c6288967144e079c7a385ab02c2059c0628489025a04a4a8b86e50f260e0c1008332887f20e462b937322fe30ac21f8c8889ab079c8f94045800213540228355952e221439f830904b20d6c7ba835106aa042c935488596fa1d1444c88390a222a4c32085d7046250bc1df89bb0dcf2a2c7a18a8c8a232df445583bf108e085409785cb0e8a225c44c8a8b151a12de26f9419147d011628884d50e3e00040228f010dce05e40738a03156a277453f8ac11df21c9c098892109be225c4428843096d05e632081788c071a4c30146e7808a0c2c26a8eb9219204846e38f410a6706344d6404589aa144485080e70a660c2c02286410bae08c4a1790e10216267c12989b6808b039c1858ab5154a29fc5608ef9124222644268839222a03fc870822f1e82563c0c080448a672a0c5628ae315723be432085d7113250bc41c918c8a230c2c39f825906b622bc1aa838b22e1135638f89412a7e2ef45be8bc72a5200048508bd50e8a227c44b879d10862f8450185670a221b9c26a8b7d0e8a225c421889f0f3a22644258b7f17e614cc6ef88b897c32f845bec7250e4e2df25f0c0010e8a227c44b879d1086144405084d596f2281c5e984d517b514462b386e717d614445bd4bd5800224fc3938be917b202846054bc78c8a405a5dec30b0e6e1e1c5a48f3f22612ee612b82f30509025634b8095251d2ede1de870d0c512ebe1298212969f08a4886830d14a7234c3f382f3055d283612b82f3050d26de39b871f0ace042c71886e70e2e18a420084fe93430ec4027c04f07d924264c681ac8d7b1dac3b686bc8a1f0f8c1e891b10e3e17fc4db850f1341064e32085d7285e0f4c1188e5b064e064c1f940fb81f6441a47ec09900a523de73f839d1dbd1f0e0ad8e4c8ea31784a2146f586121cfc1ad825906aa1c7c0a486f51359189e484955a8813102421945bf9cc2388473f87c31bc9167688587130e2a192c20391050b3a4cb49ac86c5130514ce5f78a0d09ab137c26a451197be2f8450484e709ab04c425bcf1711710cee2b0833a88eb04c4a498f6487b30e441dbc38f016d0cee39b840709ea37ca131c64b29d2)) (q (ReplayFast.packedGroup 6 0x20e439380010692325c6498c270ba21a748d6949f2aa610bc2168505191e321426e858312d50d2643c88470b9622ac9b983c9185a30a4855869d235a07fc30b9059066f085c3f4881e860b316462a85d121560084557829105d608a480394e3183a1a54a4f91b918a504a6009800b01d604a432e871f1df2226441c80eb060a114c3468b0317060efc373430581d6002c02283051df2228443087d7113220e45608229144e2fcc87080ff087d0c1632e8727000222ac1df83050d1e13242b684771f5e1082182c0010e4e211c10a8ef911324dcc5e9865d0616039c34882fb104a50b4162914d0483024405b412997be0c2c32e81291476314a094cbdf0e4e000442388ab01ce04a40f58c1c82530f0410a89690e3e43844a480ff0251004e0058ef911321c9c000874306da004c00f8b450327195c769401f90f2000442385cb11564dcc10a83bf164206e40738b0e8027002c0758b3080173be444f879d113221e443380eb00020d54022800b003e040c26f8ef9113220e400981658462144a009cef9113221e4393800102ca11ac52488470b9622ac9b983c30792223c1df8a13060e0c1400980e682cb000490a8303060e0c140b28a4d142242ac01089dd05220bac11491a528520df20b2c5d11df2226443c87270002211c45590ad26e60f0c1e483bf0026039c4e94013842a06e410b88bb0025040e5178a330ba242ac01089d705220bac114900729c6286c34a949f237228b200fc01f0cba3be444b88990e4e000408184b706922922081c4df0cba000490a8303147600043938ef91132225c08184b71421040e77c88991072225c3938001096e445407f90e10452277200fca2f0cba0d24000865d145a007c90a83031412039c34882fb0f0a4534a1680aba3421bca00fc4dd09ce28a4504871f1292252c2da876f1191002e0c98ef9112e210c098810324aa137c1aa8045113220e4000816508d6007c118824100160c0c1838305064e03fc05542418276304a00fc001008a11ac1208ef9112e210c098925509be2264393844f1812002c1838305015603fc00f8ae082cb064c08184df06aa3be444c8839000248540b283030462169a055c4df02623be445087d7113220e4393850902c600cc3c9400b8e4e04c477c88971086148c2488807113e1e7444c8f65111e0cdc05583830ba61754a47800b05de1b52227c8790002304c66388470b9622ac9b980e7042a0efc0dc8c4682cb03ac00081651406090639388e71df1072e8c68b02820704c477c889706aa0114421872701d600040c981030cae08c40e585250a4612441208be72aa2371455b424182623be445087d7113e21cc393824302ca25f45f590e101fe23645d38163006238ba0e5cef9112e201c37f8f650702139c1208165039509065f585b518c1040e0818ef911321c9c120846b17ce31bc18588470b9622ac10a888f007a0c9c183830501fe1e4a120c72702623be444b88430a46149424888a10fae227c439824302ca48544be8c730606211c4558215007a0c9c07f8ba682073be444b88070dfe3d941c084e70206072e5f385b518bd040e0b2810318e5064e0988355000219740c98e4d02a6447c4018a9d039623dc2df827d1d6d040e39381311df2225c40386ff066e090444f88730d4e3d941c1908f09d213ac45087d7113221e442388ab215a00f45d387970f8e040a0c9c1931c750d563a1836d0ff6137c34f84d106aa3be444f8873000227dc5be8657089e38ec4f987270ba21a7490a832d0c312df600089f71df2227c3ce89f32ae612b477c889910f246b421689d113e211f49b989e689a31a7c3a1836d06aa04c400084d1089e38ea268c86f09a2054c40181cb050237c23fdc35501d6000434f89e9167a2ce40b2c1311df222843eb889f0f3a21cc39385d104861a9c855869d004255cc30c82ef00b609043df829303c21fec8f981650f4e00bc6f74b038d1a3c6251dc2310d1a08ec4e648e7912e12dc44c469f8cba1a7a00ac153223e236405281cb002915e60a9911f11b24b82227c15102a6447c4018dc301ee008c01280f9016202cc975844f0d8e3b32289d11516fa50e2268c86f02a623640e584d08a231c7c7ab44cf9e320f944e64453aa6e3a6a100c0e70a2103ae07583e124a200041aa8657177903ae2bc80eb17820d545e2808b099e20d2075c0eb000242844d1806b0a2503ae3a1836d0af20d543f580010e8a226451d80e91c6e38e4580805910f2219c00091890b9646e4856803d077e441c79784dd09e2114c4478ecb040203ac1d388e6947715e458083ab0af20d543f580010e8a226443c88672312172c8dc8215077e06e4581800106aa1fac3a2889910ce46e42e5857906aa1fac0008745113e1e7444c88790d3e2bdc32e949f160d275634882fb0cba25d22bcc355000215e432b83e1015e27544ffd251075515e64ff8bc70af20eac03580010a2516761df88348af32f1c4ff856b06aa1fac00087451132219c3a1859d13460db42bc83bf237228ea2bcc57900021d144508861112e210c44f879d113221e44338bd517c628ee51d89f097c717448c491b9042a06e443789e713ca527c5f14bd593e62d7458b937d03ce3d1caa28b528af300043a2889910ce2f5400087451142218444c887910ce2d144f58b0f2312172c10a81b90af22f8e5d28fbe978f) (q (ReplayFast.packedGroup 6 0x39c393800101422a22121c7850f99085e1d78203856e090c1148155042e3be445088610fae226441c800b00ce04ec101809d0d2e0bbc47c8cb918124c6c9fd84e119510bbe280833484070adc1218155042e3be44508861113e1e7443980670e4e002c28d80010676255450e91c3187a310461a83490d3a49c4855957305de519425786170c32080c7ce85750f7d0cee1148ef9114221843eb88991072140419d839f066a53dc6008cb927f649c42178ca6869330f40108c4086773be445088610fae226441c85010e4e0cd419bd48d004212c465c4335997a303487080ff203d0ade0f58243842e019c005800104862da477c85010e720adc2b688f923a227c45ad8b65080e301215bc74306da3be444f879d08562c9c5b2813b0d3a554c5ad42438e860db441942178016019c000821702aa3be444c88790e4e0c1410b90ad1156211c05085cb113e08041218bd706164fec51f84e11861090e10a8ef91146204445088610fae227c3ce88730a021c9c28d8243065e04ec15b432f807a1a7485595730c2e07fc19b8f86856f25845118c3917b6207402e42179df2226443c8727060a1d0c1b688ab0786211c01e80a10b96227c3ce88730a360804197860b0676192c2038ec707ee206c3f28b23042e138415b432f8e4e146c594832d84862cb434e90ab2ae6185c0ff8293065a3e1a0f5c22905f63f8c34881030cba0b140d4942d21c243dc193406783d6019c55a81eb00ce039c545424d885a41e2081c7852b25019e000806702aa07ac77c88a31022228443087d7113e21cc11487270016040c5168c6f048617444b9896f0a362f9487080ff00ba04ec632405d83ce05840b385ab0b4a04b4062848900ba186c30b832f09160e82081c00102aa3be439388471156093444c8879060a002c28d813b0205093644c8879113e08a417d8fe30d2219741488ef52452426414382890d360e9c94084151d3a24e477241038e4e211c455803d0b963be445088610fae227c3ce8873113221e4433822902060cd412680ff21c22faca4f8bd0866b31e460f846318cd093685685cb04860934a2c88f30c2e07fc1499059065b20843ff424d8d3a1a9463581e702c2059c2d5812d2a2d080617d86910cba1e149c6922883d7019c0e5d089001505963c2921881d71c3c21983ff1379019e1d780010016019c59b87270e8a2284430889910f2219c8dc89e90b961c9c18280eb0277159c8e840eb963e2cd40f394f70b562cf425692f305f63d4a033c00b00021d0c1b68ed309da15ac4e3906b021a103c39c8470808b166c81b400b81d6002c0e58045173e2eb477d88991072019c118820102762e7a033c1cb008a002c5d680eb173e3bec44c883909be00045e0937317220cd4000809d0d2e4aac49f8bba808b002c0f58ac503d6072c0338001008a1fac0058745113220e40758165157107ae0e5838300cd04ee8c6925080cf002c03380f788b22b8a033c0eb0016072c022822900021fac3a288a110c21f5c44f879d1132219c38f81eb00ce03dc64d8a391316325465093730d4654e461583c90d2e3e246488bf703ce519487085ab01fe1224259816102ce04b47ec40f781d6002c0e58045045200043f5874503d6226441c80f70276285207bc0eb0016072c02280010fd61d140f58899026208a4000824d11a61f9c07b8e3904fe3932126c8390002445407f90e118164dcc5ec406783d600043f5874511421f5c44c822905f63f8c513865d1dea0a2474e806701ee3934196832f1dbe0d241b78a3919220c9c0f3824c8693137c098888f14a2172452541eb80021fac3a288a10fae227c3ce88731132219c1148c7112f228c462b8c770b922fa487080ff0dca289c63e86a32a724a2401e8ba707e21a8430b41cb8016022a0a9c27f0fcd04a677a828481ef05440a9911f100603dc01180b125d5002e0f58001025201143f58745113220e400581cb0669086632b8218866b29cc10080e7046229fa100ca7321c20cd453c41cb8252072c0f58001008a1fac3a2889910f2002c11483830402234c182829117864fac5df42018fd60d243a28897040222621a4c7eb0e8a227c439889906922ea2100c839222a12dc07f90e116fd072e000800b025201140f5820103961c7c3478b8314e50866118956c839700040058129008a07ac1008a790002002c094804503d6080432e87eb0e8a226441c81cb00021fac3a2889914fe4dcc53a42018cba1fac11482fb1fc63bd47448e9d1d6e07f416482450fda1f9410c8217079222aa0f5c129008a002c0758b9d0ba200043f58745113e1e7444c887903d62e8453b838311f22e6c5c4949f115507ae5ce85d10fd608040f58a7684032e2453b865d172a27ec0008745113221e451382fb1fc6114c5cc829117363adc0f389250cd622ac1e3892b079504a60058afb0e860db4000819302521c94000800b04020ebc3a5889910f22c04182c8470b9622ac16cc215077e06e2100c74b11322c049b98af68253002c0758af880270b6412e400b800203ac77c889910ce21e444f879d0016004c0228129060a080432b823107062a3477c88991072554487080ff021639d41df850c870708c432b83558d2a133a100c3550402325c64988f91581080677c889910f21c9c00088470b9622ac10a83bf037208021aacef9113e1e74439889910f2) (ReplayFast.packedGroup 6 0x192c73843378c96113a196cef91142218444f879d10e61c9c19b8b271652470c455832d108d0cde050833716b60e7ca7b42018016007c393800104020f2a227c7270142213c58a420185f63be444f8001089e0804593444f8d223be444c884b10721c9c0508b150e722cac9fd88bd04162d444e78dfb22fe3bfc048940487970bec3488f690e862cdc45588470cba0efc10a919112e90f0608983ca86eb42dc994925e86df1a5459588bd0e72082c1928239044a1c6c17e89cf016e27d404885db288606ac1ba82c0864b0bf4a5b80b682ff494432b83e507a6431c4fa417583e623aa097c5cb1e0a085445583bf0e8e226443c81b8803f007c00582bb064a007c00581f3022605d488d8001025e50f43938747112e22645468a8b096e2a4a0bac01f064a002c0f981130ace06b488f907b02fe00fc1b28174864b007c00582bb0016007c0978c2f00d61c9c0008747112e22645458f83096e2a32182c00107823e0a168d0ad11e642641689414859f1c3c7f0836f0ef504be00f800b064a002c00f844f025d046e08d949482ff002c617801e825f002c393801f000224bc455812f108d007e16783050002002c00f872702fe03fc3a388991072298c88a8a60803f002c00f82cf0d2a05fc0828ab0859f0b3c00f84d19f320eaa167c2cf07550c1e1838100859f007c16783050e4e00043a38899107249441df84cf1e862d0c59084591695133e59a8b1f08b22cf2167c01f0c9e1d0c16783aa8967249c74d83aa88b312c42314305803e01760f1800a803f12cc00f805d00161c9c0008747113220e459b8b450407445407f817e803f017400584b30e4e00043a38899003e05fc07f83af29f61c9c45585cb0e8e226443c830504061d1c44f879d113221e441c9115163e2c34a4f912b08b22ce202ec4b30e4e00043a38899107201742678b6916b62d1459b84631e860ebc25684b1077e47ec59344cf80ba12cc5a28b3716b61c9c0008747113220e488a80ff09be2284430884b1f062c54348907725ee410202ec4b30e4e00043a3889910f220e444b800b02ae172c4558847215a0efc01e8215003e133c1d782030372017423184b1163e241c26f83c3222a40c43cc44cf8e4e00043a3889f04020eba259c00b08e21c9c00087471132212c08a856b0a320efc4558b4520be2d6a238c11502fd118e492948c88b30e3c81f4453844639ba227c11b07c2435c28a88270ec21c4427989710c0d10fe10a81b688670aec1d543f78576002a1e5c2372a6e4394389830d133e54d21e3c69515610f0639383a18e8a22644338626870b15c4093412f842a0efc09743498ac6525487e880907b6131c27895a50b8a06947988478868b0f14462433b8df64aaa19aca450962287a197c38503c20e82177c1e71565080e3a2889910f229bc1018b3c856f00043938745113221e459e8b69040702841828b2c8397047c0868dea83271c3492d4067a3f6272423e405d966a0284592401f803e2cc2005c05d0016064c0338155178a072c1c18a8283971c8c5e580010e96227c3ce889910ce2f049449539042a0efc41a8b9f01422e4454181b79ff61f9a0c9c05d00161d0c0c982031505064e02e800b17822a0c17d805d00160004033815504522f143f3872317220284724859d173d019e02e8b050017002c0338155036e072c0c98231065d07ae53b917f14f5064e02e819314e6039c53f41938326072e02e8067036e072c5398067036e072c02e80e727b229fa0e5c71f248906de02e80f7036e064e0c9805d00ce055400580010706072c5bf8b7b17022e1445988f916f1072e1c1822906764fec87080ff0e96226444f883910f21e740e5917f0a0e2ecc5c686f70141072e5d093f7173a2e6c5c4947b115506de02e80f703d6019a0c9c1cb00cd03de0358a7280cf017452d800100ba1d2c44c874306da019c0c9887910ce000458085cb237246241df821503722be4aa58af680cf00043a1836d0326002c000805d160215ac3a5889910ce53c48dc405d80ce0cd4005805d036e055407b8231065e2f8202ec1b7070606dc1148155056e002c0338335065e08a40aa80010e4e1d1445088611132146c02e82ef067708a43f382f311a615b404e871f061654ec9a9829b00521ce48a683b1135e47ea02ec0010e4e1d144508861067601745258ccb1976118c61f405d80021c9c3a288a31022228443087d7113e1e7443980a1144225746258c4512be30dc35185c900ba03fc5cb433b946231f4610846318d10ade03381b702aa02bc15b433586761c7c19a8067068a1a345c18a96868b002c033833506760d14571824300021c9c55c80a115510d1684b8be086770cd40338a6c866b07ac0db42ef89aa302a15bc8351fe60efc6058e49182106de04580678002002c03382b705de05541c182310e4e1d1444f879d065e0cd40db432f8e72159c82d88a90f0e16244d880b3065d0cd60358a95152255cc258821915110cbe24e90250b821be479b42ef8e860db4000819300cd0ade033868d0ca20d143a180670c7a080e328822d2a520d544ea40678406002c033813b1f05019e10180e700ce002c28d80010aee05542e58727152a2a643a288471156227c439879d065d085e2c48b2b0cba134c2de40678406019c005821704860adc59587851f06416c45485890a220ba436e8e4e856f)))) (q (q (ReplayFast.packedGroup 6 0x1efe1da8f3524ad13f627e8554813f0fe404f80a503311e5e54c863715251e4e0c8856109f6112c2ac44ab888e12aa37bcab522fe2b3236ecb670036009401392470d0a179433d82b708961b74886822905f60a64291825d050d1b7604f82a7262602c48a786dc8dcf08a452941838e2a060a372c631119d1b760cc83f9267206ba353c3b307e90ab61fa85e5055a1402352c03120a111c62148471051d16762f2859c8d3f17845db463d85ba0c02313c2a30a01186e1d884228c2f31ec63a947d18da32042588c248c0f5314640460581b640ba009c28f00260a2a2edc70b0b390b66344905505b219ea2eac9510dd1174e2ad933a8b83131c3448f1c8b7f0ffc29b45bd94aa04bc51a40fb92c603ea2dac855029910263878408889f029c22745a7861626f415685248b3b1a14494867a8b1f02c405283008aff4af480d83788aef28f451a8a4f14aa28949828a588aeb1ce435f93a08a4b1c4c28089bc8a47100432594ea8a271c3c38a81db1eb914265b68424884313849e1427b879e26bc13d8faf07fa456423c427b884209ec211450188824152275c4eb198913de2f28682896f12dc62644eb98da30ec65f812f198513a6224858e8237313c6678cd302363202272c3c51901135631b863518de3f0465444d1996245fc63d44cf8c6a3be45df44b798fe33440978ccc89673ebc1d6844709b61082131c7eb04c6451c26f85e9157d11c624e916288c732946629165196d116e38787151f85113e15e82c50d16547a21fce210f86379221ace1b02be05747094433915212744d843f78bbe0f5e96c84f700510f2e03582a521750f2630291870bba176c1f943c39ba6372a1e0c48508b610d21dec44103d10e8622380b686eb240c8ba42d985c60a9a15bc78b0cf9093638f80ff063a285a101d1af2311078e28f8ec883071c4c1de417f98b604c45d141759006370c92d415585ba1b1a09acec91d22184476c412f8c62046e2e492d0820f1cec36c40f78cae0f8493c40f389c23c1a02ec7e711a60b5ca8f401f8e76060a005c05d003e24fc00f80f701e6017400f81551722002c083805d003e05545c880f30d262eec005811b175a3da400082d881e7007c02e8bbb0016046c5d68f69173e05545c880f317962f0407b80010d2e1d2c97b8899113e1bec3ce812e8237007c02e8bbb00021c943a281551722002c09a8a830d2e027408d8ee1173d055600f805d01e62f2c5dd800b000205545d68f69173e22cc1268bc082ab12c4000872508c503ce02e801f01e62e44121813482274fec15b40f3803e0174000800b02263da45cf88b3178203cc09ac01f00ba2c12089c05d003e2eb4392801f00ba00043a2889910ce002c0898b9f03c6045485893a917821c541df81350115044e392801f00ba00043a2889910723d0c1df8113099247ec541411380ba022c00f805d00022e444598bc101e6002a02ec20307ee0172080c2e70ef50176005805d1d320404101805d003e002c0aa817514fd0406101810100ba007c0058157000205545c78ba90e4a1d2c5bf889903e6044c4338839109647f40bf41558406002c00081550741080e000800b003e0174080813b040622649f48746840720e457c820315f50406005805d1ed211c202ec05d003e002c61780f680bb0404268805c85b32bd457c93fb25fa2bf2080c05d003e00043a5889910f2219c58083ab0b960b648dc40f3878203da02ec05d07ee03ca02ec01f15fe000400f874b1142218444c884b10720eac02e800b02ae0dd457a8af715f241dc0808afc86eb03fc57a8af9222a45fc57d93fb15f9017602e80f282ab05543f540f3803e03dc0058c2f01e508de5bd8b7f11662de20bfc17f173604045d9417fa312028410a90e116f503ce00f800101e62c0457c88b315ed03ce00f800b00023da408a8a5b174a2bec57f8af7160e2bd480484b11e962bf200fc17f07ee05fc00f800b01e650f460540f38e4e00043a3889902fe002c1ba8867046e007c07381552ab603cc60882152512305a1bac237003e2f8219bc55b201d0c162ad857e85a315840c883ba85771a4490d424d8576022a11bc00b185e05fe00f808a825f219c875832d0be5007e00f8305001605fc097843282ff002c00f817f0e4e00040978237287a3da42b68a8b0e8e226443c88671526235c4559189066e0f241e184e109ca2a3c12682d0846f0ebc097c17f1f3204ba11ad17f2462088e07f90b4825f05fc00f80010016088c61780010e4e04bc58a4223813a15b49fd82370e3e044c9a9830b046a438411187390052388c8ec89e0846f1c9c0978f690ada1a5c8e88b3716b64bf45a84107846e045c0838e6707ae07a211bc2370d2e0c9c1ba871327f10dd611b83271cde1c4c8da436f861a0b3a19bc5cb2b3a28fa196c3bf087d0c160bf856d2992002a16cc2d923110ade39c895884031c6ca79417f803e002c74c817f0016080415d8304840305fc1d541838f0a1df20bfc00b185e05fa080c4e122fe48c477f842f0a7e00ec07281c1030604020bfc2b70402007c005837524a205fc1df8f7b16210ade100800b003e3da43938001099e2c7c2598b33085e0adca948b38856f3da45868ef9113221e42e8866b05222cac82488bd06de0bf40d4918a8403002c00f8f690a361c9c0008201056e133c196800b003e1c9c0008337164a) (ReplayFast.packedGroup 6 0x281c7b28bd2837b0e6411b8bf11eca283a025c62f1dea05443f5800b077e103c025867b0d361b4c8a581bd1b7e0cd4a9c8a10837b3bc42fb83990379111e22386bf0cf50e864d1805883bb1d943b387690cf607741d044598eb652aa1fdcdb91c2a37340ad8e2485b30164a9f92a50015016602c91e700b208c4108d0c5001504b61d8922c811312fc23b4059825a197402c800301123b4a091c78b214a00a202cc12d00161aac342812305b20162091c12d0016116435583f109ee087c38f821107f61c2c2ce812316bd13de3c286ab0e3e43e427b8b5f209a1c2c2a4877889ef1a148a9865d28591166096800b01123cdc472832087f71a143c286ab07f60844377870b26262d7a1fdc2111e26176a1a8c65d0b590c2632588cc83d7311c64e932f18f104b6096830901120d7419081eb0e7e09649b1835103ae1bd48b841eb825a0c240448321043e0d7438f81eb23e2030639d8aef27320e3449d80c083d704b418480890642085400192e510ce2a6454992891529058eab98f8524e104b6005871f03d60c2c04483f512763cdc19887eb1ffa087c0b1822f08b24b4c07f8215025a1d0c30383fb156a490456643fb8e92226443391170fd907ae0b180890e3e0c8c0f542ad8e1a066c55541e18e6e1aec2ef83fb2021058e044800b00b2058c15681e088eb1cdc35d85df07f60fd43168027076613dc7a888ac87f7177c35d87371e120fec33e904b2769037e92c80de82c7022419141238cba1a143c286ab0b5a1ba498980271e25043e276871f063a043c0918162811302241ad800b106a11d4410850e88eb022441a847506b6002c02c83bf1526392454a44cf906a04841e885ff135a0c9a23ad0a1011107962b78b73220d058e3c59310825b002c38f833300b102261ad800b06ca02240f2826302c611d400586850f0a1c7c8fc82110e1e1c8439c832701fe1d2444c8839152204b44e98fb3151d08463c286ab04221de223ac24303c90fc632e94ee82c70d6c005816303c90b6632e837083cb0d6c005808903ca1c7c0f5c00b15322a4c545833311de2a220f2c35b001602240f2879715222a4c545874b1132228441c884b10c210dc1df856d06b6002c344836513a6079c2d584ad1e9a11dc2408a8f085a02648bf8ef30b4e03fc54682d9064e55ec54a41e586b6002c04481e18f2e2a4c54588b31511022602c808902c71a14288408980b224dc02c85670e3e0ccc18584cf0112438410a822f1042500c0c689ad12761fac7dd87490fda22644338839156e140c3fd85048113133c38f805906660d9418580ff09aa02248468ad31f822aea044c6370e96226444f8897114220e43ce880710861f5c0f580890a661c9c09687ed2aea04c48f98e491f761a8c46f8163073607940f0803d08ea0fc47ec45338f0e1ce42c488a90aea3cfc34d930d1c9d133e02c871f29e60c2c8a6856706661e1c5668ab509c2133c870822f1042500c0c0818d135a1e2c49d87eb213e21342a085450ade10b41fb838f223a3c4435f8682899f03fc26a8507107e22843a4874b099e423226ac11d02161e2c18f830b0e3e1cdc35d87e9076a4bfc137862288b3160c2ad85d30fa50fde3d8837686671a247c4405980b21aac3c286850b9a0e3c1c8833307ed10d62e68391071e1aac342878507ef3cdc8d085d48667016413190e10b9a0e4434286ab2aa2042c3c582b70cf60a941f9844716ce264a131c27904e216b202cc30b0e3e453488580591ffa3cdc96983f5042a16d407f879312760cc413183330f71098e3f584d504c50cc62f287370d760ed497f82650c45016602c90e1042a20841988ae506673eec575433180b24384410822f043e0854185910b12a61c7c1988fbb0c6e277c56c8acf191a079c2e3892b15861ce449d8de686630c2c885895321c21c7c5668ad713ba29fc57081e70e4e18d4495845915822a9449d856d0a650bbe0c693e2847f08bc10f83f680b30c2c38f80ff0242042c08e878b104e016455d8a85230a2b4a02cc71f06160474085878b104e048418f80ff221610d431b874b1132227c44b88a110ce20e4439879d100e21840f580591276022409691f32aea0bba096cabf22fe2aba044c9db22fe275a02cc7270c6e0474085878b02420c7c07f830b221600a43f49585054a0f2c11f826f06fa0e0419983310336067c37e86ff00b217c46468507007a2acc4eb8ab708b2079c09686a30c3216ac0448df6886b0c2c38f86f7107e22843a4874b1df61c9c2678ba9086a0f5a413c9a503223bf438b47b9824203fc5268bc3197a31cc39390c128ca3f042b787b91955208613c826117691aa632286a9103f177ca07481d8f1a197426986ed250210a42dd941d094a39da40dd17f0a1a0f1461947ed8e92226441c8ab71e1e45fc3f645338a664f8a401ce770dd90aa605882a92a0106f60de8e9303fa3a12400c3bf036d1ffe41a90c907a20f8c7d647fb878a2a9a303c4d50c0e3f04657863319551fb61e28c308c13178c304473d80e623f21fbd1cf106902b63b080ac85b3177c325873d080e3f2c31482d904c209b41fb83df084a11b402943f78e3e169c1fb47e9886a0fca3e6c64b100110d62ef84348f8f1a2ca71443584a656120decddd1d263ac47428e1f1c7e3b7472e8edb018600c416480e3037a23a21e1c435078637023e1d3230601)) (q (ReplayFast.packedGroup 6 0x103c2bb84eb096e079c1d08e290b9605fc9688b92881f53cc15c832986fa0dbc60742ad800e0d9c1b2862f066a066400e831d06b6002407f811b023a037c13f82790e3e469416282910ec20ab42bb84eb03ce0ca41d0836f134a0a6c0c883bb1ddd0e8663a8c4319323dc4a7b4329896e0ca41de924f07424faa1dec64d23721a74436883f09a10ab600e8279033209fc1628761234a0a441b38335063a002407f80df0c5e001c1de840f0db20ab4182440f82360d5c1b7811a877b453414b896511f50d5e1ab8ccc874321ec3ea883b02c2206c0bf436f982a2f740978bec86af31d46568cc922fe45149f5433587060662194cc43195a32646669093197d0b3e2c68396833319740cc4281a0323f4c0769057016202cc7a7426b8f0e416c2c484330df246da0ccc00701be0d9c0cc806b1535066606f871f29e6195c34c401d81be09e4870801d0f0a09ac7f1836f064d007613c90e101be09fc317835b06ca0d9c003826b064e1c54387830d061e00740c18281029a14c42c8859b065206640d687610eb60b3ca714281800e0d6c1b383650c5e037c13c90e104d60c9c38a870f061e00740c1828304fe1c7c19a8561037a4f041ab8577050207e40ce844e86af0e0c135433586420a0452c8a47144a28f452194dd271e295a0c1c7870ace09cc0c181e9240206b416c856f183602b460c8bdd17fe3f6c5f640ad98ea310c6568ccd19924c849fe401d84f20c9c18690e104fe02b4a7185ff059e1d6c00e414d9e563ed422c814c86531c3c38a900b278e14c42cd8a4103f21d6c053839710e10c8656893c71e420b643ad93c101623c0c7a742d9a04a0a560e6877c850305446df426b84f20776870809a830726c482d85890166409a06fc28304fe09e41ad871f03061a2c3e38455053a0a64a798091012e037c18e81a50352067c08583f30206270c3c5893b088e136c54e81dd076a186a06fc65d06ce09fc13c8183247e001c1ad83270e2a1f1c14c845501221a2c38980971cde111c05b81bd061e1c3c38f94f3050618bc1b284cf04d6037c60a81510aee36fc0e68f210f021a6c6078c1b05022f741e28bec8503480c30b886d26424652135d2a5030508de3c290f883d31e1c1398aaa8307197400383670c5e09e404d90e101fe0c2c86490c5023604a655e8aed155a04bc5734117a6fa2b7a04dc367011f001c54d405987c6017a023c67d0cfe1794226400780b2011ca9f800b0d16001c905808f0d4e52ca023c0592a7e002c00386bb268e177c39b868b04521c7c0239247011e2ed413382c5013639bc0788028811f192c003404780b254fc005868b000e482c39b86d70452192c5da94b3093e22c41d980138026099c22a40138d764d1c2ef87370e3e004c18e80471ddd004e35d92fb064e39bc38a808f16aa165c82391bf223a1d6c2aa400780b254fc0058229000e09ac19091a3061a04a408b81e9077a149400982b3046e0f3c0c1841308f1004e094826b00f2004a094c129000d09ae003836502531c7c02c953f00161a2c7c482290097025404e87e711a60bcc14e804b07e611041e789e0809715b473c9238800f0164a9f800b0d1608a438f804b1e6e0ca4a7980070d56197436e4007800e0164a9f822900960c848d1811d1d7e03aa009c0592a7e002c11481290f8d001e02c953f0e3e002c34594f30452012c19087130652111c8d1903501fe0c3438a82d90fd6001c0098077096619ec36080b7037a1d0c3038ed2800f0164a9f871f00161a2ca79804b04520c843898329088e001c8b1826b050237647468e811d9e457401883571bdd001e02c953f00161a2c025822906421c4c19484470e2a3cdc16287c701223bd414c80b7050a06f420e8417030643ec003423780f2004a025c0592a7e002c114804b03fb0c2c87080c9934e067caaa404b80b254fc005804b02061aac17d865d229d012e02c953f001608a438f804b01920c7408e810b12761e2c1f99311053a47ac0f5c2670f8d0326025836500b254fc38f800b0d1653cc11483270e260c3c064827d04fe0bcc17c88b901c71a2c07182b312421a0429a850881c70fe43ad85751d3e4e94a5540c980b208a419387130e2a54fc39c871f00161a2ca7982c50f8e024404b82991cde111c05b859b0191037e2cd87150e7203261ff85310a261164795404b80b254fc00582d90cc208a4025831d153a032413e827f04ce037c6f28e9d1d1245743f187e50fee1e9414a8b751d56456c70340c980b254fc005868b023a042c3c582290e3e0b143e381a5012206a40cf829d0532270c1f981dd23ae111c35e867a80970164a9f800b06ca0b6411483270e2a1c4c1878151009609f413f82f305f203242b081bd016e11242ca85528193002c34580c912421a047d7842681930acc06f843f13b1012e02c953f06ca08a4193830f02a21c4c38a871f00161a2ca7982d9058a1f1c04880971dea0a6473783a3088e136c05b81b5037a012c25980df00733a747198e891c9a388475b8eed1dd607f4164803901c603240408794837b165c90f404b85060b6402c82292a7e002c34582c501221c7ca7983270e26025c737844709b61f1c14c8365061e0c3418183a10fd61d2444b8807113e1e7444c883910ce012c5f58a030e66444c0f5404b8c5e1fac005804b08463ebc33d869b229606f4aa98399046e) (q (ReplayFast.packedGroup 6 0x398c1da853721da1664022838f0f6d037e8a6873905360df41bb819f071e0af4161826705f23a7c3ac91eb008a4aa2056c0c906b6005439c8365015a164485b93290b6d02b600383670192026c114801d06aa02b405889a3181e306c60a8bdd18322ffc5f6863101e502b61b38007003a026c1148355064e432406f80ff0159038e922826a8193026c11481fd0136005438f80fb01c6026c3458229002a0d6c1b2871f064e0c3c2b094f3029a164c2748e9f0191038e04d80150e3e038c07dc31d12760c74114811d02160fcc3c5829d03d6084a071c09b0d1608a400a801d06b60d9438f83270e260c3c05894f3029a032413e80e2819308a419387150e721f1c22a82990122025c02285bf1cdd026e04d801527f6026c185801506b603248a6806b01f622a42c4898881f709ac03540c981360c2c00a801d0e3e24ec0648b2b089a2302064c00706ce007400a80c9063e043c93681508193026c185835b002a1ce4870821f01920aa4035878720b6162413586f91e7e06a2064c0c90136438413b822f0462087c18580150e7200741b2871f1276379c4d683ed028e03ec0c693c106fa1d843ad8f550cf23f7c293842681f71c4439c88a920b6162433a847b0a61032604d823f21c1005600e835b06ca0d9c003871f002a03fc18f831d153a048408e80fb020604bc0c180c902fe037c2bb84eb03ce05620bfc561134a06441be83bb05363bba0acc4eb0aee05640bf8c4f196e3354217846282ff12dc0bf881b108220e43ec885b02c253dc5c941838206005418e80fb229a042c08e801d00d61e2c0c187850d0a16b446086ab29fe0bfc71386e8830703ec0818015000e0d9c00e831f025e04840a8412fa4da0d54035410381f6005408e812106b62a7418e831f01fe00741b28367000e1c7c2cf856729e6040c1aa92430d1604bc2c1851c825f05640978c4f194a32dc6408cd5085e445432c9378825f04bc2de8a24825f12dc2e5817f103620f4420886b105e21d43ce87d9025e32c4624924f085e4b4423086cb0cc904be09786312a724a248d68c33172655cc01e8431112105fe631817f184a31ec21786310d3a391c9668e508207159c08184d3103a1ae421c415998ea310c64c8ccd199232b421791150ba220f441b8875109219ac9bb8efe8207001c1b380150242040c0a8c0ff025304a4579410381f6005418f801d24da4f640818583134a46cc93a92610cbd040e00a831f003a03ec1e483bf024249b49ec80ff06ce001c5798abd15da2b542868aad15e220f4217928c81f70054090831f01fe00741b3800701360d5405680df85f6040a056cc0f06de306a01cc5830ace1e1c182819b05b21c349db4015803a0d6c1b28367000e0054114835521c20c9c38a830f02a202b426780b10aee306c01c8113037a3934710843f2862056473f40b185f61a447f185ad285a43da01cc00706b60d9c1b280ad002a08a4193830f099e0c0c870801d06aa303c15681510e1e306c0898e4d1c42056473f8321000e0d6c1b38365003a00541148355064e0c3c0a880ad21c20c34389870f0e2a2b4407d93c70eb64f040d880b1014a06d404b825d09b638b481783a3096609f401c8113183502b600a8229064e0c3c387871521c200741aa835b06ce001c38f92450f0e159ca79809f20661a2c0d682d9214215bc0c18c1b01be02b200ac365002a062c04d830b12a5062e00a835b0316438404f8326831700542c188d10e3e53cc2b0801d043e08c411782710fa613f434c818b131249ea04fc58311a21c5438781e8802b00741ad836506ce001c04f81dd046208bc13b831b002a026c035914d04c608fc2bb8dbf15a218140fc42ad940a289452a8a3d146a1cac2e490f281f72b4479082d8813f00743c38567013e0c2c870914d043e09c407d890d09a642a437683770eee262207dc367013e438411880fb0ace08bca01818d135a09c413b821f06ca0dd4185835b0e3e53cc3c3801d000e1a64156907b294646dc2b78335084a0ca43df433586b61e1c04f856721c208bca01818d135a1c7ca7982310d32001c1b38365003a03ec156907b294646dc2b7827104ee087c1ba830b1c460ca63b889e307860ca45e78ca5196e2114640432987f639a43688e0f1b790ab6185914d03ea0ab41c780b712ca1afc1fe858b09550ab6185914d0e3e53cc2b3878721760fdc151858b1fe903ee2b3809f21c208bca01818d099d027e2b3801d055a087c118822f04ee500c04f802501f60fb481042ad8ace0074193870f061e40cc1fc9403283e00fc00d902082030974abf8100835313148db41999e261ba208dc70b16bd044e60780df8c62305200ec35b06ca0d9c003862f04f209fc06f801d01fe0c740cc800902060ab413583830236044c5128a5529ba28d452b8a4f0d3a203a089c0df06ce001c1ad827904fe00740cc8103055a044c0cf81a924ba09ac1b2831d001203fc317811d0e720e0c08d8281066a0ca2089c35b003a0c740cc836706ca002408e827904fe040c15687390706001c06f826b050203fc31791a5058a1d640898335144a28d452b8a4f0842290a19ac0ff0c5e046c07f829106ae18bc27584b703ce0ef41b7924f05364fac731887f260214c2081c1030d22511a156c33506b6007454e836706ca066418e800901fe037c31780070e3e046c15681a5033e) (ReplayFast.packedGroup 6 0x54d40e59222828b051459e41478d1a1c6c7ab411d913e1e7444c882b0239050e2cb8cb4825f1aac9a4412d8e360cda094cbd11e862f4a091c1d5016d047643e9553085a1a6c4bb411b8c5e49b40004117853a2482089cdeb1ddd043e30e947682171c5c1098962820702949e640fb887a02da075c6c321a1037e432918881af1a443ba87771195030614f811b129d02ee2b0818f2a6102c636086bf016d02be090905d07c60f442298028813f1a44192408f98d212c461040878d3a01de21792dc80bb2184a7b404192ca171201cc4430abe3c7c2ab87110ed6483200ac01517621ca45e440158e561cb464f40098c5e2cec0004007802a001c185800906b61cfc12c93631eea419407686f506ba49ca004c0070616005438f80090ea200e4114860907e6438201cc71f002a001c18580090ea20fd48a6803921c255443f48e3107e601ac5d782a120b616245a4878729e61be41b98e4f22f212f48774039800e0fd41858015135a20849604009802a1cdc003830b0e3e0024718811d229a00e47b781910ac2209c777838f043e1824035843b1cbd00e638f8007002a1cdc18580091c621c5c0858121025a13fc1da8039221a192ca74842680730104003803900d50106003830b002a1c7c26a83311e6d00e638f80070616005439b91d7004e45340a1878729e63cfc0208231066200e2020c0070616005439b87871e7e1c7ca798143229a3cdc1dc84d5007305c434c819f097a11e2004c0150e6e001c185871f25a6438410f8229104209e41308f41031a26b471183b523ae1a7a003c0150072001c00483ef0029001e0038041002a0024047910d08120fd2020c01500121c7c020831d0ea2042c08e83f304a61f32025c56d2591010600a80090082023c11483270e260c3c0a6864b080e116ca07926f0b32166c362826704821f12020c13b00130054004803986ce1d4a004c0b1002a1cdc01c804100121c7c1fa8027004a006c2f084fb1dde03040de808f0452012c02e864b0a46100450686c308e201dc05b404b8d761a2c09140398072001e0038c2f153500e600380df009601040048015000e0fd40438a9b2a522d3c01c8c0e810f005435d84750a464432025c0090645010605880410f0e3f340474041802a0024003808f04524434a948303002640d46078c190b962fec5f68bdd221e2e1a009c7870d764bec2d488b505320b3a004c015000e1c7c39b800902f2004c607945317da023c1148697013a1f9c469804b00ba3f2413f82670522306426e87110032009c22986250b9603fc34d92e30ccd004e00380090e3e53cc34b8a9a80130d6c00a800700120c0c187831b099e2fb45ee808f2a52004c6078c19078a172c5fd8227170d00e65f68bdd078a4c842828f5b010d002601c801506b61cdc1b280070e3e023c1149529002600241938c0f18322fb408e810b1c961c5c126883d106e192c43a8843010e3bbc12991eb0db60102043ca1917f62ffc603937d170d00e600a835b0e6e2d242b387870072021c187831d013e09cc1fc8909012e1b1429189bc810f001c1b28a19000e0d9400a835b0e3e1e1c2b38039240208a40098009064e1cdc08589a10ace2d2439b878704e6161c3c385672402303c5a484510e6e05d460c8bfb17da2ffc5ee8b87085e0f147204039802a0d6c04387870e3e53cc2b3873703c21a6411883b900720c3c18e8273283d00e600a835b010e1c7ca7981e10d3202bc11883b90bae190439b83270476035c01c812c802700541ad87370d161aec97d80bb20fe192ca8e84490896004a060c7370c8a47047c086b12096189205dc64b1161021e8e08f810b1a0e5c26986b4802b5144043801520ca0d6ca9f830b0e3e442c06083f4812b39dc9484015802a1c7c9c480870616005438f80bb0e7215b4885914d01d608a4a9d8095013a1f9c469910d21c255549a982f31d3e0a6c2908281008a238c79a40eb802a15b405d808701d6474403540eb8616442c2b6871f0d120ccc49d8f0d01d626b44c082ee81d74384aa8810b07e60f2c152876d056d02ee043830b002a15b48a680bb045254ec04e87e711a64d4c74f829b0976019a05dc0870176001c07580e715cd03ae043801501d608a4079c09d2aa903ae043830b0e3e0054199914d01d608bc07d810b13021e2c07940fb810e1c7c00a83330ada0c2c88580eb045e45349f1818d0f1626b4079c62704f503ae185910b01d6001c38f90e12aa203fc085878b104e2af456a93210a0e20dc4218a871592045c4f140eb86161ffa05dc2190029021e00a8457000e090c075808f04521b9c34b809d0fce00645a7827d04fe099c60d89cd02263a747448de51c0e457401a80bb0f66021a075c0150e3e0ccc047804b845230bc02540e3a3ae11fa064c87511e502b617f8a2a802b514400a80ad0616443479b823125a61c7c06487df1e8201ac0d094f3217e1a62064c0ad061600548868f3725a6001c11880ff1ffa04a438f86851eae10d2058d53f011d02b6a2880150192468c08e910d045240d40588c2f2a7e001c1c180eb0159037ea9f8a9a8163443432e80b08193001ca288a9a815b30545fd8bdd181e306c9828bec8137139462740758e76259c7c68e77016e136403a401d89461de200ac71f06b60d9400e80150e72026c11480c9015a0c2c870857f2aa2038c06f959507e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a34093436380d64b7a1aec8f71cd60e6c75941998d0a19dc0cc42a7840e0a9c15892df0d5e1a14375423d840e001c11e42d78d561e1434288c10b5a049c06e849705ae0d745af870b11863d7a1aec9970b2e158448842d791821a1409384970b5a03743558f13008e009c16b8997054e0e442e6435b934e1c4ca97435793321b621aac70906f90d3e34e86e4814b029c05283968697030c1649486826f14ac88f400f8f92206428f8491001e04da19bc49509263b1219ac78306c506a61f081a90c010cc64c782c486531c44958896282134cfc1ff8108864b1c6419243278ae2508a192c78329d901d693e80748083158c0204321971643148f683d3244d0c763428e2b0dd10c6e38a83130f42205a187c5e5031a1e2c73680972aa902ae32e80aa861b0c1c40b42b786260ada183c11f2271016608f805883d707ac4e283e7023e1462177cb770c622dc2039c73b00e50b3e188838d21850ade10e92a28533013411e42818e760c441c6893484d70c4c7934231856e1a042518e1684230a7416c41178536529208ac68b0ad604549d4936f21620f8c1e8871109e6258c13581168307025c0c1418f8f0a1aac1188f5f0ef2076c25f4073871a22ba029c097045601cc1f1811f00a5054e2b3899a802f005c0c781052805049e3c2909080f301e4126800a81f715b404c92b6811b15b404c92b480f301e43a18007011a0db46c583330015023603c81f30f0e1f3a03cc127001603ec0058007011a01e4093809d0c6e15b4108822b278a2b440a98b1a8423002c003808d0c6e049c04e9555163501e60058007011a049c31b862f0f36177c10887e700f2099c5da4211813a087458d880b2a5e0bcc14c407980f2027446987e71772084414e829908fa278425d8fa1079e0f7c1404299813a10f422089cf1d3e0a1c140cf79005109ee0038a6e84af11040144127800e023431b8a6e81f707ac2b683db1012525412e811f11a60a744b1408d81f6049c3a1836d001615b412b83db13c21104046825d843a08ac8808e6c84af1d0c3a580fb024e02741b6800b0d1215b4215808d042a08ac9e28ad102a63eec6468b0d0afa2d720a9c29f101607dc4c88dd0811b3b4c04e845709c63a047018dd9006a0232093c1270e8603ec1b6800b0e962264433842b14de2974535861307b6054c08f873c82a71a2483981530e2213cc278817185321db412441538d120f6c15e90730e3a15b491b810d0f161f0c14c86c10eda1d949d88249062e110412e8280824f002c0b8874301f61d2c45088611132212c41c836d00161a242b68a5d14ce298487583bf14ca13848bf8127263603fc2b8809914c60bbc16789ab04924f8c88e876d031a0ada07dd44b02ae01e418380fb013a276413c815281f7002c07d817194ba00e6344856d0072111413d40fb8016297407d86890ada177c32587370d762ed424f8257139e0a1c0b8829881f729743a588a110c22264425889700161a245338a5b14c229ac39390eb0b920efc53282bd09c2049c3cc92ab0ae20c0c04c8a63229a0b3c05889f50bce03ea183c07902ae115c183809d061737648b68e02860f002c1858a5d00720c1c10a874b00161a242f58fbb191a299c5308a6b0df6192c5da931b04a64a1201cc19100710c1e1838e831f76192c535430780f21d2c44c8839112e055c7698dd90c9600c40378a5b14c229ac3d287270b923e4453284e122fe0c1c3cc430b94ba0bbe6c5891c85b3158446887d2859f11041e785e5287d0af62658f76855b45fc5a04171831a05c2154c689087a1274a82401d9cca007214cd247225e0a940144287822251aa140c285050e107420f847684f7110c33140fb8d1244bc33d947101f509ce076870084d71a2c05c83f9056a1a0433e84a3251509261248aa284c73f4c92481ac849b1aac1f84249854a3742089c4432a5e2234388811284871a14355837084831e1411841bd8e2206f211dc787047508fe35588a881431c94050423b92ce1cec058877923b6162c8bb42318d0a45aa117c3c50a1508a639d9460844f177c51b40138dae004a10fc685231d086644c889f10f21e74a4d421384b2084603c94ae84031e1c9f241fd8e3a4f520fbc5e50a0107ae27883d483d325141bf4187800e52a20a6c319241104a639d91188237439c2fd411390a652b207ec0c3055502e6a9781f70899023e04795290422023c39f93430bae182c195811b077218fc12c93a70c521044144863d01723a2474e82491bc9023e100808f07c20532047c20124a203f4003818703fa0f94108873b023608043a590c50cae459c1e986951366431c089889910720efc58d8deb1f92020c708882b1dd607ac09481e908ce12c4047842f18b907ae0a4941728763c94208859b03d5061e100869504224e640c68ab081fb080410893a3255a1c4c74d864f292e1a543c2927d2092209404f914d030e03f2089c71b124e044a100c1fd000e43141d5410382063b9a0fec5670f0e480486281470422001c3c381d114b907ae74f83ea83d348c47a18b4083bb160422489be83a31cec188838d23b64d7443841cb8d364c220dec4a10cf506a638881cb0a29031e0e880c683431d64558418b84b20d2a0c1c56b002e047c1fc417f958e41b41a7417987ca0f4c5514175800e29720b8c1050359056615289c482a31a1c100414d8ad6) (ReplayFast.packedGroup 6 0x1e7c05b412d8b0604b499a87870efe197c3868aab223a4d24005836711523ebc003836d081e105c0698ef105ca195c1f744178b061e1c096877f0cbe1c345559335000e0db488e9349001622a488f855b1da248044f1440f816a0644829412d828e128c20786c70cde04b20c9c5831de2385c0c98aaa881f1e1c2ad92010b06280436080070773002c53841b996b206e45a6436b86d62dda0f4c00716b106e621c8b2e82c7530433d4145800e01da06fc259223101de0a2841d08ae01dc32a80de828b051406fc0df13e1051621a865513f101de4fc807702c627c206fc0771c1a27e203bc74300ee002c0f480df13c901de4e8814513ee105c03b4145828a19cc4fe854f13c905160a289f7081e03044f24145886201de3a1807913ce27e431b845700ee27cc22184410e46392421f89ef113e0efc1e284b10f3a27a4aa9927713a21a6c4f593471e963d24029814513d901de4fc863700ee22cc4f4407793f201dc4f6855d13ca27440c893990772002a03bc44513de12c44fc863700ee06e44f28ae913a101de34d86bb0116172c03b44458e3a1e1c0f485630af62742221c9d10f0e279c70689f903d21a2c72483c520e627a2220d34b13f110c64e88417859e279206fc08b0b960e3406f87190f063d8c378869b0ade0e34188808b00d624f41bc94ed13da06042a189e681bf27e422089f303721a6c1c68f8113ee27bc000808b07564e5c21d8291077e037ca2c821510f2220c0db955313cd07a64fc800b088227cc0dc86c50e7e279412c81e88373002c0dc8417116906e600092e50016022c00088790756219c8c4821523720efc2e581b913ce0f144f489e50e3a15ac218888b273224f480789eb030227b485189ee888327e421fd34b113e1e7444c88790116172c00087231e0a085421989d1087e0084855947b05d60a4480389e6887f27dc20e89e7078a2e944f4443b859e4e5c8cd808a886b10d40474439a302022a21ac22d13a1058e4f3843525e227cc3918745113e1e741ee86931716022c2b68162886b18d431b89f325e227c21a5cedd1d62377476d8e93091a0d2a211c58d24fa2612210c5af26f5010e3428043269108e63b1870906ed039e42e837c80cf039c14b8066844f1e642f68504844b001c57d403994de00e4111cf990769046e537803902361f84045411b94de046c33080010e962264425800b04462d5c01c8b3d1f322cb4a129398844729bc01c84230769065e2ec952f044a08e40cb844b005105162b782d88073088c5b481451696046c59e8efb113220e49978b2d00f2000c01c842084472da40a28b4b02362cf477d889910724cbc5968b57044629ba0a2c22716d21e6c210811b167a1e6c4598b2d16de4d2c44c884b107255e40a283bf086a29ba113c2270c5e000435d881e844f108408d8b3d16d222cc596822700f110d611a809d21a62d5a210c11b167a2da43a5889910f2219c4598b2d0116172c8c491b9042a0efc0dc8a6e823729bc08d8b6908420ed2218c74109da15ac38e9277138e0c1c1df831b021a46e43c8808a823710c45b0843516963da44fb81e702361d2c45088610b4a15bc93b95a9077e39245b7411b8bd6046ca6c443588622d8477d88a110c210d44fb81e7125616945ab856f09de252c58d443595961c942108433022a29ba219c08b000222aa218d08d0f0e158c3a4889908622da49008a6e886321e438e8a6f163641cc2bd808b0016172c44544218e3a1084a768a6e88571a6c06f4421963610ac210878716c224f49cc8b570302411456e442b885622643a58ef91ce510ae59e842316ae20e4425823514dd108e211800b007300e458d4423927a2c6a210c07916d23e64537441d93ee103e20787852521105e1c689e4881f0bec4e84089a4fa4acc3478395011108d6270823485df53641774409812e0b021fdc00716690fe68d082fd21e10fde2b083b887eb0fc44c643f3a04a0e4c3be43f18b06197c174925a87df3a3409ad47302690fae05382dd1fcd0fa61b98fa687cf26ac1be43d5816224ca0c2c53d03090f2e25480b68793015c0dd84891daa1e9c7cb43c388be12d481d40a5814a264a1decd1b0ec50eee38c8783209d0ee60c894e4876b08b404742118d160b1480e809704210e8e3f3896d23550e8626e855910ed0e0e4c98ee7286d0dfe6ed88a51c090dd60058c1886e315ac090905c81cf0a6c15280e680cf1a5c4d7808d00cd0dbe4d7847c86cf001c5b841e39dae078c71e422389c23bec44c8839109644541118f4286cb001c04542ef85de2daa1b1c9f303ce2d72193c4e7064d0c763a1800306d90ac689d80272a2906664bb853525d103ee919838d27324e5c49e818d033203ec152829b00d508f638d913683330fa4a9093ac81f71a4c6f593f9154502ee2eb86410c06023a028cb4912ce3fbc05b404385621baa00dc2c92439005e10380170d1e132407d823d21c6193c2ec90a8802f197400b823d00860144a428363002e08f402680490176282c00d8198854f130c18e41998f0a066446041a9800e29c205dc2b10b5a4b7a00bc71b0d1a3d5c327820706c62cec1e9899f06ca528c26b84c3002e51c40bc818d234217dc0ed81af11a21d6c0cc85ad0dbe25da00bc3652946081c32783631676267c028868d03520a9c91d875b1e2a0b6405d8017136e4f121b2c3630c9e)) (q (ReplayFast.packedGroup 6 0x564052805d0e8617ac7f480071e762c7c3f780d716521d1c2e48fbb1132227c10a879d16164fec14f923f16460bac27086d5111e1a6c1818065061e0df2052c7850d562cac4fe955f0d66011c06080a482b3056403c800714bd05660058fe9000e05620d0c079000e002c7f4868b14be056653586331c9222cc1df927714c1016602c8793032205641f3417994c205a64598a5e82931b4c46d85a2826315b434495050902026412b40f38d1e3ef202ec05d0bf62f345d28131000e49dc1f183d107c20efc822805d09da1cc4086802900ce03cc58a8b6b00164fec08340f381ae052458e8367165e12c49fd947d01e60daa0a4c00b1c92041c1fb8b1682631e0c8a04109800e2daa083c02701e71a2c2f3829d0261017602e87dd01e6042202ecb47233e05243a084ed0e3a41143ee9089021a0c1c93b83bf07a205a40148bcd03fa2e9410785c7272e041c0338b1d16362c542f88e4910da2ca41b1805c82d313b418387dd021a052438e907482930c4c0b441318cfa478c34040df8fba46ec2f385e5224d008e01180df2a42001c4ff40df84420c8400380df004604c40bc938b04661c6c7b6873b047a052401441798e761c6c27a8591069a14c20a4c715068e0ffc9ca94330a6d037e06f8023000e04c62ec89fe81bf008c06f83ff272a1cec19093930eb21a4c953877c81bf1c6c06f402382f20c1401183e507a626cc39d899f029213e41ac853104aa0112011c02302620f1c39d871b07ca0f4c4d985dd0e2e0c1419093ef1f8a14a47d2413182620c1418d8321272e008c39d82a1034221c208bc11700d505e6098865507ba0c1418d8321000e1cec38d80a710e21d6432b8ab1269e3db42fe808f02f104c61f283d313661c6c203863f0bae04c41eb431b8f0a4a6c306430587ca0f4c4d9871b071a0c147b6831b1dc50c963c290f086374fbc1e383211f150c161c680070caa0f742fe808f163905e60bc8b1c85cb073c1e542c7877e4d9a15dc9910e690a5639d925a85270a6c9cb41038e764e641c6939726660754081877a850b001c17742018f0e163414a820084d732d405b877b05b61bba12dc3d906ed039e0c880e6846b022c00091888433001c59c41ff858e07fc14941f7831a07dc786878b0d1237443b6867c8427001c1b64203965651a493e80b683e7000c3a341eb800e27920f1c0a7072608ec94a41c98ace48020c9c72525e9063e2b581ea826b0d8410940af8ad602ba098c5e304b5049e342812681e70d8413540158fd6005206bc03916ed01562c680d6803700c402a801a81bf3db49134043808649b2044c5d12305019e033878301123dfc5ae406781122d74079808b02622d840338a6716c6000400580df026903ce533808901e62d720bdc839109608d2079c6d71625019e589817b01e62d6c533939727320c448a6818d00cd05ee0798b5b02f601e45b1417b864a299a09ad52916b504c6533808905762d72079c08916ba54a45334089811218bc53380f316c618d400088bf16c103ce9ff808981121cbc079901316c102265338b630e4604c41fd87471132219c0448b252afa0ed45ad408996c61c8c3a3889910ce03cc5b08a670d223e642b6809d16b60bec16285c900f20854044413181e62d845d28a66811349f439d85f523120efc04586ab1ebe063c0448395087a0bf2079ca671c1a2d8c0798b5b02623e64592413194ce115c1da40f394ce2c4c7068b630e46245c724934b1f760efc44c889f1142228c10a886710f21e743eb88110d4603cc592957d07f649dc2b5947b27522d0c0458077059e0a7c91f8aff06da15e4175813125ce52341978e350d4251243fc40f38d2e03cc1a7808a81bf2c9409a869d16ba0cd434e8b5d0cc22c945b1817b16861c94050843307f60efc9d4873b01be2c4a0bdc69d16ba1a6c0bd88ef07f505ee203871d1f6e05a6276830c826b04d42b5919f0e3a2d8c0b487210e4a1c8c5a18b5d09da15cc18d871682d3172c3308747043210ca09ac3fb078a299c21d8b12825b1a4431791f7238d02f60038b12803b37d418285830f0e156c05e81f503362aac2ab870d07e200741fa410780062c7205ec1070b06156c7f2812d0ce6002c2c1855b0b3e001c1b38135039a05ec454865f03261c343818553155605a47d79133072e02d417281f3033a0db4746833728e63c043708615275e02f47608dff07863af20bdc13502f604b20c9c0070ce6002c2c1855b1152197c38687030aa62aac7d7911f03e60db492281e3159105ee0e68583131104d609685830f0e1dfc35b86b9131904b609685830f0e156c0c981350de2496c3bf905b0e1a1a6c2a98aab085a3ebc88f81c903ea02c49a8800b06ce0dfc1ab817b1d1a1844761417b895a002c1b383ef1d1e107c142817b1da2085452b8203149d0fbe005893f179e450c96e43578de2001c0f9836c826b160c3c3855b292207342c181351c2e0ba42519275072d04d60e6865f0e1a2aac88e835705ca0e3c0f9819d026a0dfe3c385830ab616ea09ac65f0e1a2aac2c19335000e22a488f855b0aa63ebc3858a5d06da3a34032800b06ce022c09a841f1da20dfc34e8a5886af197c386878707dd064e3c38193226626441ab865f0e1a1e7a1abc583094649d20c9c0d90b061e1c2ad925b0efe1c3416e85530946064a096c5830ab60d5c0f9812c87df) (q (ReplayFast.packedGroup 6 0x860038e0d16b2452c34d80bf0016022c39d802116a6192c12c95470c4a4e9c2e38b511e0a085409a9119162102fe0038e0d16b21d1c44c8839291a452c34d80bf16a2299434580eb164601e4089c2cf162103ae00384b100ce1e1c454907316824cbc59940bfa54a299205ec007000218d435d8b5281770cac10940838c920c7c81c4049809204aa040c15f114901fe585947b162d01ee24d812280c307a496a9231107a20dc420882f10921f64232846120ce12b405f856f000e020c0c08b7710fa2d8c7578567028a06bc0d881df01fe059c0b0802d0f5a44d2021c6ab0f0a1944021405f817a017c44c806103e61c8c235830900fd018602f8899017a3be4003890080bf001c46a817900f6212c03f80bd000e0184033805d07ee244c02f891480c301fc345806080fb1a2421e82a90cf501ee03d81e100fa02040038226810301fc089817880fb001c485407b80f60784040807d1096045484a8457017601fc05e808f132a0fdc4a340bb88ae001c425807f123e08640cb890480f720ac03d811480ff01fc05e800106ca42b443d889b0e9501fe05e800b010201fc107889910f202ec23580eb071a045a075c0bb08d6083c44c8879010201fc075811782322532075c0eb0e3602ec235820f113221e441580bd00fe045c85588f511da089480789a921663e644af4117822e020403f89cb023317443354117817a002c0a3801f00460e2c4ab40eb817611ac107889910f202f4005808100fe26d44a390ab0ba20e344dc91e90cd902ee1078899000e247c05e800b01d602ec9cc80bd00160c4489184dd1096001c03e8081022e15bc2a685471229045e05e800b0622448c4258007052a064403581170652086205dc0bd0002002c040807f0232448c9d380bb0c8208cc1108fe11d52154472b4119846e190408c4237817a002c18a8001010201fc11b833d01761904913926f07663aa211bc0bd000201fc11b40eb817a002c1c9838d000e19a411e833f0bae02f4000808100fe18fca5380eb25f23aec754423d817a000403f863f25f23a9211bc63f1d4901ee040807b21d1089e425821980fa020410c4225909620ac040807b044e267400e855f0449089e03e8081212a1514273897900ba262a112c9a9214e257a10cc90f212a2452108c0030e95083e05e80010e95078600388d4822b001c48740bd817a04520b2c6ad018102f60b28007017a2352095c46d21dd02f60bc83bb025601ec04081e100fe37e414d829f0a960fa40c48297017a1cbc9b68783289e191c43841e1817a04ac9ee845110160a7c58c81891d3d02f638c80070f0602f2095c12b02f3001c482412b8e3204ac3c181790122025c2b087f523f2147415c8595076e0dea0bcc0970122060c3c1809d0e3201f4040807f27be395415c81a702f1060e4d3829f06320dec1c883d482f301f4040807f27be395472982b3073e3962095c78303461c64095876282cb001c3348ada8257001c3344115800e24c205ec66923f102e614f868b202a2232057c71109e613bc27881070172060c01440a59616297c1fb8b2280bf428c1088ef280b3029403c800b0e8605e4057805914f20454109832315f501660578079001605e402f80590e8602f408a82130646019c3a1800b00f20454109832315fa24ac0f38076817b15ac53d8a7d214624ac0c081df0256296a057c0bd015e001c53340af82ca017c0c680bd02f202bc0334165817a002c0bc805f043205942b580792a66500a0b2c29f03c102f60bc805f0016089405e817900be029403c818d02ca2a7c0578b2082cb017c0c68181017a002c0bc805900f2428c55080af164502f6393800b02f2017c02c80a500f21d0c0b281070d16045414f80bd04260c8c2a7811a82cb0594005817900be01642b5871d044a08dc107422583c20a9440b82198ad6047c18383e30e2a4ea49f141e186fa078438a8306841f3bec44f879d0302428c56986370962249491541e186fa0c5c40b4165814a0864393817900be15ac38e80a500f2002c3a1868b022a0a7c1fb8213020e0c8c05e8165169502f631b84b1291a0bac204881680bf05e4052800b00f21d0c02f8a8d022a084c1918b0e80bf05e403c800b0e86017c539811504260c8c57a405f817a083c0bc80a500f2002c02f82250016078454a42258ad61d0c08a821303d615e4437405f9df6225c45088611086002c3198e49077e4ea40f581e726fa53dc8f980ff00be2a3c5fe868b1285083e03c8193800e2c2a0bcc0a500f205e40c9820f000e2c82107c07906be18dc319800b041e0a7c1fb8225000e3bec44c883909be225c392822706060df45918f5900cd089660f954f1845083e005807906be1a2c31985eb0e863ce490d8bd6832718dc319862f0326083c5d581fc841f083c0038b30841f064c00583c5047a1a2c5fa921b17f1064e0c983c5047a002c1fb8bab078a083c1128f7b190d08f63aa8219800e298a0c9c079001608640c9820f8dae002a0c9c2d7157505e6052800700f2002c0338179041e2c2c59083f71646428c0c98211830210b41ad420f801601e44598b0d07ee1b5c060820e83fb001c58641a1a68e05662b0821124960b62052c00700ce002c03c81a102b2029402e8fe9000e07f4107c00b0e861fbc06b879b096222cca468b3905d63eec10a923f161907f600580790342) (ReplayFast.packedGroup 6 0xee04980b0804705d44a293990f0e4ccc2b7801d042222644258181002617a42a0401f802e007c011927d12ce005c7c68567003a001c04f89c1131a02dc496805524965434048814d00ea049200fcf8d0ace1e1c00e800b047e1aac7af8685003e1de4023858d223a0e0c0fa88c71455008e93e8967002e3e340a38567003a001c4e0898d016e108c1d782290482033c0f4401f8d1215943c386ab099a03cc10082ff04d5005e38180090f0e00ec011800900761c0c03080630012001c00b803b003e1cdc39c809b014329a452f80a114c5026e003862f04865362031c0070e5e00ec58e819514e1018634394f2802f005c01dc73b001600ec004801d0e5e1cdc1b38787000e1c0c03086c916d62d64045836b05de29c4a7694d7118a2cba030c0090e0601844a0806280c3002439d800b0e5e007401d801f00c6029466a8ccf196e313c04d842f00c10296513800880c71cbc003873b077100ee39780090f0e001c0e48a70803f001c397801f167d008e2b3857a803f00243c3873b0016159c381857b0179005e004870306650026011872f00121c843a4889910961cec1fd805900161cdc39c870b000e2cc459b8b39002e035c31a801f163e06a45998ef31e9610b4256856d00c5007e08e83bf258e2982004c73b0046016400587370e721c84003801f00761b243a4889f11421e74430800929b2019c5a28b272aa648ac75094f70d360bac2b7857103be004c0d08a688013008c01d801f014a001c3908749113220e491883bf00121cec00580670196058a052c0070e421cdc011803b0e92007c39d870b014a019a0b1c0070e721c2c5908755077e4b1c52f40a58016058c06580a482c718bc31a944114d5032e08e83bf171500ee39d802300b200ec39d800b000e00e400b8b51134a2c5201dc73b00161cbc00380cb0e76002c3978721000e1d2444c884b0076058c34280d682c71ce4385800700722d1435581628077001c5ad401f8e76008c02c80070e721c8401d801f09c2061c3a48899114220e442588610a0a0efc5ad84e100161a240f9418780461cec01d800b0e5e001c065c0d7002f005c0c38042803f1cec00581a9003d00ee39d802300161a240d48059000e1ce4390820f0e92226445088391096218401d931d0a0a0efc06581f3870a2d12065c73b004601640038b5080771c840118749113220e439d800b035200ec1df9231002500ee107873b0046002c0d484570cc2016400387390e4200243a288991072212c0f991151e8600ec0098f4b1de612bc06541f380121d1444c883903e603fc5a080090e8a226442584e111ba298a107c0230e76002c0d487390e42001c3a488991072320c1df8219000e1c2c107421980b22d6a107d2c714cd0656385870f041d05f62e485d11999008e3978737000e019c59f802301ae0654177817d14e106a6385870d241a1dc44ad417d8e5e1cdc1b38739000e2d345b5817d077e4c145978b1d252e001c397873706ce1ce45a69305165e1a5c38581a9107a217c88a85ab01fe077c88d41a98f3a0d3c36994d3011505f60be8f42832b1c2c0ca86572881065639781a88047001c3978a710f0a1cbc0038739169a019c39b83670e161c3cac6869105f62dac2e4821901163ffc32e8b2f0de61bac01191a10d361dcc1938b1d032a2d6210cc2fb06a1083e86187732179061e39d87390e5e153c0c34203a50a0a646f441f3a22a0ab20f4c1af239606ca0f3c77d09521dea071c3b101c506560ca837883c32b448004187825e19443e082fb045a3f140c3412f8ca21a543c2958d0e261c2c09781e10efa0e441ec82fd064a034494f41e18d2a1944011878526aa0fe20ccc7850dd61dec8b48778832f1cec1ca91e50ef9062e0978785016e32d437582db0ef504be3c286b723be41a200bc12f002e525a0bccf9914b9017e02f888682cf017c442416180be549a09ac05f2a2d04ae02f95188247017c7ec411980be122a08bc05f22c1045602f88228227017c7d840658d16159c00e94f3130e0084382877900ca03ae2c58382818355648e040bfaa3e22dc15740bd800e2982009c013017a029e009801f26da07a204ac785040651a417f80aa80471e1435c82f50dd5007e00f80071621007e011800716ae1e14126800b071a4acc00f86b707160252011c023014d02f60038b56814f001c5324023800e008c05380bd16ae4e5c14b8311071a1e1434892b3003e1adc9aa82fd015502f602c800b018232aa053c023000e029c3c38003071a0b3c9cb91db05221a6c3a5889910f2289c65594591965008e38d8695017a53cc01140bd800e029e00580c116ad008e003802302061e145ab40518f0e1cec1c682cf266644448ed858b2291008605380a91259004e0038e0d16b202f401082eb14ca088c5a8801300b201e4005878702762c8c3459073168202845994013817a004c003822316a201445a9934b1c92226444f88790f3a02fc089808a817f42aca3d8291200e2c8a028c0bd0026001c1118b510c9604d412c8a81119a01dc876808b00a2019c0f3874b113222844338861237253dc1df804b1645004e003822316a208547dd8b530c96004c466853b0115004e02c8013001502f600380010c6e18d405e8b5116a64bc439b8198804338340038b5900421c9c392872315fa2d045a9818b2a8e2d4434d926725cd)))) (q (q (ReplayFast.packedGroup 6 0x97c6c48ce71a02352c6c28035067101a63828703016a0faa032c58f0e0a1c0c06e82d5239a0c02022c03b0eae011403281d703b6101c91a4065a0523a7a022c2f305f200ec3ab80452ad1018e7fc803b8076018613f8d8a80ab1c0c3ab82db05ba1dea01dc71900761c6c38f82ef1b1e09f438c80730e121c7c58e8a71229a100c74f403b807609f46c5403b80761c0c384871900aa01940398367028a018c10a8061205601a46b58cf7006201d4059814b1a560d640ae89911a8101d667b82f705f61c1c73b8483137636d403e8da121b618541a08db71b2e37b416981c7026a36aa034c05500761c64032807306ce0514031821500c240ac17b806919c600c403a80791cee01f644484a71bf901e638187090166052c1ac8d211322057469c407585f6146c3838d610f6a37b46b280c5210e358c2518ca31ced01a602a803b0e3201940398367028a018c10a806120560bfc17b82fb0c22183c034814b068239dc4dd8075006201e46d18d931b3e37b416981c70256366a03cc8891e5901d667684a719f101a638c807306ce183c308803b00aa0bfc032814500c60854030902b06560bec364851b0e061c241ac807900ea33e466d8ded12fe129c6788cf51cee26440e98cdf19ba01a43e8813880f3368c4bf923480eb00ec384870300aa1c64032807306ce0514031821500c240ac1ac82ff05f61b2403a8d2d1bda25fc2538d251a5226447c78d1d0f562034034407580761c2438180550e3201940398367028a018c10a806120560d6417b87570eba057403a86e91a860734444407580761c2438180550e3201940398367028a018c10a806120560d6417f870712fe14c2031c7030e12018c6c5902b04e233846a286110c1e35446ae84a71cee052c68f835902ba073469b40738e3a007a032c27504fe0182031cd5b04e2363a030c65d0515015617d805505ee1c0c384871f0e0e46840a0853126aa297202ac65d05fe2cac3ae87571f9e1c1c315405185f600fe38f871914e100ee1338d8a804309bc6c5401f80760084005803f003e0164028800711fe29a2023c3172a2100fe010800b00aa1a1c01f8025156100fe00b801f0042002c01d805100c6018410480550e3617641198065008e1a1c3a18aa3244e26ac6f3839101e21c5ca0180f90eb612840de920b0d7e02c4205877700e600fc06780cd00ea05dc10940758cae0a32039c1ab01a6273c10987ca80cb1e4c4d58eee80c7008400f805900760144003808f14d1011e05a85c30d8251c43ac804680c30084005803b031a01543438ab080ab008400f805900760154028c00b00870a7c34580510586202c17c822b0085014604880970087060c0c6818907a900ee0ba8223003e008402c8007162900e61fb81648043008401d80510452238402180070071014601d8021045205d201dc05100420b3c0038a6100a224f4009802100a20b3c9cc818100c201943448311229a007c10888990006001c03184e10ade299c984803b25550196001800714c205a45344063909615042708a6080c300849cb82a5003e51c49cc818d0622005c38d8061011e388c59d826504f201ca030c6870bb21c6c9cb82a527320634188914d071a005c003856d01f6388c03e80b701264fc407193c5050e0922028c00700a205e40038b0d0042014400f80070d12018410a8211113e1e740018b1514ba2c6c400843680c3084444c88670006019c58a8a5d0be6027419d4051800e2c2c0fe8007003e014403380210006005c4598b1504222284430889f0f3a000c0038b1b09623a84a7b9553245605242b781df0d360bac1c9839526921de48a98207056a1d6c0ac81e880a3001c0478039962a000c58688b31615008e17d86910fe237ea010c01f000e0eac010927d0d220254011801f00421a4417d927d0f0a000c19580170cba1bcc6d891f90ec6040c05f918b03460afc13091bd00f1008e010865d0b9d00861118007003e084444c8021071a2284430889f0f3a219c001801700460fec59e814901162cdc258823523720cb458f4023800e007c3a1800304222264010893d273206049cb8291071a2284430889f0f3a21e4425801700ce035c04581490962004c0bd9151164e15bc0e594588043001c1118b1b0422227c3ce8003161a2c544778437077e008410a81b716150086108889910ce08d200fc017000e00743c3801f0046018c03280030422259c0308899113e1e7403a80390eba1c2404d80510042027c1c980b70b161de4251836f00fd027e2b391d100c2259c3c39201002e1dec0f3877d10e24a54171815505ce053c15f83a302fe0094801827704f2408204dc70912ce159c3c3801d03de0744acd839305ce078c6c580c7289900e600f800700ca084444f879d0006159c3c38017013607bc0a9959b095a1a6c36980388137008c3c394ed003e001c03280750422227c3ce80611132000c031805100ff2c3443c883924622c6c03f808a80f33aac76f8e9d037e398203ac9670ace1e1c00e926916923e4c028892c80cb008c00b85670016474403a80650d8244b2032c7870ace15ec3828779217a163403240758f0e159c2bd870503da07d405890bd00c9018e00e801280a325140284061859e259c00e80210475008e09d80230016007c0a880bd00c209ec31b800700f20282030c0230016054402ac00714d1) (ReplayFast.packedGroup 6 0xd46ba87030eae1d7416282bf24c2361c2428135036a013c6c181e7073a263c69d404fa67a1ddc69181c51b19012601a8d750e321c7c1658d83071a2c72022c03504c235d413082651b1e01cc368803d8e3e1c645bb4025800a016c03e8cf6800b0094032864b006a0084002803d004a182c3ae8dab009236dc3108da1084a363c1308044800b00f40128021009e001430f86211b5636dc024c0491ab609846c7404980621b3c1668788800b00d4010804f29aa094c01e80250c161c6c38f864b1b5636849b88425090e1a6c1df874f000a356c01890810f461e9440c87e51c16369c0248d73114e43d410d404f804a0192022c2c51ab611bc01890811b4e3fc47d4403d804a00d43258d7e804b009401a803d04c235d2012c045006a00f467280211af618bc3058d491f1e1ea412c828f10ae0092022c035007a33940108d7b018a18bc30586cb1b0218846bb8425008a09846a48f8f00621e9484587af1af211bc0428cfe809319dc1064045806a35d401ec021006e1b343688dad0c4200843178428806f1c6438f80d6804b18ec31c87570e3e01640a9831c804333cc01a8d7d004a011401b80c3004201b43d48857100a18bc2138d571b3217bc0248da5007a013c02886cd1b663ccc9308661114e35c2028c71b0e32333c17880031dea35c2027c60b021e18e43668db2809300946ab8021008a36642f78037018601b43d288150c5e109c24c8035240a0e9c68283cd01a2115c26d804905120b7c07e8d7080931d7c38180b71dd21c6c384871f26aa2c52022c021004a00d4206803d008a355c6798d7d1b3a00c484087a31032013c6d283a900a244844c18db30eee0122027c46f08d2013a028ccf3006a35f40128d57006210346ce803d11e2182c028404f8ebe1c6c38e83ad00c2013c9df8dc90365011631787050e060b9c311804480a300843178025006a1c6c38187570e321c743ae828f003e1df419f8ef5057e4c7a022c24f04aa011201ec0210c5e0094028402199e600f40128db11aae10642098d9900d200846b34069806200d46be90810f4620646ce83a50f4e030c02b87030e0e0b2400d8893022e0cac6d980e10eee36bc29684912a26044c82181331a4d019667b805b84de339a028c035051101360d283bc809336541ce8d3e807f00d46be403d806a35f41cc8d94806f00fc675803d19c100a60d28cfa804b00942068d8b04f2098438c87030e0a18a40398367005200dc3088d9c806f362c1308d668053362c13c8db0804b1c7400f80650c5e109c24c80751b160d8401b8025070200a407f875f0e121d5c38c875d00920d9c026823906f2062438187570ef61df46ea813702ed013638c8c1b0c620142024c3810e0a1c0c312875f0e061d5c362877d247a273c068807b035900de1308d8a804b362c130802900ea055c032862f1b1600dc0b7842719e601341b08d95004a0ffc295813d1cda36bc69f8d67037600d46be80c3005e016c03787a3059202048af8d0500923692012d021004a544a026c75f0e0a50241b08e86806f359c6ca802901fe01d4032862f0e0a1c0c01b8dcf0c4900de014807500ca03fc31787050e321d7421381770932036c70b85f70cfa00041b3860f1b6500a6032807d006a35f467980751b160194034840104c200dc0b9804d0c16055c03887a31f3601fc6b88207020a00a203fcf9f073e34e201bc7050e0618bc312860b02ae00d438d871f19b234446898d0d21060b243d187a51f361ebc7cf82471a1e07ec03f82030f1e00dc68a407f806a344415a8de922da41f422b89191a2901a6317806880eb362c03280750c5e1c6c38c8069050901e6308836680eb01946c580350e321c746798d7d1b32030c01990830f4a1ebc03a8d1904c219246b380ed1a4e02146828213034a0cac2d08d3e80eb00cc38d8719050a182c20380751a4e056c0a24075806a35f43af82610af2359c195805480cb01942098db080cb019421340698e0a1c0c93f406584f2362a030c71b0e3a0eb423483ec80ab0b241259080808b1c0c3ab8100807f00cc0188d4e806b01846c5827d19e6011469f803f008a051401a875f02ba057c02a81ad01ea342202ac03f008a05140ae80351a4e1d7c38e871f01ea09ca022c7050e060364034807500aa011430584051b0a18a49b8825f04d212742518d4b19ce36243528d86808b0364034803f0e3201d46c780450002015424180b506ce01e4746825f04d2352c673807d234207e46c4859f1f1e03147ee806480fb1c6c38c871f05dd01e6308860f1b0a129c6c8405580aa02da03ac7030eae02cc15d40458e0a1d74991871900d2363c06c871b0e061d5c05b8045093e0a12034c03f0e32099c109806901b21c0c3849589259607840e6835880d300fc13381ed0e32084c06c80350ebe1c0c3ab911905761cd42c583f320a6130470440658e321c6c38f84b90d920bba031c1670f45011605980a9054d00fe01a803f01661c0c3ab804500c63d9c16a877880c71c0c3ab840507fa04fa022c49b2b5500fe38e801f008a3a7c01f4045808a1c6438f807307222c72022c71d003e1c0c38487570e321c7c022877c80a31c6c38c8c0e808b4d5458e403b8e061d5c3be40358076018c01a80450d52002a022c051006b00ec32580450b1e00ec305851b0e0a0194034830101aa033c203940904ce)) (q (ReplayFast.packedGroup 6 0x9c1ed812100960ee2008d0fd0022006400283db2a5a0af42b4904f0a2e1eec38884f300363bdc010809d02e201aa010d2391f8e09241528230803715a41ed952d057a4ea404c946b036206240fc4019802243f40c78005023e0f6ca968569004e00647e382a503ee011a00cc09d033e011c035401187b603a4a4a84c70b820434098819f008d003600690fd0025003600680e907b6001c29c83ab0096014c0138816801b15a41ed800d056e014c4f08ef7021a095a006c0110976132c00681748023001c2b483db002247ec23b843d057a003452e4011800e1a5c344875906920eaa007c6ab0ff90036188838906ee0de41518189016d00160028d8b04ee01cc6c58005006a1c6c3ab87190eba00341368d7d1aae36c4007841508221bcc6d48d990da217bc667400f9ace36c438287030e3236743148078801b362c14180058042001432e8005006a1d5c3ae86f309ae183400d8005001a1c1438180191f72003c2b7875f0e121d5c38c871d0e3e1c1c00884d7099200841bc801f1ebe1dec012836707421a6c65a8559032e029c1ba91d3165d0096010800f000a004426484d70e061d5c7af877b028650ca010c00f000a00d43ab875d0eee3eaa00dc005006a3fdc00781d5000a009426b8cb4803300d400d8ce5000a004400787570eba486c00c927d237a197473e8ce9073a337a00cc71d003e00d400d80050022132438287030eae1c643ae81011dea006401382050f7a2d7c99b82bf19d633bc8778cd708ba2ab200dc71d000a00d438187570e321d7438f8021003e486c0808ef5040a006a010c011001e126c00284d7006a1d743ab865d0dd600a43818709031607640e7835306c20514693815d1a7d003667980210022104c006402985d2390a006c005006a1d743ab86eb09ae003c6be8d27018625fc6ca839d1a7e260c4db82e702ae00346b34021800a00d47fb800f03b20014381875d09ae0082007c7030eae003c3be4025806a00143ab875d1f55003e0128005001e0efc2dc400f8022003c6cc84191b61003e0128011000a130c26b8cf3006a1d5c3ae862f0dd6403470b8d271b5e34fc6ce815d1faa003c3d1402599e60044002840d004a00ec6cc80350eba1d5c20986eb05d2130c26b8e17234206d40e98d7d09921d7c38385550a6a00cc3818531006a1d743ab84130dd6420c3d187c91a4e36bc69f8da51a660574247889500be0cac1588d66804b001401a875d0eae004420986eb09ae403401d40218826062a008c005006a3fda002c035004200fc679805729aa00dc6c5801102ae1fcc3d1802502de0bb40028da91a4e36bc24481c502290016010800519e600446c5802502de00fc01b803529aa055c0148d671a4e36cc00687771b2900a63678da8804b00d400280290042004401f8cf329aa055c3f987a50fca0e7c01240299b16008401b803f04f20e7ca6f8d3c804b34e48ae8d3680370afc53840119b1600dc0108cf3007e0014008802500561c640148d39003634da015c71f04f200ac3688d4102be01da015cd3d0053057c0a240258022362c01b8035004233cca6a803f000a1d7c38d871d0e3e009413c80291a7a345c89e8083278a03b407782b51a4a0d540ae81ea80531d7c38d87570e3a1d7438f86d10d9e35041de8d6b1b6e44f404193c501da0ad40488d2b1ae648840ae83c91b2e25fc6da40258022362c01b8035004233cca6a803f000a1c7438f802500563514686806d0f461e943ed87af200a33f4329819f01da34c489a8d20804b0b2401286cf005a34dc6ae8029073a3532014cd3700ae1d7c13187771a3e35640318fd4804b1c640148d648023009401f8021000a00446b28d8b19e61c6c38c82851b5609e4014c01b1aa900960108005002235946c58cf3007e182c01480251a2d00a601a94d5034a01146814011806e00fc36880110c9636c2012c719005e02ec02a4011807e00dc36786d11b1600d40108cf329aa001438c8011005200946b6801b1ab9009601a94d500da1e943d787a30fb600c46a28025200a0122012cd45006a1c6438e875d0e3e401467e80cd033a34c4072804d057e0092026c2e324c20b946b18d6903820612018c03529aa01b43d18057059222740168cfb019a3e6c0ce8d2f0062351c171926105ca354c6ac81c122bd00c638c80bb1fd900b638c801b8176006a008c75f0eae1d7413c8d6b1b6e00443d18b7500da341c017804c80230b2413c8057002236d424481611f2a04546cb8d35038a4924695401190263e6c16482790e061d5c0e78777095240ac1958fed048a35cc00882e324c221c44c78da70cc20f04683402b8e361c7438f802b005e00cc01680311a1a357c67e8d45024a067c041909d2005012667e81a51a1900a6017802d006200a46854045805a227201ec01f29ad009600f8a70800b0014010871b0e321c7c012803d05de36aa01ec26f1b11009601e826f008a00d401280050e361c6438f80491dea4a841a182ef006a0084a6a80571afe356c6cb8d2b00620b2c0e181191b6e49846d384850245012601e826f006a00143ae8045057e013c0128d5b0042535481687a30fee0122027c71b0e3201cc98f4049806a35fc6ad81ff1ae500f6022803500420094a6a8005007a3bd46ba8d4b055635ba01ec07304a2095401e80351aea1b3c6c887190e3e01245388d4b0062) (q (ReplayFast.packedGroup 6 0xc27080050046019c00480d700860d947cc817b0002216c00889e108fa0efc1e783df095a12ec265841b081a4c944d585ab04b60e6c8a683d9132e2d541a54011802613841b28f99000205ec42d809d0ada1a5c22b842d1e7a004449190b90b5615bc0a281df0a5e446c0b6816b0615004627084ad09020efc9189325107a1b2c064400f8016000c002802300ce007c2b8817b10b6168c94384ad03be11f488d842d01fe3d82005c00d000b010c1b2800901ae002c0078001002e019c258801900221a6c0028013085e007402e93ab003d00760058365002610bc06b84b1000600f4270940726ce007c416882910c621248dc853f0c5e0da2002d3fb000a007c00b8067001e0004005800901ae0074001803d280d007600c80110d36010c27787370cc6014448d85232589004600480d70016005c033804306ca003c00085cb000a23cc43f883110fa0efc01e805d003e0c9c7978012800b006439b800901ae002c00b80670962010c1b2842d085e004c16888810cc649d42b0893d01ce4fec3b784dd0e2a15bc008800505720a6c00f88590052282c08881448033002406b800b002e019c258804306ca003c00085cb00920bbc34e947d010e4b7401e8013085a45ea00bc00f0002002c02183650012035c00e8013085e005c02482ef0d3a02241a290f510fe000c1df885100ba158c0f2804a802f2d2400b86c52261005e021800f000200c43b08b49001600740098787115222d498b801f071e0e442b784e7016e012c426883b131a543407f8041045e000a007c04f0d2a002c00480d700860d9434e803100ce12c40078013002e46b49f5842d0522039a00bc04306ca002c00480d70d3a1a5401880670962003c00988791106554c3178032801f022443f8831058e4942004c0090cb6002401a80090c5e003c3c280070042028c00b80150ca200b400c80390002004c3be83650ade000c7ed800a802b001c01b4009805600543c280090d224cc200ac009024e0092004c027001e1e1400488bd072200ec84d812f229a00bc051818906061c3c188837b0ef60a4434d874d06ca0124000804d002a0114434403b80120e4401d86e30dbe06641c3870f26a900ee00785ad00d5002600787852342082c0518008806b196c00d402ba6da006a013c7850d62009c01586911f4500ae013800f0f0a001c10f83aa804f190c3588f81238225ec0608e77094a4d02012c0070756003e0138e0d000e002c007801d002638341b280250f0a005c01587790ade3e340a38001000e00d47ed8002806b134c2c6862f100500ae706801d00260d9401280170f0a085c022803b0eee134c9bd40259c1a001c8848691006d003e355823f0d0a115c00e8025002e003c2d980ad00690096342910880471a5c0154019974a00645138391071e0024011401985f60dcc17080190d22009415a81af0eb60e440554025944e1a4416280910722009200cc2fb0032006e003804680330e3c00d8019039a1a4402981f915a2033401f82c11016085414883650f0a04b409786ef08560002029c019039a07c4012c691071e2e940048dfa8037073400c80db0d221e145d2802500120b041708dfa80331e34348801b00321082027d5290091000600081088077000401d404d800205f2025c001037101260008366808f000458e4045800221da01bc00114e1007e0008b4c80170004597400580022c22001cb3f0003001400f8b47000e000c58a80050086007c0028053006e27141e8896300160e3400293990002007c02e90b10a2a0a04094819b04de099c1ae403780160a4c002c003000e29a40038a5d003e55c407b806a8007012c108889910ce000c00f8049008a00dc057804d042a00140248715003e08548648037008a02bc04540058096084444c8879003e012427780130e2a1c443868047006e172c8be829100a60012026c04d0bf100164b182510009012e00f8049008a00dc057800a8093012c01b80450092007c0058059060e1a2c40b8107053a07742c28e9f057d012e01b801f00960adc186404b803e478400182111132219c1df80072372022a024c037043a08ac40b801e808f0124022801f006e017402386370096002c10883111132227c433884b10f2013c2e59189042a43249cc893d1116060400988cf0d364c242b78f6b1641014616891a8809f011400f803700ba012c61587250016084444c88670622011c02782152192022a027c01f006e44a4026c3bf06e208d2025c0370d16007c022804b0ac6004405c83f7015e1cc48f087a1020e04344e4404b806e0b3c02c4047800e011400f8047174a00da024c0450325011e08d8b0a808b003400f4037803e001c52e803708e62f34531804700621e1c0224047979a1d0c0038a5b042638dc43789d0808b4e5c1c68129041a19c48ed4037800e297402c83ab0622037c02c800714ba298c01b800714ce016452e939b214500fe0e68991066100ee7c0877d0ef60d9c2b7869b23a500b6348802c806f24f40094035803a16340754033924e0b4473d4005800a042a018c00529e500be00288c8805b00148fc402b800a3e22014c0051ddd009e0028f00804b00140d34021800a4e2200dc0052431006600285b0802300143b1400d9c1a15a41ed8519001a063c01383db0ad2004414e825d11a50046008812114b9003600690fd031e) (ReplayFast.packedGroup 1 0x70680150036001c00280230002003400180670d2e437c0c893fb01fe427400f911503be20e47b9885b0ade16ac28e84ad01190006009800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36632 : (runProg 6 (evenMask 217) (s36632,get4 s36632 0) p36632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h69 h78 h84 h96 h100 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z819 1),Z4809,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1794 100),(R Z5566 u29 29),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2607,(R Z6996 u28 28),Z2607,Z2607⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5217 u22 22),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1976,Z5786,Z1976,Z1976⟩,⟨(R Z2770 u125 125),(R (R (R Z7527 u28 28) u44 44) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4255 u26 26),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1232 u96 96),(R Z5321 u26 26),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2136,(R Z6062 u28 28),Z2136,Z2136⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z599,Z4594,Z599,Z599⟩,⟨Z1553,(R Z5426 u29 29),Z1553,Z1553⟩,⟨Z2429,Z6530,Z2429,Z2429⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),Z4855,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5713,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2658,(R (R Z7168 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1060,(R Z5260 u22 22),Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z5811,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2831,Z7641,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z485 78),(R Z4294 u26 26),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1336 u94 94),(R Z5364 u26 26),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2210 u44 44),Z6182,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3018⟩,⟨⟨(R u78 Z685 78),Z4642,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5470,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2463,Z6646,Z2463,Z2463⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z4880,Z932,Z932⟩,⟨Z1903,Z5740,Z1903,Z1903⟩,⟨(R u84 Z2696 84),Z7266,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z339 7),Z4018,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),(R Z5279 u22 22),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2061 100),Z5844,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z2866 127),(R Z7749 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z526,Z4358,Z526,Z526⟩,⟨Z1373,(R Z5382 u26 26),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),Z6342,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z720 7),Z4698,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,Z5495,Z1718,Z1718⟩,⟨Z2504,Z6746,Z2504,Z2504⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z5198 u22 22) u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5765,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2719,(R (R Z7393 u44 44) u108 108),Z2719,Z2719⟩⟩,⟨⟨Z387,(R Z4218 u22 22),Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5298 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5974,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2916,(R (R Z7812 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4541,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1428 84),(R Z5400 u26 26),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6422,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u32 Z764 32),(R Z4781 u22 22),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u100 Z1752 100),(R Z5543 u29 29),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4816 u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5572 u29 29),Z1805,Z1805⟩,⟨Z2612,(R (R Z7033 u44 44) u108 108),Z2612,Z2612⟩⟩,⟨⟨(R Z270 u22 22),Z3830,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1019 84),(R (R Z5224 u22 22) u29 29),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1986 7),Z5792,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2806 126),(R (R Z7562 u44 44) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z470,(R Z4270 u26 26),Z470,Z470⟩,⟨(R u121 Z1265 121),(R Z5325 u26 26),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6102,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u78 Z628 78),Z4606,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1590,Z5454,Z1590,Z1590⟩,⟨(R u127 Z2433 127),(R Z6550 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3671,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z901 84),Z4860,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5720,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2663,(R (R Z7198 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u69 69),(R Z5264 u22 22),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2023 71),Z5823,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2852,Z7676,Z2852,Z2852⟩⟩,⟨⟨Z496,(R Z4299 u26 26),Z496,Z496⟩,⟨(R Z1340 u94 94),(R Z5368 u26 26),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2228,Z6222,Z2228,Z2228⟩,(R u57 Z3032 57)⟩,⟨⟨(R u78 Z696 78),Z4659,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1672 1),Z5475,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6674 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),Z4889,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,Z5745,Z1911,Z1911⟩,⟨(R u84 Z2701 84),(R (R Z7283 u44 44) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z344 7),Z4031,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5283 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2068 100),Z5855,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2878,(R Z7753 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z535,(R Z4402 u29 29),Z535,Z535⟩,⟨Z1381,(R Z5386 u26 26),Z1381,Z1381⟩,⟨Z2323,Z6358,Z2323,Z2323⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4710,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,Z5501,Z1732,Z1732⟩,⟨(R u57 Z2509 57),(R (R Z6760 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3422⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3778,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5202 u22 22) u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1951,Z5770,Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),Z7439,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4226 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5303 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z5994,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2925,(R (R Z7837 u44 44) u108 108),Z2925,Z2925⟩⟩,⟨⟨Z573,Z4555,Z573,Z573⟩,⟨Z1436,(R Z5405 u26 26),Z1436,Z1436⟩,⟨(R u126 Z2391 126),Z6438,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u32 Z778 32),(R Z4789 u26 26),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1757,(R Z5547 u29 29),Z1757,Z1757⟩,⟨Z2556,(R (R Z6897 u44 44) u108 108),Z2556,Z2556⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4820 u29 29),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1848 100),(R Z5577 u29 29),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2623,(R (R Z7049 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z287 78),Z3837,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1023,(R (R Z5228 u22 22) u29 29),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5798,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z7596 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4278 u26 26),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1274 121),(R (R Z5332 u26 26) u29 29),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u108 108),Z6126,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u78 Z635 78),Z4622,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u127 Z1595 127),Z5460,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2439 127),(R Z6566 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z4864,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,Z5727,Z1885,Z1885⟩,⟨Z2667,(R (R Z7223 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z330 71),Z3955,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R Z5269 u22 22),Z1103,Z1103⟩,⟨Z2044,Z5830,Z2044,Z2044⟩,⟨(R u127 Z2856 127),(R (R Z7701 u44 44) u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z503,(R Z4307 u26 26),Z503,Z503⟩,⟨(R Z1362 u28 28),(R Z5373 u26 26),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2238 u108 108),Z6242,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4675,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1695 65),Z5479,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2488,(R (R Z6694 u44 44) u108 108),Z2488,Z2488⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z4894,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1921 u69 69),Z5754,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u84 Z2705 84),Z7292,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4189 u22 22) u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5288 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2072,Z5864,Z2072,Z2072⟩,⟨Z2897,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z543,(R Z4414 u29 29),Z543,Z543⟩,⟨Z1389,(R Z5391 u26 26),Z1389,Z1389⟩,⟨Z2339,Z6374,Z2339,Z2339⟩,(R Z3120 u108 108)⟩,⟨⟨(R u71 Z742 71),(R (R Z4768 u22 22) u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1740 100),(R Z5532 u29 29),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2518 57),(R (R Z6789 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3784,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1007 84),(R (R Z5206 u22 22) u26 26),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1962,Z5775,Z1962,Z1962⟩,⟨Z2749,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z421 65),(R Z4235 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5308 u22 22),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u121 Z2117 121),Z6010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2929,(R (R Z7851 u44 44) u108 108),Z2929,Z2929⟩⟩,⟨⟨Z583,Z4566,Z583,Z583⟩,⟨Z1485,(R Z5410 u26 26),Z1485,Z1485⟩,⟨Z2402,(R (R Z6478 u44 44) u108 108),Z2402,Z2402⟩,(R u127 Z3254 127)⟩,⟨⟨(R u78 Z795 78),(R Z4793 u26 26),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1782,(R Z5552 u29 29),Z1782,Z1782⟩,⟨(R (R Z2581 u54 54) u58 58),Z6925,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4824 u29 29),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u100 Z1856 100),(R Z5582 u29 29),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2635,(R (R Z7078 u44 44) u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z291 78),Z3859,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1053,(R (R Z5232 u22 22) u29 29),Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z5805,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2821,(R (R Z7619 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z481,(R Z4286 u26 26),Z481,Z481⟩,⟨(R u121 Z1280 121),(R (R Z5336 u26 26) u29 29),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u108 108),(R (R Z6154 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z651 u69 69),Z4631,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5466,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u127 Z2444 127),(R (R Z6614 u44 44) u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z4872,Z909,Z909⟩,⟨Z1898,Z5735,Z1898,Z1898⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z334,(R Z3994 u29 29),Z334,Z334⟩,⟨Z1112,(R Z5273 u22 22),Z1112,Z1112⟩,⟨(R Z2055 u36 36),Z5838,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2860 127),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z519,Z4342,Z519,Z519⟩,⟨(R Z1366 u28 28),(R Z5377 u26 26),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u7 Z710 7),Z4683,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z5488,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,Z6737,Z2500,Z2500⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),Z4901,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,Z5758,Z1925,Z1925⟩,⟨(R u100 Z2709 100),Z7347,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4210 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5293 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z5958,Z2076,Z2076⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7768 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z547,Z4534,Z547,Z547⟩,⟨Z1393,(R Z5395 u26 26),Z1393,Z1393⟩,⟨(R Z2346 u125 125),Z6390,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z749 71),(R Z4775 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R Z5538 u29 29),Z1746,Z1746⟩,⟨(R u121 Z2538 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3439⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3803,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1011 84),(R Z5213 u22 22),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1972,Z5780,Z1972,Z1972⟩,⟨Z2764,(R (R Z7475 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z428 65),(R Z4242 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5317 u26 26),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2125 121),Z6026,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z595 u108 108),Z4575,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5420 u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2408,Z6510,Z2408,Z2408⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z809 u96 96),(R Z4797 u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1790 u36 36),(R Z5556 u29 29),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6976,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4810,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1796 100),(R Z5568 u29 29),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2608,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2608,Z2608⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R u84 Z1016 84),(R Z5218 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1977,Z5789,Z1977,Z1977⟩,⟨(R Z2771 u125 125),(R Z7529 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z4258 u26 26) u29 29),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1235,(R Z5322 u26 26),Z1235,Z1235⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4598,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u32 Z1558 32),(R Z5427 u29 29),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u127 Z2430 127),(R Z6534 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z4856,Z895,Z895⟩,⟨(R (R u100 Z1866 100) u108 108),Z5714,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2660,(R (R Z7169 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z319 71),Z3864,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1064,(R Z5261 u22 22),Z1064,Z1064⟩,⟨(R u71 Z2019 71),Z5812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2832,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2832,Z2832⟩⟩,⟨⟨Z486,(R Z4295 u26 26),Z486,Z486⟩,⟨(R Z1337 u94 94),(R Z5365 u26 26),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2212 u44 44),(R Z6194 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z687 78),Z4650,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6650,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z4881,Z935,Z935⟩,⟨Z1905,Z5741,Z1905,Z1905⟩,⟨(R u100 Z2698 100),(R (R Z7274 u44 44) u108 108),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z340 7),Z4022,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R Z5280 u22 22),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2062 100),Z5845,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z2868 127),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z529,Z4362,Z529,Z529⟩,⟨Z1375,(R Z5383 u26 26),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),Z6346,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3071⟩,⟨⟨(R u7 Z722 7),Z4699,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z5496,Z1720,Z1720⟩,⟨(R Z2505 u108 108),Z6753,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z5199 u22 22) u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5766,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2735,(R (R Z7407 u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z389 1),(R Z4221 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5299 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z5978,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2920,(R (R Z7827 u44 44) u108 108),Z2920,Z2920⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4542,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1429 84),(R Z5401 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2386 126),Z6426,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u32 Z768 32),(R Z4782 u22 22),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u100 Z1753 100),(R Z5544 u29 29),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),(R (R Z6878 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4817 u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,(R Z5573 u29 29),Z1817,Z1817⟩,⟨Z2613,Z7042,Z2613,Z2613⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3831,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u84 Z1020 84),(R (R Z5225 u22 22) u29 29),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1987 7),Z5793,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2807 126),(R (R Z7563 u44 44) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4271 u26 26),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R (R Z5329 u26 26) u29 29),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6114,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u78 Z629 78),Z4607,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1591,Z5455,Z1591,Z1591⟩,⟨(R u127 Z2435 127),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨(R u84 Z902 84),Z4861,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5721,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2664,Z7200,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1073 u69 69),(R Z5265 u22 22),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2024,Z5825,Z2024,Z2024⟩,⟨(R u127 Z2853 127),(R (R Z7683 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z497,(R Z4302 u26 26),Z497,Z497⟩,⟨Z1341,(R Z5369 u26 26),Z1341,Z1341⟩,⟨Z2233,Z6226,Z2233,Z2233⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4662,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1689 65),Z5476,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6682,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z4890,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,Z5747,Z1914,Z1914⟩,⟨(R u100 (R u84 Z2702 84) 100),(R (R Z7287 u44 44) u108 108),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u71 Z361 71),Z4034,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5285 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),Z5857,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2884,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨Z538,(R Z4403 u29 29),Z538,Z538⟩,⟨Z1384,(R Z5387 u26 26),Z1384,Z1384⟩,⟨Z2332,(R Z6362 u28 28),Z2332,Z2332⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4711,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1734 u36 36),Z5503,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2512 57),Z6762,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3425⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3780,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1003 84),(R (R Z5203 u22 22) u26 26),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1953,Z5771,Z1953,Z1953⟩,⟨(R (R Z2744 u54 54) u61 61),Z7442,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4230 u22 22),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1182,(R Z5304 u22 22),Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z5998,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2926,(R (R Z7838 u44 44) u108 108),Z2926,Z2926⟩⟩,⟨⟨Z574,Z4558,Z574,Z574⟩,⟨(R u84 Z1440 84),(R Z5406 u26 26),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6442,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u78 Z785 78),(R Z4790 u26 26),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1758,(R Z5548 u29 29),Z1758,Z1758⟩,⟨Z2560,Z6901,Z2560,Z2560⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z4821 u29 29),Z859,Z859⟩,⟨(R u100 Z1850 100),(R Z5578 u29 29),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2629,Z7051,Z2629,Z2629⟩⟩,⟨⟨(R u78 Z288 78),Z3840,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5229 u22 22) u29 29),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u7 Z1996 7),Z5802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),(R (R Z7601 u44 44) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4279 u26 26),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),(R (R Z5333 u26 26) u29 29),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u108 108),Z6138,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u121 Z2962 121)⟩,⟨⟨Z637,Z4626,Z637,Z637⟩,⟨(R u127 Z1597 127),Z5462,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2440,Z6574,Z2440,Z2440⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z4865,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨Z2668,Z7225,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z331 71),Z3967,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R Z5270 u22 22),Z1105,Z1105⟩,⟨Z2050,Z5832,Z2050,Z2050⟩,⟨Z2857,Z7703,Z2857,Z2857⟩⟩,⟨⟨Z512,Z4330,Z512,Z512⟩,⟨(R Z1363 u28 28),(R Z5374 u26 26),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2239 u108 108),(R (R Z6278 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4678,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R (R Z6698 u44 44) u108 108),Z2489,Z2489⟩,Z3378⟩⟩,⟨⟨⟨Z87,Z3750,Z87,Z87⟩,⟨(R u84 Z947 84),Z4895,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1922 u69 69),Z5755,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u100 Z2706 100),Z7301,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4190 u22 22) u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z5289 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2073 100),Z5866,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R (R Z7764 u28 28) u44 44) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z544,Z4526,Z544,Z544⟩,⟨Z1390,(R Z5392 u26 26),Z1390,Z1390⟩,⟨(R Z2342 u125 125),Z6378,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u71 Z745 71),(R (R Z4770 u22 22) u29 29),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1741 100),(R Z5533 u29 29),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2524 57),Z6791,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3433⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3789,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1008 84),(R (R Z5208 u22 22) u29 29),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1963,Z5776,Z1963,Z1963⟩,⟨Z2757,(R (R Z7457 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z422 65),(R Z4238 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),(R Z5310 u22 22),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),(R (R Z6014 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2930⟩,⟨⟨Z584,Z4567,Z584,Z584⟩,⟨Z1487,(R Z5412 u26 26),Z1487,Z1487⟩,⟨Z2403,Z6486,Z2403,Z2403⟩,(R u127 Z3255 127)⟩,⟨⟨(R u78 Z797 78),(R Z4794 u26 26),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1787 u36 36),(R Z5553 u29 29),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6926,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4849,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u100 Z1857 100),(R Z5584 u29 29),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2637,Z7080,Z2637,Z2637⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨Z1054,(R (R Z5233 u22 22) u29 29),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z5807,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,(R (R Z7627 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z482,(R Z4287 u26 26),Z482,Z482⟩,⟨Z1316,(R (R Z5337 u26 26) u29 29),Z1316,Z1316⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z679 78),Z4634,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5467,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u127 Z2446 127),Z6634,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,Z4873,Z910,Z910⟩,⟨Z1899,Z5736,Z1899,Z1899⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7255 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z335 7),Z4005,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R Z5274 u22 22),Z1118,Z1118⟩,⟨(R u100 Z2057 100),Z5839,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u127 Z2862 127),(R Z7739 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z522,Z4346,Z522,Z522⟩,⟨Z1368,(R Z5378 u26 26),Z1368,Z1368⟩,⟨Z2306,(R Z6310 u28 28),Z2306,Z2306⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z714 7),Z4686,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5490,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u108 108),(R Z6738 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R Z5193 u22 22) u26 26),Z958,Z958⟩,⟨Z1928,Z5759,Z1928,Z1928⟩,⟨(R u84 Z2710 84),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4213 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R Z5294 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2080,Z5962,Z2080,Z2080⟩,⟨Z2905,(R (R Z7778 u44 44) u108 108),Z2905,Z2905⟩⟩,⟨⟨Z548,Z4535,Z548,Z548⟩,⟨(R u84 Z1422 84),(R Z5397 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2377 126),Z6394,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z751 71),(R Z4776 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1749 100),(R Z5539 u29 29),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2541 121),(R Z6847 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5214 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1973,Z5781,Z1973,Z1973⟩,⟨(R Z2766 u125 125),Z7482,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4243 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),(R Z5318 u26 26),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z596 u108 108),Z4578,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5421 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2425 u63 63),Z6514,(R Z2425 u63 63),(R Z2425 u63 63)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z811,Z4803,Z811,Z811⟩,⟨Z1791,(R Z5557 u29 29),Z1791,Z1791⟩,⟨Z2592,Z6980,Z2592,Z2592⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4811,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1797 100),(R Z5569 u29 29),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2610,(R Z7000 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3828,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z1017 84),(R Z5219 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),Z5790,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2800 126),(R (R Z7535 u44 44) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4259 u26 26) u29 29),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1250 57),(R Z5323 u26 26),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6086 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z621 u14 14),Z4602,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1559 32),(R Z5428 u29 29),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2431,(R Z6542 u28 28),Z2431,Z2431⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4857,Z897,Z897⟩,⟨(R u100 Z1867 100),Z5715,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2661,Z7191,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,(R Z5262 u22 22),Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z5814,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2837,(R Z7650 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z490,(R Z4297 u26 26),Z490,Z490⟩,⟨Z1338,(R Z5366 u26 26),Z1338,Z1338⟩,⟨(R Z2213 u44 44),Z6214,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u78 Z689 78),Z4654,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1663 1),Z5473,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6658 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z4884,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,Z5743,Z1908,Z1908⟩,⟨(R u84 Z2699 84),(R (R Z7279 u44 44) u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4026,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),(R Z5281 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2064,Z5850,Z2064,Z2064⟩,⟨(R u127 Z2869 127),(R Z7751 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z531,(R Z4386 u29 29),Z531,Z531⟩,⟨Z1377,(R Z5384 u26 26),Z1377,Z1377⟩,⟨(R (R Z2320 u46 46) u61 61),Z6350,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4702,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5499,Z1729,Z1729⟩,⟨(R Z2506 u108 108),(R Z6754 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1000 84),(R (R Z5200 u22 22) u26 26),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5768,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7413 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4222 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5300 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),Z5986,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2921,(R (R Z7828 u44 44) u108 108),Z2921,Z2921⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4546,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1434 84),(R Z5403 u26 26),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2388 126),Z6430,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u32 Z775 32),(R (R Z4785 u26 26) u29 29),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u100 Z1754 100),(R Z5545 u29 29),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2550 121),(R (R Z6879 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4818 u29 29),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1845 100),(R Z5574 u29 29),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2619,(R Z7043 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3833,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u84 Z1021 84),(R (R Z5226 u22 22) u29 29),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1990 7),Z5794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4274 u26 26),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),(R (R Z5330 u26 26) u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6118,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u78 Z631 78),Z4610,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u127 Z1592 127),Z5456,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2437 127),(R Z6558 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z4862,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,Z5722,Z1871,Z1871⟩,⟨Z2665,(R (R Z7211 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3895,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1074 u69 69),(R Z5266 u22 22),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨Z2854,(R Z7692 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z499,(R Z4303 u26 26),Z499,Z499⟩,⟨Z1355,(R Z5370 u26 26),Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z6230,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4666,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1692 65),Z5477,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6686,Z2482,Z2482⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z4891,Z943,Z943⟩,⟨(R Z1919 u69 69),Z5748,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2703,(R (R Z7288 u44 44) u108 108),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z362 71),Z4038,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5286 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,Z5858,Z2070,Z2070⟩,⟨Z2885,(R Z7757 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z540,(R Z4407 u29 29),Z540,Z540⟩,⟨Z1386,(R Z5388 u26 26),Z1386,Z1386⟩,⟨Z2334,Z6366,Z2334,Z2334⟩,(R Z3118 u108 108)⟩,⟨⟨(R u71 Z739 71),Z4714,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u36 36),Z5504,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2515 57),Z6782,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3427⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3782,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),(R (R Z5204 u22 22) u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨(R Z2745 u61 61),Z7443,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4231 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1191 32),(R Z5305 u22 22),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2112 121),Z6002,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2927,(R (R Z7844 u44 44) u108 108),Z2927,Z2927⟩⟩,⟨⟨Z575,Z4562,Z575,Z575⟩,⟨(R Z1443 u96 96),(R Z5408 u26 26),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6446,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u78 Z788 78),(R Z4791 u26 26),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1763,(R Z5549 u29 29),Z1763,Z1763⟩,⟨Z2563,(R (R Z6913 u44 44) u108 108),Z2563,Z2563⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R Z4822 u29 29),Z864,Z864⟩,⟨(R u100 Z1851 100),(R Z5579 u29 29),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2632,Z7071,Z2632,Z2632⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R Z1046 u22 22),(R (R Z5230 u22 22) u29 29),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1997 7),Z5803,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R (R Z7614 u44 44) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4283 u26 26),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1277 121),(R (R Z5334 u26 26) u29 29),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u108 108),Z6146,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u121 Z2963 121)⟩,⟨⟨Z641,Z4627,Z641,Z641⟩,⟨(R u127 Z1598 127),Z5464,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2441 127),(R (R Z6586 u44 44) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4866,Z907,Z907⟩,⟨Z1894,Z5732,Z1894,Z1894⟩,⟨Z2671,(R Z7228 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),(R Z3986 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R Z5271 u22 22),Z1108,Z1108⟩,⟨(R Z2052 u36 36),Z5833,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2858,Z7716,Z2858,Z2858⟩⟩,⟨⟨Z514,Z4334,Z514,Z514⟩,⟨(R Z1364 u28 28),(R Z5375 u26 26),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2240 u108 108),Z6286,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u121 Z3048 121)⟩,⟨⟨Z705,Z4679,Z705,Z705⟩,⟨(R u65 Z1700 65),Z5484,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2490,Z6702,Z2490,Z2490⟩,Z3380⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨(R u84 Z948 84),Z4896,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1923 u69 69),Z5756,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u84 Z2707 84),Z7337,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4191 u22 22) u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5290 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2074 100),Z5869,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z545,Z4529,Z545,Z545⟩,⟨Z1391,(R Z5393 u26 26),Z1391,Z1391⟩,⟨(R Z2344 u125 125),Z6382,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u71 Z746 71),(R Z4773 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5536 u29 29),Z1743,Z1743⟩,⟨(R u57 Z2525 57),(R (R Z6814 u44 44) u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3434⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3799,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1009 84),(R Z5211 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1966,Z5777,Z1966,Z1966⟩,⟨Z2758,(R (R Z7464 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z424 65),(R Z4239 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R (R Z5313 u26 26) u29 29),Z1212,Z1212⟩,⟨(R u121 Z2121 121),Z6018,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z593,Z4570,Z593,Z593⟩,⟨Z1490,(R Z5413 u26 26),Z1490,Z1490⟩,⟨Z2405,(R Z6494 u28 28),Z2405,Z2405⟩,(R u127 Z3256 127)⟩,⟨⟨(R u78 Z799 78),(R Z4795 u26 26),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1788 u36 36),(R Z5554 u29 29),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2584 u58 58),Z6929,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),Z4853,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1860 100),Z5708,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2646,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z293 78),Z3861,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1056,(R Z5258 u22 22),Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z5808,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,(R (R Z7628 u44 44) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u78 Z483 78),(R Z4290 u26 26),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1317,(R (R Z5338 u26 26) u29 29),Z1317,Z1317⟩,⟨Z2204,Z6174,Z2204,Z2204⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u78 Z680 78),Z4635,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1614 32),Z5468,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2449,(R (R Z6638 u44 44) u108 108),Z2449,Z2449⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z4874,Z915,Z915⟩,⟨Z1900,Z5738,Z1900,Z1900⟩,⟨Z2693,(R Z7256 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z337 7),Z4010,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R Z5275 u22 22),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2058,Z5840,Z2058,Z2058⟩,⟨Z2863,(R Z7741 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z523,Z4350,Z523,Z523⟩,⟨Z1369,(R Z5379 u26 26),Z1369,Z1369⟩,⟨Z2310,Z6330,Z2310,Z2310⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z716 7),Z4694,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5491,Z1706,Z1706⟩,⟨(R Z2502 u108 108),Z6743,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3760,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R (R (R Z5194 u22 22) u26 26) u29 29),Z969,Z969⟩,⟨Z1931,Z5761,Z1931,Z1931⟩,⟨(R u100 (R u84 Z2711 84) 100),(R (R Z7366 u44 44) u108 108),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4214 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5295 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨Z2907,(R (R Z7783 u44 44) u108 108),Z2907,Z2907⟩⟩,⟨⟨Z551,Z4537,Z551,Z551⟩,⟨Z1423,(R Z5398 u26 26),Z1423,Z1423⟩,⟨(R u126 Z2380 126),Z6398,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u126 Z3204 126)⟩,⟨⟨Z754,(R Z4778 u22 22),Z754,Z754⟩,⟨(R u100 Z1750 100),(R Z5540 u29 29),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2542 121),(R (R Z6852 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5215 u22 22),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1974,Z5783,Z1974,Z1974⟩,⟨(R Z2767 u125 125),(R (R Z7483 u44 44) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z436,(R Z4246 u22 22),Z436,Z436⟩,⟨Z1224,(R Z5319 u26 26),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z6050,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z597 u108 108),Z4579,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5422 u29 29),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2427 u63 63),(R (R Z6518 u44 44) u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u1 Z814 1),Z4804,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1792 100),(R Z5563 u29 29),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2596,(R Z6982 u28 28),Z2596,Z2596⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4815 u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1799 100),(R Z5570 u29 29),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2611,(R (R Z7032 u44 44) u108 108),Z2611,Z2611⟩⟩,⟨⟨(R Z269 u14 14),Z3829,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1018 84),(R Z5220 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1984 7),Z5791,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2803 126),(R (R Z7548 u44 44) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z469,(R Z4269 u26 26),Z469,Z469⟩,⟨(R u57 Z1251 57),(R Z5324 u26 26),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6094,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u78 Z626 78),Z4603,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5429 u29 29),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2432,(R Z6546 u28 28),Z2432,Z2432⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,Z4859,Z899,Z899⟩,⟨(R (R u100 Z1868 100) u108 108),Z5719,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2662,(R Z7192 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u69 69),(R Z5263 u22 22),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2022 71),Z5817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2838,(R (R Z7674 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨Z493,(R Z4298 u26 26),Z493,Z493⟩,⟨(R Z1339 u94 94),(R Z5367 u26 26),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2226,(R (R Z6218 u44 44) u108 108),Z2226,Z2226⟩,(R u57 Z3022 57)⟩,⟨⟨(R u78 Z693 78),Z4655,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1666 1),Z5474,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6666,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z4887,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1909,Z5744,Z1909,Z1909⟩,⟨(R u100 Z2700 100),Z7281,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z343 7),Z4030,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5282 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2067 100),Z5854,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2874,(R Z7752 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z532,(R Z4399 u29 29),Z532,Z532⟩,⟨Z1379,(R Z5385 u26 26),Z1379,Z1379⟩,⟨(R Z2321 u61 61),Z6354,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4703,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1731,Z5500,Z1731,Z1731⟩,⟨Z2507,Z6759,Z2507,Z2507⟩,Z3417⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨(R u84 Z1001 84),(R (R Z5201 u22 22) u26 26),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5769,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7419 u44 44) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4223 u22 22),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),(R Z5301 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5990 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2924,Z7835,Z2924,Z2924⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4553,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R Z5404 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6434 u44 44) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u32 Z777 32),(R Z4788 u26 26),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1756,(R Z5546 u29 29),Z1756,Z1756⟩,⟨(R u121 Z2551 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4819 u29 29),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1847 100),(R Z5575 u29 29),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2620,Z7048,Z2620,Z2620⟩⟩,⟨⟨Z285,Z3835,Z285,Z285⟩,⟨(R u84 Z1022 84),(R (R Z5227 u22 22) u29 29),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2812 126),(R Z7595 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,(R Z4275 u26 26),Z476,Z476⟩,⟨(R u121 Z1271 121),(R (R Z5331 u26 26) u29 29),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z6122,Z2171,Z2171⟩,(R u121 Z2957 121)⟩,⟨⟨(R u78 Z632 78),Z4614,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u127 Z1594 127),Z5458,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2438,(R Z6562 u28 28),Z2438,Z2438⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z4863,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,Z5723,Z1879,Z1879⟩,⟨Z2666,Z7213,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z329 71),(R Z3911 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1075 u69 69),(R Z5268 u22 22),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2038,Z5829,Z2038,Z2038⟩,⟨Z2855,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z500,(R Z4306 u26 26),Z500,Z500⟩,⟨Z1358,(R Z5371 u26 26),Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z6238,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4674,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1694 65),Z5478,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R (R Z6690 u44 44) u108 108),Z2484,Z2484⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z4892,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1920 u69 69),Z5750,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u100 Z2704 100),(R (R Z7289 u44 44) u108 108),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5287 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z5860,Z2071,Z2071⟩,⟨Z2888,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z541,(R Z4410 u29 29),Z541,Z541⟩,⟨Z1388,(R Z5390 u26 26),Z1388,Z1388⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,Z3119⟩,⟨⟨(R u71 Z740 71),Z4722,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1739 100),Z5506,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2516 57),(R Z6783 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3428⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3783,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1005 84),(R (R Z5205 u22 22) u26 26),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1957,Z5774,Z1957,Z1957⟩,⟨Z2748,(R Z7446 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z418 65),(R Z4234 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1202 32),(R Z5307 u22 22),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2115 121),Z6006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2928,(R (R Z7849 u44 44) u108 108),Z2928,Z2928⟩⟩,⟨⟨Z578,Z4565,Z578,Z578⟩,⟨Z1484,(R Z5409 u26 26),Z1484,Z1484⟩,⟨Z2401,(R Z6454 u28 28),Z2401,Z2401⟩,(R u127 Z3247 127)⟩,⟨⟨Z791,(R Z4792 u26 26),Z791,Z791⟩,⟨Z1765,(R Z5551 u29 29),Z1765,Z1765⟩,⟨Z2576,Z6920,Z2576,Z2576⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4823 u29 29),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u100 Z1854 100),(R Z5581 u29 29),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2634,(R Z7072 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z290 78),Z3858,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1051,(R (R Z5231 u22 22) u29 29),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z5804,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),Z7616,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z480,(R Z4285 u26 26),Z480,Z480⟩,⟨(R u121 Z1279 121),(R (R Z5335 u26 26) u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z6150,Z2187,Z2187⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z644,Z4630,Z644,Z644⟩,⟨(R Z1600 u96 96),Z5465,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2443 127),Z6594,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4870,Z908,Z908⟩,⟨Z1897,Z5734,Z1897,Z1897⟩,⟨Z2677,(R (R Z7244 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3990,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1109,(R Z5272 u22 22),Z1109,Z1109⟩,⟨(R Z2053 u36 36),Z5835,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2859 127),(R (R Z7728 u44 44) u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z515,Z4338,Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5376 u26 26),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2241,Z6294,Z2241,Z2241⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z707 7),Z4682,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5485,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2495,Z6710,Z2495,Z2495⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),Z4899,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,Z5757,Z1924,Z1924⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7341,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4197 u22 22) u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5292 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2075 100),Z5954,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7767 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z546,Z4530,Z546,Z546⟩,⟨Z1392,(R Z5394 u26 26),Z1392,Z1392⟩,⟨(R Z2345 u125 125),(R (R Z6386 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z748 71),(R Z4774 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R Z5537 u29 29),Z1744,Z1744⟩,⟨(R u121 Z2535 121),(R (R Z6835 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3801,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1010 84),(R Z5212 u22 22),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1971,Z5779,Z1971,Z1971⟩,⟨Z2761,(R (R Z7470 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z427 65),(R Z4241 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),(R Z5316 u26 26),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2123 121),Z6022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z594 u108 108),Z4571,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5415 u26 26),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2406,Z6506,Z2406,Z2406⟩,(R u127 Z3257 127)⟩,⟨⟨Z802,(R Z4796 u26 26),Z802,Z802⟩,⟨(R Z1789 u36 36),(R Z5555 u29 29),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6944,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),Z4854,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1863 100),Z5712,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2649,(R (R Z7141 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z296 u69 69),Z3862,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1058,(R Z5259 u22 22),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z5809,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2829,(R (R Z7629 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u78 Z484 78),(R Z4291 u26 26),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1328,(R Z5363 u26 26),Z1328,Z1328⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u78 Z683 78),Z4638,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5469,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2454,Z6642,Z2454,Z2454⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z4878,Z917,Z917⟩,⟨Z1902,Z5739,Z1902,Z1902⟩,⟨(R u100 Z2695 100),(R (R Z7261 u44 44) u108 108),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z338 7),Z4014,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),(R Z5277 u22 22),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2059,Z5841,Z2059,Z2059⟩,⟨(R u127 Z2865 127),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z525,Z4354,Z525,Z525⟩,⟨Z1372,(R Z5380 u26 26),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6334 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z719 7),Z4695,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R Z2503 u108 108),(R (R Z6744 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3761,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5197 u22 22) u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,Z5763,Z1937,Z1937⟩,⟨(R u100 (R u84 Z2712 84) 100),(R (R Z7384 u44 44) u108 108),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z386,(R Z4215 u22 22),Z386,Z386⟩,⟨(R u71 Z1167 71),(R Z5296 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5970,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,(R (R Z7792 u44 44) u108 108),Z2914,Z2914⟩⟩,⟨⟨Z557,Z4539,Z557,Z557⟩,⟨Z1424,(R Z5399 u26 26),Z1424,Z1424⟩,⟨(R u126 Z2382 126),Z6418,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u126 Z3205 126)⟩,⟨⟨Z758,(R Z4779 u22 22),Z758,Z758⟩,⟨(R u100 Z1751 100),(R Z5542 u29 29),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2544 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5216 u22 22),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1975,Z5784,Z1975,Z1975⟩,⟨(R Z2769 u125 125),(R (R Z7484 u44 44) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z440,(R Z4254 u26 26),Z440,Z440⟩,⟨(R u84 Z1227 84),(R Z5320 u26 26),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2131,Z6058,Z2131,Z2131⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z598 u108 108),Z4582,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1499 u125 125),(R Z5425 u29 29),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2428,Z6526,Z2428,Z2428⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u1 Z817 1),Z4807,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1793 100),(R Z5564 u29 29),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2605,(R Z6994 u28 28),Z2605,Z2605⟩,Z3525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36632 ok36632)
