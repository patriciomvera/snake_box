import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s21470 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150548914451132366872) (lf 155653) (lf 155653)) (node (lf 1008894837687255184) (lf 1117015865373425760) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1777873) (lf 8191327237512327004198) (lf 1777873) (lf 1777873)) (lf 140203773452495)) (node (node (lf 81000833945388945089052676) (lf 1053941280125911080) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653541) (lf 81373255860236) (lf 11879653541) (lf 11879653541)) (lf 132506252353741) (lf 3522841)) (node (node (lf 46731190542357) (lf 8265096202707324796972) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961228892078224) (lf 7231916387398939181068) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 119311441764505) (lf 3449251)) (node (node (lf 7969714099905612644488) (lf 8486511179185817124916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551866527) (lf 8781505945485701529622) (lf 140200551866527) (lf 140200551866527)) (lf 15772459235) (lf 1008922874092453972))) (node (node (node (lf 1335435) (lf 8412471988117571960860) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 139653681872972) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 7969876242132420296752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507124760752)) (node (node (lf 1302673) (lf 119859251052584) (lf 1302673) (lf 1302673)) (node (lf 8633913990596238000266) (lf 118761215164496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14698569875) (lf 3522881)) (node (node (lf 117110136348821) (lf 981884786404933684) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 7969687075554907602964) (lf 1499191) (lf 1499191)) (lf 9150593986187843240088) (lf 1116976279800709144)) (node (node (lf 1286173) (lf 918836590779400246) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8781370839695903424538) (lf 15235326147) (lf 15235326147)) (lf 125909249589412) (lf 9150287705672744402968))) (node (node (node (lf 13221601413) (lf 837769596718465052) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 9150666041026793046100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 8191291221909447508030) (lf 5436465223) (lf 5436465223)) (lf 16577650871)) (node (node (lf 5435957261) (lf 8486466136592473571368) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 8191029983444245594120) (lf 792728653582860428) (lf 792728653582860428)) (lf 1761367) (lf 3473749)) (node (node (lf 100615985504407) (lf 139650460450868) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421737) (lf 8191291198819703324692) (lf 3691421737) (lf 3691421737)) (lf 123710025162959) (lf 1080956278606266408)) (node (node (lf 4228128799) (lf 9150548930943806783542) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 7674593220167616217120) (lf 15369543875) (lf 15369543875)) (lf 1974503) (lf 6715425574329711493144))) (node (node (node (lf 10268778629) (lf 1144050655263916060) (lf 10268778629) (lf 10268778629)) (node (lf 1384489) (lf 9150612004428334268512) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 8781623065464292442182) (lf 16040845519) (lf 16040845519)) (lf 3449251)) (node (node (lf 1204243) (lf 7527082324569524437036) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 8191327221019652587528) (lf 16040452263) (lf 16040452263)) (lf 9076798002144061472918) (lf 3457381)) (node (node (lf 1677893641) (lf 9150539922645040398388) (lf 1677893641) (lf 1677893641)) (node (lf 12550758555) (lf 7674593214670058078230) (lf 12550758555) (lf 12550758555)) (lf 53332689952801) (lf 128654940471307)) (node (node (lf 14966841503) (lf 119860996030548) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 7674737335355692335136) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407411765419) (lf 8264961083723387158552)))) (node (node (node (node (lf 548875) (lf 9150593950447406153752) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 139653279072356) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 7305793452179133595690) (lf 1663051) (lf 1663051)) (lf 8855513644349823500462)) (node (node (lf 112711552835717) (lf 837769597523771432) (lf 112711552835717) (lf 112711552835717)) (node (lf 1342097980609806346) (lf 114358605185036) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 15101206673) (lf 3473693)) (node (node (lf 86321931657363) (lf 9150548925446248644652) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550856883) (lf 8781541968785162420236) (lf 12550856883) (lf 12550856883)) (lf 14564384921) (lf 3187075)) (node (node (lf 972865490711117960) (lf 1144037462734798900) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1144019321196232862) (lf 7969930271034297679894) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15504007363) (lf 1117010364661170262))) (node (node (node (lf 1597603) (lf 6641602571436743295004) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 8412679184486756958292) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 8191246178216592326704) (lf 44535388872717) (lf 44535388872717)) (lf 1859795)) (node (node (lf 1433739) (lf 1116994973444538408) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 5534689829625983565832) (lf 26941055131661) (lf 26941055131661)) (lf 186922882998340) (lf 3260741)) (node (node (lf 7822230220957885309074) (lf 8855256909476329340980) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642841239) (lf 7969714097152671875092) (lf 105015642841239) (lf 105015642841239)) (lf 122060489244874) (lf 810740300963545128)) (node (node (lf 18143888187405) (lf 1026922981836488758) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 7305703371390492999706) (lf 14161633475) (lf 14161633475)) (lf 196819494158374) (lf 7527028270378879615000))) (node (node (node (lf 7231862348606289805445) (lf 1008908581582143516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218610196643) (lf 9150593984532266614870) (lf 96218610196643) (lf 96218610196643)) (node (lf 6375989319) (lf 8781650082664010203198) (lf 6375989319) (lf 6375989319)) (lf 140204310388959)) (node (node (lf 5436088337) (lf 1117012565630582824) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 7969714090555602108424) (lf 3154468903) (lf 3154468903)) (lf 52232641372183) (lf 3408215)) (node (node (lf 6715326495144419672198) (lf 8412634130898297126964) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 991287) (lf 7010456384819777716246) (lf 991287) (lf 991287)) (lf 140202833862815) (lf 810742500255236140)) (node (node (lf 4228112407) (lf 9150593966940080570422) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 7674638256163890004000) (lf 14295867589) (lf 14295867589)) (lf 1974501) (lf 7896017195049270280216))) (node (node (node (lf 11342585993) (lf 8264916056523206393896) (lf 11342585993) (lf 11342585993)) (node (lf 3288670247) (lf 9150666047623862812768) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418129) (lf 8191327260602071187536) (lf 62127843418129) (lf 62127843418129)) (lf 3227913)) (node (node (lf 10403094675) (lf 1053941280394346540) (lf 10403094675) (lf 10403094675)) (node (lf 3288703017) (lf 7231799293808627335180) (lf 3288703017) (lf 3288703017)) (lf 66526426882133) (lf 3408231)) (node (node (lf 5972893705) (lf 8412679166894570913844) (lf 5972893705) (lf 5972893705)) (node (lf 1532085) (lf 8781415873493153955862) (lf 1532085) (lf 1532085)) (lf 1585320401054597152) (lf 139650057429044)) (node (node (lf 6509830173) (lf 1080980471284629588) (lf 6509830173) (lf 6509830173)) (node (lf 15503843527) (lf 8781623044573571514400) (lf 15503843527) (lf 15503843527)) (lf 129207784521898) (lf 119859250921496)))) (node (node (node (node (lf 1106053) (lf 139653681446936) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1117024661466447984) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 8781623050071129653290) (lf 120410282221763) (lf 120410282221763)) (lf 1974385)) (node (node (lf 7527046280383705464964) (lf 8486322021404397453352) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 118757188632596) (lf 129204227498147) (lf 129204227498147)) (lf 14430150867) (lf 3162411)) (node (node (lf 117110136283283) (lf 1117021361992040492) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 6493929535256949604372) (lf 1482805) (lf 1482805)) (lf 123709622493337) (lf 756688309341978648)) (node (node (lf 120407060603027) (lf 1144039661758087220) (lf 120407060603027) (lf 120407060603027)) (node (lf 401441) (lf 8781650060673777647638) (lf 401441) (lf 401441)) (lf 8634112179769926238370) (lf 136355146424440))) (node (node (node (lf 4630585349) (lf 6715425576528734748700) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 1117012568583372884) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724033677) (lf 8781623053369664536624) (lf 114912724033677) (lf 114912724033677)) (lf 17114800375)) (node (node (lf 1695879) (lf 1144026466813050920) (lf 1695879) (lf 1695879)) (node (lf 1351106279510409228) (lf 7674512142180183867400) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 119311307530389) (lf 3260743)) (node (node (lf 1237015) (lf 954865387664212020) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7969786154746709934100) (lf 135801968320663) (lf 135801968320663)) (lf 999919527894007962) (lf 918826688060915723)) (node (node (lf 88521223397525) (lf 1053954475205165110) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021443) (lf 7674728324857902694426) (lf 55531042021443) (lf 55531042021443)) (lf 16040911015) (lf 8412471985918548705304))) (node (node (node (lf 581639) (lf 1053958871506911260) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 1117021364810612822) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448519) (lf 8781587035567761784900) (lf 14027448519) (lf 14027448519)) (lf 140204243271902)) (node (node (lf 11879456909) (lf 9150611973642008690728) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 7969741112153366380552) (lf 11879702699) (lf 11879702699)) (lf 122610110881943) (lf 3440993)) (node (node (lf 7896026205551422750854) (lf 1144026467618357300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 991285) (lf 6493974572352735019030) (lf 991285) (lf 991285)) (lf 140202699579599) (lf 102266662117428)) (node (node (lf 10805829783) (lf 9150666024534118629430) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 7305766425083811184672) (lf 14295801989) (lf 14295801989)) (lf 1876137) (lf 1053941279052169240))) (node (node (node (lf 221195) (lf 6715425583125804515368) (lf 221195) (lf 221195)) (node (lf 2751766537) (lf 9150666049822886068324) (lf 2751766537) (lf 2751766537)) (lf 14027448525) (lf 3244303)) (node (node (lf 12013723795) (lf 9150404810258172526636) (lf 12013723795) (lf 12013723795)) (node (lf 7583703057) (lf 7969687071156861091852) (lf 7583703057) (lf 7583703057)) (lf 66526426882073) (lf 3441009)) (node (node (lf 119307280507029) (lf 1008926175378800692) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482909) (lf 7674638250666331865110) (lf 1482909) (lf 1482909)) (lf 123709622460577) (lf 1116992772206690358)) (node (node (lf 123705863954585) (lf 1008923976758198358) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630405) (lf 7969759141945038684196) (lf 1630405) (lf 1630405)) (lf 140203907735787) (lf 1144026465739309080)))) (node (node (node (node (lf 1597573) (lf 6715371533333206204444) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 8486511192379956658252) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 7969849220534656024624) (lf 129207314768067) (lf 129207314768067)) (lf 202317723467824)) (node (node (lf 253969) (lf 1144014372184965160) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 96768029491236) (lf 129205167022243) (lf 129205167022243)) (lf 14698602707) (lf 3522869)) (node (node (lf 99516071190661) (lf 837769598329077812) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170901) (lf 7674521155976508391444) (lf 12148170901) (lf 12148170901)) (lf 16711950553) (lf 119856969113624)) (node (node (lf 6862900449933387776138) (lf 1117021362528911412) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 7305631313796454940698) (lf 5033730115) (lf 5033730115)) (lf 195719848296484) (lf 6346382606463792283672))) (node (node (node (lf 11074084997) (lf 8264952078723155656732) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 1144037464882282580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713499443340) (lf 7674737351848366751806) (lf 112713499443340) (lf 112713499443340)) (lf 17114783959)) (node (node (lf 7600842271574581133446) (lf 8855392010868080934952) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 7010438362724686807048) (lf 95119232770189) (lf 95119232770189)) (lf 118761551708308) (lf 3178833)) (node (node (lf 84023517546404981246148614) (lf 1026922981702271028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107986125593821334) (lf 7305793440084505690132) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025195735) (lf 1008898684568207400)) (node (node (lf 10805813389) (lf 1053958873251741750) (lf 10805813389) (lf 10805813389)) (node (lf 11953940565910645915652) (lf 8781541976481743814682) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407143526567) (lf 1144006674529714200))) (node (node (node (lf 1630343) (lf 9150611967044938924060) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 128658163056740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972619) (lf 8781560015069509140550) (lf 14966972619) (lf 14966972619)) (lf 1148553160883421374)) (node (node (lf 11879587985) (lf 139653681578024) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 8191147077034557440008) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061571270) (lf 3539297)) (node (node (lf 48930482233367) (lf 8412670159695316156468) (lf 48930482233367) (lf 48930482233367)) (node (lf 991257) (lf 7674566193072293806102) (lf 991257) (lf 991257)) (lf 9371950412022486253726) (lf 1008905281906409524)) (node (node (lf 12819095707) (lf 1080976073238118476) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 7674728328156437577760) (lf 125907840311429) (lf 125907840311429)) (lf 2039977) (lf 837769596450029592))) (node (node (node (lf 1400971) (lf 7896017203845363302440) (lf 1400971) (lf 1400971)) (node (lf 11342766245) (lf 87970057289736) (lf 11342766245) (lf 11342766245)) (lf 16174948559) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 1116994973712973868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 7969714092754625363980) (lf 797232803100295312) (lf 797232803100295312)) (lf 66526963769369) (lf 3252619)) (node (node (lf 88520954912905) (lf 1080983769416859700) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309487) (lf 7305766419586253045782) (lf 105015911309487) (lf 105015911309487)) (lf 123709957996704) (lf 15704998027)) (node (node (lf 725166411895472272) (lf 136354073100408) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14027366537) (lf 8191147093527231856678) (lf 14027366537) (lf 14027366537)) (lf 140203907735727) (lf 1053958871238475800))))) (node (node (node (node (node (lf 286725) (lf 1144031963297529880) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 128658162794596) (lf 2886000675) (lf 2886000675)) (node (lf 1712265) (lf 7305703380186586021930) (lf 1712265) (lf 1712265)) (lf 140203773452463)) (node (node (lf 81000834017446539126980612) (lf 8855247895680004816936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11342749833) (lf 87970325725196) (lf 11342749833) (lf 11342749833)) (lf 123709085556881) (lf 3244315)) (node (node (lf 46732801155093) (lf 9150539918246993887276) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 7305703363693911605260) (lf 12282405043) (lf 12282405043)) (lf 15101272279) (lf 3473785)) (node (node (lf 972865490711134356) (lf 1053965470187388980) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200551833775) (lf 7305793441184017317910) (lf 140200551833775) (lf 140200551833775)) (lf 15369789635) (lf 1117009265149542484))) (node (node (node (lf 1597579) (lf 1053934682250739740) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 9150666036628746534988) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 8191237171017337569328) (lf 1679437) (lf 1679437)) (lf 2023651)) (node (node (lf 1433745) (lf 1008908582387449896) (lf 1433745) (lf 1433745)) (node (lf 8633913991695749628042) (lf 5460866824533992112136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8043744303020015894674) (lf 3547567)) (node (node (lf 117110136283269) (lf 8264961099116549947444) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309031) (lf 6125039689778361270292) (lf 4228309031) (lf 4228309031)) (lf 122610245066955) (lf 139648178380824)) (node (node (lf 18143888236565) (lf 954865387798429750) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7305676349792728727578) (lf 13624729795) (lf 13624729795)) (lf 61029808136231) (lf 6346436649659320827928))) (node (node (node (lf 11074183301) (lf 1053942378832248860) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 1144050659022012500) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6376005711) (lf 8781587032269226901566) (lf 6376005711) (lf 6376005711)) (lf 2039929)) (node (node (lf 2214731785) (lf 8855401018067335692328) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 8781325793804024987656) (lf 1433647) (lf 1433647)) (lf 52232775721031) (lf 3490133)) (node (node (lf 118209782161559) (lf 7896125296833490157620) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120623157) (lf 8781587009179482718228) (lf 8120623157) (lf 8120623157)) (lf 140202833862871) (lf 1080956277062172683)) (node (node (lf 2080595991) (lf 1117012566570106934) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 7969759139746015428640) (lf 117111747289283) (lf 117111747289283)) (lf 2040039) (lf 837768496938385432))) (node (node (node (lf 11342520453) (lf 6641602578033813061672) (lf 11342520453) (lf 11342520453)) (node (lf 26940786663461) (lf 9150621011627589025888) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 8781650087062056714310) (lf 1712209) (lf 1712209)) (lf 3482023)) (node (node (lf 1543675923) (lf 7822230229749414133804) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 6124985642184786214924) (lf 16040583343) (lf 16040583343)) (lf 9076798001593970114710) (lf 3506533)) (node (node (lf 5972893717) (lf 1144030865664933940) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 8191102048734865047574) (lf 105015911276699) (lf 105015911276699)) (lf 53332287299617) (lf 128654941184052)) (node (node (lf 1318945) (lf 1008922877246570580) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 8781541979780278698016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130857656139978) (lf 1053942378563813400)))) (node (node (node (node (lf 548883) (lf 1144037460855750680) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1117019163908309094) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 8781532978078582079530) (lf 113813212455107) (lf 113813212455107)) (lf 9372026984762365821102)) (node (node (lf 112711552966797) (lf 7822239234749645635624) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218878664867) (lf 118756651761676) (lf 96218878664867) (lf 96218878664867)) (lf 16174948497) (lf 3522845)) (node (node (lf 99516071190675) (lf 1117012565899018284) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388643) (lf 8781587004781436207116) (lf 12282388643) (lf 12282388643)) (lf 136903762043033) (lf 3219847)) (node (node (lf 1269787) (lf 1053967669210677300) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 8191291199919214952470) (lf 516145) (lf 516145)) (lf 15504007331) (lf 139652339130454))) (node (node (node (lf 7158066364012550996100) (lf 7822194192156302082076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 8855401042256591503444) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495237412451287052) (lf 8781541988576371720240) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763)) (node (node (lf 1695883) (lf 139650460352552) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 5682263782215928414216) (lf 24741897609229) (lf 24741897609229)) (lf 186922882998292) (lf 3162439)) (node (node (lf 7822230218758660702340) (lf 9150404814656219037748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 8191075026037589147668) (lf 100617327796375) (lf 100617327796375)) (lf 122060489244826) (lf 810740301231980584)) (node (node (lf 1279039888305635348) (lf 128655344189494) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 7969786158045244817434) (lf 15235375299) (lf 15235375299)) (lf 16040911075) (lf 7822176175558769311768))) (node (node (node (lf 73735) (lf 1026922980091658268) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 1144037465016500310) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449731143) (lf 7674737355146901635140) (lf 7449731143) (lf 7449731143)) (lf 140204310388927)) (node (node (lf 5436219409) (lf 139652607836200) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 7674584199774221926408) (lf 4228243499) (lf 4228243499)) (lf 1540282755513507862) (lf 3424599)) (node (node (lf 7895918115861830975622) (lf 8486421107193269551156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120623145) (lf 7231817313704694988822) (lf 8120623145) (lf 8120623145)) (lf 140202699612375) (lf 819754097288069172)) (node (node (lf 6375596055) (lf 1053967669344895030) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 7969786161343779700768) (lf 15369609413) (lf 15369609413)) (lf 16175112361) (lf 981883685014241304))) (node (node (node (lf 11342651529) (lf 8855211866882985787432) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663433) (lf 1144050659827318880) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192721) (lf 8781623070961850581072) (lf 62128917192721) (lf 62128917192721)) (lf 3244301)) (node (node (lf 12013707411) (lf 9150395803058917769260) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 6125012663782550487052) (lf 62125695672361) (lf 62125695672361)) (lf 48934106603545) (lf 3457383)) (node (node (lf 84628054144109948558278664) (lf 1053959972629168180) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1532077) (lf 7010555464011580047382) (lf 1532077) (lf 1532077)) (lf 123710025179345) (lf 102266796335158)) (node (node (lf 6509830169) (lf 1117009268303659092) (lf 6509830169) (lf 6509830169)) (node (lf 15503909063) (lf 8781650066171335786528) (lf 15503909063) (lf 15503909063)) (lf 1071985919098699946) (lf 1116994972370796568)))) (node (node (node (node (lf 1138821) (lf 1144050654995480600) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 139654621249656) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 7231979457584931782704) (lf 129206375243971) (lf 129206375243971)) (lf 62129856716849)) (node (node (lf 7527046286980976582794) (lf 1053942379637555240) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 91269531746326) (lf 129205167038635) (lf 129205167038635)) (lf 14698586323) (lf 3522861)) (node (node (lf 86321931657349) (lf 139653681610796) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557072917) (lf 7010438369321756573716) (lf 3557072917) (lf 3557072917)) (lf 16711885013) (lf 810731504870522904)) (node (node (lf 120409073885339) (lf 1053968768722321460) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926021586976) (lf 6125039693076896153626) (lf 175926021586976) (lf 175926021586976)) (lf 1876069) (lf 139654620831864))) (node (node (node (lf 4630683653) (lf 7527082315773431414812) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 8412724220483030745172) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362968260804) (lf 7305793463174249873470) (lf 114362968260804) (lf 114362968260804)) (lf 16712130775)) (node (node (lf 1433759) (lf 7896161319033439420456) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 7969660047360073564168) (lf 97318390292645) (lf 97318390292645)) (lf 117112149942421) (lf 3293511)) (node (node (lf 47832447000599) (lf 963872586918969396) (lf 47832447000599) (lf 47832447000599)) (node (lf 855784546461073558) (lf 7305766418486741418004) (lf 855784546461073558) (lf 855784546461073558)) (lf 1826911) (lf 954855489039663144)) (node (node (lf 86322065875085) (lf 9150503894947532996662) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 7674737332057157451802) (lf 55531042086981) (lf 55531042086981)) (lf 16577781927) (lf 1053934681982304280))) (node (node (node (lf 1122439) (lf 9150539909450900865052) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 9150666042126304673878) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 8191327254005001420868) (lf 14966989007) (lf 14966989007)) (lf 140204243271870)) (node (node (lf 14026940557) (lf 1144039660952780840) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 8191102041038283653128) (lf 11879702695) (lf 11879702695)) (lf 135804250415255) (lf 3473761)) (node (node (lf 1253401) (lf 7896161325630509187124) (lf 1253401) (lf 1253401)) (node (lf 8120606761) (lf 7010483406417541988374) (lf 8120606761) (lf 8120606761)) (lf 140202699579551) (lf 918833289358835764)) (node (node (lf 12819112095) (lf 1144050657008746550) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 7674701306558673305632) (lf 15369543813) (lf 15369543813)) (lf 2040049) (lf 8855247886883911794712))) (node (node (node (lf 352267) (lf 837768498012127272) (lf 352267) (lf 352267)) (node (lf 3288670217) (lf 1144050660095754340) (lf 3288670217) (lf 3288670217)) (lf 123709085573325) (lf 3260687)) (node (node (lf 14161207443) (lf 119859251085356) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 6125039685380314759180) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769429) (lf 3457393)) (node (node (lf 88520954929289) (lf 1026940573888315444) (lf 88520954929289) (lf 88520954929289)) (node (lf 1417373) (lf 7969786155846221561878) (lf 1417373) (lf 1417373)) (lf 123709958062288) (lf 1116992772475125814)) (node (node (lf 123705863938201) (lf 1117010367815286870) (lf 123705863938201) (lf 123705863938201)) (node (lf 1777863) (lf 7969786163542802956324) (lf 1777863) (lf 1777863)) (lf 132507192090799) (lf 7896161310237346398232)))) (node (node (node (node (lf 1204359) (lf 7527028272577902870556) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 9150593979034708475980) (lf 55528894275619) (lf 55528894275619)) (node (lf 8043708269824413548682) (lf 8191210149419573297200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194321)) (node (node (lf 81605370723245044590002182) (lf 918836589839876136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 130853293113386) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14430134467) (lf 3350935)) (node (node (lf 117108257235077) (lf 7527091336166825705524) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 7969669061156398088212) (lf 99517816152213) (lf 99517816152213)) (lf 15101272217) (lf 1026904287253135384)) (node (node (lf 8043492070650799079562) (lf 139653681676340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 7674566195271317061658) (lf 5033746499) (lf 5033746499)) (lf 15369789637) (lf 6641530511643681980440))) (node (node (node (lf 13221568645) (lf 8412526031313100505116) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 9150611997831264501844) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362968211596) (lf 8781541996272953114686) (lf 114362968211596) (lf 114362968211596)) (lf 17114783927)) (node (node (lf 1187857) (lf 9150539916047970631720) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 7305586267904576503816) (lf 97318390243469) (lf 97318390243469)) (lf 972894631594852500) (lf 3244369)) (node (node (lf 84023517546408279848181766) (lf 128655344173108) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220062870) (lf 7674737328758622568468) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025195727) (lf 1026913083077722152)) (node (node (lf 720662262378037388) (lf 9150539923744552026166) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565911115702276) (lf 7969930273233320935450) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 135805726941351) (lf 6641602569237720039448))) (node (node (node (lf 79790579942186610048679940) (lf 1117021360918298652) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 1117018066544164964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714443) (lf 7969930297422576746566) (lf 16040714443) (lf 16040714443)) (lf 3187075)) (node (node (lf 14027071633) (lf 9150666016837537234984) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 7674737322161552801800) (lf 12819226795) (lf 12819226795)) (lf 8191327264458147414166) (lf 3375461)) (node (node (lf 1677910025) (lf 8486457135990288580660) (lf 1677910025) (lf 1677910025)) (node (lf 8120508441) (lf 7969714098252183502870) (lf 8120508441) (lf 8120508441)) (lf 1843297) (lf 1026919680415924276)) (node (node (lf 14966579355) (lf 1117004870257147980) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 7969876233336327274528) (lf 125908377182341) (lf 125908377182341)) (lf 1117024664420122792) (lf 7527091320773662916632))) (node (node (node (lf 1663115) (lf 981883686087983144) (lf 1663115) (lf 1663115)) (node (lf 97318121824393) (lf 90169080578056) (lf 97318121824393) (lf 97318121824393)) (lf 15101206733) (lf 3227927)) (node (node (lf 1220629) (lf 8855355984270085161004) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 8781370831999322030092) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12691900407449987481624) (lf 3375481)) (node (node (lf 119307817394325) (lf 1117012566435889204) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911309471) (lf 7674701301061115166742) (lf 105015911309471) (lf 105015911309471)) (lf 1013431976446263456) (lf 136351925198968)) (node (node (lf 1008894837821505688) (lf 17047437498) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1777861) (lf 7674728331454972461094) (lf 1777861) (lf 1777861)) (lf 140203773485287) (lf 9150539907251877609496))))) (node (node (node (node (node (lf 548869) (lf 1117012564556840984) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1080989267377651812) (lf 11208532131) (lf 11208532131)) (node (lf 1777801) (lf 7969786166841337839658) (lf 1777801) (lf 1777801)) (lf 9372026984762366017742)) (node (node (lf 112709673787525) (lf 9150395800859894513704) (lf 112709673787525) (lf 112709673787525)) (node (lf 792726454291169416) (lf 90169349013516) (lf 792726454291169416) (lf 792726454291169416)) (lf 132505178579089) (lf 3391773)) (node (node (lf 46732801187861) (lf 1144030865128063020) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 7969786150348663422988) (lf 12148170915) (lf 12148170915)) (lf 123709622509721) (lf 3506553)) (node (node (lf 972861642219094152) (lf 8855446060660679245876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833759) (lf 7674728322658879438870) (lf 140200551833759) (lf 140200551833759)) (lf 15369789603) (lf 1008923973604081750))) (node (node (node (lf 1335443) (lf 8855193845887406506012) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 1144050658485141580) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388921925) (lf 8781532981377116962864) (lf 44535388921925) (lf 44535388921925)) (lf 2023635)) (node (node (lf 1695889) (lf 128655344074792) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 5682227753418909384712) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 3195205)) (node (node (lf 6641530511650192507012) (lf 8412535051706494795828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228309015) (lf 7305631310497920057364) (lf 4228309015) (lf 4228309015)) (lf 122610245066907) (lf 819740903148535836)) (node (node (lf 18143888236557) (lf 119859251167286) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 8191120065332397817882) (lf 14161600707) (lf 14161600707)) (lf 196819964190790) (lf 6641584554839210524696))) (node (node (node (lf 13221666949) (lf 9150404801462079504412) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8412724221582542372950) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 8191327250706466537534) (lf 7449747535) (lf 7449747535)) (lf 25233924184)) (node (node (lf 5435957257) (lf 9150548923247225389096) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 5903651732698609958920) (lf 3288719399) (lf 3288719399)) (lf 52232775720983) (lf 3539285)) (node (node (lf 100615985488019) (lf 981896881033019444) (lf 100615985488019) (lf 100615985488019)) (node (lf 450601) (lf 8781623037976501747732) (lf 450601) (lf 450601)) (lf 123710025162911) (lf 1116985075893731368)) (node (node (lf 4228112411) (lf 139652607950902) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 7231916398394055458848) (lf 125907840311491) (lf 125907840311491)) (lf 1892521) (lf 7527082313574408159256))) (node (node (node (lf 92919001391241) (lf 7527046293573482151976) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751782949) (lf 1117021365481701472) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192783) (lf 8191291228506517274698) (lf 62128917192783) (lf 62128917192783)) (lf 3383707)) (node (node (lf 1812127763) (lf 8264952087519248678956) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 7305577262904345001996) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 3539301)) (node (node (lf 2214797321) (lf 981902378591240244) (lf 2214797321) (lf 2214797321)) (node (lf 105015911211163) (lf 7674611229068567592982) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457315920) (lf 1116991672695062580)) (node (node (lf 2214830105) (lf 1035944475010842708) (lf 2214830105) (lf 2214830105)) (node (lf 14430036163) (lf 7969930276531855818784) (lf 14430036163) (lf 14430036163)) (lf 130857656139946) (lf 8855256894083166552088)))) (node (node (node (node (lf 548899) (lf 9150611964845915668504) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 136355146842232) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 8781541985277836836906) (lf 120410416455883) (lf 120410416455883)) (lf 9372026984762097385646)) (node (node (lf 6346382602072256233604) (lf 7896026211044618059816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 87970862596116) (lf 129204361732267) (lf 129204361732267)) (lf 132506252353681) (lf 3162407)) (node (node (lf 117108257235091) (lf 8412724198492798189612) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 8781623033578455236620) (lf 12282388627) (lf 12282388627)) (lf 15101272277) (lf 3416479)) (node (node (lf 1270031589404983306) (lf 8855464075059188760628) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 516129) (lf 8191327228716233981974) (lf 516129) (lf 516129)) (lf 15772442819) (lf 1117015862219309152))) (node (node (node (lf 872488965) (lf 8412490002516081475612) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 9150548947436481200212) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082885) (lf 7969930285327948841008) (lf 114912724082885) (lf 114912724082885)) (lf 1728691)) (node (node (lf 1302663) (lf 8412634124301227360296) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 5903624711100845686792) (lf 26941055082509) (lf 26941055082509)) (lf 186922681532436) (lf 3211591)) (node (node (lf 7822230220957683957892) (lf 1144014372990271540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 7010555462912068419604) (lf 105015642742935) (lf 105015642742935)) (lf 122060489179290) (lf 819747500218302504)) (node (node (lf 1279039888305635340) (lf 1116994974384062518) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8338874188302428700867) (lf 7305766421785276301338) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504007335) (lf 981877087944376344))) (node (node (node (lf 188423) (lf 1116994972639232028) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 9150611998930776129622) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449862223) (lf 8781541999571487998020) (lf 7449862223) (lf 7449862223)) (lf 140204310257855)) (node (node (lf 9731940489) (lf 8412724196293774934056) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 7969732104954111623176) (lf 7449468967) (lf 7449468967)) (lf 122610110882003) (lf 3277145)) (node (node (lf 7896026202252887867526) (lf 1053954475070947380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 434217) (lf 7305604289999667413014) (lf 434217) (lf 434217)) (lf 140202699612367) (lf 819754097556504628)) (node (node (lf 6375858207) (lf 9150611981338590085174) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 8191147090228696973344) (lf 13758931077) (lf 13758931077)) (lf 2040037) (lf 8264952076524132401176))) (node (node (node (lf 6198790635083801870468) (lf 9150359772062875484200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782921) (lf 1117021365750136932) (lf 2751782921) (lf 2751782921)) (node (lf 12396716465226540220432) (lf 8781650092559614853200) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162383)) (node (node (lf 14161191059) (lf 1144013272941756460) (lf 14161191059) (lf 14161191059)) (node (lf 7583703085) (lf 6272586616372495335436) (lf 7583703085) (lf 7583703085)) (lf 66526963769431) (lf 3285391)) (node (node (lf 88520954929301) (lf 9150548929844295155764) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532061) (lf 7231916392896497319958) (lf 1532061) (lf 1532061)) (lf 123710025179297) (lf 954863185621057590)) (node (node (lf 88521357631641) (lf 139652205330516) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486466157489704943750) (lf 7674593222366639472676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1957999) (lf 139650460221464)))) (node (node (node (node (lf 1204357) (lf 6346436651858344083484) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 9150539935839179931724) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 7305766433879904206896) (lf 129207314784459) (lf 129207314784459)) (lf 202317723713616)) (node (node (lf 7527046286980775231620) (lf 8855256902879259574312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361715875) (lf 96767761055776) (lf 129204361715875) (lf 129204361715875)) (lf 14295916739) (lf 3424565)) (node (node (lf 99516339658901) (lf 9150666019036560490540) (lf 99516339658901) (lf 99516339658901)) (node (lf 169328347742228) (lf 7231799298206673846292) (lf 169328347742228) (lf 169328347742228)) (lf 14564368537) (lf 810731505138958360)) (node (node (lf 120409073901723) (lf 8855473082258443518004) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 6493974574551758274586) (lf 1597507) (lf 1597507)) (lf 23891583044) (lf 139654620864632))) (node (node (node (lf 9463472261) (lf 7822230220953321111580) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 8855446078252865290324) (lf 125905692565637) (lf 125905692565637)) (node (lf 936861435992506508) (lf 8781532989073698357310) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712130743)) (node (node (lf 1695903) (lf 8265096200508301541416) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 5903633718300100444168) (lf 11879686315) (lf 11879686315)) (lf 119311307415701) (lf 3342663)) (node (node (lf 84022336846697872777953286) (lf 119859251150900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161190) (lf 7674701299961603538964) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690001999) (lf 963862688294420520)) (node (node (lf 10537361557) (lf 7896161326730020814902) (lf 10537361557) (lf 10537361557)) (node (lf 55531042021381) (lf 7969885237237047148570) (lf 55531042021381) (lf 55531042021381)) (lf 15503777959) (lf 8855193843688383250456))) (node (node (node (lf 1237127) (lf 9150548916650155622428) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 1144046261109653590) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 8781623064364780814404) (lf 16040730831) (lf 16040730831)) (lf 140204243140798)) (node (node (lf 10805715081) (lf 1080992564704575528) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 7674638242969750470664) (lf 12819243183) (lf 12819243183)) (lf 122609976631495) (lf 3490145)) (node (node (lf 1677910037) (lf 981901279079596084) (lf 1677910037) (lf 1677910037)) (node (lf 335897) (lf 7231844335302459260950) (lf 335897) (lf 335897)) (lf 8265145767599913156766) (lf 954862086377865268)) (node (node (lf 14966595743) (lf 954875283671515212) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 7969849211738563002400) (lf 125908377247941) (lf 125908377247941)) (lf 16712081577) (lf 9150395792063801491480))) (node (node (node (lf 1155211) (lf 7527082322370501181480) (lf 1155211) (lf 1155211)) (node (lf 97318121824421) (lf 139654621642872) (lf 97318121824421) (lf 97318121824421)) (lf 132505178595533) (lf 3195157)) (node (node (lf 12013756563) (lf 1026922981165400108) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 7305631306099873546252) (lf 97318390276241) (lf 97318390276241)) (lf 53332287332377) (lf 3482023)) (node (node (lf 119307817394327) (lf 1035947773143072820) (lf 119307817394327) (lf 119307817394327)) (node (lf 102266662387868) (lf 8191147084731138834454) (lf 102266662387868) (lf 102266662387868)) (lf 1013431976446263456) (lf 139650191646774)) (node (node (lf 123705863938193) (lf 125358956822628) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630345) (lf 7674638259462424887334) (lf 1630345) (lf 1630345)) (lf 140203907735783) (lf 8265096191712208519192)))) (node (node (node (node (lf 1597575) (lf 7822176177757792567324) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 9150611993433217990732) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634004080183119200394) (lf 7305793455477668479024) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194289)) (node (node (lf 1187979) (lf 954865386858905640) (lf 1187979) (lf 1187979)) (node (lf 8633859947400709554314) (lf 114361021104176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14430134419) (lf 3408193)) (node (node (lf 117110136316053) (lf 7822239241346715402292) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148056213) (lf 6125012668180596998164) (lf 12148056213) (lf 12148056213)) (lf 136904298930329) (lf 128653062135832)) (node (node (lf 8043618172539944263818) (lf 9150666023434607001652) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 7969714100451206758426) (lf 13624713411) (lf 13624713411)) (lf 15369789605) (lf 8412417942723020161048))) (node (node (node (lf 10000375941) (lf 1053941279320604700) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 9150621005030519259220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695823) (lf 7674755366246876266558) (lf 1695823) (lf 1695823)) (lf 16577781975)) (node (node (lf 1140957193) (lf 1144030864859627560) (lf 1140957193) (lf 1140957193)) (node (lf 11879686285) (lf 7674521149379438624776) (lf 11879686285) (lf 11879686285)) (lf 117112082825364) (lf 3342673)) (node (node (lf 84023517546408279781031942) (lf 1080966177230815284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 8781541973183208931348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 140202833862875) (lf 1026913083346157608)) (node (node (lf 2214846491) (lf 8265105215404137693238) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 8191327230915257237530) (lf 13758931139) (lf 13758931139)) (lf 9076870067985174806694) (lf 7822194189957278826520))) (node (node (node (lf 9739988966106397196292) (lf 139653681479708) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707362447494) (lf 136355147104376) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14966972615) (lf 8191291226307494019142) (lf 14966972615) (lf 14966972615)) (lf 3195139)) (node (node (lf 14027202705) (lf 1144050656069222440) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 8191246156226359771144) (lf 16040452267) (lf 16040452267)) (lf 9076798002144061571222) (lf 3391845)) (node (node (lf 5972893719) (lf 1053958873117524020) (lf 5972893719) (lf 5972893719)) (node (lf 12819325083) (lf 8191075027137100775446) (lf 12819325083) (lf 12819325083)) (lf 53332690018385) (lf 128654940471303)) (node (node (lf 12819095703) (lf 139651668459596) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 8191237162221244547104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411962059) (lf 7896026202248525037592))) (node (node (node (lf 1155085) (lf 8264952085320225423400) (lf 1155085) (lf 1155085)) (node (lf 11879653543) (lf 96766150443016) (lf 11879653543) (lf 11879653543)) (lf 16174948557) (lf 3277079)) (node (node (lf 46731190509587) (lf 9150503889449974857772) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080961229026328720) (lf 7969732107153134878732) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123709622509781) (lf 3408249)) (node (node (lf 119307817394313) (lf 139652607934516) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551866551) (lf 7969849206241004863510) (lf 140200551866551) (lf 140200551866551)) (lf 123709555343520) (lf 136351925231736)) (node (node (lf 1008894837821505680) (lf 1026943872825852000) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564237449) (lf 7674737338654227218470) (lf 14564237449) (lf 14564237449)) (lf 140203773485263) (lf 1144030863785885720))))) (node (node (node (node (node (lf 155659) (lf 8412724187497681911832) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 1117018064396681316) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 7305766430581369323562) (lf 972891882010476680) (lf 972891882010476680)) (lf 9372026984762366017710)) (node (node (lf 112711552868493) (lf 1144013272673321000) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 96766418878476) (lf 1400875) (lf 1400875)) (lf 16175079633) (lf 3440925)) (node (node (lf 83418980732527781374738436) (lf 8265105209906579554348) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 7305766414088694906892) (lf 12148170899) (lf 12148170899)) (lf 16711885015) (lf 3539321)) (node (node (lf 972865490711134344) (lf 9150593965840568942644) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 860289795624386718) (lf 7969885235038023893014) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772475619) (lf 1080981565829988363))) (node (node (node (lf 1597587) (lf 9150341751067296202780) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 8265105231896812109908) (lf 99517145063587) (lf 99517145063587)) (node (lf 42336231399437) (lf 7969885249331675054128) (lf 42336231399437) (lf 42336231399437)) (lf 2023603)) (node (node (lf 1302667) (lf 1080966176425508904) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 5903588682303826657288) (lf 26941055131685) (lf 26941055131685)) (lf 48933972254741) (lf 3227973)) (node (node (lf 7822122132367603810436) (lf 1053942380442861620) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691307031) (lf 7674566191972782178324) (lf 3691307031) (lf 3691307031)) (lf 122610245001371) (lf 774711504212951080)) (node (node (lf 15944730714125) (lf 1008908583326974006) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 8781415875692177211418) (lf 15235342531) (lf 15235342531)) (lf 196819964190758) (lf 6715371531134182948888))) (node (node (node (lf 13221798021) (lf 954865386053599260) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 8855446079352376918102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 8781623061066245931070) (lf 5302214727) (lf 5302214727)) (lf 16712122584)) (node (node (lf 3288604689) (lf 1144031964371271720) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 7674566185375712411656) (lf 7449485359) (lf 7449485359)) (lf 48934106488855) (lf 3359063)) (node (node (lf 118209782145171) (lf 8265060178308352278580) (lf 118209782145171) (lf 118209782145171)) (node (lf 450585) (lf 5903651740395191353366) (lf 450585) (lf 450585)) (lf 140202833862863) (lf 139649252122664)) (node (node (lf 6375596059) (lf 1053965470321606710) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 7305703374689027883040) (lf 125908377182403) (lf 125908377182403)) (lf 16712081637) (lf 7822230218754297856024))) (node (node (node (lf 10268844169) (lf 981879288041406504) (lf 10268844169) (lf 10268844169)) (node (lf 22542605918217) (lf 139653682036832) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 8781587038866296668234) (lf 62128917192781) (lf 62128917192781)) (lf 3178761)) (node (node (lf 10134659219) (lf 8412526040109193527340) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 7969660049559096819724) (lf 7583703087) (lf 7583703087)) (lf 53332287348821) (lf 3359079)) (node (node (lf 5972959257) (lf 8265105214304626065460) (lf 5972959257) (lf 5972959257)) (node (lf 855786745484361882) (lf 7969759134248457289750) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457315872) (lf 1116991672963498036)) (node (node (lf 53328528777241) (lf 128657089052756) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430101703) (lf 8781587015776552484896) (lf 14430101703) (lf 14430101703)) (lf 130857655943338) (lf 9150404799263056248856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117021360649863192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 17047568570) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 7969930282029413957674) (lf 129206509478091) (lf 129206509478091)) (lf 9372022478413690945710)) (node (node (lf 7526974222789667537028) (lf 8412535045109425029160) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 96766955749396) (lf 102815948431523) (lf 102815948431523)) (lf 8855446076609906966672) (lf 3309863)) (node (node (lf 117108525670547) (lf 9150593961442522431532) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 5903633724897170210836) (lf 12550824099) (lf 12550824099)) (lf 136904298930389) (lf 3383707)) (node (node (lf 120407194837147) (lf 9150611980239078457396) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228259873) (lf 8781623039076013375510) (lf 4228259873) (lf 4228259873)) (lf 15772442787) (lf 1117018061242564708))) (node (node (node (lf 1409359877) (lf 9150359765465805717532) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 1144031967324061780) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082829) (lf 8191327243009885143088) (lf 114912724082829) (lf 114912724082829)) (lf 135255098540210)) (node (node (lf 1433735) (lf 9150503887250951602216) (lf 1433735) (lf 1433735)) (node (lf 1351106279510458404) (lf 7010429355525432049672) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1531272257522401300) (lf 3227975)) (node (node (lf 7822230220957885309060) (lf 918836590645182516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505322647) (lf 7305703368091958116372) (lf 135802505322647) (lf 135802505322647)) (lf 120410617757850) (lf 918826692020633640)) (node (node (lf 1279039888305586188) (lf 139650460467254) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 8191210137324945391642) (lf 1613893) (lf 1613893)) (lf 16577847527) (lf 8264898033328603856920))) (node (node (node (lf 319495) (lf 9150503880653881835548) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 9150621006130030886998) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448523) (lf 8191291225207982391364) (lf 14027448523) (lf 14027448523)) (lf 140203773386943)) (node (node (lf 10805715085) (lf 9150593959243499175976) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 7674593206973476683784) (lf 7449600047) (lf 7449600047)) (lf 119311441748119) (lf 3408225)) (node (node (lf 7896026205551489900678) (lf 9150503893848021368884) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 434201) (lf 8191048005539336503318) (lf 434201) (lf 434201)) (lf 140202699612319) (lf 102266662084660)) (node (node (lf 10805829787) (lf 1117021362663129142) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 8781442900588476366880) (lf 15369674949) (lf 15369674949)) (lf 16711983273) (lf 8412526029114077249560))) (node (node (node (lf 106507) (lf 1144008874626744360) (lf 106507) (lf 106507)) (node (lf 26940786647049) (lf 139653682069604) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078771728) (lf 8781650096957661364312) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3211535)) (node (node (lf 10403111059) (lf 1053942379905990700) (lf 10403111059) (lf 10403111059)) (node (lf 7583703081) (lf 7305604284502109274124) (lf 7583703081) (lf 7583703081)) (lf 53332287348761) (lf 3408241)) (node (node (lf 84122774184073) (lf 1144031965176578100) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482925) (lf 7305703369191469744150) (lf 1482925) (lf 1482925)) (lf 123710025113761) (lf 963870384875814966)) (node (node (lf 123705863954589) (lf 119861130248278) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027382981) (lf 7969741127546529169444) (lf 14027382981) (lf 14027382981)) (lf 62129856897071) (lf 9150503878454858579992)))) (node (node (node (node (lf 1335429) (lf 6641584557038233780252) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 8486466156383682871372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 7674701315354766327856) (lf 129207314800843) (lf 129207314800843)) (lf 202317723713584)) (node (node (lf 139275) (lf 9150404808059149271080) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 118757993938976) (lf 129205167055019) (lf 129205167055019)) (lf 14295916691) (lf 3506485)) (node (node (lf 117108525703317) (lf 1144050656337657900) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170917) (lf 7305586274501646270484) (lf 12148170917) (lf 12148170917)) (lf 136903762026649) (lf 819738704125280280)) (node (node (lf 120409073868947) (lf 1080992565509881908) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 7010483408616565243930) (lf 4765294659) (lf 4765294659)) (lf 23891583012) (lf 6198808653873847435288))) (node (node (node (lf 10000343173) (lf 981883685282676764) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 9150593983432754987092) (lf 125906229436549) (lf 125906229436549)) (node (lf 114362968260748) (lf 7453376422963449479230) (lf 114362968260748) (lf 114362968260748)) (lf 17114783975)) (node (node (lf 1695919) (lf 1053958872312217640) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 6124994647185017716744) (lf 97318390292621) (lf 97318390292621)) (lf 118761551708356) (lf 3440973)) (node (node (lf 84023517438318590189256710) (lf 1008908583192756276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974220161174) (lf 8781505944386189901844) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 53332690001951) (lf 119858042044427)) (node (node (lf 88521223348365) (lf 8265096208204882935862) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 8191246166121964421146) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407143526599) (lf 9150341748868272947224))) (node (node (node (lf 1368199) (lf 9150593952646429409308) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 1144050659156230230) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893198023) (lf 7674755370644922777670) (lf 13893198023) (lf 13893198023)) (lf 140203706269886)) (node (node (lf 11879456905) (lf 1117021361723605032) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 7969786148149640167432) (lf 16040468655) (lf 16040468655)) (lf 118211661586583) (lf 3514795)) (node (node (lf 2214797335) (lf 8265096207105371308084) (lf 2214797335) (lf 2214797335)) (node (lf 991273) (lf 7305631311597431685142) (lf 991273) (lf 991273)) (lf 9371954918370892693662) (lf 963869285632622644)) (node (node (lf 10671579287) (lf 1026932877709574220) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 8191210140623480274976) (lf 117111747289221) (lf 117111747289221)) (lf 1974441) (lf 1144013271599579160))) (node (node (node (lf 1269899) (lf 7822230227550390878248) (lf 1269899) (lf 1269899)) (node (lf 92919941079177) (lf 82472499068936) (lf 92919941079177) (lf 92919941079177)) (lf 15101206735) (lf 3162391)) (node (node (lf 14161240211) (lf 128655344107564) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 7674566187574735667212) (lf 132503030833297) (lf 132503030833297)) (lf 66526426865689) (lf 3506545)) (node (node (lf 119307280507017) (lf 128657491656756) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 7231979443291280621590) (lf 1564735) (lf 1564735)) (lf 123709958062240) (lf 14631256203)) (node (node (lf 123705863905425) (lf 15705260218) (lf 123705863905425) (lf 123705863905425)) (node (lf 1712325) (lf 7969786164642314584102) (lf 1712325) (lf 1712325)) (lf 140203907735759) (lf 8412670144302153367576)))) (node (node (node (node (lf 1204363) (lf 8264898035527627112476) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 1117021364139524172) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456714) (lf 7674728336952530599984) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507191877809)) (node (node (lf 1187975) (lf 963872586113663016) (lf 1187975) (lf 1187975)) (node (lf 8633913991695816810634) (lf 118759067680816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14698569923) (lf 3473729)) (node (node (lf 117108525670533) (lf 7896026217641687826484) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517749035156) (lf 7305604288900155785236) (lf 99517749035156) (lf 99517749035156)) (lf 16711884953) (lf 1116976279532273688)) (node (node (lf 8043618172539877081226) (lf 1144050656874528820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 8191075029336124031002) (lf 14161584323) (lf 14161584323)) (lf 15369543845) (lf 1053928084912439320))) (node (node (node (lf 11074117765) (lf 9150395794262824747036) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 1117021364676395092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465227) (lf 7969930293024530235454) (lf 5436465227) (lf 5436465227)) (lf 16577781943)) (node (node (lf 2214731789) (lf 8265105207707556298792) (lf 2214731789) (lf 2214731789)) (node (lf 11611185293) (lf 7969669054559328321544) (lf 11611185293) (lf 11611185293)) (lf 118761551593620) (lf 3391829)) (node (node (lf 100615582834835) (lf 1116994974249844788) (lf 100615582834835) (lf 100615582834835)) (node (lf 450613) (lf 7969930269934786052116) (lf 450613) (lf 450613)) (lf 123710025195679) (lf 128654135066635)) (node (node (lf 2214846487) (lf 1053959972763385910) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 7969732118148251156512) (lf 14295802051) (lf 14295802051)) (lf 1892581) (lf 9150359763266782461976))) (node (node (node (lf 9740061023700435124228) (lf 9150666010240467468316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 139654621511800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 8781587036667273412678) (lf 16040714439) (lf 16040714439)) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 6715425585324827770924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 8191291192222633558024) (lf 12819226791) (lf 12819226791)) (lf 9076770979996205891734) (lf 3424613)) (node (node (lf 2214797333) (lf 8855392017465150701620) (lf 2214797333) (lf 2214797333)) (node (lf 12550824091) (lf 7305658333195195957270) (lf 12550824091) (lf 12550824091)) (lf 53332690018337) (lf 128654941151284)) (node (node (lf 14966579351) (lf 963886880972783700) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 8781532972581023940640) (lf 1630279) (lf 1630279)) (lf 131407411962027) (lf 981884784525885464))) (node (node (node (lf 42334217805837) (lf 8412526037910170271784) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121808009) (lf 118756383326216) (lf 97318121808009) (lf 97318121808009)) (lf 14027432081) (lf 3326231)) (node (node (lf 29139004497941) (lf 7896161321232462676012) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026295952) (lf 7969759128750899150860) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14564384981) (lf 3424633)) (node (node (lf 720660063086346376) (lf 8412724202890844700724) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200551866543) (lf 8191210135125922136086) (lf 140200551866543) (lf 140200551866543)) (lf 15504023779) (lf 963886877818667092)) (node (node (lf 1008894837821472912) (lf 1080987068354396256) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613961) (lf 8191246172719034187814) (lf 1613961) (lf 1613961)) (lf 140203773485231) (lf 8265105198911463276568))))))
set_option maxRecDepth 524288 in
private def p21470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b742ca4d478a1a12e26a2c4930979350e118831e9a8319042714d3f860634b269ec641066d34ee1e784be9a7301ac0c44d37892212e269ac303063d34ce37e86448aeb07cc2ba4d318a1a12da697c3d50b4134b63208143066d34ae25586c30e0a1912694c5810bc5349e20a85289a4b19040a1850909b9348e32081430a021372690c1930a55347e08f84bc9a3b16142c1802a9983124c29442f385e6330268dc1ef0af134662fc80b883df07d40f780b887df0fbc25b41ad83d206b268bc453091a02e268ac45b0c11344e03a80cf0171334600a8238975f01040474b7f883e10841ce843a969f2d3c0e18b7e969f2d3c5a481cb175d2d3e0e481c5039a2d3a5bfc1c7038a2dfa1f0c3e119a2017a66bc1d501b6335a688c5870bc500d601a808e9a1f12642944d0d83ae03bc0cc4d0b864a04d2684c51b0af5341e2cf83dd07f612e2682c0e9039e06c40cc4d038332067407b852899df163c6774d018b2218ba67fc2d505f933f631d865099f7140c2a18572874f0e9c1d2862e99f30dc409342c98bee1942101c2c90405117622e83ec99ef18e42a18654810300b4214805d0cd6020267ac5fd0ca133c62f885e699c301546704c7d83c231f2676c4ff09221bfa665c397048d321e07381508d1b077402a8cf0865f11843464329865e0ca43174c7d85c6321a387c5810bd11a36327868c8e17082411e468d85c61832083c4a7020d0a2638583868407080c34682888e1b0824120470b85c61942384c6390ca106e60dc808c8e030e841cf862e8deb071c35146ed8c72150c32846eb81aa05e401b8cba8dbf06dc676433b8296190419a43338666189c19d400580a200121f1c0d918f9020e037808280bf012c02f405b8096016a0c6c07103190f8602883e2848f01441f0404f809e091a09ec04d027904de02681368273013409c413b809a04ea09ac04d026902060378080851301cc144406d80aa01b2365c7010d951b5e38086de8d0b1c3434246a38e12332a350c6a30d411a6635186988d271a8c349468b8d461a2a340c6a30d011b5636b86d48d871b5c36146e78dea1baa370c6f50dc11af638786e68d371a6c35e46cd8dda1b32352c70b0d4932f6072804d197933ce0668035197505ce0298172992f01e464b4c9180f23242649c0791925106e03d841a812b01d404a409180ea024212bc05704ad107603d841c84bf015c12f425b80ae096a12cc05704b1097602b825c854701e4151429b80f20a6a14ec07905390a7e03c829e946b01e451a42a180f20a820a4c0550291053e02a814e82a301540a8408f80ea023a046c0750119024e03a8092829b01540a6414b80aa052a0cdc0770335066603b819899e30b8c3474cef8b1a00aa676c0cf03f10fb602c83ec99d717c432b406d806e01b2674c47d0865339e01383dc99cb03a40154ce380ae0b842d8825c99c3074405c4cdf827e03e266ec2050479336e1f584de948f01e45234cd98a3615f266bc45301713356243857c80db05bc0364cd38c2611b2668c6ab0ccd333e28d8572883f01ec20f4cc185ee02e204dc09b198204da210c07b0841333623f80b8810700b4041466d813619b438486b908d931de2b08c76999719b404d4683813619b4384866700bd0176025805c8cdf012c018805c8cbb19ec341400f801e026c337865c8df301540ef84d102951a9e37c86a68d6b1a6c35a4c77813611bc63b866c995f034417c48518086081411c47f981420be2335c6690cd5197e02b8cae857701d406882bb0cbd1e7e3cf87d112ba040441e479f8f3e03fc08188508f3f1fe4082879e998b02840568cc4995f0b4c65746bf8e1a1afa659c24d06691ace0678cb282e703540b9806c8d2307741c4468f88aa02e232dc0cd0cb51a3638486908cd31be4334465f807e023232dc075006a0232002c68d0d1e196c32f86670d660012338c67101350016002805e8d5f1be43574cc981ca19ca663c1d30711331601b806c9987113c05c46738ce6026a33dc6f90cf5330633d86f90ce119ce339867d0269001600283e2996701d40db8cb28cef1c2433b4cbf85b60e2265ec1c3026932ee029806c8d571c24355466f8e1619ba65cc2d50711067603b819c8ceb1c2c33a4cb580f232d2644c07b191132de16f8338996b0b6c14f424386b221b211dc23b002e090a659c03d011932c602b82df195f081412b46f380ae0b7c10282588cc7198c3794cad803200a411c419f80ee067a655c5f50ca51bfe1e484b6841f083c108862e8d8f050c19c46618da2198437f46658d8e199437d86448dff1bfc3224ca98baa0be2653c6350c8d239e1a888e6994b12442808ca3822e12e2650c4850c41327e3188652993b036417c4c9b8e1e1b1a34ac7010d29326601280270b21325e10a82dd0539325627781330995324e16d829a99230b6414e4c8f882a10ca270c3a309c13236358867d8dda19f2645c0ab016200aa104c209041618ba644c4590841321e23080b8990b03b42514c838c4618a426e4c8186d627ca100c09f015a07f20fdc201014207ea63fc6310c8d31f617f8c7b816607f263cc0d905f931de38486b889c301ec22b841a89b7138431284da98eb08dc115802a948f0b7414f4a35841a0a6a36ec70d0db911de23b8489017128ae5158a3509d2291a515c4ed09e628aa639c495092e00aa638c2ed0c31) (ReplayFast.packedGroup 6 0x2662578caf1030d37d619f87708e83139c08281e90e8235726f9c131099537c623d85190ae537be23d843a9bdb0d4419f89cc9bd70d4419f89ce9bd30f646f3c2350b4137961a88a129bc70d445384de186a229ca3c8c3510f21377e1ab88829bbb073c05c4ddb879616823cdc1eb0f35376631886549baf26646eac349124d24a6494834913391fce27687f29ba707a40d54c4f88fe0f3421d4bdb8faa0d243e04b2b850a176a305c2dd0c152c9e2728b270aba158c5ed84a716552c9e5938c4f0abe2f626dec4f309ce25b26cdc34912592d060e781fc91030d5c4404b27894e2d042af8b269a0f011c6834d79893234926bbc3591b79353e16a8d7698a707546294d0b8392342a040c0c101010fbe31c83ee8123034c0484083817a020a292c1db0a4919762d6865c992f177c64b4a3585b228d267ec39d0979000e2d18002994f064c2964c918bae08ea600c2dd01712ffe233856497f3064c56e4b9d86120cd25b1c4ff096d2c6e2868d52961f142426d42bd85a6034415e41b9819e06e257ac20504b5197e316833884eb09d432f4af1829e321c0c44aef81a6024a002c45b05ba1784304400380060012559c6390932152c26c4aa98a96356239cc043025918ce1ac83510f850bfe39c8633173909fe3918abf02aa2aca0b1c1631551035e13f80d705fd22b61ab88ac8a4b03dc29240cd8ac611ba01ac0cd00692b86103823c95bb124c2954ad983b604ba569c62f0e022b162c5802a955713cc6bf4aa7841a3242416c38919fa0e1a40bc58d0826178a40ac815102e20a4110882c902f087410f883a902b20544108223102d181e06c81f906e60be2302c605016e181a32ec6230c5209f410782d304b1063632e818c954b010404644ef9566056c58d400f80e203940e1800e89d713ac27784f1146d2a8e24784068e831afc36785688e77128c31747398352068c57847358a2207e209bc1cb099204da15ec2bd05f11cce320833c8e5f0db40cd472d8c8235e2003c6b10d5e19f43388007026d1c46314862309bd0f862bf85a084cf099c5cc81a715e9099e0d481a315dd07fe20a85e28037022c21d401180222ab455181a5155500460088aa7034e2b12008c1a903462a92006c267001a0044399851f0bb20d14388401184ce1e2c28f85d90e51003613380ad013e006c008815303fe1cbc006878b0a2604aa006c5d9068e0d543964003801a000c1f047338a3e1c5a397c05500a62c3a283c6670d56091a133c5d91a9e099c283805700a62b84600826d08c601640298739080e174c2e683af0e821cec233872f0b2a0f243718d9b0e65099e283846300b2015402982670bb21ce46a784db0e6a139c39984070ba60f243a084670e5d1e2e31a8dce84cf0984057809f00ae014c6a7878b15a609cc133478b84c202bc04f805304da09a456c85d305fd099e2e982ff17f1098e131826715ad141e283805900ae01540298d4f09b61e2c5708ac115a62b7419384c7194e1dba3c5c5070c8e141c6a7863100aa016426d80571ba609b46008bff16c6131c3c54dd38c6217643a34d4f816202b43238d4f0c62155a6e8c15d15692c3e3918b0f02be37360ab8aa8961f0154391805315bf2ad40aa8aac8e4705940b0815b161d141e39180ad1b9a02c4283855700aa014c2008b8b02b62b7a391c51f0e46373628f86310bb210043948dcf015a027c0ff8dcd0e220d1438b4dcf80ae015418183388e53373c1aa834f0e51373e389834d0e21373602a80531b9a2af40ab8ac69b9b05940ad8b58809f0dbc11e4005800a013a6e5c6290c5a085a6e4c019003a008c0148c730975371e3d083510f3537161ce841a9b8718ec32945258a4a067a6e0c1c901c605546854dbf875618ba6dec355069e221227ec45b0bba0eac20e43ef8a8613f42b9849107de13626ddc05704b2008405c4db99a921bf22fac5f51b6f18dc3284db5892236ce320862e9b63144c37f4daf882a10e26d6c581051a17926d5c64109b136a60b281690ad1369e1e083d30055339e00a8ce69b4b14446a64da380820252378c6d70de132ae31b8caa9b43147c3234d9f8a0e353a6cec5190c8d364e03d80751b25366e36184a89b3301ac0c24d978a2a12e26cac06b030d364e23d84369b2301ec03a8481086d363e03d80770a7a14b26c4c07b00ee36226c6c4eb0955362e34c86c49b13124c297405b805a016a2d5c5ab0c5d361e33186149b0b01ec03b84990a9614c26c1c07b00f233c26c0c5f10c4135fe32286fd0ed71b742cb4633834e2be20a4c01f014e05240a8876b0efa142e319850b0c8d1dae1a4876a9afb0b6410682589af70b4c102827504b135e60a18491096e0fc426f421384260854317409181220dcc0474c538ada155a5eec0dd091d135e26b83a507d92f6e5ed855d0ac62f725edcc530ac22f6a6bbc0d91aeb074c05c4d7381b235c60ea80b885670b441598d6f840e0a6a6b6c0271ac631cc0934d6b87ca00aa6b4c45f0ca1041e01981069acf01e416d80b88137013404d4d65808e00aa6b1c5891ac318fc3174d5f83ae03bc0a8430183b20d9416d838685f70c0405182fa9abb139c2554d5b8d7a1b6a6acc4990a5504be0748198825304bc00a81289aaf0f2425f4d5589261bfa6a9c493096d354631286468123034c0484d4f8c66191a6a6c4930971352e1e484bc9a93)) (q (ReplayFast.packedGroup 6 0x39ee73d802a988313c440548ff89da13cc47f491392263102402c80512f53a8e27f8d369d43089c117802a9d3f0d444be4d9b86a2366a74ec35112c53a6e4cf833f13a51b1e32086c69d33126c6b14e9786a225fa492c34906a2249274ac35112b13a4e73389869c4f0d447134e5f9cbe253a725ce4b12f51ffe27b84e90ffd1a5e111869690cf088443346978d2e23b2748c34f067e0d343d34e8f8d261b92746c21f0f493a2e28f8c7e9d130f2439a4e8788b21552666c47119993a1601484a29d070e9c1f6469f8cc61a7a5eecbdd01ba02dc17e4e818bda14cc4214e7f893631d272ec49b1c85396e24d862e8def1b5437b4e538bda210a727c33f1389390622c841c9c6f118c29985649bd7119c638473382861cca6b0c57f1ac1375e1a4835710e136c61a687b697b7244c5ed4cfd88a6332620684329953121421b4c4580aa014c0c24c418faa0d1c4954b6386b21f32569cad30f9a13c44b34ad389f213b43e44a858922390a537c0a50aa9299e5338c410ac62f5a533c55f0aba2f4a50fcbd5187e1584622491386a20cfc1a787e690df0cfc1a6889690b7390421c4823873a1072187c30f0b0a18ba408c49116c51e460268cc88e6b045c28a84be8c1f0d4473345d585da185a1afc63715a50d7603f8a84816300f4046401d803a25dc1ae801d01620d4452e401d86ba175400e850f1ca500761ae85d5092614ac0ca8e5b17f201ec39a801d090215e42b9879106be14440fc80a3019e036421d862107ae2044654860e902316bc56945d586ba216c1b5891310de2fe4727899b092614ac0c58a6710221754411491390b636c41ae4811922629bc11188110d2a374a408c0fb01fe353428b88108d2b1a1c34a831490b7216c4cc899b1cae375242dc35d17f238dc727836b092614ac0c5835114da287c42d8a651222088c0d68e5d0d0d32a672b8deb1bad02c6058836d19521084014802700320ea41ce8cfd0a2e12da654c36b195136c62498db09cfb088c1108868900b0d3c4024e7b8c7e39e62c5862e9cef00f4068808c90f30d5c43c48678446219a73ac3091b691cd605a87349cbb1a5436b83151cba16620d6c07f035938de1ae849317f238dc2954e4f86d6393a730c33f11e138de1e48e3708fa12f4672c03d0875007639a841d0052007400c8cfd0a22339239ac0a5089e15e439a85729cbb0ebc07d84bc9c0b124c0238043097937ee18486350c5d37de111890291b30c241b3435d8ba60d7452e88d91cae39826f8cdfb1bed313e1ac87d6938f0ecc6a449bf86da215a464c34d119126e61ab887a91df0d5c44348d986ba23644bb486f8c6237647028651083a13f41d4852b06c618ba257c4af0dc51a5e110886e86bb397434b835d1cae26e21c0c195070214ac35bc6250ca91a5e4ae835d8b920d72215c3511089102637385a486bb39741b68e5706ba1adc41e435d9cba10241b58c4f1cae10ac6f58dd906ba2aa408288ef04460cfc4df83150d2e1b0c6ae8df1138d10ae72b842a989f395c6274e7389e62602738c63f067139b605981f89cbb266c46cc35111b123be19f88ee91b329d42ea834d11b1395624c864102861372707c4810af1313e6ea89cb8ba626624d8c51b1c45262e240857291d307a40f287cc90bb021462748438c621942204c36b10ba393c2048e5713720dac727895d081321741b68e57081239a435bc33f1085102642e8e5706d61024082842b0d6e0cfc70788ee8d6f0cfc4d8442b867e272a204c409129a23a44c583b300fe10ac73686b690bb21744ae83511ca9393e7278e5d0839288601f809490bb0db442e85c906d6266c1a881051226288470785d314d9383e11183b31c1e0c526dfc3a91b7d32a60528ca8948b13a42798a449c9f00a400c8e4e9cbb02dc0528e5d0b960be2737c3b30b2939b636b85949cd7116c05c4e6986da20f2654c0b719523972727c3ab073a16842e582389c5338a472789609c530d447144e67867e2722726c44f0ae537fe6ff83511c99391e723883e9ccb0ddc1728392895f1b0c2574e6387561642730c3511ba9397e19f89b2915f0d34457487586ae21d272ec44f08b6188272dc4a1032e14aa72cc44f0839383e70786969caf0df431d86549cab174c51f4e53890e15ca728c3a308ae1072727c33f137539361a688ce9c970cfc4e14e49910a0d144954e47869a209a722c42d089e12dc24a84930841390e31c862e8037100400d4e418842113c21d4cfd80f600ac0928cfc9c7f0d3c4064e3d821a337a71dc6610acd339603d84b709720e746724e399a0a15da71bce3701d2352a3c8c7910ebd38de1e486ff097a14540924e35869a236a719c35710ed38c61a688dc90270d3c40940b1803a02c2717c34f101d38b624d802a9c57050c5874e2986922472713c349124102c605884209c4b0eac2104e1f86fa387a711c3590fa1388617986209c3f18ec32c44ad895a387636186e29c33116c16e8e189c3718dc2de4e19854600a42104e17893a00aa0cdc1d701de066a70ac3491245384e23d85729c2307a40d74e0f8d8612b2706c37b066d22561a6833f1129382e1a6833f1131208e1a688229c1332143174e07893a18ba702c6310591380e1fd85729c03039c19c4dff90fa0d5c4c349b9867e26e26fec33f138119b6065866c9bf70d341a888d69bf30d5c43f4df79102) (q (ReplayFast.packedGroup 6 0x1e123bfc77f09da1e02395c3510e553db6053809d03f93dae23385689ed313a43ab42ff89d212aa0d2c2ff03490f561ea8efa9ecf0f3c4084f6587923bea7b1c6431aed3d8616586729ebf35747aec6bf15e71b3c77f4ae387963bea0d3c1a715e51d167ae874484cf099c5714f5d869a1d9a7adc07900ee3d661be88d89eaf01ec03c85e89eab12642984e798c6e39e27a9c027093e2bb62978aed0a511036206853b0a51379e03c807b0e1d1c261ed8de68cd7152c384465d9afa19742f240838cd6020a486c90d12c13d4612285a69da30d641a887ce9cfb0d44768490d8766253a472c0e30271233643e897f043e239210ece7d121a08744664f4f84be0a127a6c0c50cdd15160f885450aed3d2e1a8875690ab041442a4f498aa20b22246c48d1e85214e4298103107d3d1e1a6898e9e8b12247a1c1f70af93d062c385e49e7f161c79ec5fb0bc93cee0f0855489c714c468684e29e730e140a54f379d7600aa79ac335067207747678db502953cce24984b915b314bc56c85289e6335246994f2f807a0252796c3d5096d381e703802a9e57105465345538c72154c32a4e3d8a1a0f72025c04b009a014455d4d2389260c240cb8e3c989f1244592c6410286137a591c4911a452bae02284b6835303a4076852a834706a40d18aea9643189462740038896000a58ec0bd00bd2b9e302860908c21952572c57301b615da571cb1d15c92afe55f8ae2834b2b9c59081a516512c7659281a5163d2afe58e81a51645059e0ab816502ce2afa794c21305353c9e0ec83651a052d261098c92838307045a44dcd81e60542411c44f10452bb60ed8198829f077c0a74a6782be078c3918dcc943f01cc0388aec88af299c50f42d985760adc10b41d7841a0b6412b40ef81de075a1d1c45707460fb2792c4150a5d3c8e29e852a9e430b8412e4f1f83ba053a726c53b1c9a14a248dc34906a2246a2dec63d07d616f278ec143030d11b621f846c960b0c0c5828ede9c8318a4295852f0756390278dc4590835382e63984b68aeb146c2ba4d0f808e0ab266bc54b1a1d1366705834d068a24b2228ccd708a21362661c1cf00ee036c6614f19839e0662669c0cb19a51a0e02586828c17112466544478882131c66540d581aa15f21cdc4470736091a10ac29f053608542f145e18bc2182a75cc5810bc937d62f885e48a2f145c63f47698e521da438983590bb21d923b4c34f06a2176438f40af8ed2015c02a8351015e0d2419c874a815f02bc02b83490e960c2475c47699e321da43b287930c7637d23b4c6310c6a1da419f877480b3016402a876f161e1c5a78cc35106921d2c31d87689e2f14546a64f1580ae0154789c62b0c460ce2788c0af015a015c02a830306d20ccc19c863b0711013e027823e9e1f022c21c4e198bc23862757c6351d5d35b60148d6c8ce701343394007809a001a786c4a707713c2e318865105c63762784c6370c06194a783c6311d5d1a3e06d868e9e0b144425c4f03939e26ae1a8892706d226aa68cc2ed072517de2fb8d189e0314f42bc4eff83d2159a77ec06b028614240c24efb80ea01ec21c4ef980ee01ec2974e15828e0ce2703cec71c0d36c609f83388e431c841a787668e2b0d641a8871497ab36c460c839117a9183e3078e1492272f6c4894ef78c56188c19b4ef58496085a2ddc5bb0c5d3bce0f083889de3331c0bf412b808a04aa777c30d033d3b8e0e981ba9d7f0c243634e5b8c82396a6bbcd7706a23afa6b1c11703e614442bb81bb0a4a12e2457c8af129d3566464897a97e308e4582c2050d8d2bfe1818d6295fb14e46ac42ad80f63b8a155c2ad180a2c141558bf2855b2bf415382ad15fd2bf657e82a917e13bb622985569c93064472442d185a20a7a6d9c4991b653b9e05b8ee69dd70b4416b85e49dd30b4414d41d783ae052a3fcc0b30ff13b9e05282f889df13bc0b08155157d3b960ec819e99a300946684ee3873a00aa1d4c3a908353b8619c833503ba052a73fcedb1c0e39fa758c0a11d613b7e0a186c71a7a3b7616f82589db70c0c6d94ed9882210ca76bc35706b21ee219dc33b066522661ab834911313b560c7852a9da725b4768c34d118938ce1a88e329d9f0ce4766c0f30c5d381e3208e069d970d4443145f38bd217cc14d4ec9860a0c1c0154ec786163b1a269c057015e3ae2267c4d3099e18ba763c30d00553b16170825890f30d4443c469186721a4419a4ec386a20d5c439469185b61a42718c13f066523be47783511c613b06320849d061a18ba087cc730056043c25c4eb782860cca627c62d0669204e4098351189d36c61c5838d1795306e1a78886979b2f341c5839117ad2f3660d838d179935de75b8d771b613afe6bb83570f491e9e1ac834906ae1e9a75ec8bb069a2582438ce9110e20d1c3d24ebb81d603b431748ef91de267a705ce0b110d3ae602a80ad07120cca724c4a10a5521be6eb886f1c91375e1a88dd696ff127c20e440b886e2dfc2058c8897b7190c1ac8bda9d6f35dc3ea48139026267a75ac223044221b266ac51b19a9348629e8d209d672454111899c9d1f0d3c4b042b19d1e0ac2758c0a50ab13abe28e86469d5b18d46ce4eab8a3231fa754c1f319b311ec66c4473890611cc05c4ea786a22642514c4ed1451365e08b8d96958b16245624ce9879233a2752c4e91495) (ReplayFast.packedGroup 6 0x134007469786221a5a2a7c7150e410e062a7838088bf178c2f4845f18011a160678bae8cdf389c72546698a4e1ffa32fc125025201146a9425b84b6096419082c30ce517be312865e84bb0b7c12e4393876613cc79841cd81fa272c4cb417d822e145469d40fd924e26643af89830d0a2574279875d0ec224ec69586450dfa1c0c38286bf0cc61b54254894d0ad2159c232846b06da20f408087d117f2264c17380fd152e29e4284866f12d6199c29b86a281fb1d7c4c1892713321a144ae84f30c8a1c0c3318bf913260b9c695893b0e0a1b544a686fd0d7e12a42b4836d107a04043e880fd08d611942b3875d0ec20734284817502fa25ac29b86710cd219bc53b83490ce50b9e17385ef0c2d073623183af0c8a1c1c35087030dce3ebc2038a7f07be19bc2d485a50cce0b3430981cd07252fe649385c51be129e653c8405152d25363af898303d239a2342c99b0d0a25ac4a687d10a0233b44bb8ab38a962acc7288cc0929b249c7d84685924e26643af898309da191437e87050d0a1b546e9883d1c4625345fc893a9c471d7c4c18927133213b432286fd0d0a1c1436a8dd31c4620f26e9c75f1306249c4cc84ed03d23bfc2b4853308ce25dc56e894d0926062c1e484bd01f6374a711c92713323a247114fad88c618625fcc92713321d7c4c184ed0c8a1c1436a84670aca25dc2998bf8951b3e6c70e8e6e924f249c1b6893a924f3eb43e889270ebe07ec3e88983107a07a4289895d025204045464fad8a3e3eb2164c54d05913ee62498d969f6b046c1e884ba9b9b094c10b4c879b9a321c25c4e13877e12da3afc75f1335375608b81889363144465142a383360a8a3afc75f0a7a25da493c3470c8e18d449347638a36384a216cd53085a33023afc99b0ebe1d8c28c89988ec726c43afcdd50ae615dc572875f0ec63edc7da884313313ed63b1875f15ca15dc2b98fb51f6f11546ba4dd59bb219546ea89989f6b37543284fb38a0a136a7d8c35913313ebe0358df09bab18ec6ea4fad98fe266a4e5c9cb0c86175c6f84fab86ae299274dc4931c0a1c2a0c0c57d07f20602440c351110124a6494833f06a227426cdcd9b1d353ea62a7852d0a52076431286588bd702e42a685fd0a5a14a468186250c52387c32c83010bd534462fd8d109e7318ec19a8f3906713e9e20a8ad90942049c022803d1b5d3e9651784f710053e8e2f485e305ba18327d0c299042d3de619b833905be3de27cfc2df04bd39fe1818e7e9cab0d344364cad8a9639525f8c143195a3a1c7638bf09af3152c6bc4f9d8a9612646934f9b89ce3e126d5ccef0bd135ae244857c853b16047c185b91b5e081c01f82b90539180631b85470c0219423ccc7991b56051c6b54f99802e00940934e6d814639b261ec429084e30f27cbc0cf012509ee13d82589f2b18dc32a4289851219527c9c4e1089e101a283c1dd05be0e1a227c44f0835031606284410a0d39ee0e981fd01460e1a716c0ed1c592bfe1818aff1cf5023e067803d011d3e46250849f18e93a4e764862e99b7142466d460f8c1e3a4a76ac53f1da90a86014829b05420b7440b4f8f882a33c200ac025002a08f2158c2b10b2d3e3623386149f1717c43294e0d82820c247064eef8606046418f4545860634b428283690a8a0e22743c04300720612735c3030d8d28b60fb8d088d3f0bb468c869f0c2d289e0138019024913ae2758a2d09ee13e45134d7180f6015c1708e6a949301ec22c8d70945b13ac52484eb09ea28b2558cab11632058455e4ab182aa056c55847f38fe620243fd84e710011ffe0ed8e868feb0c2477747f38fe61ffc3fa47f389e61fca7c4c6250c5a0cda7bfc0b304b11bc630a86f10b2912367b8848d017120a602b8f7e82cf059c4144f878a0234da7c2c3b309513e0e20a85e8853b023405180d3191e0a72277c433087205a6069808c82c718ac311833482bb13bc0ae816902c5073622181cd0d4535d61718d74858f031c1634ee383b23b8a30fc2d70c3e0bf27c0c6050c1a116c2f44f7f840a35927bec03101893dee0ba814a9ef3083c12c42c7858e19c2629c441037e05642638c530012026a629c159037e2a9e26380068b77072404d45b98b021682230c5ad0c5d0e6e230864f18a504f609e8c8d07350b3e2dc85ba85470dac5538366848f11141678670800f001c123421384260a8a7bbc45f07d93b3606c8ce09bc3131c0ae813a8cdb184c33640f181e23b3263bc44318ed14be2978558859701cc16586709acb1c046b24dd183be052a6cac20504ee0962303c1d30c0d0316062805e9047050419b442d885a208a2d7cc7d0ae516ae2d785aa88a702e42fb82c908a618823e2c7c5069e0d644a74b599bc22642564c4f709f228ca471c5091b2920ae5ac855d16b920a64148ac902b62d6a414c1691ba11ef67638d3c8f33190426e41038f321ef4415810310511ef607f810111c51e663de8799020a1eea3e2c7ef06a21f12332c66509953dd62738ebc9ee706fc263813a819b11040664f6180e63d827b8c54705913dbe01e812c88db01140964425884a11b204dc09b000e002e00582469ed307c42bb4adf95be07ac0f2881e95bf1ebc0f4879694cf10542f340f581ea0662391c72314ce2b7a3a9c3510ea51d561a887548f0b3da43aa474986a21d223c0c3510eb11dfe3bf84e909e6)))) (q (q (ReplayFast.packedGroup 6 0x2f3a07bc0f7033d131627d84c70e5e13146148c5d0c26318a27dc04d0aba13246348bbd18de13ec617455d98b62ed46308c2709f701c4336441f883e0d241a288c488af0c944e783571125107e4468357138105ce31f833080a301442e48c5880a309dc102882b04b202dc27d855b01662bd422b863b0c82155c31a86230c4e18940b982c301523b1476e8d7d04f63ec420283f508060ffc0288d530d9901462ed8eb90ab6155c45b8027075a0d9c0cf841f169e108c7968b750abe1aa42b1807300a21bac58c40518aba2e3c0288b86916f156c02986a70d9b2dd4354838b16f51aa65b8855d16e51a9e4ae84ba88af05cc27d8277040a20ac12c8ec51dba2bd420283f508ae156c05b80b3196e194c2ab456396ca2da46628b6688af09dc10280391f6220ac57a8edd02e60cc411c84fb0ab60964059827b00ce1014201845706e607f222bc55f0ac6115c1c78b5c86630c0c19b432b8b9a0cdc181823e82e713ec13b82051056096405b80b301523b1476e8af504f63ec4202840307fe00e4029817302de0cc4195813f0286013c68e802b0b9a223c6e48faf0cb22f5459388bd06ae290a27dc277040a20ac12c80b7016602a47628edd1afa2bd413d8fb1080a100c1ff803900a62d4402785cd1d72167427d817306620cac09f8143111e00ac6e48faf1a1219645ea8fab117a22fc27488ce89f73ec413b882b15ea00e41028b51009e3b146be8eb90b263b7412c827b080a0fd4201815307fe246425d8f530d4e2dbc5b98b1116da00cc1cb84a707721aa436684fb06ae22da353c0cb16261a9c35d8bab07162e02589c38b16252d4e253803307712c4e5898b7916fa2ddc01983971e192d4613b820510563b7413d8fb10dd605bc5a8838d07222daa5a8cb5107162d4a415c27700723d822afc53316b6157c4154b5b96b62e222b1cb7116a2158c5b94b5b8ac22d6a58ccb89170a2c6425389ec911f18bc31ec4a1111d126e31e849b1c2d2dd65c68b8b16ea33145c84b7b96f62dac5be8cc51701223e24f802a904f209c4e68357111d209e1a4834511a1206640c834506ae211240cc8190692209a07bc02701ee3a4a7d8c03904ee32ec0518d951ec308142df8f6080a301443364be387222f8a7d7c6530ab13dce27484f3117d316613b80391ee510fe2208445087e31627bdc927185514be2978d089ee708147b0ccdd06de08fa7a9cb7107162dea3cbc3570f2d21b646d82ed10d93316309872e97571114309846e972f07247b04b4782de039c662814a957315f40ea8572955f12cc642494d8caa15dc4a6857295031ce423685a08ec71bfc1e4847b0ec6125422e8406945707dc06f49cb86a2272a397ca2b14d2294c2738a40838b092c14241c38b1e0a442f241c1924e2eaa0dec1bd038606fc0e48b96837b07040de81c516a507060e08b468c17056c0aa8aae80bf2c4c0b08ab8805f017c305802f15010d9e39783668deb01c437a4f498bb60fcc63f436383b20d8c07a4e37991e38dc6934f37803a3302476c053006e3cda34bc697110f221c10f822111d93d1e24c84dc9d9f25bc27489628cdb111433642bf86e20afc32d46958d2a06ba257c3b3095e39ba552c437154a10ca734c2910b1e3bd272fc63b0a7a1952728c291042d300624b8c009a5f3cb43148d2e9c970dcc720c36b109938d628a8d569adb0a442c7821697f314546aa46198c322fe46b6836b13f137e6201843a9adb2fe46fc85d90a1635b2711c5d1131d35b61a6834f0f5918661a88df8893b119c30c40eb8a12050c0c18f1d1ada01ac012849d01d618f476f4df997f20dbc1b5893491c7050c4714de59d8e00ac2c78db49bc704144304dd383a60a221f5c3eb0bc1371e0138019025903e63158629028e03e265bc641196d35b60a181831e3a00dc09646338c6635b265bc4df12333e2416f85ee90830fc42f040bd81523b1c05e48319232210408289a2885710ac41847bd844a08b401540bd8c8232dc3de405b817a016a6c5cae503f215da429c3590f8d1f563ea8853020203fc4b047d58ff61e8408287d49adb24fc1a787ea97f30dcc1b58d9f15520dbc6f289409553152c55486390caa0eac5fc4d69882a10da6a0c3511bf134ee71a899c99b7371c66d8359107d336e1a78dc68fa73d1c46847b58fa61ed41a788828fa70d341aa87d290eb0d4443a4a1f8b4216e4720494992fe07a441d45b786a225221d5c6410932152c3358aa90caa287c1c183850a52116c68683ab0bba06646a080250b6e16442e48608909307ac0f2884899a70f2c14e4c538ba221ba627c4990a962aa431c8d0d09b9213e082884e980302240924bf983b20a225d7c91b1cbd2c7627e852895fb0d344544a2d9b160c5250fc4990a962aa431c86551c86076407a49cb86b21f4a4cccafd0a723c642bc49979bc626323e7c7cf10fe0d3c3d847cf86aa0d343e7499395fa14e471c49838be219aa4b5ced1101a0d3c4c742138c4e18b410945518aa235a24aec10d023600aa4a6c0db1f6d18f631e8cda924f0324629415982b23dca066c0c9019910462088f52907b111466947ff8a2a3ed23e8c4891459141e196850684f70b4c13d461f81ba187a3b0c1d11ef5182e0168b1c8bc3140462744c388b617820dbc4c30c15023e0db808e8ebf18e47a4475d80de287a390c0231ad91c561868ece801f) (ReplayFast.packedGroup 6 0x26c00483911859026e1c68c388013112c26380078136002400340cd97ca2f645f0844b072e2a9a04cc1bf03922f4a01ac131196e246405b80b3015217b43758039006a02640df81c9037a04d45eb80e90a4e056201ac3210dd600d406580c917962f1c5e287f3088d00d63758131196e02dc05980a9007200d408a8373047100d60a9844506420394098804d0072014c01a81070eba04f435186730c261ae4070846f0ab603342ab85550c76354c1988738819b2e7c5de80cd176d041e0748159025e00ac6a983691b8d0396038879081af148c22c83a8817f01bc21183f508063ec40a9840504ee0004375805107fe00e410280d70b6616fc2d685b1047e045418d803501ca31b46358c5f17ce3144585862f098e06fc1cb80bf084e001c633843d0a460ea2072c0e5020e249c62a84291619041e6268429161103965ef842915f5035e1fa840300023ec420282770dd6014409883ff0072081413d8af51afa096476e8ec5015202cc05b8919196e0394119406f8806000413b86eb040a00e4083818d01ae01bc76e8ec50467310c1c68be6831b00047d8827700a204c401c820500a6338c0eb825719622bd405480b3016e170c2d985bf0b5a126c11f8f410636223c7d784571891035e08380d707ea100c0008fb1080a09dc375805102620ffc01c820500de35f412c8edd1d8a02a405980b7123232dc072c18d01ca311c1c78be881cb032c1908153026a039407481590a4e2fac4938c6282b31fd41b3819e81cb032c09881bd046603942208be281cb0134339867101ca19ec5dc8159174108ce0398071174d04d60988ef70642054c02983ad087e23b4015863b01c203a40de852f0ce6155c09a418d89f630c206bcd7b05a6170406b413981922f1a083c00104ee081401c80330bda100c102827b0c42041a09ac07300e22e92083c039040a09dc02881311f622bd476e813500023bdc375827b080a0fd412c8cb7123202dc05980a9064217b4201815307fe041c31d8659066223b47d783ad1db2149c0c68139115d063609881bd036e06341c88b9a826b18d41954107880a00047d8827715ea014409883f5040a096465b8919016e02cc05483211dba35f413d85ed0806054c37583ff0072176c75c8a75020e04d42bd85590a4e06f409c81b7031a2eec5d98bb11736131c2258397018e001a0c6c0e5031a32f20e0c04d0896131c66582c717b106de5e4838d182d04e676e8131037a01342228139027a01c40728cbd04b619fc06486b517962f1c2238bc4827b2ea40e08b94827319b430983570e8504d62ab8bcc820f04c477b86eb064217b40a98053075a257401580e101d206f429781350aae19fc26286b514aa041c62e813d18c9041e30986cd185d038e35a81b68183029c1b4838880df0814019c5bf063a08fa000c405040a09dc4158af51dba3b146e1820504ee20ac7628d7d15ea00e412c80a31976013c75c859302a60c8476e827b00a20bc44498033098e112c20185cd14ea01bc1cb8ccb0d5a1ac435786a50cfa1aec5a981390276000404c81c907722cd459684f3175501be13b882b0072081412c80a31976013c2e485cd0806224c019844b00a20bc426384691d8a35f475c815305863b7413d83ff1be20afc2af8b01183e304c03780c10b7500ce449827710562bd401c820504b2028c65d815306423b746be827b00a20ffc019840307ea312c60e8c331672302422280cb01c62e5a019c89308d209dc4158af50072081412c80a31976013c0a980b701660c8476e8d7d04f6014409883ff006632f420183f50b9a1724083818306d20dc411982bf03fa10ec2b98559048e30e460a8c07175a2c1c3098527055230f447d42479b82342c58f80e11e31041e1028ec51afa013c75c8df08067100c33f869b0cf21a94449846905e2081413b882b1d8a35f401c8259014632ec0278eb90b26054c05b8edd04f601441fa80331872305459980cb0c2620f45a9842508460e5420e8c36806719e4352859307ea17342e48a75020e2cec253803316a60eec1ca83990846107462b4107839219e433a86a50cf601342228247165e300c07184a700660b2c08383bb0182068421180351605091e33f869b0cf6032c3098bab048e13b43c3489385e2081413b882b1d8a35f457a803904b2028c65d804f1d72164c0a982c3016e0c8476e827b00a20ffc20183f51126317c6158b3d1876303462680cb01c6129c01981c9172e04d421f86790d4a2d4c1dd839508461072449c4c7116e224c61a8c25181631440e480cb00e6110404d48b791ca04ec0e48b3691270e5c33c867f0d4a1ad45a98447168511a6102827710562bd401c825901520144098805307ea0ede32084df0e2218b42ae42f1840a09dc4158ec51afa2bd401c8259014632ec0278eb90b26054c190827b00a20ffc20183f50b9a17241db8a7505e2224a1dbcec51dba35f46358c31188e2d146088c610882032c0e480e300e6096a178cedd1afa22dc45f844b03920edc59f8c2d181e038c03982f104b50ede2258d7d0c2630145988c2100e6038c019839704b604d423486790d4a0eda45fcc3f0c26306245bcc5b0c26309a449c35711a91fce6468de08d9b308c2238c2885d30ba4177891481ef223c07b46a98a1a12fa2b1cc730979157e52a82ef118d157672d8e0689d713ac3f944fb9ef6)) (q (ReplayFast.packedGroup 6 0x1ad635a87c709e2254a35ac4e909ee1f22358cfa509d213c43fe46af8d5e292c27c88028d5f13b46204679892619e2356c1f31ba91a9e66e865e8d4b1804287857a8d4718b41ca83d11a3d1a6e0fb843e8a07140c03581f31e39150e2a184a68d1f0444015457b8a361524180857a8a7f15f42bb853f060119fe1df84728cfb3ac43e8467b861a36c233cce050e1919d61a889688ce70d4441d46718ab631e2336c3511319197e38a8ee08c7b041451684aa8c3f08bc77746138a723d1a2fbc4190bc517ae08e8da48bbb07a42ddc07f150516ce2588d50819b17c40668f8a8a9315247b4423f84ee14f479b40cd847e03322d7cae70ca515ee7a180b8894f129c328456389263534791853d1c7115860d4865e8abf18dc226862e8abb047469a455b814631ea2a9c65703a620b2297c0a5016a07e20cfcee5033e149e2a486548a1f0e0c78444fb8c62129c42141ed831206140f6815089bb0a24771865489a70ffc1424431849600aa02acd631362045c28881f3097e15f42bb80410862149402a409381a2024a006c00d0ac5001e0068006876f00341db44c7801a223a262c00d0c79129e006894c893700342ae448d801a1a9a240c00d1bc911de00687bc88e700344ae40bd801a02f222fc00d08bd11be0068bf088d300347c84457801a2922229c00d1c5911460068d1a889b0034562444b801a1e62223c00d15fd1116006848c888700346b24441801a343a21fc00d1ae910f600685ae885300342294427801a3472212c00d1c15107e0068cc28817003422843bb801a17da156c00d05590ee60068e7e821f003408743a9801a3b221ccc00d08e50e560068ec6871f0034666438d801a3a821afc00d06bd0e2e0068da686cf00343904365801a35ca1b0c00d1acd0d2e0068d4e85e70034179432b801a344a0f7c00d03dd0c860068c748173003405c4301801a11da015c00d00550bc60068c7285a714cc57942cb86fa33da163c58d1cb90b0e184837d1a590afe29e8d26855314f47918b7f0a59038e00685f11b0610547c780e305523ea414682f3194217aa154c5f1082a3e3c0ff82150c460b6c7c540e3801a02dc05280b501c509ee2f88ceb0ca21894311863b0a560c046fa42778be214f4083818d19d6189431d8df506023c8a13acd030a5909be1d98d490d9e1bbc5ff8e811f19096e4e38d3284af08640dcc0fb1a69033e240898b0afa102c06781b9154a00646444247801a3dc468b8e20847f0b6c10a82331691033667880cd1be908e60128e84846718941d480d719e908761b08f248403003479281971a4e10541b28dab0bce31f42428085810a10da0ebc0951b4600fc2dc41cb801a1a3c30f8a9483933bac06882fc838306fc1b28f24837f10547c185e70b0e0cba0decd271e5618a40db40f1820a03c20dbc4151f063c9c29641b58c7204d20c6c53d0c52188c29485dd020d05ce09c862e82b314cc6f9413d86a2073209dc6310a1e04d209cc00d19dd04d6006853d1b1e2534083411583ee3c02083c53d0ca103de7378e1d1f0903c67ae84aa81cb00341138ea10b1a223a071c4170bd503861bf85ff0ca503362c68f1a819717ec6db40c98dee3e32057c53d0aed02b62a584dc813f0f0c25b409b81ce052a04cc0f102950246139809a80b3182432840578c5a12f202ac0910375014e2f685d4801b00341a4835100ae1d2c02983710e49014e02b800d069202641a8874b015e1db402a805303420164272851b040205fc07d8d2a80b300341a4805701320d443a580af0eea1db40d08153015a027c02a8053188a061c07d81fd019201643b740af8a2a0474622405780aa015c0068351015e373c19c83090e9d02be31d84d306d202ba064c4e91a5502be31d80af001b003402b805501921d9419f877101960ce431d879281970c243bd40c9801a032204cc00d0132032c1ac834f1e221d92065c00d01321c7c1a88f110e2503261b4877a80b3150c02c40bf8a12061a04cc09906920d6438b40998ee20d1c38f400d80ae0154006878b0131003605680bf18fe18c428f800d0a661da4063c369051102fe2ec8775068a1d1a04dc269159d02662ec85ef1e2a37ec2698c7f0a3e1ca2006c5190019025e0ff86291a4d01ce1378ad080df124c6a540518bc617a416e8f28809b0e142a9403586fa3e2a019c8ff120e13a44804009843a2332003c0771bb9000600082c310563652000c00104ee081401c800700663b72003c051026209dc1028039000e35f40eb85bf02e608fa003c40304ee00043758fb1001214cc68483f500a204c45878153080a0ffc01c820500a6001c2e185b30b7e16b42d88659047e0c6c0b9836904ea095c05480b301ee013401a806f064a30e2026c06f009a01cc2b08a6b0696228a039c32517a101be264841e800f3ec41fa80510012072c201800102a6101413b86eb07fe081401c805304f62bd412c8ec5064202a40598099006a110c02684c9000e04ec06580c90cfe2f2c0718bc4809b01340658138809b110c0e5804d01ca2ee409e8b991746184c0398c76806b054c11981b7006a0e445f04035889a072c26480070276025c063867f0cf62f9435a81c080130fd420180011f62054c20282770dd601441ff820500de108c05f882b04f62bd46be82591dba00d400481b7018e0e2c5e94099836a041a004c099019a) (q (ReplayFast.packedGroup 6 0xdc43ec49a593be10ca4d0cb0b0a7a02bc09a8ae5162639b42978625000e3c8a3ecc9a1134a1f64598c51b16272c2c29e8135189e3da43128f231abe04bc6cc49ef833e02bc09a831f135318946828f2293430dc41b489ef161626844d589a51f3a1dc44d489f18c8a10546bf8db904320ebc6478daf02d2005c01e8b1304d51dc63b884e909e627c2597c40107f6323a4d0c36913de0d244d049ef93de15f6035857c934b0d244d249ff93fa3bfc42541218926048456c49ef86d21f62278c7e909e227ba4f0c4ff189d158e2868562819b17c431c8983019912ae25589e093d317c4066c0cd0ca10afe29e818d057e06dc35b49a9869226a24ecc9d913fe0e4c4f44857868e1efa0f2c1e503d6215a596c491013e1a3c69b4b278272122a47dc47d11f522ce2c082171165202e2f680968ffb0ecc2568e6e8fe31fc43fe839310152c7e0808902809302240244b1d877e1a3a58cc1491eda05fa589c62b063d15f608e8f870a2a06240c281d1190d0ff628d8f4487f30fdc2be406980d20ff41fc8ab8961717645854ab9957207e42be4b1181b60a0a585c369161518162c78604960f036c67044c39dd60bf2212c12308490ea61ed83a88493130c7c08249042d12f64da84bc95d72c1c25e460b9cee0bf406e843a8c0b04e4302807904c50e9e1d38c8b1d05017e305805e8b4b16946ad8596846308c42dc42a185422b9a302c6050272177c0548aea961f0b5c17e406580ca0622586c06503ee061a1d6c41907592c2e5098349135d17ce31185f284d717a413585e2961339b463c82850b8a097a400c0b301422002583c6291eae0bc2581c347136517ce2f985e29603009c57a4aff8166028417e4afb868e2112400c2fd1e9d1e3640088090ff6203454687ee8f1310643a1478387da101a3bfc77f0f061e34273878890570a6c4154af588322bb2141c283080d2bce7ab849a95d716341318c8b0c192b9e20985e895af0ecc520426584ca09c41368bec9597004413681a284cb2b2c1328ace95a337147d14acd8afe0772564c0a9111d22ce2dc82ad0e1d20ae7c085e484d70b7414d42638bca179c03d813880e701cc1318acd04d62fca039cbf700e62fba139c045105509a6139826904da2b5a139cad104e62fda00cc0270032049a445c88b026622ca257c101095d184e32085050286184a562c63b02692afe21383951b692956035847b14a91116293863b1b2217e4222441d8a4e18ec557853d020e09d422d841d0552009c0cc4aaf86fa397a553c63b020d045629386010a1e0e6408a80b893570d244d544838d660234241857c85c30b843294a55880e17141d1843280af015c18f49a19346269c4d483931341292e08e8e34815b126431c80ac949314541e785a10c5212ea522c4f30ad128e6274825a9467190c6294a2f8cb6101a493c92712a613b44ab47638a2201ac2e28762945b0ebc6a24a29833e18ba4efc3a3080d271e29e8db691d3144425c8189030a125c0f881508f8f1f1c27987cc87530f1c1d447698ed2049a3cdc8e90f350a3e178828f1b95102e05b840a92bb363c4ae46ad8a221ab22a1c6390a85067e313819e8cff362433f439f873e2aba32ec2d518f1154631c8550881702ac20542cd84fa1972001c2cd000520e61818ede8f371e6c41c47d986920d643ec474b8e86107405a812f0e95067e316819f1e4526f602283dc8e5318dc39449b7813a02a417e49b58c5a125c24a838d063d1ca622687288b13162472e40c1815203024d8c53d1e02262e6e9865492cf1254190495d8a7a18046db860308a1256e31b813492b321f427988768edf25643b789b692b313cc27689b4929b041417f492789e6241e2748966920307a47b548ff8312039c0c348fb879210ea476c3d1008612fa472c2f111aa049401583bf0019235628a84b90a2a384c23948cd92fe13cc4ac476f89d226f20d3c76f09e63a920d1cabf0346069c5c948898692222238bca450e2d22fe739895a8ecb2b243b248b787a20efc1d441ed822e14546cb849703d922d608e8f1691273a1c12048538a2a354a1b1c62310a5067e29e83630ca9063e0cf818f0a7a0a22447c20504b1219e2fc863b0a4e144422248538c5214f458e8106828b051419b4823870a208a41eceb90e1e20ee2fe841a90573aec09348078af6151c25348038c7616bc32982e106791fde3158f788feb050c7d945f9870617e46e147f3898a14a23c9c2f10f251f467c08eb88ef705bc2f741dd8c4618ac3148f7901ce052c05981dd0ef51f2605180b7091d1c4e7b987128f7b14bc2bc479986a2214a3c9c4731e091e462c08ec08f1735f476285e48f0f051c7bc477b8b0a09640b1477584b23b146d6477193be13b44f1476f947213b45174183830606140328b40890b0c842c183b888eb121423a80b88edb029405a81fc8ed3326475d45278c760e14293405586da015233fc5151a9a19fc6a94765900e13cc3fb475d9c3a16623a7c029003208f23a5cadd08b21d0a3a3c2150bcd1d0e2498ad88e530bc4317472590ce21ea390c385070611e2245c4930c5d11e623c848b01711c7e04484348e2f28a45194713916613b445a46f782820cca366c38301710dee00a84a286f30de41bd80b886cf00641b3468f82461a3a35dc3d7097212dc1e1847287af1254178847307ae12fa35ccaeb0971) (ReplayFast.packedGroup 6 0xeb2278c5d900d207942e8853f09e2110e22182e089e301a41b7831f144207942e8853f0a7201a44d081fb09d613c43c6453989ca0b821eec22f19ce0f7401184bc83cb14fc1b780691b1215e47978111024612ac47a86310ac607ec29c84d315f6079458145798a7e124c580831f1a0e35122bbc263107617a229fc5d9095f01a44fc42e18fd6276c4f58a07095e213212fc25f1f3e0b8229cc85711e107960f285ba89e32c0c57d81e515f22ca403f8b1e89a71efc3f787a10bba2022261ca47196a194a243c5d1090d0eb61d68578890f05341d044258536324c05980b70bfe1092227c29b1926325c05980b7084b3ebc32c43ad880215da1d0c1fb09d61e34290827e829f053c32a406986de01a2168c3a915090a86380873a80d317440344295890e33ea124c45b04e906e62c88e08834f13141d640e584c601e409c85f7005502d62f880b513d218843118ee91be902d64f4844f0be501a62eb85c50fb2039426180690372139405a84e509220c7425c40b5892212e4088812306060da46da84b70c0a0e842c8824b05a2134a034c4c3034e1f641818069016a007c05380c104f20cea05ac069045e089c0dc80e509ca0bc425c8b1d09ca12da034c4c306d2283c3ec80e51a6a044409183690986069c0dc84e5060618147ab82a100d209241258f35042e189425b8ad1016a32fc19d4249824604443028f57163a1092034c7d901ca0da469a81230222130c3028f57054206e40d3837109ca0c0c2498aed0f1214e4124824b04c60a5403486ae8987069c3ec80e50372139426184f1044e08bc3058b2d0a7e2acc1b489f68c1736147ad877689e303943ec83030986069c1b88d3506d2048c08883ab0eee23d44fb44c38fb20c0c31d81a701ca130c278860b04f23cd2305c63b1932182a278c4c30372069c3ec80e506e20c0c69a83690222211c27844c38372069c3ec80e50c76139418184c3044e08bc29f801f0c1709e4770453f860623d41788111097114e66c48d4d0f121a3a261c1a70fb2039431d83031a6a0da4091811111ea12ac3bb41a781ca06e42728369023a353425c8777136903962e2836901ca069c507444b882216446d942d195fe0b4465c8163042d069e1b48371034e1f640dc86430985069e1b480e5034e27da17ec301050506fe31d83831965069e3ec837101ca06e42728b0b195a1dc2072c36905fa0dc43ec81b901ca069c35883030a7e089c1178af30c5213940df860b0a723be4225460b8eca0d643f8453f81ca27ec3ec8d3501f60dc40dc80e5034e1ac427281bf1326182c3b241a7834e0bf607289fa834f1f6407281b909ca069c18e82270c3e0dc417e86051eae12f611384c515ea0e3217ec13f097a0614311800110560ccc17182db0bc9069e3ec80e516260dc430f81b9060634d408586051eae14fc3128aed083200ac1258217052a069c03583fd05fa0a12305c9dd0ffa27b229fc4c704961a4410b40e581ca06e43ec864306e2130e40584438c76139409a83ab09d503963ec81b90c3e190c0728443044e0c7431d84e5060612f43bb8182897b04fc33d80010309110e30f863b09ca0c0c69a810b088634fc7358143049628d40c1826300f6193c64185e8888718ec3bb8139030618bc0148c84830704e40158dbf0bc617a42ff829a81cb187c1b8863b09ca0c0c00283ab0efe110c11380e5098a042c09f818319bd110e035861f060634d40858139098e00a412582850392130c05280dd07da101c6b483dc837317141b484bd1202110c50781b90926362425e822f044e110c3ec837106062c04347853f082a3c94693826b1a1a188c19c8337049a3bca29fcaeb09262c0468344bd8fb206e469a811d088612f2150cd35023a0dc418182a10d1e092c79a82170c4a0a541e486ff0c1610141424069892634c471e80690a7e31e414244bd86b21fb2221c3690fb218ec0dc8371060612f44ea8219044e095c249848b0886398c56c44439b12122c6a28c990885275625e87d9060606e41b88d350222047442389f687870f0c6df84ee908f18ec4f0848b0e863ce41258e62897b12f442389018432095a25ec847045e1f6431d81b906e20c0c6c4849309562c0408884bd00de341a423c7d903720c0c69a81230222047442348f58c7604e43178f3504960bc2423c63b0956202e1ac87e88957362459341b986e206e212bcd7f13e906fe1818fa7082a0c7c113826b0c52188c7928d271a1a06fc77b41b986d2095c4fd81b904af17141b487d904ae1f641d588f50fb218ec255830310162a9c002818d0bda08bc32f8d35048a03ec32287031a561b9c2d389e489570da425589fb095606e63ec86450dfa06e450489ed13e2096c4ee44ab8b8a211c25545438a0a150a255c7d904af34cc36e86bf13ea165c12b84aa908f1f6430f8847000b00145854847908e23d63ec884b9a6606e636e8a030b2e279c10c81b91a55211e3ec880b8c8a1c0c38286630daa211c4f889ff140a23d4299880b0ba9211e42389d91409211e37e87050daa0c0c4238d2b01f60c7c10c876b13ae27f4480884a908f278c423890113a92c4e69f8e6b093209347798d249617397c293853d154e0e0c68a827493bf1054113826b0c3e0c0c07284c5027e3bdc69381bf969206fa002c63b0606149c29e8aa71b1e063413a84c7000a089c77a47d986d2))))) (q (q (q (ReplayFast.packedGroup 6 0x27da210c36f001a1804278850f0afa15e43148551000a17743a780150c1614342518f831b1e149c31d83030cbe20a4210460b8afa00142ee80150e9e00342bc855109e214342518f3f083917762df800d8af2182c2908497092615f42788303000a003431d85dc801b1ddc006460b86de182c2be84f10c760c0c00280150c36397c3798ee08c3715f43058005002a1d3c2bc850d0945182e2bc857d09e218ec3148527013208ac302c6290606001432f891904b115ae2b58399070619522feccf307fe37e2153c4eb03f601cc56f8243177e2f0c1538bca8be7038c0dc457986de15e427885f30afa0c0c00280151e7217f428380628bfb0c0c31d862f0b5a0ce22fbc0a10aaa0be405584288be715e42be836f09e218ec1818005002a17762ed85f9111e3b8205ac0050e9e164405a85da884311ec2198def08420cac78042cf800a0b3a121c2430f4502860508a6e8b9f18ec19e86f90ca90b3e1678ec48afb34d4278457989e20c0c31d862f0b3a34d22b1c0ab0c1115461b785508aa71e846bf879c8aa30da4278863b060628d42a884d50c52197a2a8c4f10c76130a29fc0cb0a46344229cc079087210ec70c838f070a370a26ac63b16923ca42ff8dc2899b133426a840689e30da415d43bb8c36037c1dd44798be211e431041bb993a06ea271c10b023200aa269c297017112f61048d00895f28044f584e713e5121e2ff85fd01710fb631b85fb0196194c1f68f3a89070dbc4f4445f9042207c40e839310350c6e31c84990a9619ac32a82e30c12154422d84e285a312442c08de705a2390c2dc831b1d45113e28d8134875336242bf83a909150fb622c8d10874b0e3c21a43a194a229942738a3e871b34ac4f342bb800a0aec1ab8888865302bc4d48134860f363c05789ef1a0a11a479143058dd635ac65d42bb857622a2169c4e713750aee1a289ac8567191437e86bf0952227212fc357114108be00285da844f1c4c46788c509ce22ea0dcc5f108fa188477387f90aaa33ac16a882c819303247b541a78c420aec159843b008e098a006c22b046e0f3c00640d5880e035455c417f946e0ecc50d40e58bf6039208acd8f154e04542fd841c80df161c2fd83291c360e9425140058b8a0012034c49300de362473c868e800b17641b48371000a0e8202bc63b1045014e00c8f99037100ee04d8338800b175c1b781a700ae014c30f83030c7600ec03484af082200140bf80fb021604743be884d11f22844500825f005607a4362824b0d420cd41bb8d1882ff015c02984af0076104431d80690efa34d411383031a86187c01d84c7071a277c64c412185421682029c053063a014c1178227043200ec25780690ba204840bf8a0d0efa213450389eb13e6280420a84c50ed6139c169852882ff12bc45a80568243014c1178227095e015c6c784c51e46357c28d8d9880a7015c090810b023203ec01d8a4b095e01a40bf8a0d0efa23e4508825f082a04e436085e30cc6014a0bfc0570a3627ba090c4af00ae0484035817e84bf27ac4f98d5d1401048601d831f060a0c1c23d825f07fa2a941e682ac80af069c03483ed00ae13ac29081fb152e21243f540578076015c11384af08223624347806e80af00ec0348057095e048420a8a0c87db01a401d847b13f214f415f83ec8843108464487bc84bf00ec18f8627060a37bc12f865b050a03445878cff0ca5110e2868d57079214342418dee87db3c0429783ec884b360c2c7818287db39b4304855287bb3c2c304403b86e20da401d43ad944a290c5468a6a8077176401d83a180d2284a01dc03b0bb2069e0348aa913f1014656289f8807717640348a0d0bb200ec0288119095e0eb40d385d1023a01a41d043ad895e00ec028811d00d2174459883a193e6276c5038a01151a27aa18cca4d14763574530431795ae288a093c51b100d01462ec8051024d05fe58c836f063e189c182830704be20041428151051205fc2a6855b06c909d622d865080a3175c028803b0a7e34d413c82270c3e18ec181867b066a12f40728385065e01ec13a41a784ee0012028c5d900a105260d3802a80a305242e883170076175c0358b19095e014411783191a7236641ee84bd0ab61db40138ce107da2c4218cc4e500d217440a4803b0bae01ac58c84af00a208bc11384c506de086418c817f0262357c2958533140e1dac36484cb13e50c662ad8e7b05360c642f686530c46179218cca070ed61bbc50885d511f101461b7831f0c5a189c3158305060e097c0288801050a105c0a882891dd60d940bf42fd949e28f42738a62829300ec598803b062e17441b7831900d634e46cc81f703e205240a88025004e0c1c673831f1f260bf4311844f094e179c2a385ff0af50bf622f85e30bfe0bf218cc51b00750c5e2be803a846317a42f185ff1add07963a58dbf0e8505360fd84d28077176401d812780d22832031c63b066e374432a4057863e18b425c83fb00ad00ee093831903ca049c1838303029a0c1431680690a7e067c576807b083200ac01d85d900c60e8201dc0690b9e08c401d848685c320f41ce870e83cb049c0f28d89062e0c6445b805683cb049c18c8127060a18ac313862d06de109418b80510bca015c2fe8dc4824f17640f2853f0ba213c42eb831d00d20dbc221812709d60b82093cf990a7a06a409380371612) (ReplayFast.packedGroup 6 0x2c8403481fb009a18ec0798721099a1942034c00d052a009a029c36f00c613c402c8027001a27843af83031b6a38941f785f90046001403482f9195e32a412f805280d3003467684f10c760c0c19a800d07de07ec2488db50ebe013479784ff096e01a438080210b2101a62fc80b90e420ffc06f40638b92009a02cc4f1001a009c3af85f9009a008c31d8303000a0b1c6c180b900b23e6423c82f7195e3ba406e80cd19e20c0c21d885d0672051c1564059860636d42c7868e804f008c18e8027001a0c6c01389f680a7235c1aa814c804f008c117800d09e218ec16880a080470dbc278800d004615f41d5802713ee13c40068005002a01342fc80cd1b0617c423a81a6804f1724011c0050bb6009c2be84f1001a008c0568d85028e1212011c57d09e20034011803b9bce1de2013c57d043213c4006830309ca009c029803b1b663e74105844a80a700142be8027002a0864278800d0606014c6d9854b0b9e19ac1c284fd03323d52029c4e50077095c4fc40278afa13c4013800c80470c0c24280230771009e31d8303066a0ce41c184d1028e133c32884850b02158a011c63b01f2051c0ce8385067900361b4800d063a13c401185f9001a001402c8f99004e170412c4027801a13c4011863b0606009c65583850075009e1b780d5001a016427880230c760014013847d0b9217cc3b4804519c9009e27883030c76003402c8f99004e0354011800500c6014c7c58df5070a18a404d8f7880a7003400c89bd0a4213c42fc863b060600143b48053006e0b241538e8305f203742034063801a13c431d8303000a2b3432f405989e2008c2fc800d0c760c0c0028111024601641b783c31e72018c51a83850a0e033c0b385f500d217da0b3c36f09e20c0c31d8123078617e40028f7904b217cc25884930966008442d84750cb62692067c36f09e20c0c31d83c31b2200ac108850d091637d40674059801a13c4181863b004601640f289f681e718741dd40ed8bba18ba02cc123022212ac2414023801a0c74278863b001a008c02c81670606069407d80ed09d60e3450640ed81da016427880f30b622a9a079c00d09e20c0c31d802300b203b400c80f2834b00642c38fa71c11035627880d50019059e1b780ed00b2008c006800505f63cbc51a8f3f02ce148427582ab04860d5c488416789e20c0c31d805901da28d479f800d0046006420e80f3990a1182076c36f09e2016400680231f3218ec181800505f6009c0768521054e2d1c73840ed8a4e026c73840278536324c01340d58c760c0c293803a804f009c19e40a18b0209cc2dc405989e200340118f990c760c0c002805904b23b74059809b066d0166006800509e218ec181805901da039c7bc405989e218ec1818ee080470dbc01140278166026a011c4f1060600340118367014218ec013862909260fb402c82530cbd01663bc868e804f008c278800d0246044431d83030c5e157c2c38778804708bc27880a103f6009c00681110c760c0c06a802306ce35842bf84b300b203cc190865f014e00040a581670e3903ce006811109e20c0c01380d50046358425983e081ab3cb469783d512cd008e0068123022213c431d8303004612ac0f24023801a0444278863b06060014011862f092a03541908ac90cbd035600684f1060618ec011862f073e1682011c4f100460032050c00d0246110c01384f1158a0034181863b0a4e04440a580a106ce03cc1cf8629000a048c1828d8b034a130c18e865f1b9a16d434780d50ade059c38c41a589e22b14181800d06ce149c6c5854708363442079c123022212dc1af809d07ee2ae2050c0050bb613c431d8527004e0c0c006811102962b1400280f30c520e7c24a8059100602842d040f3879e12da050c6f30cbd01666f383210b71009e278800d0246044431d8303096218bc01385871cf21de43944027800a009c2ed4047800a1c2a013c4f1060618ec00684b10c5e008e00281dc801b0da41b7800d0b8213c42bc8629001a17e431d8303000a1082006c57900b2128430584f10c76003402380231aae13ac0fd8303014206942be800509e218ec2bc8629004e0c0c01f86a6814315f4305800d008e009c6ab84f109d608642a985790c52011c0fd800d0c76028413f809903be0e1432a40a1800a17f202cc0050af2003402380271aae0dea013c5bf004700142ed80470af218a46ed802315c611a2011c5790c52011c6ed82370c1603cc278800d0c760d6c01180270542023405180a501420162150c3cb10b5008e01186291bb608dc11584f10c760c0c25182a1074e36fc292809910060e0c1c78a2f0869149631d80b3070a16ba1adc579000a18a40238ddb045613c431d83030f16197a011c01f0046128a079c00d1aae011e1b786050aa215e40798f3f001a13c431d8303000a011c30581fb09d615f410c8a21002a0d6c0d2c1a51a1a14940cc83850cb216c419e435b89d6154c506835b08bd182e0238605001a15e42788005158a0dea023c4f10af2181400686290c7634d418180050cbe337402384be8c0b16fc079c4f10af218a431d8303000a03cc2fc8421884215f22eec21705e103ce079822e8843223c32f40f38af218a4278863b060600142be822b0cbe181437980f300c50dee2be874f06f508ce119870e801b15e4210852109261544006850f9e7e)) (q (ReplayFast.packedGroup 6 0x35c2f1405380c6075c2c085b91bce028408a863b1f1617441e983c1072a18bc091814d0bda2c846be82fb07f6013c321808303c60d5c029414d8bc6035c32c41239bce0e542c087911b661ccc6be857682430d5c3894063809e190c2e88d77009e0dd4050806306fa045208cce3309d221e2031c1d70b0203942dc83f70ba2172417d8a2b1bce02840318527090e370a031c0a10b720f4c6f383c1072a16042e485d102323e8414c80628233379c2c0838b0f1638c208ac5d1009e042e32188ee81f314542e885c9079e29242d0811b021a18ac31185850b0603cc2138c8b074e05bc04e8aa281e718a43fb40e587fe168206fc3fb0b4103761ed83c7157d03567998d4d1aa60e743a540cd86163732064c3fb07f102ee1fb8e0281070ffc1fd818911fe11b202dc08300b502d60c4818503a20542050c04f146501be0a08cbe809f0d5c027406384a21f4202cc643001a001445e84e9118d013e321800d000a0da445540399cd634fc78e8063198d00ce321800d000a3b5a017c3690c860aea011c8bd043e241200cc1f11ed2077c0c0400d86e20032008c3570f6100361b480230b820014278800d0046004473588390606050c31d8f791afa08446fa849913ed004601185c106de0014066801109e200340118019009e001402c80150c760c0c2fc80571b0600cc23c831d007232740c44011800a0334278800d060618ec00280230bf20164447833902e2013c00c8e9b002a01bc3b0817700ae06646b782c91d0617cc6c185f1144202e405d8011000a22a4565884c80230d5c22f81a30022099c01780030cce080c54d406f8c7614f413b8135083a1d847074059801a13c469a863b0606008c00c8eef021600cc5068357000a2292019c5f1084a09ec2f185230c5d0066027802309e2003431d8303000a00cc00a874f00320164251862f041212f40dc80b480b301640068023006613c42fc8d6f023a12e43148df513ed01660068023009e00cc00c84f10c760c0c00285f90e9e005402b85f70ca217c425e851509450066002874f002a13c42fc83030c76146c22289e9097a128c4338013003100ce278863b0606008c002800d00ae17e469a8033067205b466a85f70ca217c44fb404f8b92008e1b7800d0046013c2788e6b0286094c002806f00b208f42848e8680b313c41818023001a013c73582530b1234d42718aa90eed013e1b784f10c7600340118059009e03240028115060601bc05080fb023233745708e711e7e05c40b782fb01aa235c1d0826881ab01141c640a180b2008c278800d01aa028400085b1030a141c6e140a189e20034181805900de18ec011804f0192045419a80a11e7e2834002804510950356278800d00de18ec0118059009e032427280dd146a16b479e80d481bb01bc27284f10606003402c863b0046013c064833501423cfc06ac84b1419033e174886c819b28341ab88a48193001408e8e9b07523512037c5bf0045013e0028059004601bc01080130b7e013a037c4f1001a008c35283ed13ed0166278800d06de0c0c0118eef1a6a042c037800505f6032412980e50c7616b402c40c989e2003408a836f1a6a042c08e8eef0c760c0c00283351ce205bc0b880a1019201d43bf826905561c9a064c303089a111c10b84c4814332d429f84d480df0dbc0378a35004616b479e89f680df13c4181800d004634d408e810b0c760cd4738806f13ed01a61c7843a809b196c3598f1c80470014278800d00462c14735863b0606050c7bc88390bb612641088d7d1bb608cc4fb4023800a008c2ed40339a6a047431d80050066141c3298ec50472083a019c303000a0cc47bc82391db9008e01184f10606003402b863b000a00cc379822b111e08dc1988ec5015202dc09f86590642109c7d7849f0c5d00ce278800d06de008c18180570c76001469a8eef023a042c026862f1bb604842d0849f1e5e018c1fd83ff07ee0c1c019406381520944271403385f635f412c80210066229403183570741018e15588f680670bec13185e90bda121c06b80df0caa078c1bb805300c61cbc257869f0065018e1558357121e23f4064891480a7089c155886b10d20324432404d8422109c0548258804700142ed84f10c760c0c0068339004605bc0b881190cf60134183805304560e9c11584f10c760c0c2ce859f098e101c04e80ab15c6123a029c4f1001a008c31d8303067205c4026800506de0bec0b6816f0232015c33d8199066a0e0c0298063143e2b8c1c789a480c713c431d8303066a0e0c14f859b0c5e085c3bc84c480a7379c2dc88b319a60fdc79780df0172121c20b8214809b0034011811909e218ec33d830300a608ac1b7804c80a713c4006863b0606008c08e867b024216044fb4023800a176c2788053060618ec006867b06de34d411582370046167402cc779098d014e27883030c76003433d836f1a6a08ac11b804d804627da022c357044d008e6f381828033013c010863b024d00361b4836f001a13c41d58023146a143c00c4023801a13c41d5800d003227dc2c385fb0b79006627880050032008c10286f31d8a370a011c4f10046006431d80050afa3e64013cedd1d8a194a011c00500320034278863b060636d42488211059e3b7432940198046014c7cc801900b213c4013800d0c76018c3b48591002600dc022803d1db6) (q (ReplayFast.packedGroup 6 0x190c0b780450046014c0f2818706a225a44bf894909da38ec10b8533131a264449c81cd0be2387a0f2c13d00a6008c0c383511da226443ad827a808b0794022401186b200420f2c64302df0034002802300a60d5c469404586a207341a8802300a601143ad818706ae3b440b7887e838b0bcc23c418780a6008c49240458046014c1a8835710fe01142eb8186808b0d440298023124a01143098972830f25fc4a488cd042e26320c0c24b0d8d05be2f084911dfa1ffc1f2810d090101160298ed10047011401180050c8600341ab88b0808b008c32187c510ea00bc022816f00d6171401a863b06a220cc4a38943129607a427686451c761c0c38385330dce1a8449783091c3e08bc0c3417594fe05d453c416f8046190c3e2802f0a1205bc6568351128905be0118034808b008c3a986430f8a21d4017806b006a18ec151403586a22542011c1e5005e190c0c08035000a00342ae836f0262011412d80231afd04c61b48643001a34fc73582df198e3bcc2848e2b07ea3c7201ac18103ca00bc1a8816f006a04c40e284ed0eae078c31d89651266073424983091a461ffc0b941e389da25ba0e2c4a506a21d644c4863b12e2097c49b81cd09260f441848d2302e5061e1428e65066904c6098839309da254a098c90712ad00d601781e506a20d5c0c0825b006a04c40c38f31075e214c43d418784b60d4479885d7075e214c133897903d2085a098cf31075e097a01ac25b06a208544ab88350c7607a410b8645027a04c401a818682df0d5c1a8818103ca00bc28481c502de1cb44ac416f805e07940c0806b11c6156c3b68f6d02de00bc0c081e50a120d4410a8cad12e20e4c4aa41c5805e06041a8825b038a06741348e32838b0794017806b11c6156c3b68f6d03c605be2f08b2310820f941b281c502dd078e47181e312ae085c2eb813084d30fac033420f838a00aa0c0c1e5005e07ec0c080051a6a09a41b78f2f06b20d5c56f85bb0f4506060f2802f0c8635dc409835101421e6c1c9879903022b4c10b820e83030d441ac81810f95083e2eb89ca83cb00bc0f282730aba0d441ab820f0c7606d443d802f03ca09cc2ae820f0c760d4403582a1024e3d6c3a8420f86a2157432188ef0aba25f42ae867f0616092c0e6820f12810a8e09382a1870609346e182d7050909ee31d8127014609da139c1e5005e190c01988130c7606d41ac83510f950796017864304e609ec1ab82a1001a079445e805904b50a8632188ef1c66067412d81191be203ac0fb827684f709cc017835104f60a56002827f052a146c5628954853f06fc0934295800a096c27284e9158a259213fc9631d9e096a13dc0050c2625f4165893484ef149c31d84870ca2370c2a386cc84e700bc32180330f32204c1ac825b09ca054456282cb0fd109a61ac879683cb34fc0f282df1cd5091e31d8034812b18ec29385f11b0602520dac49306c628a204ac5f9048e1942017c095005e375a04ac351000a190c0da860f175e0e4c7148349085607a42eb8929042e13b412b8d9b0c72186432180051226183c5d78349085607a428a85d71252085c276825709221ffc23388df012a0bb403f8a8715122a0c06c840b091d099e41b88531069097e4ab885312e106d61a881b4848701fc34a41b58c86001448981b50a222ebc6cd83ef0a92321c586806b11d22bc407d811b021a078c1a48643122614442a484a5135610ac3a6848711ca070c46f807f035e1a1c36b8595075e090a0dac0050c862ebc714825b09d206d412bc35104ad06d612d84e5000a190c6cd81b51c4d095e1a4891e8487247458d89208473221c6bf423386861dba117c5ed1ea1089e111835c842f19847b542159312258c1c98950830f061c49841e583ca1512107c58f1f41082600288388407001458240cd8b160332100c58d15cd027e24a809e83cb3c1c0064047808e1c320e0c2d50c0d06f610081c10379077643a88ae837315846a64187925e0e4c4a383b31b7104c64c2839312bd019e2488641028617843ff8f7907ca0e52031c48900ce28aa029c5bf009e190c029806281430d445b14053814205f402940a18ba2013c05085b91101028602780a10372069a06bc2ad0fe502861d7804f0c8602842e88e331bfe13cc0b340a18b02014c050804f0c8617242e883ff07e20fdc1fd8d770aea035c0f9853310f204640c381310cc906e61b68052834b0e0c1268eb681af050c59284db01ae3e220ccc53b082e3302029c053009e0376321806280a7014c050804f01ba06940cc81a786a224ea0ccc63b06120df47ad8b9d066e066415141a5809e068a07cc87909da37fa06ec1a500a6028406e80f8834b014c1e78d310c5216820d1c351133506761ab872a8333124c18788d48307285c2768a18830327842a58cd71cea13f470f40dd9bce16e43c880dc82df1244280848c822b092c7284053809e04f40278053022a013c0b785d11c6505be2dc83af02cf19140b386fc80a7186402941678d7e12a20a8c3510d6905363cf8d2a80a7014c027813c82470d444bb41158ba20462029c04f0c86014c031c5d11aed014e03185810b72379c050804f00a6045431d838306fa17242e880e507e20f4c1e083fb072a18bc06b8e2b024600945408121029a141c0c2414d85f616e41d780730565048e2c08de70536131c17040d7865e) (ReplayFast.packedGroup 6 0x70c02285931922070c02286430046045c1b681e10bae03e20f0c6450dfa36e4516816e8387190c02281c300461cd41d783d101da07846ff887909da3cc20f0c51500d6092c0f08284838714544768593008a0904103820b0052009410c8515027a35fc13185e908b6106c6a6867901f6070a0f0c1171946062432e8b20838718ec2cb86e50d320c540f1898882170ef4100841305720a341d2405b84e2016a073c8251106230c4a688b8812b18ec093838306690226293863b0ad501b625b877b097d01161b7820d06de011202cc35700b10116073806d033a0114352810a810f02241e68dee80db039c08580450b26190c07385db012a37c2022c36f01ce190c6bb8619008a170432180e711de0114036808701ce11f471982150c8a1bf435f84a9075e067409e85f90c763e2c2f881e10386205c1c282cd05e619ec207871f1915021e073829480db039c022819d0b82190c0738515008a084c71a83c90dfe11f467488fb0c4a18b41d18087080e01b419c891911de015c15e842884270dcc01180e704f101161b78045041b039c7b140458c320dbc2c9864301ce0a0c15382130bb60dcc1b58045027a0334185820d1ad9084e2ed863f0a2a38d41e486ff1df618b41eb836b019a083414582911ce2084c0348b47071e021c13380b8854f0a0c1b98022854708646bf428381ce0a0a14ac64303ba37fc1c98e3285070dbc13cc643043221e46ff84ed1afd084e059814104260ce213ac62d0d7107862f88d811f1619440f08474834f0e1437b40e786e6039a0a8ca8b00b629fa091c36d125d047e03582751d7e3adc65c828481cf186407340eb800a03ac03582751d6e0d2c1424115850609340d340e7823e001409180e70c8604541268151102600140738123023e045412681510a3629541d782791e6105463218151034f18ec6c98126822b047c002812301ce190c14a881301ce048c08f829508f6001428d806b14aa0ebc04183cd077a07c40fb81a7050a3cc41b5811484f30d44767411599720ccc0b1813f000a0d443c281cd072a045401541a7800a09e400f867b027e18943118333034e0de42068e9e834f32fc21e85e5034d0a560028643050605462a781510c8a1bf46a483af1bde021c13b813c8507149c31d847b0a3601ac33d8cd914aa15cc0fb83bd0a8e09e41508457065610da13cc225088211dc03a8436823f001409180e70c8609e440980050c76047c1414279800a039c2eb8145024635fc03582950432001414282e506d609e214ac24b05070dac022c1450c8a1c1436a86fd0dba165409e83af06a224d43a88937082238dc02284a1005509fe31d8005050a0b9413c827d86fa2e7213cc1450c8a1c0c33186fd0dba165409e83af06a224d449e8fad191d048e073802304f2008c002864304fa048c13a88130c860b2c3194123800a190c09187990f8a054412d412384fa001401ac03502461d4c1a88294806b001401a835104fd048e28d8ac504f6048a13ec0050046190c0dc82750f321f141c980a084eb19040028efd0cf61ce20dcc023043235fc0a2c351124d039e1b980e6823f0094185824b1dc1043e1e48853021d03b617888d481cf001407380ed1aaa2cbc09e40ed800a039c32180ed1026043e1e48efb00d6145471a84b7013e0434314862d07ae11dc1258115050a0b6442d40ed87923bec002863b01da043c20084330876021c044813d081e104c1ca81bf11ea02e41c28144821f03b431d83c91df633b400284b7013e355c314862d092e197c0df812508ee09f4044836b0a720b02076c63b07923bec03585151c6a12dc04f810d023618a431683d708ee045412580ed10b60adc14240e7821e00140118219044a08b413c811f1b1219fc472830d0b2e1b84381864509ca354c6a681b907e2039c1db833306721934357411f8c320ab400280230432043c6bf811f03070d44569411f821e008c10c85d71afe139431d811f04f2171433d818307ee12da0c1c0230432001431d8515045a08943b58d7f0dde04f40c18283077e09d4015418387be13841d3862b0bc617b42d2818306a226547c68980823f125c24a82a2821f14340028643054e0acc2a7811f07a20efc351810f049608946b6813c823f0acc69886a90c4a18a43168497092a047c2188f34856701ac35642a78a1a001432182b300460a9c1128ac50cfe204a159c50d000a33b41e486ff1aae37bc52a8c00854f008c13c82a7055b001474f42a7804608b4112800504ea149c1f7863b11ca0bc438a867b1a8e026c78942a3804611dc13ac36b0eed09ce2078455086509a622b827484cf176c1f4840680370fec00d422f81720e3c66442158e260d4c49341e58f8e13dc27c8956805f00bc3218217001a08bc307821509e613b40f28e28842b00bc10a82170c8600345ed8bf91c4d08561a48643042e003471482150c86085c0068dd7135600bc0b383af0bae24a432287031c4e097e3318096842b190c10b800d042908be01789ab042e0afc321800d1c4d085e3218899000a366a10ac8311a56268a0f2cced04ad06f60828314812f10546478daf1df6118c06986150bda025c7d485e70a9a134a071cd830be2038c0ff86290c4606f47c54187991e36bc23f80b082df1dac49a822311e5011604483cd1b5d008e0298023008a05bc00288ac82df014c01185b7008b)))) (q (q (ReplayFast.packedGroup 6 0x2852032c5950dc61b0c2548df712c101165348a5314462904759875d1f35008e00c8013000a176401180471dfa238c04b80fb011e01e2011c3ad14ad008631d827c8033008400c80230c7601ac0938055045a0a82011c0191d5e004c0108023023603b4185807514e9008e2888f05097e125c24a83d108ee008c3c940218032008428886bb008e1d8a010c0130032008408d804500ab02c418580ec808b004c00c8eaf008a297c01080551e5e018c757806514ea3abc0cc83791425011600c801300423abc02a8f2f000a0a0402240658042046c076824b066605b406488528043144478286250c5a008429384a7037e151c05c81f700c900866d28eaf14bd006600c80130bb20084087806f0142297405bc51506d60352050c10d02360014050802911c90286086811b08e611dc1ca8e6880df008400c85c50a2a01ac0c28189027e05042ad876d1d9a07f406d806f077e0f4423b820e8047092c147802280eb08947344021803201d4010863b0a2a01ac71a86ff079233b404f86bb0236043405b862d0496015c0df8335071e101c2e28f7708ba20b2010c07500262fe401040758032004c03a85c5000a028408d810d06ea02de31d800506fa2e7412588e4814301ac28a85171a9a06240c2876d03a207f406d813f033601bc1df83d1005627e452e82991eb101d62ec80130032001403a80fb1e5e01e6022886114d6267c48b8a25043207a412140758a2a353452f406f8976135c203404590c2267c48b82271449008e1258dcb164201bc2f740198026006428b8fb906da27e2010c5d914bd006600985d91f72297a009c5930c86011400c80210026007c03a8079047a008c6bb8cf91a69008e2c980450032004c0108079047a02841b88f650045028603c80751ec501e603a80190c8600142a74075803201d4027819c80eb164c0228019002600840028241003e028405b875500ea13a47a58503025a3bf203ac7490b26004c010824100ea01e405d80231b2226dc28d82aa81771d54754825b0ea502de02a802319da01543b180228143001400c878101421d542798019000a1e04050875507261d4c32286fd1a920ebc77d40a180321e042c98045002600841208d890142008c05b86fd0c8a13b46768f4a816f011400c8e9f1eb605ba050cd8906da1dda039c2231d19006600c8033003201cc1a883590c86204c3e58aaf0f8501ce00c80a10c8601cc0fd8045016e0d441ac879b01761e640f283930f8a204c0a68f9d0f9502ee1a883590f76190c66d8ced00461f1451085ba816f006403981fb03060d441ac879b1afe2a5c10c87cb027a2cbc011407380320d441ac836d0f8500660398131003100e671583f5007101ce05b8643017601cc00c40bb816e190c6ff8593008a006401a80b71c6613cc1a8823905863b0a05bc593008a006401a80b70176150c066c1430a0a2c3447181f1023e093405c854107ce1fd205dc0b70b26011400c8035008e050c1a888e31dfa14242ad876d01f603ac122824f017635e406688bf058605bc14d86e90b52169c1ef85ed0e2217940e640cd9a56255205dc35112c602ec2798988817734ac74e40b78032011c04bc1430c823bf42848109022600ac22983e509bd01ce2a188ee808f0c2c0c0403599da12442808ca5028619040118e87008d0066027803500e6046400c804506a20d5c28d82390c7604d443d401980e600d43218dff00320d5c02281191c66191437e86bf06a212a41d787030cc6190c55582390c763b0c3928df106fa0db404b8f8b01cd02c631d829e812b11ec28d89a4811b105464784711f4618a47928d2703b63bb2039c35100e6023413d81cc811b175c1a881cd008a00d42e28351028a191437e8d7f00321c0c6a483af04321bec64d86e700e618ec0358069011a09144ba85a70bda05bc184837d1c3e25940ac8336811b086413f40698c7601ac20a8c8f1b5e11fc034824d049608bc0a083851c1a3bdc135406980d20a12039c3510b8a01ac01a801900e63b3c32286fd0dba11ec28d89a5075e1652039c1a3006a051432286fd003235241d78e9f00e611f46474073803200d403585c5008a051432286fd1afe0864039824d1a920ebc74f8415191e023423886231f45023620a8c8f08e20e3c3068e0d0e8d01ce0a286450dfa011414285d71a920ebc0348daf1d3d01a606881c919fe058a01ac019008a00d403485151c6a23ec1e4809f0cb602c42e0805880d3190c2c980690bb6006428a86ff0c4a1aec18583c917f2011403482fb10f2164c11d864304a60334738833500da0b6c0a0838f04ce0d8403986a50cf901ce2c9823b0c8637fc2768d7f00e61c92034c045006a006428a8e3517f20f2403586bb013e1bfc08d824b0c522c842f781410b8a016467f808d050a081c42d85e505c601a202cc0a508fe1e0a01ace890033006401a837100b202da01ac019012a00d4321887903ba28e47194095812a00141b88121016f0a8c011409583720d440a28f3102460ecc1b6893080330114321859301f2144404a8005001a0c0c2ae8369023a17ac00a8f05097e18944148019066a0e2405b85590175025607c804500aa0dd4011851111da03b41028309012a0ff474f83090046144447680ed040a025408b849310a639341bc833302da032208bcda51d3d03e632180f9001a0da445a89fa81f3) (ReplayFast.packedGroup 6 0x21640f4810501e20c6453685330d7e1b3c0118f6b1439008e0118c8f079a035a059c01b0012263c0048e3f140e0084125867f14b5029628a806b07921aec4d2830b0045028e2e8801b01370024539409986a2377a04ac3571d95023e1a88972811b094c262408b9caa23aa01ac0091da200d474a40799426297c53a83090b0236ca00dc01b1d1601e2040c58103fd01e62e685d9001201e41a6899080f30024469406f840a1e2a00dc5cd001217643e74013878a0f641ca400f84aa0cb4778400980260024007800d06d2284a007c009001e004c3a2800f001201bc00d80790c76164c0408f710bf215ea040c6a50bb501ce79781888037003c004801b00e601e46f885f90c763e2c1c280810ebe0712040c63b1f160e142fc808105920712040c63b1f160e142f886510bf2155423c8459056a33c203ac36d127d01ce039836d003601e4037800f001201cc0098df100ea260c4fc40758bf217c43a3863b0ca23e2c1c280750bee044c08484190a460e540b940758bf218ec2f88f8b0ca21d1c1c284790cd232bc0dd4073801e002400d8df106ea091c477401b8026002403a801b00e501e6007800911dd01d6039836b0026003c0048afc80e700240098593001e08ec039899d110a23ac175821f05f62a62039c0090026164c007823b1d6a0bec0678a9880df00240078d76801318d46ce800880330dbc03940098c6a368400c836f00110066037800900f200641b583550f850066004806f00f2003c00c85d30f6a21dc3d284f500ea020463f4075801e01d203cc34d001e01e400780190c6a174c3da864709ca01d4040c36b04de22944508b2f113501e61a787aa80eb01d41a683550fad01d660d87b8808b18d46d040098c6a3684004806f0b8618d42e98045001e164c6cf807386060dc4034831f002b005477086f3111e0cdc059814a808b003c3da859305f608ec02282ef153101163da859305f608ec039834f008a218a039c0450f4501be31a85130c8d006600c8355069a1f3200cc7af069e21f2004c5d3001e00241b88019069e0d541b688728013086431a800f00de31fc6cf85130b861014004830300d234d2004c1fb05f6164c00c87b5102a0024094834f10c621dc1768101151d01be10c8635001e1a5c1818d350c8e367c28985c300d33e6402dc05b1dba3804770405b866e0cd47bf809a801304a42c98009102a006410f827103ce040c556401980e61e8c11087ba801f001400780190bb2153a02bc30d1c2901461858074803317640098005001e01440098005001e016c02b80690a4e09dc0518301100a09dc05280a30026001400780190a7a397c0c684510faa06dc03c4069800a003c409405780260014007805b00ae01a40378051002600140078019100a0db47ce87d500f31ff43e2406f800a204a034c00f0a4213ac009800506da04a43ea8a9080b70014007805b00ae0c24409881106fa00841df83d11a7a092c0a3802a80b7001400780570612204c31d837d06d60cdc07788d91cae370c0ef8c970131015e002800f0c65014671781cc80333a3c3fd400f8bb2003c009877d1eb61e52007c00f00a20c2400c85271cae06fc2a383fd017100660028019001e014403585c500ae3abc0098a430a36016c04a83af133e0db46f180a080b7290c02d80a101f6267c0c4810503e6218202dc3b3144901460078eaf0026146c028800f1d5e004c50940578a060332007c5d7001d008e02b81bf071d003e2ec808f075e008c009800f008e3bf404b861900de297c0c38a74808b0bb454c400f8032008c04785c5002601a403c800f06d62802007c3b507620014022801301023204007801b86d624fa007c06b0026003c27382a500d6108c0a982610c7a3904045801b02a1003e27382a50846054c00983130436357436086c50cc61a2c17383731c8207a40788741035606bc29a846b00b6003c0ba8a768103004c06a40698026001400c8023011e0ebc2e280450176023404080fd12f624fc0348c8f1b5e00fe1b6803f02d1020603583af02a603242cb876b0dca1bbc34c81bd010223e41b6882e81030bb463882b1010229f41408a7a81930864111890b00d22442046ca5f011a29d205dc00512c2240c11185970dca1b7434986ef019228c2022c01314821cbc0228013133a3acc508863d06da217a047c5d9004600640028013011e034405d89871402028408289be8177008c05d808e81ab0dac50540bb800a006400980d10176004c2ca80a10dc61b0c25484e7095e0db442a806481a300144b085950dca1b7434986ef13d628c41b589030193088c17682af0baa28fc14385ed14cd023e00c80050026290404780bb9dfa03ec050c4ad0b29023e0098a410e5e12a436086e1002616640228eb2804700642ec8023011e004c03c83b306d6276a03cc01300f1023e2ec80190046186400980790b2a1b8c36184a906d612ba03cc36b13d501161b58a108047006400985d9004601bc00980050bb20114486831702fe01e43b585970dde1b9434c8315011e240c4848a8d11f9023e6388467142a276c1b6884e80f3088c18989030ffa23f2022c5d900260114037c1430586142405689f8808b176400980050b8a011417e85950db61af4257837d004209142d385ed1b8501964c38dbd12c1011602280650b321b8c36e86c30dde12a451b89031bd6)) (q (ReplayFast.packedGroup 6 0xd543ad80050e79000600885bf002a004c18180111d32008469f8e6b04a6142c2718369001a0c7c000800e802300540098011002e08241018d3f1cd6050c2c2825106d21684285800d198e0ffc05f40178026004400a8017004600140218024802f004c00a8011000a008c1b8804f004e00347b38f99002e16e453a40278b9a0042012c22b00aa0ee2011c303000a0c7c115823700aa126a008c0150026004410482031a7e39ac014825106d234d4285800d1de6142401c40118046004c00280090ba60042011c01500260014010850b0bb500860048013000a00446cf8015802a16fc00980150042170c0064021802600241b48a0880370da4006803314250056009801506d20066006800511560d5c50940158b9a004c00a800d000a0024469835714e500560098045000a002400a8011802223441aa880c802b0c0c00286350032005402d81111dc208442d9862e802b0c0c002831f06de0052009c0210026018c757851b00de2b14013401787a60f04011838a8027004c1b9801a802700d42e4801b006a00840098017004a161411480510b7e173407280df079e0f2c1fb8dff1aee015c09681dd0106061423383e30d0a050c1608d7d00a5011e1ee8842802700d42df8012804f01346ac401380c600d401080130c82050c76f850901e618b41868b2500ce0fd454081848027008403180350b9a015c6ff801b008e004c039806f0c76009c0ee80490cf601843e484031be216045408189030a1db4583406188ce2a82024c7751be1009e00d802100c600d4023806f06d618ec0368013004e069c33d807900c2109c02480750b4101e631d867b034e269423f838f03fa0e0c0c48163150101ce6ff82151eea3b4a009c02100c600d42e680471bfe006c036806f0c760dac03981a70cf6004c202802100ae0774233801b08020fcc02982350b3a01e409e8149009901e66ac81491be1014e02982651da63af472387411109004e010801b0026037c6f4804900eb104408589f680e7008403780278c76009a037c03500421734477406d804217341e083d3009218ec477404780c600d400d804711a9015e04c8d3a80930e5402b40138026160c079859d027e05dc0b880490055004e1e2801307b2015a031c0211aee173401a40558c52160c02a4057805604fc33d8edd066d015632083950f0e00aa011c147004602f412c40518b0a08a42d040478c521c241784035804200246a08035004200243e940358042002431a8da10f9d008601086190035008e32080568043175c2e880230036002401a8eaf00422d6428d8ac506e6011c13b8a58808f146c03582f503ee018c0c488ff1edd00860048023006a3abc0108b58806b00242ec89970bb2014402a8009006a01b40234035801200d2036c009003601b403780730c8a16dc381870508ce198c36a849d07222912039c009143a263c23387411c9501be74a8a3a80db1c5c2738a3a80a3006c1b985d900aa008c00d800900a2023c52d40518cfe014405b40558046006c00485d900aa04545ac405580360dcc00d80230bb200240878047006a015433981451d2a191437e87051a561afc36a8105095225241d7856908c6023c647813c80ab263c42c8a3b0e8204142318d5d0d8a1a2c708807d14b610dc20a8a6c808f19d452640359d2e2982011c5d1001217644b5401b8046011c01a801b0a36190c4778ac5009b0d444dc40478ba2008c00480350036146c0238ac5011d011e0048ea7004500d6011800901ba3b42011c01b006a011c31d844f0046006c01a8eaf1ab100d601180350035011e00d8023006a3abc47740359d5a35da011c5d1003600242ec898f1c7e146c5398ac514b5008628d80b104ea015200dc0090046011c6a085c90046011c00d8d77001235040268099006a38cc04c8dff10f213b432286fd0d7e23bc25483af06a200246a080fd1d8616042dc806d004100d60238023003637fc6bb80091a82013443c84ed0c8a1c0c3318095006a37ac0ee404d8a1201342378052808f006c01180471aee00243e98509028601e40568d5880db16fc037404d879616fc32081430a1203cc23785a0808f008c00d80090fa6172400d80231a760bec0678dff008e3af402681dd00da01d42338e7d09ce2a7c2008a9c80db37fc0ee808b05f6033c723807f03d22a547cb8a86809b00243e983cb11de013403a80090fa623241b68df100b316042dc8415046101361e58ebd05f6033c026897b053a37c2026ce47020a2a3c46481871be1011e00d802301160bec06780090fa635dc0be8515006a391c0ee804700fe2a1a023c65b1f2e01ca01ac51502fa0f3c6978e350b7e027c66888ed10a213bc01a806d1c8a269201ac5151c6a12dc35d811b00da2c842f7820704c6016434689a48047174401a802300123a5a01ac5d70ba2028c04d802300123b444738035008e050c0d288e30a123bf404b82c309e60a6c63c8893009a0aaa051c5d10136008c00488e70b8a00243368ed106a225a417684ed0c8a1c0c3318c71093a118c0e685b7014a3a540b383af191e25ca04dc5d10046002475340238036002401185d114c1008e2eb801b0012388c011801b0ba2002404d80a30586281a051c0091c7d008e2e880a30036002453880090036263c5268e3f0c7602cc51d84e7140e0c241be8021066e092c09f8a5b06da) (q (ReplayFast.packedGroup 6 0x22746ae889e810f0014040800d000200243188d9f00c2020c2008405010e022a046cac704da2f02045cad517ea2dc4136815b004502262e6800c801f0da4007408786de0bea041cc7f001902062e9800c80af0bbc24e402380f60dc404087b10046174c01b80830f72015c3d780810f62021c3d5802509ca09bc3d487ad165e1eca011c0230f6d015e3dc80570f6e14640124087810e020e04187b6810f01dc63f87b88107020401187b08103173400d4037806e229a03ec00108550096000802480f70004438407980022062037c0011b3501a6000891a80cb000426c405d800237b202cc001042d015e00087a6807b01744ce403b800219ba01bc03706d2220a01bc001112900ce4c4801d1d160144000834712450076000860e8023016c188800500ca236a007c001134e004449b801d001d00460028001002100760028937067e269a008c9a7068a228a007c3411145001e00e8037000e271c301853d1f2a18046c7800f1e460764008400f801e00741b584a10932001c4ad86371b1e11ec0438f0113621d8401d400f803a00dc00389c70c0614f47ca86011b1e003c1c0801187320042007c00f006e00341ba401d800e180429e80cb05523e540ec8d8f138e180c01b8301002301bc780400f800e271c3018d8f12ba003c3168010801f007400386371b1e0db44ae895b0a7a00cc0078089085e1372007c033000e257429e80cb0c6e003a019c0070c6e0db429e8e49006614b200ec037001a001c4e3803d003a067c09484930b55007602b80010a7a001c065863712ba0074316847b001d015e01e80010a7a06a401b800d000e18dc660852d0252064c0c7403d800e146c4ad401d806e003400389c70c0614f40658f9512b618dc6c78f2303b20a241cc8d21003900ee04685ee806f001c28c895a806700040c740078066001c28c80ae8067001c03c80ae803b396451385111b8d004676a8300800f363c29e8033000e07d40d88f230a5a189402b826900b1001e29e8033035201a4003898b065218940084007806601a403d800d0a7a06a401b8d8f070200ec31286230a523c8c01e857315ca107c1bf8657000e00742438d71085a2a0439c8b2a807b00cc034807b02f6006a01dc03300d201ec006853d035204d402b810702f614bc094803b047e06d401e860880f714f46c7863109f604ec28e801300aa0a22034c19f0a7a00cc0d48527158a18ec72b807b025e15c44cc8add02520014034407b9cbe2a9c29e8e570a4e363c0f982490d3500ce000803280df1a6c00d40339b1e14f40198dd90caa195c67b86251e46357c0e7806f090e01ec2b889ab080606140ae880e80f714f42b98dd900f3146c00d406f806614f46ec806e806714f401981f700f100ce0e98d8f0a7a00cc21f82e30c96116c03d8386806714f4421801b0dda041c3128f231abe14f4421800d00fa01ac019407d999e15c40c2407b994e049c0fc400781b214f432a86570c4a0b5c294845b000d01e657285190035001e6c7853d000e10fc35b8f2280ef144c28a801a807b36bc2498d45007a3c9200ac6670029011e023892a80eb1744019407380022eba032c34500c901be0fb801a80db0d5443840678bae00ca032c001125600344e9406382a6006a030cf1f029d005e00b89c28073247c002888c8043000401c401b8036008200ecceb00390176321805b800224a201ec03d01d206cc09240518042176402887a4804b31fc01240399d2200e202cc05703dd009e318802680af14f408382e30ca900de01b81790dd60014092405586d204a2029c92700c901461a68001068a1f02027c19109423c92026c001104d01260008e28808f211408289ba808b000449240438fc21f6c23387e48083000412b8dfd12d900ee25a812a80731f041a287a4806b00046eb4033800221ba014c5cb0b8e009e0008025801a21ba011c001005d00860008912802f005c4e8802301c6274a00bc6110042005c422802386da26b2010c4150042008c42283cb06da10547878058804706846694017804627244e889cd13a600347ce80171256270424989bb020a02846ae83af0d82097c4d640178342274401283af1a4e3c9420a8773002e17b432480270e1e17a44e686f108c626b421b8197008204e2013cf251a4e076c2ef821d01ea18ba00bc00d1256105401283af0102179c4e685950dca26b434c829311e2007c00b8314804b3c9469381db082a1dcc67e8c8f1b5e034c05c89d30bfe179c14b89ac8047068415f89d280430f2c2c085c90b7e3e8c1398d28803f088c10f892b000a225a00bc0ff0fce03ec0828e351375002e33b86ab099211240058136802b00c402e8f4d01862f02009c1d303aa3762008c56d1e3214aa007cdbf1cb1002612e8f21193d0006000800f002200242858d3f001a0302004c00f002200041b4800500120054757803b002500560078011002a3a2c0064015800200440028009002a005c2df8012802f170c00ac0010156029c2ab801101820014054809d00f601dc6dd8b210a620da43bb40138e7a0d5c3c740118002002400880130b9a06743a240138eb60d3439e40118ba20004004875b06a217643c7400f801e00442df8303000a00040078de7015602a4053809d003e36ec19d80c1001a18ec63f8f390b8e0ce42688046802300042a785cd001f0004004871b069e) (ReplayFast.packedGroup 6 0x38001000600240164001800e001463f80008013147c000400580ca000e00283690006009a003c5d90003002c0008029000d0006007801100020024188806e800300240038001067e005a004c0350032019c004800300ba0da4004c02f003201d4009803b0a66006c0218007009a010402a801d002a1afc015803300a63bfc25486d10db20ebc36586a1001a132c68c8009064a000400f876a802b006403a804d0082015401080590076004c2998057005e1a743648d190002011c00a80530a8e03842bd401b805e010c00c80130a660084026804100aa006c01980531ebd006e02b80e1024e006a00ec00303d2008c019401980020db401b836d00320132007c5d7006100360398d290b0217a416e85a1008a10e401f8d6e800f000c024802306da012c0128003000e00ec01e800f006600e4176800c800f0db400180630096001c027805f003a0024111807f05da0ac200ec02f00460db4025802500060072027c003004a016a025c00306d601260268001006d00d6025800500690116039843280830da40098061008500c60128044803b075c000805b003a018c19f800703d200c41768a830ce22a1a01cc03300d200f2005c00b009200140374031808201fc0284013802600ae0118042802701d401c803303d2013403b804f0076015c02181cd004a004c039803d00da01c401882ed0c5201ac2f485e305ba0a6424381cb010a00aa027c039006601d401d804f035a1a243318043004a37ac01e4077806601d401d818b00860734012803d05da004c027800f08ce00360068a9d15de2a1a009c073002501d61b5804c802714b40094073882a004a038c195002501b60cb801280d7127c009406988ce013a006c02515fe000c01c800f03d2024c0068bdd15ed019e01c800500f1018e19f807c804b174c01240618a96004a02fc00300e501160058048806b002c01a4037867e0112017c0011e06002c19f8037000a0732003c007005d005e0038016801f001c0074047800e011a008c0070021007e003801e80bb001c5094059800e1f5202bc0070ecd0156003896c80a3001c4d9404f800e253a026c007127d012e00389608093001c46e4045800e26b2021c007133d010600388f08077001c4754039800e20fa01bc00711ad00d600388ba806314a40094007800e0162017c0011cc100260268005001100a600980771aa9009e00588aa802b0c94265400d81b207f2003c007001a000c02280030c8601d2003c00700290096001806680430084011c007002500860018027001a01140018025004e00a432287030cc600bc0188033006a174424e82ed00420dac0114035800601a2018c351004d00a6013800d0c62000c0148003008900a6014805a805f18ec01389ab00620054013c02f004e18c431d8016804f009c31880250c7600bc4dd89b301ee00d2017c33f005d00d62e889cc805f18c40018639006625b44b0802f131e2a344a781cd12f600c6311862503fe1924693402f8ba2009a00bc017139d009631880250c7218c400180530c7608ca012c6390006014c31d802f067e0092017c6310c72000c029863b1ccd00b6005807a804b0b4c4e0402391c2015c4314021925e015c439400b868a0004005800306d226ba005c34d04c200040058051004224ac28f8025125900861308034802b190c010401380260052010c0030075004e001803b0006002c63f85d90006004a00ac021002a25f2010c001000a232c1a289c4802b000472740138a3e0082007c94f107e01fc475400d8c86000400d802f13560164001801d001a01046528049072601a47ce803a801b016400180350c86006c035801d000226ac01784c109da191437e86bf03da012417f839301f601a40068b2f007500362608001016a013c01d400b80161764031400b8002054c0364009808a01744c74003801a3aac0068e8b001a170c041800f00020224040800b00060d541a280430fc62cbc3ef4003801a00146cf851309ca008c001815702aa222c004834711190026002800d1aba1afc36785670a66394c00a400389ca001400680090c6202046cf80610a260fec2008f49080a012c0118003156e2aec01680fb06d21c8c00980310a660a22018c15f09ca00142b386d10d9600c44488c95118100c656080fb0e46139418885a315860e6c02f8323099600e2016c005004607ac0068631000a367c030802302d62ad434080130db2159c29980c680070014011816502c2056c0458a93001a367c0438005010200dc232846b001a1b3c2b385331bb2000c5aa8b15002607045b682c500aa2d2c03881c70d0600b436f8ae880071b3c2b386ef08d6000c232846700620e5c06285370c2e0b1434187310e6e323c39f408b800a020401b846508d600347a48d9f16be2e0c58b8b571efa199c04386cf0ace14cc6ec81c116de0b1437a8b4d00ab34140d88054810f00140474015826613246c6889108121b02005c00d010602040028089080a10041fd80010c62367c0308f490012003c27280870a66376442185ed001600dc01180150ad236a40ab8abc802b361c369400b8122022c0e0808d012a2b3c5fe8bfb16c205940058014812b09b455e8adb064e055c26487dc810f003404180050a26101420080010c62367c0308009001e13940438091000a008c558856501f61b3c047c6bf06d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21470 : (runProg 6 (evenMask 217) (s21470,get4 s21470 0) p21470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h61 h64 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s21470 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u96 96),(R Z5570 u29 29),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7627,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z2868⟩,⟨⟨Z269,(R Z5084 u53 53),Z269,Z269⟩,⟨(R u116 Z1009 116),(R u61 Z6031 61),(R u116 Z1009 116),(R u116 Z1009 116)⟩,Z2070,Z3439⟩,⟨⟨Z453,Z5270,Z453,Z453⟩,⟨(R Z1234 u96 96),Z6984,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2272,Z3861⟩,⟨⟨Z594,Z5398,Z594,Z594⟩,⟨Z1595,Z7264,Z1595,Z1595⟩,(R u121 Z2538 121),Z4564⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4915,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R (R Z5749 u53 53) u63 63),Z879,Z879⟩,⟨Z1923,Z7708,Z1923,Z1923⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u71 Z320 71),(R (R Z5107 u29 29) u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1074,(R u61 Z6675 61),Z1074,Z1074⟩,(R u121 Z2128 121),Z3619⟩,⟨⟨Z485,(R Z5319 u45 45),Z485,Z485⟩,⟨Z1341,Z7064,Z1341,Z1341⟩,Z2291,Z4044⟩,⟨⟨Z652,(R Z5420 u29 29),Z652,Z652⟩,⟨(R u65 Z1695 65),Z7306,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2611 u118 118) u122 122),Z4749⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4952 u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z5786,Z915,Z915⟩,⟨(R u7 Z1984 7),Z7788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z338 7),Z5160,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1125 u118 118),Z6761,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2189,Z3712⟩,⟨⟨Z525,(R (R Z5339 u29 29) u63 63),Z525,Z525⟩,⟨(R u28 Z1396 28),Z7164,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2432,Z4178⟩,⟨⟨(R u7 Z713 7),Z5479,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),Z7418,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u116 (R u100 Z2698 100) 116),Z4784⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5056 u63 63),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z970,Z5841,Z970,Z970⟩,⟨(R u71 Z2023 71),Z7829,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3333⟩,⟨⟨Z387,Z5197,Z387,Z387⟩,⟨(R u71 Z1174 71),Z6878,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2240,Z3780⟩,⟨⟨(R u28 Z560 28),Z5380,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u94 Z1481 94),Z7222,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2463,(R Z4299 u53 53)⟩,⟨⟨(R u71 Z751 71),(R (R Z5543 u29 29) u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),Z7469,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2761,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4887,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5576 u29 29) u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z7660,Z1871,Z1871⟩,Z2874⟩,⟨⟨Z292,(R Z5088 u29 29),Z292,Z292⟩,⟨(R (R Z1049 u29 29) u53 53),(R u61 Z6083 61),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R u100 Z2074 100),Z3455⟩,⟨⟨Z467,Z5283,Z467,Z467⟩,⟨(R u121 Z1274 121),Z7021,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u100 Z2277 100),Z3866⟩,⟨⟨(R Z598 u92 92),(R Z5402 u63 63),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1603 u96 96),Z7283,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z2547 121),Z4616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4921,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z5755,Z897,Z897⟩,⟨Z1937,Z7715,Z1937,Z1937⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z325 71),(R Z5113 u29 29),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,Z6731,Z1079,Z1079⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3637⟩,⟨⟨Z489,Z5324,Z489,Z489⟩,⟨Z1379,Z7078,Z1379,Z1379⟩,(R (R Z2342 u110 110) u125 125),Z4126⟩,⟨⟨Z663,(R Z5425 u29 29),Z663,Z663⟩,⟨(R u65 Z1703 65),Z7346,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2637 u49 49) u52 52) u59 59),Z4757⟩⟩,⟨⟨⟨Z87,(R Z4972 u29 29),Z87,Z87⟩,⟨Z944,Z5800,Z944,Z944⟩,⟨(R u7 Z1995 7),Z7795,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3254⟩,⟨⟨(R u7 Z343 7),(R Z5170 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z6789,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2207,Z3718⟩,⟨⟨Z540,Z5367,Z540,Z540⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7179,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2437,Z4192⟩,⟨⟨(R u7 Z722 7),Z5492,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),Z7439,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u116 (R u100 Z2704 100) 116),Z4790⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5066,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z975 28),Z5850,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2046,Z7843,Z2046,Z2046⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R Z5204 u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1193 32),Z6909,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2245,Z3786⟩,⟨⟨(R u28 Z566 28),Z5384,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7237,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2480 u46 46) u64 64),(R Z4310 u63 63)⟩,⟨⟨(R u32 Z774 32),(R Z5548 u29 29),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1797 100),Z7485,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4818 u29 29) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4900 u53 53) u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5584 u29 29),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z7684,Z1902,Z1902⟩,Z2878⟩,⟨⟨Z296,Z5097,Z296,Z296⟩,⟨Z1056,(R u61 Z6155 61),Z1056,Z1056⟩,(R u121 Z2112 121),Z3517⟩,⟨⟨Z476,(R Z5308 u53 53),Z476,Z476⟩,⟨Z1288,Z7042,Z1288,Z1288⟩,Z2281,Z3978⟩,⟨⟨Z632,(R Z5407 u63 63),Z632,Z632⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7291,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2556,(R Z4714 u53 53)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4937,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z905,(R Z5766 u45 45),Z905,Z905⟩,⟨Z1963,Z7729,Z1963,Z1963⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z329 71),(R Z5147 u63 63),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6743,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2166,Z3647⟩,⟨⟨Z493,(R Z5330 u29 29),Z493,Z493⟩,⟨Z1387,Z7124,Z1387,Z1387⟩,(R Z2347 u125 125),Z4147⟩,⟨⟨Z679,(R Z5460 u53 53),Z679,Z679⟩,⟨Z1720,Z7372,Z1720,Z1720⟩,(R u116 Z2646 116),Z4762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5017 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,(R Z5812 u53 53),Z954,Z954⟩,⟨(R u71 Z2010 71),Z7811,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z363 71),Z5181,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z6814,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2222,Z3760⟩,⟨⟨Z545,(R Z5372 u63 63),Z545,Z545⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7191,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2444,(R Z4260 u29 29)⟩,⟨⟨(R u71 Z736 71),Z5506,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),Z7454,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u116 (R u100 Z2708 100) 116),(R Z4795 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5073,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z984 28),Z5860,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u100 Z2057 100),Z3385⟩,⟨⟨(R u65 Z427 65),Z5220,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1202 32),Z6928,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2252,Z3828⟩,⟨⟨Z576,(R Z5390 u45 45),Z576,Z576⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7243,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2498,Z4362⟩,⟨⟨Z791,(R Z5552 u29 29),Z791,Z791⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7508,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2853,(R Z4858 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4906,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5733,Z864,Z864⟩,⟨Z1914,Z7701,Z1914,Z1914⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z304 7),(R Z5101 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R u61 Z6359 61),Z1067,Z1067⟩,(R u121 Z2121 121),Z3570⟩,⟨⟨Z480,(R Z5313 u29 29),Z480,Z480⟩,⟨(R u94 Z1320 94),Z7048,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u100 Z2285 100),(R Z4020 u45 45)⟩,⟨⟨Z646,(R Z5413 u53 53),Z646,Z646⟩,⟨(R u1 Z1666 1),Z7300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4734⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4945,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,(R Z5773 u63 63),Z911,Z911⟩,⟨(R (R Z1975 u110 110) u118 118),Z7777,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z333 71),Z5154,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,Z6755,Z1108,Z1108⟩,(R (R Z2185 u110 110) u122 122),Z3689⟩,⟨⟨Z517,(R Z5334 u29 29),Z517,Z517⟩,⟨(R Z1391 u92 92),Z7145,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2428,Z4162⟩,⟨⟨(R u94 Z692 94),(R Z5469 u53 53),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1736 u36 36),Z7382,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2652,(R Z4767 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z966,(R (R Z5824 u45 45) u53 53),Z966,Z966⟩,⟨(R u71 Z2018 71),Z7822,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z368 71),(R (R Z5189 u53 53) u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z6836,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2236,Z3764⟩,⟨⟨Z553,Z5376,Z553,Z553⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7197,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2453,Z4288⟩,⟨⟨(R u71 Z745 71),(R Z5539 u29 29),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z7463,Z1757,Z1757⟩,(R u116 (R u100 Z2712 100) 116),(R Z4799 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5079,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 Z1000 116),(R u61 Z5971 61),(R u116 Z1000 116),(R u116 Z1000 116)⟩,(R u100 Z2062 100),Z3424⟩,⟨⟨Z436,(R Z5233 u29 29),Z436,Z436⟩,⟨(R Z1229 u96 96),Z6942,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2261,Z3854⟩,⟨⟨Z583,(R Z5394 u45 45),Z583,Z583⟩,⟨Z1590,Z7258,Z1590,Z1590⟩,(R (R Z2504 u110 110) u128 128),(R (R Z4408 u29 29) u53 53)⟩,⟨⟨(R Z805 u96 96),(R (R Z5564 u29 29) u45 45),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1857 100),Z7585,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2860,(R Z4864 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4875 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5573 u29 29) u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7636,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z2869⟩,⟨⟨Z270,Z5085,Z270,Z270⟩,⟨(R u116 Z1012 116),(R u61 Z6043 61),(R u116 Z1012 116),(R u116 Z1012 116)⟩,Z2071,Z3445⟩,⟨⟨Z456,Z5275,Z456,Z456⟩,⟨(R u121 Z1265 121),Z6985,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u100 Z2273 100),Z3862⟩,⟨⟨(R Z595 u92 92),(R Z5399 u53 53),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1597,Z7265,Z1597,Z1597⟩,(R u121 Z2541 121),Z4584⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4917 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,Z5750,Z882,Z882⟩,⟨Z1924,Z7709,Z1924,Z1924⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z321 71),(R Z5108 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1075,Z6713,Z1075,Z1075⟩,Z2131,Z3620⟩,⟨⟨Z486,Z5320,Z486,Z486⟩,⟨(R u28 Z1346 28),Z7069,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2332,(R Z4046 u63 63)⟩,⟨⟨Z653,(R Z5421 u29 29),Z653,Z653⟩,⟨(R u65 Z1698 65),Z7336,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2632,Z4751⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4962 u53 53),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z916,(R Z5788 u63 63),Z916,Z916⟩,⟨(R u7 Z1986 7),Z7790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071⟩,⟨⟨(R u7 Z339 7),Z5162,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,Z6763,Z1129,Z1129⟩,Z2194,Z3713⟩,⟨⟨Z529,Z5364,Z529,Z529⟩,⟨(R u28 Z1398 28),Z7166,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2433,Z4179⟩,⟨⟨(R u7 Z716 7),(R Z5486 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z7430,Z1743,Z1743⟩,(R u116 (R u100 Z2700 100) 116),(R Z4785 u29 29)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5057,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z971,Z5845,Z971,Z971⟩,⟨Z2030,Z7831,Z2030,Z2030⟩,Z3335⟩,⟨⟨(R u1 Z389 1),Z5198,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z6888,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2241,Z3782⟩,⟨⟨(R u28 Z562 28),(R Z5381 u63 63),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1485,Z7224,Z1485,Z1485⟩,Z2472,(R Z4300 u53 53)⟩,⟨⟨Z758,(R Z5544 u29 29),Z758,Z758⟩,⟨(R Z1788 u36 36),Z7473,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2766 u118 118) u125 125),(R Z4809 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4888 u63 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5579 u29 29),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,Z7666,Z1898,Z1898⟩,Z2875⟩,⟨⟨Z293,Z5092,Z293,Z293⟩,⟨Z1050,(R u61 Z6087 61),Z1050,Z1050⟩,(R u100 Z2075 100),Z3458⟩,⟨⟨Z469,(R Z5290 u45 45),Z469,Z469⟩,⟨(R u121 Z1276 121),Z7030,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2278,Z3868⟩,⟨⟨Z599,(R Z5404 u53 53),Z599,Z599⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7284,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u121 Z2548 121),(R Z4618 u63 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4927,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,Z5758,Z899,Z899⟩,⟨(R (R Z1949 u46 46) u54 54),Z7717,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z5114 u29 29) u63 63),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z6732,Z1082,Z1082⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3642⟩,⟨⟨Z490,Z5325,Z490,Z490⟩,⟨Z1381,Z7079,Z1381,Z1381⟩,(R (R Z2344 u110 110) u125 125),Z4128⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5427 u29 29) u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z7349,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2640 116),Z4758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4973 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,(R Z5801 u63 63),Z945,Z945⟩,⟨(R u7 Z1996 7),Z7798,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3255⟩,⟨⟨(R u7 Z344 7),(R (R Z5171 u45 45) u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z6801,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2212 u41 41) u59 59),Z3719⟩,⟨⟨Z541,Z5368,Z541,Z541⟩,⟨(R u28 Z1403 28),Z7180,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2439,Z4254⟩,⟨⟨(R u7 Z723 7),(R Z5495 u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),Z7440,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u116 Z2705 116),(R Z4791 u45 45)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5070,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z976,(R Z5852 u63 63),Z976,Z976⟩,⟨Z2050,Z7845,Z2050,Z2050⟩,Z3375⟩,⟨⟨(R u65 Z421 65),Z5206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,Z6919,Z1195,Z1195⟩,Z2246,Z3789⟩,⟨⟨Z568,(R Z5386 u53 53),Z568,Z568⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7239,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2485,(R Z4316 u29 29)⟩,⟨⟨(R u32 Z777 32),(R Z5549 u29 29),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1799 100),Z7487,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2771 u125 125),(R Z4824 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4903 u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5586 u29 29) u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z7697,Z1903,Z1903⟩,Z2888⟩,⟨⟨Z297,(R Z5098 u53 53),Z297,Z297⟩,⟨Z1058,(R u61 Z6183 61),Z1058,Z1058⟩,(R u121 Z2115 121),Z3534⟩,⟨⟨Z477,(R (R Z5309 u53 53) u63 63),Z477,Z477⟩,⟨(R u28 Z1302 28),Z7044,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u100 Z2282 100),Z3986⟩,⟨⟨Z635,(R Z5408 u53 53),Z635,Z635⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7294,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2560,(R Z4730 u63 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4941,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z5768,Z908,Z908⟩,⟨(R (R Z1971 u110 110) u118 118),Z7769,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z330 71),Z5148,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z6744,Z1103,Z1103⟩,Z2171,Z3649⟩,⟨⟨Z503,(R Z5331 u29 29),Z503,Z503⟩,⟨(R Z1388 u92 92),Z7138,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2401,Z4150⟩,⟨⟨Z683,Z5462,Z683,Z683⟩,⟨Z1729,Z7378,Z1729,Z1729⟩,(R u116 Z2648 116),(R Z4764 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5019,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z5814,Z958,Z958⟩,⟨(R u71 Z2012 71),Z7812,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z5182 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z6815,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2225,Z3761⟩,⟨⟨Z546,Z5373,Z546,Z546⟩,⟨(R u28 Z1409 28),Z7193,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2446,Z4272⟩,⟨⟨(R u71 Z739 71),(R Z5508 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z7456,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u116 (R u100 Z2709 100) 116),Z4796⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5074 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z987 28),(R Z5862 u63 63),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2058,Z3386⟩,⟨⟨(R u65 Z428 65),(R (R Z5227 u29 29) u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z6933,Z1212,Z1212⟩,Z2254,Z3829⟩,⟨⟨Z577,(R Z5391 u45 45),Z577,Z577⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7244,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2501 u110 110) u128 128),Z4364⟩,⟨⟨Z797,(R Z5557 u29 29),Z797,Z797⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7518,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z2855,Z4859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4910,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z5736,Z873,Z873⟩,⟨Z1919,Z7702,Z1919,Z1919⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z317 7),(R Z5104 u29 29),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1070,(R u61 Z6491 61),Z1070,Z1070⟩,(R u121 Z2123 121),Z3613⟩,⟨⟨Z481,Z5316,Z481,Z481⟩,⟨Z1322,Z7049,Z1322,Z1322⟩,(R u100 Z2286 100),Z4028⟩,⟨⟨Z647,(R (R Z5414 u53 53) u63 63),Z647,Z647⟩,⟨(R u1 Z1672 1),Z7302,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2589 116),Z4735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4946,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z912,Z5777,Z912,Z912⟩,⟨(R (R Z1976 u110 110) u118 118),Z7781,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 Z3057 121)⟩,⟨⟨Z334,Z5155,Z334,Z334⟩,⟨Z1114,Z6757,Z1114,Z1114⟩,(R Z2186 u122 122),Z3691⟩,⟨⟨Z518,(R (R Z5336 u29 29) u53 53),Z518,Z518⟩,⟨(R Z1392 u92 92),Z7153,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2429,Z4166⟩,⟨⟨(R Z700 u110 110),Z5471,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1738 u36 36),Z7388,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2657,Z4768⟩⟩,⟨⟨⟨Z162,(R Z5052 u53 53),Z162,Z162⟩,⟨Z967,(R Z5826 u45 45),Z967,Z967⟩,⟨(R u71 Z2019 71),Z7823,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318⟩,⟨⟨(R u71 Z369 71),Z5190,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z6864,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2237,Z3775⟩,⟨⟨(R u28 Z554 28),Z5377,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1414 28),Z7198,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2454,Z4292⟩,⟨⟨(R u71 Z746 71),(R Z5540 u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z7464,Z1758,Z1758⟩,(R u116 Z2714 116),Z4802⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5080 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1002,(R u61 Z5975 61),Z1002,Z1002⟩,(R u100 Z2067 100),Z3425⟩,⟨⟨Z440,Z5265,Z440,Z440⟩,⟨(R Z1230 u96 96),Z6945,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R Z2268 u36 36),Z3858⟩,⟨⟨Z585,(R Z5395 u45 45),Z585,Z585⟩,⟨Z1591,Z7260,Z1591,Z1591⟩,(R Z2505 u128 128),(R Z4414 u29 29)⟩,⟨⟨(R Z807 u96 96),(R (R (R Z5565 u29 29) u45 45) u63 63),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7607,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z2862,Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4881 u45 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5574 u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7639,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z2872⟩,⟨⟨Z286,Z5086,Z286,Z286⟩,⟨(R Z1017 u92 92),(R u61 Z6047 61),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2072,Z3452⟩,⟨⟨Z459,(R Z5276 u63 63),Z459,Z459⟩,⟨(R u121 Z1270 121),Z6988,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2275,Z3863⟩,⟨⟨(R Z596 u92 92),Z5400,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1598,Z7267,Z1598,Z1598⟩,(R u121 Z2542 121),Z4596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4918,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z891,(R Z5752 u63 63),Z891,Z891⟩,⟨Z1925,Z7711,Z1925,Z1925⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z5111 u29 29) u53 53),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,Z6715,Z1076,Z1076⟩,Z2136,Z3633⟩,⟨⟨Z487,Z5321,Z487,Z487⟩,⟨(R u28 Z1347 28),Z7075,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2334,Z4062⟩,⟨⟨Z654,(R (R Z5423 u29 29) u45 45),Z654,Z654⟩,⟨(R u65 Z1700 65),Z7340,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2634 u49 49) u52 52) u59 59),Z4752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4964,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5796,Z917,Z917⟩,⟨(R u7 Z1987 7),Z7791,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z341 7),Z5163,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z6764,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2196,Z3715⟩,⟨⟨Z531,(R Z5365 u45 45),Z531,Z531⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7169,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2434,Z4184⟩,⟨⟨(R u7 Z719 7),(R (R Z5487 u45 45) u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z7436,Z1744,Z1744⟩,(R u116 (R u100 Z2702 100) 116),Z4788⟩⟩,⟨⟨⟨Z184,Z5062,Z184,Z184⟩,⟨(R u28 Z972 28),(R Z5848 u53 53),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2038,Z7834,Z2038,Z2038⟩,Z3341⟩,⟨⟨(R u1 Z398 1),Z5201,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z6894,Z1182,Z1182⟩,Z2242,Z3783⟩,⟨⟨(R u28 Z563 28),(R Z5382 u45 45),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1487,Z7233,Z1487,Z1487⟩,(R (R Z2475 u46 46) u64 64),Z4306⟩,⟨⟨(R u32 Z770 32),(R Z5546 u29 29),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1793 100),Z7479,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2767 u118 118) u125 125),Z4810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4892,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5582 u29 29) u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z7672,Z1899,Z1899⟩,Z2876⟩,⟨⟨Z294,Z5093,Z294,Z294⟩,⟨Z1053,(R u61 Z6111 61),Z1053,Z1053⟩,Z2076,Z3498⟩,⟨⟨Z470,Z5292,Z470,Z470⟩,⟨(R u121 Z1277 121),Z7033,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 Z2279 100),Z3875⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z5405,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7287,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u121 Z2550 121),Z4668⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4931,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z902,Z5759,Z902,Z902⟩,⟨Z1951,Z7723,Z1951,Z1951⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z327 71),Z5142,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z6733,Z1088,Z1088⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3644⟩,⟨⟨Z491,(R Z5326 u63 63),Z491,Z491⟩,⟨Z1384,Z7119,Z1384,Z1384⟩,(R (R Z2345 u110 110) u125 125),Z4130⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5429 u29 29),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1706,Z7363,Z1706,Z1706⟩,(R u116 Z2643 116),(R Z4760 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4977 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z948,Z5805,Z948,Z948⟩,⟨(R u7 Z1997 7),Z7802,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3256⟩,⟨⟨(R u71 Z361 71),Z5172,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z6802,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2216,Z3729⟩,⟨⟨Z543,(R Z5369 u53 53),Z543,Z543⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7181,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2441,Z4256⟩,⟨⟨(R u7 Z725 7),Z5497,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),Z7441,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u116 (R u100 Z2706 100) 116),Z4792⟩⟩,⟨⟨⟨Z188,Z5071,Z188,Z188⟩,⟨(R u28 Z978 28),(R Z5858 u53 53),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2053 u36 36),Z7847,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R Z5207 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1197 32),Z6920,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2248,Z3823⟩,⟨⟨Z573,Z5388,Z573,Z573⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7240,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2487,Z4330⟩,⟨⟨Z785,(R (R Z5550 u29 29) u63 63),Z785,Z785⟩,⟨Z1817,Z7496,Z1817,Z1817⟩,Z2825,(R (R Z4825 u29 29) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5715,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z7698,Z1905,Z1905⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z298,Z5099,Z298,Z298⟩,⟨Z1062,(R u61 Z6307 61),Z1062,Z1062⟩,(R u121 Z2117 121),Z3566⟩,⟨⟨Z478,Z5310,Z478,Z478⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z7045,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,(R u100 Z2283 100),Z3988⟩,⟨⟨Z641,Z5409,Z641,Z641⟩,⟨Z1659,Z7296,Z1659,Z1659⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z4732 u63 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4942,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5771,Z909,Z909⟩,⟨(R Z1973 u118 118),Z7775,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z331 71),Z5150,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1104 94),Z6749,(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2177,Z3651⟩,⟨⟨Z514,(R (R Z5332 u29 29) u45 45),Z514,Z514⟩,⟨(R Z1389 u92 92),Z7140,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2406,Z4154⟩,⟨⟨(R u94 Z684 94),Z5464,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1732,Z7379,Z1732,Z1732⟩,(R u116 Z2649 116),Z4765⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5027,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,(R Z5815 u63 63),Z961,Z961⟩,⟨(R u71 Z2013 71),Z7814,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z5187 u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z6834,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2226,Z3762⟩,⟨⟨(R u28 Z549 28),(R Z5374 u45 45),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7194,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2449,Z4276⟩,⟨⟨(R u71 Z740 71),(R Z5532 u29 29),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z7457,Z1755,Z1755⟩,(R u116 Z2710 116),Z4797⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5077,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z997,(R (R Z5871 u53 53) u63 63),Z997,Z997⟩,Z2059,Z3413⟩,⟨⟨(R u65 Z430 65),(R Z5229 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1220,Z6939,Z1220,Z1220⟩,Z2255,Z3830⟩,⟨⟨Z579,(R Z5392 u45 45),Z579,Z579⟩,⟨(R (R u94 Z1547 94) u96 96),Z7245,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R Z2502 u110 110),(R Z4366 u63 63)⟩,⟨⟨Z799,(R (R Z5560 u29 29) u45 45),Z799,Z799⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7583,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2856,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4911,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z5741,Z875,Z875⟩,⟨Z1920,Z7705,Z1920,Z1920⟩,(R u116 Z2911 116)⟩,⟨⟨(R u71 Z318 71),(R Z5105 u29 29),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1072,(R u61 Z6515 61),Z1072,Z1072⟩,(R u121 Z2125 121),Z3615⟩,⟨⟨Z482,Z5317,Z482,Z482⟩,⟨(R u94 Z1331 94),Z7055,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2287,(R Z4036 u53 53)⟩,⟨⟨Z649,Z5415,Z649,Z649⟩,⟨(R u65 Z1692 65),Z7303,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2590 116),Z4745⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4948 u53 53),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z913,Z5781,Z913,Z913⟩,⟨Z1977,Z7782,Z1977,Z1977⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z335 7),(R Z5156 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 Z1116 94),Z6759,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R (R Z2187 u110 110) u122 122),Z3696⟩,⟨⟨Z519,(R Z5337 u29 29),Z519,Z519⟩,⟨Z1393,Z7157,Z1393,Z1393⟩,Z2430,Z4168⟩,⟨⟨(R u7 Z707 7),Z5474,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1739 100),Z7392,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2665,Z4774⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5053 u53 53) u63 63),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z968,(R (R Z5833 u45 45) u53 53),Z968,Z968⟩,⟨(R u71 Z2021 71),Z7824,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319⟩,⟨⟨(R u71 Z370 71),(R Z5192 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z6866,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2238,Z3776⟩,⟨⟨(R u28 Z556 28),(R Z5378 u53 53),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u94 Z1476 94),Z7199,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2459,(R Z4297 u53 53)⟩,⟨⟨(R u71 Z748 71),(R (R Z5541 u29 29) u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z7465,Z1763,Z1763⟩,Z2757,Z4804⟩⟩,⟨⟨⟨Z247,Z5081,Z247,Z247⟩,⟨(R u116 Z1003 116),(R u61 Z5987 61),(R u116 Z1003 116),(R u116 Z1003 116)⟩,(R u100 Z2068 100),Z3427⟩,⟨⟨Z447,Z5266,Z447,Z447⟩,⟨(R Z1232 u96 96),Z6955,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2269,Z3859⟩,⟨⟨Z590,(R (R Z5396 u45 45) u63 63),Z590,Z590⟩,⟨Z1592,Z7261,Z1592,Z1592⟩,(R (R Z2506 u110 110) u128 128),(R Z4416 u29 29)⟩,⟨⟨(R Z808 u96 96),(R Z5566 u29 29),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1859 100),Z7613,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2865,(R Z4867 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5575 u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),Z7653,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2873⟩,⟨⟨Z289,(R Z5087 u63 63),Z289,Z289⟩,⟨Z1023,(R u61 Z6059 61),Z1023,Z1023⟩,(R u100 Z2073 100),Z3454⟩,⟨⟨Z462,Z5278,Z462,Z462⟩,⟨(R u121 Z1271 121),Z7002,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2276 100),Z3864⟩,⟨⟨(R Z597 u92 92),Z5401,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1600 u96 96),Z7274,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 Z2544 121),Z4611⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4919,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z5754,Z892,Z892⟩,⟨Z1931,Z7714,Z1931,Z1931⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z324 71),(R Z5112 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,Z6716,Z1077,Z1077⟩,Z2151,Z3635⟩,⟨⟨Z488,(R Z5323 u53 53),Z488,Z488⟩,⟨(R u28 Z1349 28),Z7077,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2336,Z4124⟩,⟨⟨Z657,(R Z5424 u29 29),Z657,Z657⟩,⟨(R u65 Z1701 65),Z7342,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2635 u49 49) u52 52) u59 59),Z4753⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4969 u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,Z5799,Z940,Z940⟩,⟨(R u7 Z1990 7),Z7793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z5164 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),Z6788,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2198,Z3716⟩,⟨⟨Z535,Z5366,Z535,Z535⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7173,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2435,(R Z4186 u63 63)⟩,⟨⟨(R u7 Z720 7),(R Z5490 u53 53),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z7437,Z1746,Z1746⟩,(R u116 Z2703 116),Z4789⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5065 u45 45),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z973,(R (R Z5849 u53 53) u63 63),Z973,Z973⟩,⟨Z2044,Z7836,Z2044,Z2044⟩,Z3351⟩,⟨⟨(R u65 Z415 65),Z5202,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1191 32),Z6897,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2243,Z3784⟩,⟨⟨(R u28 Z565 28),Z5383,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1499 u125 125),Z7234,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2477 u46 46) u64 64),Z4308⟩,⟨⟨Z771,(R (R Z5547 u29 29) u53 53),Z771,Z771⟩,⟨(R u100 Z1796 100),Z7482,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2769 u118 118) u125 125),Z4811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4899 u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5583 u29 29) u53 53) u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,Z7678,Z1900,Z1900⟩,Z2877⟩,⟨⟨Z295,Z5096,Z295,Z295⟩,⟨Z1054,(R u61 Z6127 61),Z1054,Z1054⟩,Z2080,Z3505⟩,⟨⟨Z473,Z5296,Z473,Z473⟩,⟨(R u121 Z1279 121),Z7038,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2280,Z3881⟩,⟨⟨Z629,Z5406,Z629,Z629⟩,⟨(R u32 Z1614 32),Z7289,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u121 Z2551 121),Z4688⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4935,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,(R Z5760 u63 63),Z904,Z904⟩,⟨Z1954,Z7727,Z1954,Z1954⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z328 71),Z5146,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6739,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2162 u46 46) u58 58),Z3645⟩,⟨⟨Z492,(R Z5329 u29 29),Z492,Z492⟩,⟨Z1386,Z7121,Z1386,Z1386⟩,(R (R Z2346 u110 110) u125 125),Z4146⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5430 u29 29) u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,Z7367,Z1712,Z1712⟩,(R u116 Z2644 116),Z4761⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z5809,Z952,Z952⟩,⟨(R u71 Z2007 71),Z7809,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3257⟩,⟨⟨(R u71 Z362 71),Z5176,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z6813,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2219,Z3759⟩,⟨⟨Z544,Z5371,Z544,Z544⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7185,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2443,(R Z4258 u29 29)⟩,⟨⟨(R u71 Z733 71),(R Z5504 u53 53),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z7443,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u116 Z2707 116),Z4793⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5072 u63 63),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R (R Z5859 u53 53) u63 63),Z982,Z982⟩,⟨(R Z2055 u36 36),Z7850,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R Z5218 u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1200 32),Z6925,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2249,Z3827⟩,⟨⟨Z574,(R Z5389 u63 63),Z574,Z574⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7241,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2489,Z4334⟩,⟨⟨Z788,(R (R Z5551 u29 29) u45 45),Z788,Z788⟩,⟨(R u100 Z1845 100),Z7497,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2832,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4905,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z5720,Z859,Z859⟩,⟨Z1911,Z7700,Z1911,Z1911⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z302 7),Z5100,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,(R u61 Z6335 61),Z1064,Z1064⟩,(R u121 Z2119 121),Z3569⟩,⟨⟨Z479,(R Z5312 u63 63),Z479,Z479⟩,⟨(R u94 Z1319 94),Z7046,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2284,Z3990⟩,⟨⟨Z644,(R Z5412 u53 53),Z644,Z644⟩,⟨(R u1 Z1663 1),Z7298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z4733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4944 u45 45),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,Z5772,Z910,Z910⟩,⟨(R (R Z1974 u110 110) u118 118),Z7776,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z332 71),(R Z5153 u53 53),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,Z6751,Z1105,Z1105⟩,(R (R Z2183 u110 110) u122 122),Z3674⟩,⟨⟨Z515,(R Z5333 u29 29),Z515,Z515⟩,⟨(R Z1390 u92 92),Z7144,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2408,(R Z4159 u45 45)⟩,⟨⟨Z689,Z5466,Z689,Z689⟩,⟨(R Z1735 u36 36),Z7380,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2651,Z4766⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,(R Z5816 u63 63),Z964,Z964⟩,⟨(R u71 Z2016 71),Z7818,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z366 71),(R Z5188 u53 53),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z6835,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2230,Z3763⟩,⟨⟨(R u28 Z552 28),Z5375,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7195,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2452,Z4280⟩,⟨⟨(R u71 Z742 71),(R Z5536 u29 29),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z7458,Z1756,Z1756⟩,(R u116 (R u100 Z2711 100) 116),(R Z4798 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5078,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z999,(R u61 Z5963 61),Z999,Z999⟩,(R u100 Z2061 100),Z3422⟩,⟨⟨(R u65 Z431 65),(R (R Z5231 u29 29) u53 53),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z6941,Z1224,Z1224⟩,Z2258,Z3831⟩,⟨⟨Z581,(R (R Z5393 u45 45) u53 53),Z581,Z581⟩,⟨Z1553,Z7257,Z1553,Z1553⟩,(R (R Z2503 u110 110) u128 128),(R (R Z4392 u29 29) u45 45)⟩,⟨⟨Z802,(R (R (R Z5562 u29 29) u45 45) u53 53),Z802,Z802⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7584,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z2859,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4914,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R Z5748 u53 53),Z877,Z877⟩,⟨Z1921,Z7707,Z1921,Z1921⟩,Z2914⟩,⟨⟨(R u71 Z319 71),(R Z5106 u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1073,(R u61 Z6519 61),Z1073,Z1073⟩,(R u121 Z2126 121),Z3617⟩,⟨⟨Z484,Z5318,Z484,Z484⟩,⟨(R (R Z1338 u92 92) u122 122),Z7061,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u100 Z2288 100),Z4042⟩,⟨⟨Z651,(R Z5417 u63 63),Z651,Z651⟩,⟨(R u65 Z1694 65),Z7304,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2602 116),(R Z4747 u53 53)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4950,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z914,(R Z5784 u53 53),Z914,Z914⟩,⟨(R u7 Z1981 7),Z7787,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z336 7),Z5158,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1119 94),Z6760,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R (R Z2188 u110 110) u122 122),Z3708⟩,⟨⟨Z522,(R Z5338 u29 29),Z522,Z522⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7163,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2431,(R Z4175 u53 53)⟩,⟨⟨(R u7 Z710 7),(R Z5477 u53 53),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),Z7407,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u116 (R u100 Z2695 100) 116),Z4782⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5054,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z969,(R (R Z5837 u45 45) u63 63),Z969,Z969⟩,⟨(R u71 Z2022 71),Z7826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3326⟩,⟨⟨Z386,Z5193,Z386,Z386⟩,⟨(R u71 Z1172 71),Z6875,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2239,Z3778⟩,⟨⟨(R u28 Z558 28),Z5379,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u94 Z1479 94),Z7220,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2461,(R Z4298 u53 53)⟩,⟨⟨(R u71 Z749 71),(R Z5542 u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z7467,Z1765,Z1765⟩,Z2758,(R Z4805 u45 45)⟩⟩,⟨⟨⟨Z267,Z5082,Z267,Z267⟩,⟨Z1008,(R u61 Z6015 61),Z1008,Z1008⟩,(R u100 Z2069 100),Z3430⟩,⟨⟨Z452,Z5268,Z452,Z452⟩,⟨(R Z1233 u96 96),Z6978,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u100 Z2270 100),Z3860⟩,⟨⟨(R Z593 u92 92),Z5397,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1594,Z7262,Z1594,Z1594⟩,(R u121 Z2535 121),Z4556⟩,⟨⟨(R Z809 u96 96),(R Z5569 u29 29),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7615,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z2866,Z4869⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21470 ok21470)
