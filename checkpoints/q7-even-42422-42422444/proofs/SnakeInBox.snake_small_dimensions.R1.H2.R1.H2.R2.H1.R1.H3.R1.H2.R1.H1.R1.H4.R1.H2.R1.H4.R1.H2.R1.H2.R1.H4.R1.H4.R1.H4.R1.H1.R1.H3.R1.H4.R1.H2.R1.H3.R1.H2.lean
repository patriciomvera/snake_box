import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s37189 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359063) (lf 8560172056890246201400) (lf 155653)) (node (lf 58827831861283) (lf 102258876825628) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291179273090748661770) (lf 1053968763756265536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 102258473926667) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 963864884029227052) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 9150621005030519259220) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 7674512144379207122956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256632915856606773254) (lf 100064618414134) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 7896161325630509187124) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 1103473178103300116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941693) (lf 8560172037099036901396) (lf 1941693) (lf 1941693))) (node (node (lf 15235080355) (lf 136348770959432) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1080966172667019322) (lf 15235342531) (lf 15235342531)) (node (lf 14832836817) (lf 1103500669115629636) (lf 14832836817) (lf 14832836817)) (node (lf 3162411) (lf 7674737337554715590692) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3514795) (lf 7969885260326791331908) (lf 1335431)) (node (lf 8633913990596238000266) (lf 119852807815196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 1035944469373550664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047258185) (lf 7305676339897124077576) (lf 7047258185) (lf 7047258185))) (node (node (lf 647185) (lf 136348770959388) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 8043744281021662281772) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 8855464095949909688410) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 7453223273088327909388) (lf 974899) (lf 974899))) (node (node (lf 14563860617) (lf 963872583899070522) (lf 14563860617) (lf 14563860617)) (node (lf 8120639541) (lf 9150639001836842729524) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 1103509462121775126) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 6789149499130388987926) (lf 3285391) (lf 3285391))) (node (node (lf 125905692565637) (lf 1117009264881107028) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 9150539925943575281722) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 134704133947472) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 7305739406784581795878) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3506539) (lf 8560289168072744091736) (lf 4630683653)) (node (lf 103915460059301) (lf 1053968763756265500) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871693) (lf 1080989262411497544) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 8560117987306438590472) (lf 1925227) (lf 1925227))) (node (node (lf 5436219409) (lf 1035922479140667403) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 8043600170231632674868) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530437) (lf 1103464381204840456) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 117657073008704) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 954863182198407222) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 134701181157412) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 7674674281662374150170) (lf 3162383) (lf 3162383))) (node (node (lf 1035923583015338118) (lf 1117012563415990362) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 128649974579264) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132933) (lf 6789068426640514777096) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195205) (lf 8560181054193896308774) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8486529206778466173004) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 7969930263337716285448) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509587) (lf 918833285130780683) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638441930775) (lf 1026919677798383668) (lf 34638441930775) (lf 34638441930775)) (node (lf 47834326425623) (lf 1103463281961631756) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023639) (lf 7231871355800711905300) (lf 2023639) (lf 2023639))) (node (node (lf 4228112411) (lf 116553870278667) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 8412697182392592056374) (lf 34638576148527) (lf 34638576148527)) (node (lf 1576312102153994270) (lf 1103490772168654896) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195163) (lf 6789194542823244169252) (lf 3195163) (lf 3195163))) (node (node (lf 7046832165) (lf 1117024658312331376) (lf 7046832165) (lf 7046832165)) (node (lf 48933703852101) (lf 1117009263874179136) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798918) (lf 7969669054559328321544) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 8560118009296671146032) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3227993) (lf 8560181064089500958776) (lf 286731)) (node (lf 96218878664867) (lf 112155286831132) (lf 96218878664867) (lf 96218878664867)) (node (lf 120410416455883) (lf 1117021358502264896) (lf 120410416455883) (lf 120410416455883)) (node (lf 7047274597) (lf 7010510420318724866056) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000833945388945089052676) (lf 9328721948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583834161) (lf 1080958476085690412) (lf 7583834161) (lf 7583834161)) (node (lf 12396716465226540187664) (lf 8486484176279750525014) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7583965233) (lf 666609718046916620) (lf 7583965233) (lf 7583965233))) (node (node (lf 84023517546408279781031942) (lf 981884780365135883) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 8486466143189543338036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1103489670777962516) (lf 1777753) (lf 1777753)) (node (lf 2015454) (lf 8560181044298291658772) (lf 2015454) (lf 2015454))) (node (node (lf 1351717) (lf 1035940071326973963) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 963872580610621498) (lf 46734412161093) (lf 46734412161093)) (node (lf 122060556402896) (lf 1103496271203270726) (lf 122060556402896) (lf 122060556402896)) (node (lf 3326251) (lf 8560226089090658467876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3457381) (lf 7969930296323065118788) (lf 1597579)) (node (lf 26941055131661) (lf 136347495497756) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 981902372551442504) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032777) (lf 7453277314084833198088) (lf 8121032777) (lf 8121032777))) (node (node (lf 81605370723245044590002182) (lf 837764098019508268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 8412697176895033917484) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 9150621008329054142554) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 6789149493632830849036) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1777813) (lf 1080966172666970123) (lf 1777813) (lf 1777813)) (node (lf 16711622839) (lf 9150422830154240180278) (lf 16711622839) (lf 16711622839)) (node (lf 1777877) (lf 1103473179177041956) (lf 1777877) (lf 1777877)) (node (lf 3514795) (lf 7231952421693516349462) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 1035945568885194763) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954875284410613892) (lf 9150566947541339553850) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8634112179769926238370) (lf 5460866824533992112136) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359035) (lf 8191183122324250886182) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 6715425585324827770924) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 1117019159478976584) (lf 121510062301325) (lf 121510062301325)) (node (lf 1630363545428901930) (lf 7969849198544423469064) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812127763) (lf 1080958476085461003) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995749) (lf 9150404814656219037748) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307415701) (lf 1103475376321282056) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 7453313345080875483148) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 125353654517824) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 1035927976699035702) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 1103490771497566246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293455) (lf 7969885237237047148570) (lf 3293455) (lf 3293455))) (node (node (lf 3288653861) (lf 1035953267949748324) (lf 3288653861) (lf 3288653861)) (node (lf 1035945575865442438) (lf 963882476215304256) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9003074085041039229124) (lf 7969660047360073564168) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211591) (lf 7969786166841337839658) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 94562832351276) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 9150639015030982262860) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 972852293685411848) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836931262867980292) (lf 1026919677798285323) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 1116991671687970868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110882003) (lf 1103473177566429196) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 6494019607249497178132) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375858207) (lf 125353386082376) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 9150611981338590085174) (lf 12819292335) (lf 12819292335)) (node (lf 1827035) (lf 1103489673193881656) (lf 1827035) (lf 1827035)) (node (lf 3440925) (lf 7674638258362913259556) (lf 3440925) (lf 3440925))) (node (node (lf 3825606665) (lf 1116987273641295900) (lf 3825606665) (lf 3825606665)) (node (lf 48933166948361) (lf 1053959967663112256) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608643271) (lf 7305604282303086018568) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 7453376415266868084784) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 7969930289725995352120) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 125351036977180) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 1026932871938015304) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755017) (lf 7674593206973476683784) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 117657073008668) (lf 112711552835717) (lf 112711552835717)) (node (lf 131953275027628) (lf 8412634126500250615852) (lf 131953275027628) (lf 131953275027628)) (node (lf 16174948557) (lf 9150611998930776129622) (lf 16174948557) (lf 16174948557)) (node (lf 132506789224625) (lf 6272586616372495335436) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963870385950048390) (lf 1080963973643681803) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 8486484157588052852788) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865737) (lf 1103472078725873686) (lf 66526426865737) (lf 66526426865737)) (node (lf 16510599358) (lf 936830093736149012) (lf 16510599358) (lf 16510599358))) (node (node (lf 6778363941) (lf 1117004865827602443) (lf 6778363941) (lf 6778363941)) (node (lf 97926090784102505085681668) (lf 1053944574500208698) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 134703462858822) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 6789194543922755797030) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 1044942873072304196) (lf 7158066364012550996100)) (node (lf 1351106279510458404) (lf 1035944469373550620) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495237412451287052) (lf 1117010363385823304) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905372803303) (lf 8560081958509419560968) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695879) (lf 94567328710700) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 9150566939844758159404) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 8855473108646722584676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 8560036924712169029644) (lf 2007219) (lf 2007219))) (node (node (lf 1515657) (lf 4832362507) (lf 1515657) (lf 1515657)) (node (lf 34638576115739) (lf 963870381587300406) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 1103486373316771876) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7969885235038023893014) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 1117010364392734806) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 9150639005135377612858) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603338648727339076) (lf 6789032397843495747592) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506491) (lf 7305793449980110340134) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 8633886968994110799916) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 8486457149184428113996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 129758144512202) (lf 8560172030501967134728) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 14161191059) (lf 819754091852234763) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 8633913994989921583156) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 1103489669972656136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798679) (lf 7453376395475658784780) (lf 7986798679) (lf 7986798679))) (node (node (lf 119859250946186) (lf 128649974513675) (lf 119859250946186) (lf 119859250946186)) (node (lf 846779546229620890) (lf 8633995060882726027318) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810651) (lf 134701315375142) (lf 1810651) (lf 1810651)) (node (lf 3227925) (lf 6789149506826970382372) (lf 3227925) (lf 3227925))) (node (node (lf 3825606695) (lf 1117018061242564708) (lf 3825606695) (lf 3825606695)) (node (lf 57729259987013) (lf 1080976068271767616) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 6051207670890045292552) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342663) (lf 8560172049193664806954) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106507) (lf 100064618266635) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 981879282807078956) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 9150548947436481200212) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 6124985642184786214924) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295408787) (lf 1053941275965161483) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 981883680853655604) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1103492968776024076) (lf 135804250415303) (lf 135804250415303)) (node (lf 136904835801273) (lf 7231952420594004721684) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2886000675) (lf 126453166161992) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 9150639002936354357302) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 1103503966845255736) (lf 14967070927) (lf 14967070927)) (node (lf 3359011) (lf 7305739405685070168100) (lf 3359011) (lf 3359011))) (node (node (lf 10920940896786848202788) (lf 954862082686615580) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729796874249) (lf 1035947767908483136) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608413863) (lf 6272631650169745866760) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 7969930285327948841008) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1044936276002537528) (lf 1335429)) (node (lf 129205167022243) (lf 136347495432220) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 1117004865827602504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227529) (lf 747672312316477448) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112161729912970) (lf 128649974218763) (lf 112161729912970) (lf 112161729912970)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 9150639020528540401750) (lf 6107603027) (lf 6107603027)) (node (lf 132506722107568) (lf 693631315811188748) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1237129) (lf 102263910039610) (lf 1237129) (lf 1237129)) (node (lf 66524816023607) (lf 9150611980239078457396) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248486510664) (lf 1103489670912180246) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3162371) (lf 6125057705276382412822) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565667) (lf 981901273039798283) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 9150503897146556252218) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 134703731294282) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 8560081975002093977638) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3359083) (lf 8191327255104513048646) (lf 4630585349)) (node (lf 97318390292645) (lf 1080983764853276700) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 1080983764853276744) (lf 121509793849541) (lf 121509793849541)) (node (lf 131957033582820) (lf 7453313342881852227592) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3288473613) (lf 963864887586111532) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 9150638997438796218412) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522516036) (lf 9150639029324633423974) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 8560054939110678544396) (lf 1859795) (lf 1859795))) (node (node (lf 972878684649324680) (lf 116553870213131) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1414164371814629402) (lf 1053942375476887606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1103496268921569316) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 7305658335394219212826) (lf 3178765) (lf 3178765))) (node (node (lf 127005338427555) (lf 1035947767908483083) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 117653516124224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727093284) (lf 7969624018563054534664) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3350935) (lf 8560172046994641551398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 7896026213243641315372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 8486466156383682871372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 129207784521898) (lf 8191246156226359771144) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12013756563) (lf 98965375156276) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 918833285130879028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 1103500665089097736) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130791) (lf 8560262104693537964044) (lf 16712130791) (lf 16712130791))) (node (node (lf 156132597514252) (lf 136348502523968) (lf 156132597514252) (lf 156132597514252)) (node (lf 12685058221) (lf 9150539923744552026166) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 1103496269324222506) (lf 1810637) (lf 1810637)) (node (lf 3277079) (lf 8560036937906308562980) (lf 3277079) (lf 3277079))) (node (node (lf 7046897703) (lf 1117019160754192486) (lf 7046897703) (lf 7046897703)) (node (lf 44535120453641) (lf 1026937269984591936) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 7010438362724686807048) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 7305739412282139934768) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 136348770959367) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1080958476085624876) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 8486529211176512684116) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 7010429357724455305228) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295670933) (lf 1116991672963498036) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841255) (lf 1080962874132201524) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 134699570544652) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007277) (lf 7969822183543728963604) (lf 2007277) (lf 2007277))) (node (node (lf 12013838499) (lf 131948912115723) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 954865381221597242) (lf 14161584323) (lf 14161584323)) (node (lf 1827037) (lf 1103509464806129726) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 7453367401470543560740) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 100060390408220) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1035953265466703936) (lf 1663051) (lf 1663051)) (node (lf 1044962122311188646) (lf 7453223270889304653832) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3424597) (lf 7305793459875714990136) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 7674737348549831868472) (lf 548869)) (node (lf 90067113590792198824411146) (lf 1080966172666970140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918090) (lf 1080990361923141696) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454243941) (lf 6272640657369000624136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42333143932933) (lf 102263909990428) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477613) (lf 981879282807144492) (lf 4362477613) (lf 4362477613)) (node (lf 12396576851988690042896) (lf 9150639019429028773972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584211025) (lf 7969660049559096819724) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777031044682629126) (lf 100064886849590) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 9150539922645040398388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1103475377126588436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1810621) (lf 7674737328758622568468) (lf 1810621) (lf 1810621))) (node (node (lf 12013887651) (lf 954875276826345483) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1116994970222854202) (lf 14161633475) (lf 14161633475)) (node (lf 1810649) (lf 1103503967650562116) (lf 1810649) (lf 1810649)) (node (lf 3195179) (lf 7969885242734605287460) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3375461) (lf 8560181070686570725444) (lf 1597575)) (node (lf 8633913991695749628042) (lf 125351037042716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 1053958868151468104) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 6789194527430081380360) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385055) (lf 810742494416699403) (lf 385055) (lf 385055)) (node (lf 12282405043) (lf 8412679162496524402732) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 9150612001129799385178) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 7969732107153134878732) (lf 811091) (lf 811091))) (node (node (lf 14564139159) (lf 981886979388424203) (lf 14564139159) (lf 14564139159)) (node (lf 8120705081) (lf 9150666023434607001652) (lf 8120705081) (lf 8120705081)) (node (lf 1777879) (lf 1103472078994309146) (lf 1777879) (lf 1777879)) (node (lf 3318163) (lf 7969741119849947774998) (lf 3318163) (lf 3318163))) (node (node (lf 125906229436549) (lf 1117009263874179083) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311429) (lf 8412679170193105797178) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 1103509466550960216) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7453313359374526644262) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 1117019159478976540) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 1117018059967332424) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076604459) (lf 828737105609293832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 1035922481624170540) (lf 1204243) (lf 1204243)) (node (lf 1387139475112755220) (lf 8412535051706494795828) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307530389) (lf 1103466580228128776) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007269) (lf 8560081960708442816524) (lf 2007269) (lf 2007269))) (node (node (lf 50029859659795) (lf 119852807749643) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015911276715) (lf 963870381587365942) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 1103478676869480486) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7969822186842263846938) (lf 3211535) (lf 3211535))) (node (node (lf 1035927981061849222) (lf 1117012562409111563) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 963883583311200390) (lf 131948912115776) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307766132901) (lf 7231790284410349322248) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227973) (lf 7969930279830390702118) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 837764092986343468) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 9150611993433217990732) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 8560226073697495678984) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004465157) (lf 963869285364187188) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 1035926877187342388) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1103464381473275916) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023607) (lf 7305658332095684329492) (lf 2023607) (lf 2023607))) (node (node (lf 6375596059) (lf 116557561364552) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 8855419040162426601526) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913148743045081579550) (lf 1103496269726875696) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244315) (lf 7231916400593078714404) (lf 3244315) (lf 3244315))) (node (node (lf 3825508361) (lf 94562295316508) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 981902372551442496) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 8559964864919107715080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 828759095841849392) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 891813888671662136) (lf 548875)) (node (lf 102816082665643) (lf 116553870213148) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509478091) (lf 1117024657037197376) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 7231871349203642138632) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 116557292929052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 1116987273641525292) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448525) (lf 8855419057754612645974) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856721) (lf 7453160222693544607756) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 1026920779927552054) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 8634040095779488186420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1103492969312894996) (lf 48934106603593) (lf 48934106603593)) (node (lf 2015422) (lf 7674755343157132083220) (lf 2015422) (lf 2015422))) (node (node (lf 3020202019) (lf 1053954470104891403) (lf 3020202019) (lf 3020202019)) (node (lf 55530505183301) (lf 981886979388538938) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 1103500669249847366) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 6494019617145101828134) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3506533) (lf 8560226106682844512324) (lf 1335443)) (node (lf 24741897609229) (lf 1053954470104891420) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1026938369496236104) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 7674638242969750470664) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1433739) (lf 94562295316491) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 8486484153190006341676) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 8855491117547673960538) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7305658327697637818380) (lf 2023669) (lf 2023669))) (node (node (lf 12416360585) (lf 1116994971229945914) (lf 12416360585) (lf 12416360585)) (node (lf 16711622837) (lf 100060390490166) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 1103475378200330276) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 7305739397988488773654) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 1035945571368353878) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 8486529196882861523002) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8560118003799113007142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 810742495222071340) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1080992560946430024) (lf 130306155323533) (lf 130306155323533)) (node (lf 1630361895557480490) (lf 7305793433487435923464) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10134659219) (lf 1080958477897957420) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 837768491032854580) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 1103478674856214536) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 7969822179145682452492) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 126450682822667) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 1053942375476953142) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 1103496269055787046) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326223) (lf 8560181047596826542106) (lf 3326223) (lf 3326223))) (node (node (lf 3825524773) (lf 1053967664244621323) (lf 3825524773) (lf 3825524773)) (node (lf 8486466157489704943750) (lf 1026932871938015296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 8191020976244990836744) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 8560081977201117233194) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 918828887084367916) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 9150666036628746534988) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 5534689831825006821388) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981046450943836164) (lf 1026919680415924276) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 918833285130944564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1103483073171226636) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 7231916391796985692180) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 125351037042699) (lf 1335331) (lf 1335331)) (node (lf 105015844192430) (lf 8634112154473037873206) (lf 105015844192430) (lf 105015844192430)) (node (lf 1827031) (lf 1103490772705525816) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 7969786163542802956324) (lf 3473693) (lf 3473693))) (node (node (lf 7046897713) (lf 819754091852234780) (lf 7046897713) (lf 7046897713)) (node (lf 57729259970569) (lf 1080981565829988416) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608643239) (lf 7674539163777948139528) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539277) (lf 7674737344151785357360) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 8560226100085774745656) (lf 1106053)) (node (lf 102816082649251) (lf 126450682822684) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 1035940071326974024) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121032807) (lf 7969741112153366380552) (lf 8121032807) (lf 8121032807))) (node (node (lf 94567463469188) (lf 119852807454731) (lf 94567463469188) (lf 94567463469188)) (node (lf 131953275027628) (lf 8486421102795223040044) (lf 131953275027628) (lf 131953275027628)) (node (lf 131955422773452) (lf 8634112172065223917654) (lf 131955422773452) (lf 131955422773452)) (node (lf 132506990739664) (lf 7305604284502109274124) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1237141) (lf 1116992772206690358) (lf 1237141) (lf 1237141)) (node (lf 3825655861) (lf 8855419039062914973748) (lf 3825655861) (lf 3825655861)) (node (lf 1549287205854937160) (lf 1103473178237517846) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 991345) (lf 8191327227616722354196) (lf 991345) (lf 991345))) (node (node (lf 6778429477) (lf 1117004867103031372) (lf 6778429477) (lf 6778429477)) (node (lf 97926681079912863791333380) (lf 1080966172667084858) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024067) (lf 1103496271471706186) (lf 6913024067) (lf 6913024067)) (node (lf 3506477) (lf 7305703377987562766374) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3457383) (lf 7969903275824812474438) (lf 872488965)) (node (lf 1351106279510458380) (lf 1053958868151468060) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920055308) (lf 1026940568519524424) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136905372803301) (lf 792708308590264328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695919) (lf 918828887084204043) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 8486529189186280128556) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 6494019602851450667020) (lf 2023651) (lf 2023651))) (node (node (lf 1777801) (lf 9328721984) (lf 1777801) (lf 1777801)) (node (lf 34638576050203) (lf 981884780365217846) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1103489671851704356) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 7969930271034297679894) (lf 3227913) (lf 3227913))) (node (node (lf 3691372583) (lf 1117010363385823243) (lf 3691372583) (lf 3691372583)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339044) (lf 7010393326728413020168) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522875) (lf 7453367402570055188518) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 9150395803058917769260) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 8634031101774372962380) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 129758144512170) (lf 7453376393276635529224) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 10403111059) (lf 837768496066019380) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 8855274923874838855732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1103490769484300296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 7969903243938975268876) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 128652189450304) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 855786745484361882) (lf 9150503894947532996662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853205) (lf 1103483075184492586) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 7231871364596804927524) (lf 3162391) (lf 3162391))) (node (node (lf 3288653833) (lf 1053968763756265483) (lf 3288653833) (lf 3288653833)) (node (lf 40136939708425) (lf 1117004865827602496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 7674755355251759988778) (lf 3408201) (lf 3408201)))) (node (node (node (lf 221195) (lf 112159246352395) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1026915279751872556) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 8634058127770183745620) (lf 14027448523) (lf 14027448523)) (node (lf 62129856897071) (lf 6272559594774731063308) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283283) (lf 1053941278180196404) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505339063) (lf 1026919677798449204) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 1103496267310956556) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521933528) (lf 7305739396888977145876) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 87650737709102135901454371) (lf 128649974579211) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5033746499) (lf 9150666024534118629430) (lf 5033746499) (lf 5033746499)) (node (lf 14967038159) (lf 1103509464403476536) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 7674674287159932289060) (lf 3211559) (lf 3211559))) (node (node (lf 10920940896786177097736) (lf 1053941275965161500) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57730333745161) (lf 1053962166686400576) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805189808295) (lf 6493992579054663139336) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 8191327243009885143088) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 8560172060188781084734) (lf 1597573)) (node (lf 6862972516324592599178) (lf 112155286896668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 963886874261880904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161893) (lf 6494019600652427411464) (lf 7584161893) (lf 7584161893))) (node (node (lf 139275) (lf 131948911755275) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 8043735273822407524396) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 9150666042126304673878) (lf 5704933395) (lf 5704933395)) (node (lf 1085497268139327664) (lf 6125057699778824273932) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1515671) (lf 102263910105146) (lf 1515671) (lf 1515671)) (node (lf 8120639543) (lf 8634112153373526245428) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 1103490770423824406) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 6493992586751244533782) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 1035944471588290644) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 7896161328929044070458) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 1103500669920936016) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 792724801264680998) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3391851) (lf 8560262136579375169606) (lf 1409392645)) (node (lf 103915728511147) (lf 1117012562409111580) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886871749) (lf 1117012562409111624) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355080093924) (lf 7674674271766769500168) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5435957261) (lf 981879286095626284) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112869924) (lf 9150666019036560490540) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522515988) (lf 9150666050922397696102) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 6789194529629104635916) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 116557561364544) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 1080963973643763766) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 1103500666968145956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 6494019610548032061466) (lf 3195149) (lf 3195149))) (node (node (lf 127005875298467) (lf 1053962166686400523) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 119852807815232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425541) (lf 5534689829625983565832) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 7453376409769309945894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 8043600165833586163756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 9150548943038434689100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177963) (lf 8560181037701221892104) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161240211) (lf 98965106786356) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 954862082686713908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 1103503963624030216) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 7231799298206673846292) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279038238836817932) (lf 136348770959424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916332548268) (lf 8043744286519220420662) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832804045) (lf 1103500667370799146) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 6494019616045590200356) (lf 3293463) (lf 3293463))) (node (node (lf 7046750217) (lf 1080992560946429963) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745223) (lf 1035944469373550656) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808365607) (lf 7231799291609604079624) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 7453313364872084783152) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1269899) (lf 94560953008139) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1116987273641459756) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 8634103163766457532500) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 7231790286609372577804) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283269) (lf 100064618348598) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 1116991671688036404) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 1103464382010146836) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007261) (lf 7305793440084505690132) (lf 2007261) (lf 2007261))) (node (node (lf 15235063971) (lf 131950724382792) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 963872580610555962) (lf 15235326147) (lf 15235326147)) (node (lf 14967054545) (lf 1103490773510832196) (lf 14967054545) (lf 14967054545)) (node (lf 3408169) (lf 7969876235535350530084) (lf 3408169) (lf 3408169))) (node (node (lf 58826892337187) (lf 954863182198259740) (lf 58826892337187) (lf 58826892337187)) (node (lf 50033081294923) (lf 1053967664244621376) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076843046387410583718) (lf 7674584199774221926408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 7453367412465659838520) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 7969885253729721565240) (lf 155655)) (node (lf 90068884478223274941366282) (lf 1116994970222805020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 1117019159478976576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 6494001586253917896712) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 4295196683) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 1026915279751938092) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 9150666041026793046100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584210993) (lf 8191020978444014092300) (lf 7584210993) (lf 7584210993))) (node (node (lf 10256777044238822162438) (lf 954863185621057590) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 8043744285419708792884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1103483073708097556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134156258083004) (lf 7969885233938512265236) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 15235113123) (lf 981896874993221643) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 918836583665827898) (lf 15235375299) (lf 15235375299)) (node (lf 1810641) (lf 1103509465208782916) (lf 1810641) (lf 1810641)) (node (lf 3244331) (lf 8560181053094384680996) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3391845) (lf 891820485741428804) (lf 1204363)) (node (lf 1417261) (lf 126450682888220) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1080980466318344264) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121098345) (lf 7010555456314998652936) (lf 8121098345) (lf 8121098345))) (node (node (lf 647199) (lf 810742500255236140) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 8855401020266358947884) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 8634112174264247173210) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 8560027917512914272268) (lf 811059) (lf 811059))) (node (node (lf 1220745) (lf 1035930175722176523) (lf 1220745) (lf 1220745)) (node (lf 12416639157) (lf 837769590544482358) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 1103489671180615706) (lf 16711885015) (lf 16711885015)) (node (lf 3326211) (lf 7969786155846221561878) (lf 3326211) (lf 3326211))) (node (node (lf 810742502000967812) (lf 981902375571374166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377182341) (lf 9150548933142830039098) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 1103509466953613406) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 7674674288259443916838) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 1117021358502264860) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 1053968763756265544) (lf 130306155323589) (lf 130306155323589)) (node (lf 1630363545429098570) (lf 7305766411889671651336) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1543675923) (lf 1053936877918584843) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 8633895980591412068404) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 1103472077786349576) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 7231952416195958210572) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 119856096297024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 981884780365283382) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 1103483074916057126) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 8191183115727181119514) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981531652230) (lf 1117012563684425818) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035941177349128326) (lf 136347495497792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474179749) (lf 7305577260705321746440) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 8191327237512327004198) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 837764093523214380) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 8634112166567665778764) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 8191327221019652587528) (lf 16175177933) (lf 16175177933))) (node (node (lf 46731190509573) (lf 981883680853491723) (lf 46731190509573) (lf 46731190509573)) (node (lf 30239992635415) (lf 1053941275965259828) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1103466580496564236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7674593213570546450452) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112407) (lf 117656804573256) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 9150566945342316298294) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 1103500667773452336) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 7305703376888051138596) (lf 3277083) (lf 3277083))) (node (node (lf 7046897701) (lf 954857684640038940) (lf 7046897701) (lf 7046897701)) (node (lf 44535120437257) (lf 1026938369496236096) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214755541699262988326) (lf 6789095448238279049224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440973) (lf 7305793455477668479024) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 7674755362948341383224) (lf 286739)) (node (lf 129204361732267) (lf 117653516058652) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410282221763) (lf 954875276826345544) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 7305658325498614562824) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017453136398098442) (lf 116553869918219) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030849709) (lf 7822338316140471222316) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 9150566962934502342742) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856689) (lf 6051225687487578062860) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429642899) (lf 1053942377423388726) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 9150548929844295155764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1103496267847827476) (lf 66526426882133) (lf 66526426882133)) (node (lf 16510599358) (lf 7969930269934786052116) (lf 16510599358) (lf 16510599358))) (node (node (lf 55528894275619) (lf 1080976068271767563) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 1026922976333332538) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1103503967784779846) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 6789167522324991524902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3539301) (lf 8560262135479863541828) (lf 1597587)) (node (lf 26941055082509) (lf 1117004865827602460) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 1053959967663112264) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132506789404901) (lf 7969786148149640167432) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695883) (lf 94567328645164) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 8634058105779951190060) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 9150639022727563657306) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 7453232280287582666764) (lf 2007267) (lf 2007267))) (node (node (lf 14563844233) (lf 1116994971498381370) (lf 14563844233) (lf 14563844233)) (node (lf 136351858475188) (lf 918834384642506806) (lf 136351858475188) (lf 136351858475188)) (node (lf 2040025) (lf 1103478676735262756) (lf 2040025) (lf 2040025)) (node (lf 3383707) (lf 8191183113528157863958) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 1053959967663112203) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 9150611983537613340730) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139264581) (lf 6272523563778688778248) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440955) (lf 828753598283710502) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 810742495758942252) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 1117021358502264904) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900137643) (lf 7674728314962298044424) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 837768491569725492) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 1103483072902791176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 7453340366678639755276) (lf 8121147479) (lf 8121147479))) (node (node (lf 102264984453258) (lf 126453166161984) (lf 102264984453258) (lf 102264984453258)) (node (lf 855787295844221082) (lf 1080963973643829302) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 1103500667102363686) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178773) (lf 8560199061995336056858) (lf 3178773) (lf 3178773))) (node (node (lf 2617548809) (lf 1080989262411497483) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 1035940071326974016) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003056068993060733092) (lf 8559955857719852957704) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260743) (lf 7010591503803715354666) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9195012228) (lf 3416479) (lf 9195012228) (lf 9195012228)) (node (lf 7449468971) (lf 954857684640202796) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 8412679184486756958292) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981059645083369476) (lf 1035926877187244043) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104703966975552176150) (lf 954862082686779444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 1103489670241091596) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032761) (lf 7305703368091958116372) (lf 8121032761) (lf 8121032761))) (node (node (lf 2617548835) (lf 125353654517832) (lf 2617548835) (lf 2617548835)) (node (lf 1441187619047669808) (lf 9150620988537844842550) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 1103496270263746616) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 8560081973902582349860) (lf 3490077) (lf 3490077))) (node (node (lf 7046832137) (lf 98960341893148) (lf 7046832137) (lf 7046832137)) (node (lf 57730333810761) (lf 1117010363385823296) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805324288199) (lf 7969687068957837836296) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 7969885249331675054128) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 8191327247407931654200) (lf 1138821)) (node (lf 129204361715875) (lf 128649974513692) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314800843) (lf 1053954470104891464) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274569) (lf 8191102041038283653128) (lf 7047274569) (lf 7047274569))) (node (node (lf 112159649513604) (lf 125351036682251) (lf 112159649513604) (lf 112159649513604)) (node (lf 16107577518) (lf 8633995055385167888428) (lf 16107577518) (lf 16107577518)) (node (lf 1728595) (lf 8855473100950141190230) (lf 1728595) (lf 1728595)) (node (lf 132506990739632) (lf 7453178237092054122508) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10134659209) (lf 1116992772475125814) (lf 10134659209) (lf 10134659209)) (node (lf 66524279136309) (lf 9150566944242804670516) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248486510676) (lf 1103478675795738646) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 991297) (lf 8560262109091584475156) (lf 991297) (lf 991297))) (node (node (lf 55528894341157) (lf 963886877550231636) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 1116994970222919738) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6913024035) (lf 1103503968053215306) (lf 6913024035) (lf 6913024035)) (node (lf 3522861) (lf 7453277330577507614758) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3539303) (lf 7969930297422576746566) (lf 1409359877)) (node (lf 1351104630041640972) (lf 1117009263874179100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082885) (lf 1035947767908483144) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621465828) (lf 7231952413996934955016) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 113261375733894) (lf 918828891312324652) (lf 113261375733894) (lf 113261375733894)) (node (lf 6863008549520194945170) (lf 9150611975841031946284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 9150639028225121796196) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635))) (node (node (lf 1777849) (lf 112155286831115) (lf 1777849) (lf 1777849)) (node (lf 32439015923739) (lf 1026920777310011446) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275482) (lf 1103490771363348516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 8560262110191096102934) (lf 3260681) (lf 3260681))) (node (node (lf 6912663591) (lf 1117010364661170262) (lf 6912663591) (lf 6912663591)) (node (lf 56629748359235) (lf 112155286896704) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134550210374361710628) (lf 7305541231908302716936) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244351) (lf 7674728331454972461094) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3473779) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 819749694476828716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 8855392030659290234956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 129758144315562) (lf 7674737322161552801800) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 12013723795) (lf 98965106720820) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9150422829054728552500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 1103492968507588616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 8560199054298754662412) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 131948912050187) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 8043735279319965663286) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 1103489672254357546) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7305658340891777351716) (lf 3211543) (lf 3211543))) (node (node (lf 7046832167) (lf 1080990361923141643) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852103) (lf 963886874261880896) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616135) (lf 6493929528659879837704) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457353) (lf 8560199070791429079082) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 117656804573195) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1035922479140831276) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 8855419056655101018196) (lf 14027448519) (lf 14027448519)) (node (lf 110620845065368920025317422) (lf 6493920523659648335884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147925125) (lf 1080962874132037643) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 1035926877187407924) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 1103503963892465676) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933496) (lf 7453313349478921994260) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11208532131) (lf 128652189450312) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 102259413745722) (lf 13356277955) (lf 13356277955)) (node (lf 14967087321) (lf 134702523334712) (lf 14967087321) (lf 14967087321)) (node (lf 3227943) (lf 8560118002699601379364) (lf 3227943) (lf 3227943))) (node (node (lf 10920940896786848202760) (lf 1116991671687872540) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 99135754527527676485877828) (lf 1080983764853276736) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1108013067185963206) (lf 6789140484234552836104) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3375445) (lf 7305766438277950718008) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7453376426261984362564) (lf 1138823)) (node (lf 8633859947400709554314) (lf 116553870278684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 981901273039798344) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500738633) (lf 6789167505832317108232) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253969) (lf 136348502523932) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 8634031084182186917932) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 8486529214475047567450) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 6272631652368769122316) (lf 974947) (lf 974947))) (node (node (lf 1777815) (lf 954865384644313146) (lf 1777815) (lf 1777815)) (node (lf 4362543157) (lf 9150620987438333214772) (lf 4362543157) (lf 4362543157)) (node (lf 136903762043093) (lf 1103496267982045206) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227907) (lf 7231862349700968775702) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499013) (lf 1053958868151468043) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 8043735281518988918842) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 1103503968455868496) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 7010591501604692099110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 8191327260602071187536) (lf 4630618117)) (node (lf 97318390292621) (lf 1053967664244621340) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1035953265466703944) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549880550) (lf 7969822176946659196936) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3288473609) (lf 1026915279751708683) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112869908) (lf 819754092523339828) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 9150666053121420951658) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 7305703363693911605260) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 117656804573248) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559987) (lf 1116992771199598646) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350219) (lf 1103503965503078436) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 7010591495007622332442) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 1080983764853276683) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 125351037042752) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474425509) (lf 6124985639985762959368) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 7674737338654227218470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 8412535047308448284716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 8855419052257054507084) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 891787500392595464) (lf 15906726117) (lf 15906726117))) (node (node (lf 7748434236364146507923) (lf 98960878764043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 963869282075672628) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 1103509461182251016) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 6493992585651732906004) (lf 16712130743) (lf 16712130743))) (node (node (lf 156132597465100) (lf 112155286896651) (lf 156132597465100) (lf 156132597465100)) (node (lf 1564735) (lf 8486466144289054965814) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1103509463463952426) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7969759141945038684196) (lf 3326231) (lf 3326231))) (node (node (lf 3825606693) (lf 1117021358502264843) (lf 3825606693) (lf 3825606693)) (node (lf 48933166964745) (lf 1053958868151468096) (lf 48933166964745) (lf 48933166964745)) (node (lf 65428391780423) (lf 7305586267904576503816) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293515) (lf 7674674293757002055728) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1400971) (lf 98959536390155) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 918828887084433452) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 9150611997831264501844) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 7305577262904345001996) (lf 1974385) (lf 1974385))) (node (node (lf 954862087049461892) (lf 100059853537291) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 8633995059783214399540) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1103466581033435156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007229) (lf 7674728321559367811092) (lf 2007229) (lf 2007229))) (node (node (lf 11476983971) (lf 136348502523976) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1026922976333267002) (lf 13624729795) (lf 13624729795)) (node (lf 1827033) (lf 1103492972534120516) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 8560172045895129923620) (lf 3457321) (lf 3457321))) (node (node (lf 58827831877675) (lf 1053942375476805660) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 1080989262411497536) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108013067185733798) (lf 7969732104954111623176) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3490133) (lf 7674728341350577111096) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155659) (lf 3211609) (lf 8191246182614638837816) (lf 155659)) (node (lf 90068884532267569981440010) (lf 4832362524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 1080992560946430016) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498697) (lf 6789149491433807593480) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 80999653353768227677749252) (lf 9328656412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 1035922479140896812) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220432) (lf 8412697199984778100822) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856716849) (lf 8559955859918876213260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777044239291965446) (lf 963870384875814966) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 8412679166894570913844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1103486372243030036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577716415) (lf 8191246162823429537812) (lf 16577716415) (lf 16577716415))) (node (node (lf 8338730055520019054755) (lf 1026932871938015243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 954865381221662778) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 134703328641092) (lf 1777873) (lf 1777873)) (node (lf 3309867) (lf 7969930278730879074340) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3424613) (lf 8560199085085080240196) (lf 1335435)) (node (lf 26941055131685) (lf 131948912115740) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1117009263874179144) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161865) (lf 7305703361494888349704) (lf 7584161865) (lf 7584161865))) (node (node (lf 647215) (lf 819749693805658123) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 9150548925446248644652) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 8855473103149164445786) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 6494001588452941152268) (lf 679987) (lf 679987))) (node (node (lf 1515669) (lf 1053944576715079738) (lf 1515669) (lf 1515669)) (node (lf 136901614297269) (lf 837769591081353270) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711885013) (lf 1103496268250480666) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 7010591492808599076886) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049378) (lf 1035945571099918422) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276964839618) (lf 8855419042361449857082) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442787) (lf 134705744560232) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 7969822193439333613606) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 1117024657037197340) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 1080990361923141704) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098538) (lf 7453340364479616499720) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812111379) (lf 1053936880133685292) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 8855256909476329340980) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237829) (lf 1103473177297993736) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007221) (lf 7305739392490930634764) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 125351036977163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 1026920777310076982) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1103489671985922086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 8560172040397571784730) (lf 3260687) (lf 3260687))) (node (node (lf 8486322024707295297670) (lf 1035953265466703883) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 954875276826345536) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497435301) (lf 7674512142180183867400) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 6789194546121779052586) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 9150422824656682041388) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 8560262102494514708488) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801187861) (lf 981883684142137396) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1080962874132135988) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 1103472078054785036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 7969741118750436147220) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 119856096297032) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 8634103147273783115830) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 1103509463866605616) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 7453277329477995986980) (lf 3375389) (lf 3375389))) (node (node (lf 7046733833) (lf 1053936877918584860) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745221) (lf 1035945568885194816) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118569510) (lf 7010456377123196321800) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457357) (lf 7969876242132420296752) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 909828287181176888) (lf 548883)) (node (lf 129204227498147) (lf 119852807749660) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 981896874993221704) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584161895) (lf 7453232278088559411208) (lf 7584161895) (lf 7584161895))) (node (node (lf 81000834017453136196747268) (lf 117656804573212) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879694508) (lf 7896125292435443646508) (lf 11879694508) (lf 11879694508)) (node (lf 16174948559) (lf 8486529212276024311894) (lf 16174948559) (lf 16174948559)) (node (lf 132507057660081) (lf 6125012663782550487052) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429905047) (lf 1053942377691824182) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 8412697181293080428596) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 1103509461987557396) (lf 66526426882121) (lf 66526426882121)) (node (lf 1818814) (lf 8191291198819703324692) (lf 1818814) (lf 1818814))) (node (node (lf 3557138469) (lf 1117004866834595916) (lf 3557138469) (lf 3557138469)) (node (lf 55531042086981) (lf 1035930175722291258) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1103509465343000646) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 7010528451209908797478) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3359079) (lf 8560289157077627813956) (lf 1597603)) (node (lf 11068262641749675245580) (lf 1026937269984591900) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920104460) (lf 1080981565829988424) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136904835916005) (lf 8191147077034557440008) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 94562832187403) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 8855419034664868462636) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 9150666044325327929434) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 7969741114352389636108) (lf 2007251) (lf 2007251))) (node (node (lf 14564139157) (lf 9060286528) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 954863182198341686) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1103483074781839396) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 8560172038198548529174) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631049348) (lf 1080981567373705302) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172895966150788) (lf 9150620990736868098106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 6493884492663606050824) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 7305766428382346068006) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 8043591158634331406380) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1117024657037197384) (lf 130305886822541) (lf 130305886822541)) (node (lf 129207851638955) (lf 7969876220142187741192) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8412553066105004310580) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1103486371437723656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 8560172032700990390284) (lf 8121147447) (lf 8121147447))) (node (node (lf 119857170497674) (lf 128649974513671) (lf 119857170497674) (lf 119857170497674)) (node (lf 855787295844155546) (lf 1116992771199664182) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 1103509463195516966) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195157) (lf 6494001601647080685604) (lf 3195157) (lf 3195157))) (node (node (lf 7046750245) (lf 1117018059967332363) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964805) (lf 1053954470104891456) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074083391570215076) (lf 666607519023661064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293511) (lf 7453367404769078444074) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 963864884029161516) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8634040113371674230868) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 6051198665889813790732) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147925139) (lf 1053941277911760948) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 963869282075738164) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1103490769752735756) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543862660726840) (lf 7969786154746709934100) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2885984291) (lf 126452897726536) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 8855491097756464660534) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 1103500668310323256) (lf 14967070935) (lf 14967070935)) (node (lf 3522845) (lf 7231952429390097743908) (lf 3522845) (lf 3522845))) (node (node (lf 7046897673) (lf 98960878764060) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852041) (lf 1026940568519524416) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805324288167) (lf 6125057697579801018376) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211601) (lf 8560181059691454447664) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 8560262128882793775160) (lf 1204357)) (node (lf 129205167055019) (lf 131948912050204) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768067) (lf 1080976068271767624) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642341) (lf 8560036922513145774088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891447050372) (lf 126450682527755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16107577516) (lf 8855355984270085161004) (lf 16107577516) (lf 16107577516)) (node (lf 5839167571) (lf 9150621006130030886998) (lf 5839167571) (lf 5839167571)) (node (lf 132506990543024) (lf 8559982881516640485388) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14563860629) (lf 102258876825611) (lf 14563860629) (lf 14563860629)) (node (lf 4362543159) (lf 8634103146174271488052) (lf 4362543159) (lf 4362543159)) (node (lf 12691900403601495457864) (lf 1103483073842315286) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 925761) (lf 6789095455934860443670) (lf 925761) (lf 925761))) (node (node (lf 99517413499043) (lf 981901276059746388) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115943860034904068) (lf 7822338323837052616762) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 1103509465611436106) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 7969786164642314584102) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 8560226107782356140102) (lf 2483101701)) (node (lf 1351106279510409228) (lf 1117010363385823260) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082829) (lf 1053962166686400584) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621465828) (lf 7305739390291907379208) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140957193) (lf 954857688331354156) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 9150620983040286703660) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 9150666049822886068324) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 7969759128750899150860) (lf 2023603) (lf 2023603))) (node (node (lf 14564139145) (lf 112159514787904) (lf 14564139145) (lf 14564139145)) (node (lf 1414164371814629418) (lf 1035927976698970166) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 1103492970386636836) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 6789149501329412243482) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952352403462) (lf 1026940568519524363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 116553870278720) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 7674476113383164837896) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 7969876236634862157862) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 819749695013699628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 9150539935839179931724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1062978719843958954) (lf 7969885227341442498568) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14161207443) (lf 98960341893131) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 98960878862388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1103496267042521096) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 909804097925365772) (lf 2040055) (lf 2040055))) (node (node (lf 156132597514260) (lf 131950724382784) (lf 156132597514260) (lf 156132597514260)) (node (lf 12685107373) (lf 8634031089679745056822) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 1103490771766001706) (lf 1810645) (lf 1810645)) (node (lf 3227927) (lf 7969741127546529169444) (lf 3227927) (lf 3227927))) (node (node (lf 3825524745) (lf 1117019159478976523) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874311) (lf 981901273039798336) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 6789077433839769534472) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 7231952435987167510576) (lf 3162443) (lf 3162443)))) (node (node (node (lf 614411) (lf 126452897726475) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1053936877918748716) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (node (lf 13503521126143666798638) (lf 6789068428839538032652) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14295408773) (lf 1116991672695062580) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 1053941275965325364) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1103509461450686476) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521802424) (lf 7674674278363839266836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11476967587) (lf 131950455947336) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 918836583665762362) (lf 13624713411) (lf 13624713411)) (node (lf 14967087313) (lf 1103500668712976446) (lf 14967087313) (lf 14967087313)) (node (lf 3260711) (lf 828752498772082724) (lf 3260711) (lf 3260711))) (node (node (lf 10920940896786848186376) (lf 100059853537308) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99135754527523827993837576) (lf 1117012562409111616) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1108013067185963174) (lf 7305649318299359805448) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391829) (lf 8560145035292481929272) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 7674737355146901635140) (lf 1204359)) (node (lf 8633913991695816810634) (lf 117653516124188) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058123378647646346) (lf 1026937269984591944) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121032805) (lf 7010528434717234380808) (lf 8121032805) (lf 8121032805))) (node (node (lf 385041) (lf 136347495137291) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 9150539918246993887276) (lf 3557187619) (lf 3557187619)) (node (lf 14430150867) (lf 8634103167064992415834) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 6493992581253686394892) (lf 974931) (lf 974931))) (node (node (lf 12416376969) (lf 954865384912748602) (lf 12416376969) (lf 12416376969)) (node (lf 66524816023605) (lf 8855491096656953032756) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384981) (lf 1103500666028621846) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 6494001593950499291158) (lf 3260675) (lf 3260675))) (node (node (lf 125906229502117) (lf 1080980468130512980) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 8855392020763685584954) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 1103509466014089296) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 7231952430489609371686) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 8560262142076933308496) (lf 2483200005)) (node (lf 130304007577771) (lf 1117018059967332380) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793849485) (lf 1053967664244621384) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549880548) (lf 8191183105831576469512) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 5435957257) (lf 1026915282369413164) (lf 5435957257) (lf 5435957257)) (node (lf 11363446580124630417428) (lf 819754093060210740) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522401300) (lf 1103463281693196296) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1108019663920054450) (lf 7453277316283856453644) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 32437539397651) (lf 117653516058635) (lf 32437539397651) (lf 32437539397651)) (node (lf 105016045559979) (lf 918834384642572342) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350171) (lf 1103509463061299236) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 7305739400187512029210) (lf 3326221) (lf 3326221))) (node (node (lf 819750800901554310) (lf 1080983766665396314) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 126450682888256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 6493920521460625080328) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 7969885243834116915238) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 8633895976193365557292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 9150566957436944203852) (lf 5436465227) (lf 5436465227)) (node (lf 15906726093) (lf 7969903241739952013320) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 98965375221812) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 981883680853590068) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 134699302109192) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 6789149498030877360148) (lf 2023655) (lf 2023655))) (node (node (lf 2080595991) (lf 112159514787912) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 9150548930943806783542) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913148743045081579550) (lf 1103489672657010736) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162395) (lf 8560054952304818077732) (lf 3162395) (lf 3162395))) (node (node (lf 3288637449) (lf 1117021359777448042) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 1080980466318344256) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 7674521149379438624776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 7969822198936891752496) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1663115) (lf 100059182235659) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 954857684640268332) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 8634112170965712289876) (lf 1712209) (lf 1712209)) (node (lf 7584211049) (lf 7453151215494289850380) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 100064886784054) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 9150503893848021368884) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 1103472078591655956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1941725) (lf 7969876226739257507860) (lf 1941725) (lf 1941725))) (node (node (lf 12013854883) (lf 136347495497739) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1053944574500143162) (lf 14161600707) (lf 14161600707)) (node (lf 1827025) (lf 1103496271069052996) (lf 1827025) (lf 1827025)) (node (lf 3522857) (lf 7453376408669798318116) (lf 3522857) (lf 3522857))) (node (node (lf 58827831894059) (lf 1116992771199516700) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 1117018059967332416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 8191093033839028895752) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539285) (lf 7969876246530466807864) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p37189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee43e2481d903a212240dc8471035202e423880a8e3721ac38d47c190d61f02354c8590d51213e42b86a88ee321543544725909e1aa20b9c77102e5004639280108e3f1c7c008471d8e3a004238dc71b00211c6638c8010a1d7032402d90ea8f9711d43e5511980ca4462854c07d215142ae03e90aaa0bf019c82f441980fe106204bc079012d172e36185ca85af1b1c16b42d98d8e0b620dfc065037d106e03f841a883f01fc20f41c780ca071a0e1c0650385070603281c0838b01940e2422380fa088a10dc07d0435087603e821c843f01f410f505b80fa416a110c07d04411bce36086f2899f1b1426743c580ce0f12088c0630221025603c8094812701e4049409980f202622e4c6c30b91174636185d08b9b1b0c2e645cf8d86173a26ac6c509a9134636284d0899b1b1426644d38d8a134a16ac6c705a90b6e36382da85a71b1c16946f58d821bd237bc6c10ded413e03d904e829f01ec0a7414d80f605321e3c067078d0f2603383c88787019c1e150b78db242da843c6c7210d420e1be9082a0930194824516d84a21c128b5c5a5006145a632f8704a2cf08d48b2c79d0f2321343c8444b889641b28b1c6690e0945863368450a2bf010c83243cb80ce0f2a3dac7570f6945761ab834e8f6f20743db4e2983a2075c71447df8f721f7a3afc8690ebd456e01683aea2b301ec8a75157819a00c23a3c175035102a63a380a8a2ab047c186515380420064036515188ea02d28a7c47701694406880808aa29b1a1c242514b8f8e1cba393c05900ee1c9c89d51378ec21f223e5c0650be20f223a2c851106110161b984048e8302a43a2885b0f961d04434872f07b244dc89e47d990d61f628a4c07d04ea02d220ec07f0839451e02c9146a1df02a48778102a28f01ac00183b8884301fc2105073a0e612228a2c06504ee02d28a1c3e50905450602c9136a27f00cc045513b88be01641b9913aa27b016489dc3d9077544e63f68484a26f000c035474b8e9602a2202c643080944d639987f0a2671d04054485190da214435451318d220a52897c05900720fac035512d844a0a3a895c7570ec543a600880a921d21c6a3c3c81d0f0d1f0e42d87c2a25305dc12d47d18f721f42880d1010151449e0bb81a48e871d0c05451258e2a2df2876c17521d9448e02c80b7010e01ac890c7330e79080e1998202a1bf019486f511f80ea080a3d5c86d0f5544763f987b90e7d446e50a87151489440e03c824b2205446613b81bea22f1e743bec84d0ef91ca639487fca1bf09dc86f481190da20423a4c74901511fde43687f6a22b0a7415e5113853a0ce2888c29d05751d3e3a7886b0e61443e0a09106a21b0b3c0d25107853a441a3c0c8690f01442e0b885df036d1dd642d87748e67216c399510980b602a48778108a20f0aec86483388f5321bc3d4473b90d61cea882c5b321031aa48408822a2070134049478390d61e0a880c74110d21ce287fc0790086024a393c7d101521c9c3a550fd8e8a02a287dc85b0f9543e61b984e3077d43de02d8720a1eb011c832410180b60402879c07f21e311cc05a47218e4202a23abc85b0ead43be3ab885b0e891c863908746a1c701e4871475390d21d4a876c27f0ecb019417881be8eb3211c3b247218e421d6408050eb82be04023b0c86b0ec11f1e43487c6a1d321ac3a1415180f60542873c759108e1dda872c86b0e9d4206437884e835f01f40d7477980fe4202391c7230ef120ee436883a835f09f410f41a7834e00640d7415380f6034c0a950e38096024a870c06504fe437e0ba81bea1bb019413f81750381436e00d90d9805e069286bc04920c9435603d81528f4f11f42c4472b8e561e9a864d0c90f5106060bf81810d7d1ca63948864a1a7043c18441578282055a868c2bd219f217c3ccc86d0f31433636382a305a9432e0bd80308f4721bc3d150c990de1e5a863c4990975431614d81b505d1214e42986a88ff321843fc480f901e21bc3b350c38dae1c2a396c72d101e14ca860c535067242fe40b88210f6142f625c853321771fd485cc86f101d42de36086310de542d6354881310c2214a859c4e50fea20064378800a15b42b435f50b18ed21e6e430879aa15f127429a50ad805600b42d450ab84fa086a854c27b0439429e28590a5892e12e2851c017005a0ea2850c34d06a2427e03e817704fa087284ec4f909ea0372837c37d20dd426e03f847906fa108284cd0991cc20f5c72b5099a12a398c1ed8e54a12f0d5c1a8509587da0f5472d509380ce0f1437283c2a1231f34847c8470eb14236033847921170f14844c5e90bda1afa843c355054a0b4a842c0ad016200c20bdc17902f61afa27fc6e509fe019c23c83c4a107019c23c83c2a10311ec210507f95760d5c5d9507d81a212c283dc55908ad41e635986b90a0141de2ac845aa0eb1b0436b86f6a0e71f1c43487eca0e31b5c36f8634a0df01fc23c84188a0b141435a84fea0db1614382506b8aee1c12830c07f06ee4182834c47520cf019c1ba83c4a0cb0184036506380c211d41e25061886a11cc20c505f88ea0f0a82ec1a3033600c282dc17d0435416642f882590da209282bc6af20ab19b4829c5590e0941461fe8538a09f036c0a7504d89461294018504b85420d7c19b504982fa09ec0e35047893a14ca822c1b5062e07c2821c3b707e9) (ReplayFast.packedGroup 6 0x4a362c785b6a51701541805289a4da02d403d8350a50f109c2128e7aa50b1c5c65e52838e2e32ba940c71317e949fe32c865f083149f60338504a4f713b438452638db6498a93cc033084e022293bc53107fd49d63dc8788a4c71484931414582be03240a252738a3a0ea2938c27906d549be2bf8dc6a2e701048b946778c8619da936c07d04fa02d2935d09b20de49a632f86528e9f0fa425b874f00d5499e06280c91cd91d3e3a780eaa4cb036486a52638ad61402877c05b21dd44ae062815502be05148958102a4c30154018525f8b42497637386bea4b711bc2ea83baa4b302cc8a981c0a4af034c088525588fa0f224ebc47913ad494e1a3925184fa0daa927c6dd064e1bda926c58d0b6544162c69104a497155c38252498aae1332923c4a70a95491625084cca487149c91952418cb61c124ebc37d07890ec64eb8430874f0e9c00d83b0a47f013c21e923d86ee0ea291dc6f30d66172a91cc7a1057548de35d85cea46b1f9c21852338aa612842675231854a0d42917c7f7104a16c435184b8a45b1284269522b833e0b62914c49f09a1489e24f84cea44b0a8c16b522390721e2a910c39f0b9d487e8649114a43b084484b521b8ff21eb290cc5990ca1485e2aa84110a91275e41c87e093ab1ba4087851f0a0126262ce8030929716742cd8030918312842a448978d6a152229dc53b13a921de14680b48a77230429d8877112e205243bc56d0a76205441f898910ee01bc2bb86971296275c385921584f202d24ebc6d713ad484e1ab870493af1c544eb453b8a76230638486d7118148462948588937301cc038815893531dbc0ac453b80e601dc2ae85690ad626e44d4849d0a7527564ea87171295056e073815aa41f1e5411a520d86821c121a2c34501b20532905c2110ca54826108834a93a71f9c40a49c7853a0cea476c07700ea249244bc8970d8223064eb87151295225e41f898911da225c460498980ee01d4331865b138e274c492c58f0c9523b603a80710f2208cc14087e700ee1a5c23f842f0922262244bc07300e201d4333870506ae0d6444b892511da0a7419d92078f621db40ac5205893214e2901c7e70ed548063708710a3ff01e405a51fd802e06928fdc5550a9d47e61ba83c28e8b1d142f151f7809e02528fac41d08420ddc83b51f380b6138c42c9091021147c63a98738a3df1b1c36181aaa3db167c32851eb80720f4c1dd914b00d53f967f38fed07d23f927f3c3d307ba3f9a8f4ced70bbe3b428f3c279226147960218094a3c701ec2b68569016a478600f814ea3bf034c0a651dd8cda11628edc545209d47660b282e70201475e066814ca3ab069c0d482a705a9474e05d803d0856022a8cbc65d232d47460a6815101b615228b5c5a722d516a62d486bea39f093c38251cd84f20a4a8e5c6e30e1147261c0837f0d7d471e2ac8450a38b45d419b51c3889202528e0c475078946fe42288130a6546f613c828ea377126429951b985460b4a8dbc47d0795403e232900ea36b1b842b5870ca36700cc1f2842b00d646c68908088a35f1cdc3f98488a35b197c32b51ab802a41928d4c5990b91469e32d8654808b011483251a580c602d28d1c24d0e09468613690fc8d1f124c347906c8617093c185519f84f2453a8cec36f0771466e3328704a33301541d44301a1320eb217dc30105f61afa8cac47d2329465e2cc8656a32b13e41e4519386ea13b48c8c47d0785463e14e8336a31b19f431c518b885602228c4c497227d461e16281aa8e3f040c87381b68d17423c38f430b86161a2c382518586ea0ea28c1c7b90ced460601783aaa2ff05ec0d4517d8d821c128bdc10322f31d4c3a6517789c6042289cc821227145d63d986a8a2e712dc075517188fa419a8b7c423090945b6197836aa2a3156c3825143a27a1c1289fc7250f2d112e1b783ba84b3112c04a425584b21c0412a513d809a094404951338b8a0eb2891c375075544362238096a2171714880c375075943e6330825aa1330dec1bc86be84a7094c8b6509586d202d2846c6e10ad61c22845c7a30f2d21be24c838909710c2e225849286070c0c35b830a90db01c4880486b80ce422a393c4670e4d13fe27f850090d30df4846420380ea080a430c0bf2285101603b84048ac711c42b1485b80be442a42cc46921f1215e038912290ab180484c406d80ce01b2429c06722a12136230913c909701c489f484980a24432423c3ef212901ae02c806a828b01cc0a2408b80e2022a047c071011d081603a8204828f01cc0a3414980e605221ddc05f0775021e0388086880301dc20043b980be0ee21dfc05f077d0ef602f83bc836f01740db410980b60422081c05b0205041602d8104820f016c08343ff80ee0ffa201c077080502260388088811b01c4046420780ea081a422c86110a5200e4308802904f218441347e390da1f8a3c6c86d0f191c7642d871c9013216c404475190b61d42410c86922651c6643487188faf21a442247bd90d21f5a3d9c7bd0f651e863de87a08f2b1ef43ca477f8f7a1dfa3b7c7bd0edd205e41088168ffb20843fe47e990421fa23b6c8210ed920fe426883e9067213441947e7909a1f9a3eac84d0fa920a642688288e4b21bc392417390de05ca41cc86f107120be437882e8f731ee4425481f8f72207a406c7b910191fce3dc87f28f8b)) (q (ReplayFast.packedGroup 6 0x40529fbc19505864fd697285b8a7e74f7c6c053f1824e404281ecdcb27aa4f74033903d27e20fbc0939002a7e3019c0939004a07b372c2bf903c888b02c4222937b092545c63749170a7df143c28589a0a7db0a040e99386a7d707e4825503d80ce049c8034ff39fe640f29eed3d51b964f7409393e6a7d315641d453e780ce018471b8e3d07aa38ea9eecdcb0afe4f729f2ce5b079e39429f1c01301294f8636b86f2a7bf008c00986c50d860eb29eec061024e38fa9edc0230026110c26583a8a7b308a443653d7815e0a529eac1291b954e0e0118013075a19a41d44f1380ce01947df93831f793c3e7c183ef1f013c1e78383ef07e240ea783d03507e640da6e5cdcb00ce01846e28f0f1e060fbc782857d1e0d3c3e0338dcb0afe3c1a6e5cdcb07ba0f64787857f0afa3c32787cf130b0e3c3a9e9c023002614a41d453d18e4a2172937cdc907aa371a6e5c0611b96370409a8dc907aa49ba9e7c6df0bfd4f3639486eea7971f3487d908f21fa001c08153c98f3a1df40f953c787a239329e2c81d0cf14f0e2cb85caa7831ae435985029c6338c470b53bf8c7e18f42cb85cea77b02bc346863f0cd60a429ddd3bb039a077c7e186911f2d4eee7ab8f8703a61a447b553b98f320b0a2fec5fd0d6617e29dbc55b244d4ed601180130d8a1b0c1d68d08a7674ecc1f983dd20114ece80283df202d400680083eb07a64022800cff907be40027fed00307a63ff2899c023002644ca9b4d36726d14ec600f801323ae0d5407e53af8b8a092c0d453ad882219429bdc0230026199433183aaa6e71b7c9b94e2f82be4a8270ac06500c2384c02b8e6926f609c47744dff80ca018470a8dff039238ba9d5c19322214ea60ca85b8a74f199432d841a90e70184038807710e636c421e8e38a74b43bc28f8874a74709c472153a180ce018471b83d71c814e7e36b86f4a73b108c1d7539b8cc617229ccc03900d60e4c3e08730a72f16342d8539587b20f947fc539380ce4e4c1ec83e51df54e4e03380611b8a0f346e14907935e18c448353918fe6120a9c7c66b0e0940e603380611cca0f6481c538d8dba0ca437b538b89be3c628f5c36f23d54e2649e8289135d4e1e033806500c238349c2cf5503be3e4a9c1c06700ca01841ea83ef1c194e0689f82baa6ff07240e68e2ca6fb48e4926537b80ce018473485df1cad4de614d81930b1a4934820c6d3210124164cd81b512093fce82091311fe54dde19581aa920f269c0da8906a6eb1b7437a4e31839238c29b9c06700ca17f29b8c4430e094dbe1aa8704a6db08e4147536b80ca018c1b282ab06194da603280611c0e3e440ef8f50a6cf074c0e68f60a6cb19ac0cf923705a54d8e032806305460c229b0c06700c238dc0e98fd8a6bf004c01081ab06b206a2962c6fd25894d7600c81bea28f1cd43e683d9228d4d6e1ab834ca6b30dbc1e783b88fb71f0c3ed5357a10a0f129aac43d26a70ddc20c53518afa04e29a7c0c702aa051a9a6c6e30e1515162a290d4a69706040df47dd880219d440e87dca69314c40a4534782d209cc1b1534582be03240845343870a1afa9a0c269036d4cfe02983aaa67b14bc197814102a237aa99dc16502114bd628d92e102264bd299cc83f10294cde36687130e2a42345f545ad8f2e1e8439288670b5a1bba99ac0650382009c05a53338a6a203e4078158a6631b7c384532f899e135425183aaa65b1b7431c86f2a6570e34994c58f0b611a7e34f86a125994c9e253854913ae141a992c38b0c3a16c2991c4a10afe161c2a591d724654c861c6922ea63f181c2c685b1085a4c763f4882aa47b172c2e4805524794c6e2cc820d0ca54c6615480f305b14c5e33885910c89456e00b915aa62b06441418236a62714a491953119c0e3e7c1e98fa0a61f3e347d186431f594c362c7930b8b6648e691c882ca61301e403e866b033e0972983c52b0ded13461c384d09f37190c7cd53058b3e1962981c14125a627127a9c6df0e153c767b78f1d05c63d4a980c1910b714bfe3d68338a5fb009c0df52fb8a4e41d297cc6d725ef14b437b52dd8ab24b7297ac49f0ad61b8428052e980fe01f48cb80790052005432f92e8a577196c95d52f3909e4bc63fe84b8a5df1ff442752ed8cc61c12975c1b51e6d4b7633292dca5d30eb422c52e78b664b96414879ca5c70a6c15e52d38aa24b4a970c5570a36489a774c679103a1d22759c07900fa3acc0aa8ee8a5bf063c0c888eaa5bb01fc03c849108ad4b6e2c785b2a5b30ff432252d78c3616ca96ac3fd0a654b2603f807b0aa64b22969c07f00f615a42a652d18b1e07f4967c3fd0c954b3625d82bd25971e843ff52c98942153a963c55d0e194b168f7825ca58720fc3d752c1905216c295fc19124994af61ae91b4a57701fc03e8654a5731eac3d25121806601ac890884aa56f24b495ac71512314ace36d85250ded4ac6012811101560dac8da52af84f605f40e052ad84ee4a92955c04f012d4aa634e86a309c945c6087849f099a14048b88502a54f060c0c286be84c701d41318748a54b05d40e052a38bbe0ef2950c0c921dd4a7e03b846910414a761a3814c8877156421d8704a5371a4414b52998d2211d4249529784ea08e494ac17704354a4e7ec92711fe94a4619a8850a51f4a3c71881d71f314a3e0f581d103d2385a93ec06324f9) (q (ReplayFast.packedGroup 6 0x222c25984b71c960ea42ac938300c2019c669870500c2019c0318ddd018a0194706801f1dc2040c3ad87b7011e37a40a68edb065e391413782e706c5023e030806700c6377406281030eaa439439d802300260ea421180651c1a01cc0478db5247e111c0498e531caa091c127845f1c4e372406092a0811f031401d912b02aa023c074832f044a0adc1ad488b80c2019c06f801f1b8e222c0a78de89117018403380df1b8e37346da850919a6004c04a80930cda222c72c891d134a05049098920923b19b49db89970282484c48e4e5980ce0184224844d1caa0f84725488b911e4edc4454dcd80c2019c0318ddd018a47846f4815f22f63b926e3c50900ce018c91989950aca141221dc00100c2019c0318ddd1c6e037c011801f0026371c72a8dcd1cae211c26e850f0a160f8472c8e4b08761c047718e451dce37a48f0814d2466151c1ab809320f60ea2773c06100ce018c6ee80c500ca38348ec875521ca1e0c13780131dca36d489e8093048e37dc1128e2102da080a772c03b02aa03aa771c06100ce02bc76d8de91dc60dac2b48329138222740a0892a9dc7018403380631bba0314009832f06ae024c6da803b02aa051407587638ea21d8a76dc01f1db53b86030806700c6377400f816502be39146f48edb8682053221dc5c100ca019c0308e0d00c6377466980af0e0a379471382650876057c8f18de88b83008c009855727d110ee03080671caa334c06f80af00ae004c01087051bca4e0c2e08e27099e4cbc06090570846197c21d844f043a394c6da8e2108be00ec9ec4dcd80c2019c09a8e369b8f018403380631bba15fc2c38e5909ba395a436c5c9050f1ae4269400190da0a1c0008dcd0b0e371a6f2c68d0529373643682870002019c0308e371c6a0f342c38e3a9b9309946e44dc7825e371a6e5c3d7278d371e03093931b8d37261348e1a9b8b0b74083486d8002161c6e283e510da00040339003025e3c0a6e2c86d050e00040338ff9025e3bea4d7c5970b9121b66e283d907a6372c143800100ce37344368ffd09c61244291852d135d21b66e58001050e0f4c1ec83df1b8a37340b3842308da019409793b51dc23c04378855910da37226e7c55f103e1d726e6c0631e5204bc76d4dc580020a1c1e983d91b8a37340978dc507b20f4c14380b100ce01947fe8f9f0926074c3488fd69b9b02c40328efd1dc2124c3488dc983a63baa6e2c3df07a60a1c0008067200204bc78049af93621c4c4d7486d815e4ef46e191311d0200cc05b886c9b8702bc8e7828e90db019477280af00ae0a3c1128f1104e221b2143c287026a00026e0c1fd2095263e3ff87a105850a1e143858700010a1e000806700c20a1c2648dc11de60f6477b428780020a1c0948ef6850f372c4c7828700c20f646e0806100c6375c271816708da4e0c9ef87052762379406481031b771d7440f8560931f000403381291de5241699b86ee850f00040118013098e4fa2000c023002600041438905131e36ec2218557075136ee03380611337266c71b83e91ff1266e1ee83cf1c69263e48282870002019c0308ef91c7a40149ed83d31ffd24160008dcb0aba49f403380650046007c00985590aae0ea46e18dc901fa0cac1928dbb131e4cc4482899b076e3efa4c7cdcb0aba49f400085590aae008c00983a91b86007c6e480fd065636ec167806500c2125c25d87fd10ca37144c783891c9e3edc0e68f7a9b8b1b3431486ee9b87007c0098dc301fa0cac9f789950a2226c26e1c06700c2370c6e283e91df5370e1ee83cf1b85372603380611b923c141e98efe850f40440938f0c8003372c000855d0b1100066e68f1500020a1c1ee8dcf024e074c7774dcf80ca049c7734dcd850e019c03288751e2a0a1c0338dcd024e3bb26e6c1d3000136ee49e89a78e2a26c243ac1271dc50a1e0008f1500ca0a1c145cfa703a63f7a143c06700ca0f749b08fa080033c546e5855d24fa02c4033806500c601846dd8e231c6e381c6eb8e3d08da136c1ed83cf04ca059c7208e35134e124c4d784471b62108c43a8057127a0a1c145886d000243ba4d3c06500c2381c0338e370046004c24883ab134e390a6dfc06119b21c126ddc1271b7536f61ed83e71c9536ee78a8dcb0aba49f4033806300c236fc6e28dbb1b92138c1ed83cf1b9a370c9c4806100ca36f40338dc50046004c24883ab1b9e269e31689a69e2b02bc033806127ce3c3478a8dc51b920f6c8988dcc9e2b4f9c78680af24de0f7c1ee91311e2949be78680af00ce3c141f991311e113c36033926f1e1a3c141f78f029e1b0f741ec8f0ca4df019c030926f1b894f9e6e5855d27ce1624057806727f2049c89893b2934f177c4d353f9824e157493e80af00ce018c030801f002638dc6eb8e3d09c60f6c72086910526223c1ac835701fa4c8c8eb8921134a05046f253e780ce0184093901127f238dc71e8ccd079e4f9c71a53f9a022019c9fc90051ad60fa49f38ff8a7f340441e983dd27e63ffc9f3c44520d9404603393e727f20f741ec9010a7f340141f79002a07b019c030901510aa40f41ea8e62a7e34fc481083f320454fc61f483eb20754f761e983df07ba40b29eacd8907ca35ea80ac3dd202940f6033806110aa399a80ac3d907be40fa6e5d3dd207a0f741ec8dcb27aa4fc46e593d527ba40f41ee857f024e) (ReplayFast.packedGroup 6 0x5c49a04db58dc2129c2b784fc9b6315bc92349c180a203f24d8c38f2519269e2ab84ce934b0f6434749a18dce165c2fa492b8c4a183c6244855925621524cac35104724282423c92b1cc6211c733493d95e6307c0738a229257405478349218c4e1894621454581b61512483c2390b8a238e0bb81a8911f12842a548738d7e4264438c5a30061201e1ba905e8f6f0dc421283fe8e4305f4854443ba70a074c21d45c1a3960daa28ac35926c9131e32f85a5081e1942222c28f0cce0a52137c6b30d5a1ae40c0808f84ee070201fc04f0125000601f8001011e018c032844507ba3c8c1ef8f3507b23ccc13781d31e491116031806100ca33046f08dd307aa0f3c1ed8ddf1bb6378c222826f1baa170438284c703923742263c5c526bd0c0e2ad84d285e715ac9984265893212e2123c547029d05b62c08704828b06942e74001800200fe09a803e815f01c403b8eac80af12c435f4001811e019402b83dd07a60f649f98001207a3f0c81485c1015e074c7f840af815e01946f293d70e0a0a3c12493ba800300042bf808f00ae03140a2808f07be0f641ee80af00ca3f140e98ff2828b059c23680e389c636ec0584057811e015c1e783d500c2038c72680651c2240f400084df007e02bc2e0814502da16242b58329127a241c33e8289052a38aa0b6c5c100c2335c06f806700c626c428292e10aca22744d0938313821c1499e80e712560d5447b4145811e015c1e783d500c2038c72685c10002137c06f806700c614446e381450ad614120a2c0df00c2007c0098995134a133c447814f267a37ac490912b1b6e024c04a835720ad038e0008057011e137c01f85850afe49f449e888f134e49f426f80c501be02bc375832b11c6038c07389950a2a133c26a8807100a1ad487287530de602c48988dcd1bfd015e047800100c2051481e8e61079a1184727816d0b820c0c132805702ca091c7244057818a018402b872100e201dc6dc8e5f087a4f8a132c06119b202bc05d80c11b7238b46f28dc2848f00fc12382f300c20514730801f02ce057c81c8ded26d615a486a42478606018404781451cc20f3472785c108c202bc438836b04ca16248f18e2d1bda057c123430380c2023c0a28e61079a393c2e0846100ca384c05782dd05ce39241b5858923c637b4039826502be091c716426580c2023c0a28e61079a393c2e0903d015e379414783571b7d091e0308e6901821a1c70a416d80ca018470982711cd105160478001018a018400f80130afe49f4732816708da138c058875d103e223c2af852f029e37b40aa85311b72397c21b8094807f023c000806300c2004c01082471bae03140a290111c760f3423093a11c6a0c0c0b384e304ca388c0b6803b007e36c49d78df482db21cc3db8061048e00040318dd7018a05148088e3b011e11841e68e350606059c27184c70eaa4e840328e0700ae14a48998df502da1c6c1b98e39087a36c405d93a321dd21ce0308247028a404471d808f079a4f4c71a47b7848e018404781451c760f3471a807110e636c421193e284cb01840318dd700ca381c011801304ca030487793a510e6108c1d44303848e01840a283032021131e1238061011e0514808800100c6375c06280b1060715f471f42938b0e04e2123c08f07be0f6403380650026008412390111ffa35b47d29013039a074c7b98fdd2266171426381a926be468a123c08f07a602bc0338065048e40047cf81d322623f5a123c02300264f7c222824704de4da42e283ab26be4dc2137c0af2261091e0338587276505162c380610002037c03181388163059c2718102811f019c04780b1048e05149ca826e828b091c04780670162051480483f104df161c80141458002018c03380b11e56031404780651f4200d40098021028a1d340e68dc91ee10516058808f0002018c0338f2b018a091c2c39003017e15f4803816708c609bc1ae85831ad6004c3a9875f02020b741818fd925260cbc14987051db60d5c79f8093028a0554763430380ce01940e98fa084df018c0338f2b00ca3e8402b83031fea09bc17388710e41091e00080630162018406f81388163023c00080670162091c09a87b71fda0fbc1f98feb1fde019c22280651f264f7c0e68ddd1ec91ede09a82470002023c03380650f6e36d41f981d31f8136d603380651b693b8621a90611cb348cc1d447b781621edc0e98f128f6f11149ef87b71bbb17149af906c9b9b004c0108dc9a26617140d584b3056e03b2123c08f000202c40338065026a3f941238db583a63efa123c06700ca0fa40e98fb0816302bc033824701624f7c4cb913127a9091e05780671bca091c2c382930d1f1a3c1f283eb206d1a3e80f83f120450a4e057802300264dec149866d0cd60eaa123c0671e0e11149f840b180ce037c0588023002636d46e481351e0e4fc434783a90756161426786b90b9609241234dc9815e44c409a80670046004c7898dcd075617146e44dcd9b9a0fbc1f4901e9b9b40841f290349b6b019c05785591b6a1c14898828f049204d47898dc9839a3c3a6dac067015e04d478384910529265e03393df1b1e24761f58d7a9117155422b47b7a7da019c9c3843b839a3d921b1c067002600848f78d34848f004c01082cd0349023e0338061000238dc21d806700c2023c09a8e56811f018403380230026)))) (q (q (ReplayFast.packedGroup 6 0x215636b8708908f21544234ded8932481485d84b89bcb37943844deb818244e26f2c6ab0e0937864e390c92221377e2c891749b9b164436887249b97211441e864a9b8f0e348534b1f878617fa4eec29d0da216348e249db86224b8a4e7c31525c527361d189cb8342173a4deca4701ce32124ddc845107926de5728717163d26b618a8b38931f263c25f49a58c324caa4cec17d04f6088a4c8c6d70e192636301937c8fbb11ac3ee498b89e249ea4c3c0411b99261637c92c4930702fc8a3497f87164c7a2b0c4630ac125e628f917092e7059c8f94727817e1c9a4b5c47f134925860638ee492bb075c9b3493187be372a494d3dd27e124463809218920f058c9a448dd8aae4c8a459c46f2545226605d918a90b702ec8d9420384d6080a202c4670809158e0b4856290b309b442d485780be2162425c03310ad05fe0bf8dc69083015448347b788be1eda3d7c66126351e2e2ac92e88ed7180c9264721816e212a344c2a51bbd1a1632e921884df17ac137464986b24c222fcc27b20b502be057865b0c9219744e688dd116601c403b80750cc223240ca82350d121e4a057c64911ba01cc03b807100ea17e434289310ed63ad474a88410f161c8446480af11321ebc4628929068e3b3438686e30dc2244492b82e71d151e2e0388077116619ac3c5484192621dac03880770cce198c46e8841119b069c75048418cc6199c466476b91ba1924420895d119222643b589b9113525764ae893100e201d446e86491082198c0d388cd1d39257646e8649108222cc211895d0032006c10e80b30835257683288dd0c922104459842312c200bc4ae841b0166087a4b0c8dd0c9221043908663126201c410e81ad04ea23346d58e9b03a63a7a4aec8dd0c9217e4420893100e601c40bb895d1d1a0d1c387495d8cc6233446e493191ba1924459842310820262476c54b0d7a0d42466c193031e22f2420c685108222ca342c8b300ee01c403a8684918b01cc03a89c68bf3192446e88b300ee01c403a85f90d0b276c34286631396065411a87930fd210c41c589728bf3237432488cd0bf222cc420842300e201d403b80991d6917e646e88b30c92210439088cd118a198c47685f9034e24c22fcc07100ee1c84057868d04ea3b5476b821d0bae00840c2853b229211f42fc493180e201dc75080af03923afa476c8b308460262466c8dd0c9222cc42084230e0201cc038807508f6106c20e802f00360e141be8547119a025c74848cd80e601c43908221043a09f404b834d1d323a4c74786b70bbe17fc29d48c591661574420807300ee232444c88150a6e15a44de489980e201d43c8818f0469210603b80710cd6199c3c5c9cd11da2104344c7e908620e2c4bc468593b6199c462464991ba1a1438b86490aba01cc03b89510cc21974344878b217214dc2b489428d0b2374459807700e21a1421784810e2e24c2342c6850cba19843f587950e2e1a260388075115623344a346858c92226445986ff00e601dc03886850b1211fc217920302b11a1632488b30d0a1a244ce49358d6e0d2a466c19504691a264b9807700e212041c4842f0fca1fe4853852313591a1632488b300ee01c429386850cba1a24330893512ba12041c5842f0fca209c466495d8e2625fa49ac6190c2e25fa466c5b9032a2332344c713139d1a1638989dc8c9322cc342807300ee01c403a868911da192498b864b0a76162c3519331126a1a0c21785690fc226dc85c8538926b1b7c38593310cd62334470c62f0dea1bcc2fb85f504fe0bc423e84ed23f21734457c175037d1a26459807700e221043f4842f09021c4c34286ff0d1225fc03b807110821fa4217848108fe10c440b88430ede01cc45785890aba15a40ac8537112522be293896b071e2582344c66b115d1a1603b807100ea1a14324884310821e543f4868904651a16038807511c21a1411948e180ee01c43c987e90d0610ba459c8b30cc619a44c68717126922ce459807100ea261c33686650cbe22f44e689cb11c20a1411948e180e601dc03a878b217220e498b864b0a761a8c99885390ad226da459c07100ea23844ae88b30cca197c4ed88c911da06549078842916725740388075131a22cc32d8195131608d491188ec92bb199c336898c91c323844c286610cda260c4c548e191c201c403a8195046a1e2c41c88ed12ba197c4b949859166197c462898391da163c41e882711e1233638988cc91eb0aac18248f183264b5a470c8e111e2198432f88b291e3238430c88f50cda23c44c548f5918a23c6476858f11d320f441381930b65238630c807300ee01c403a8195046a1e3c3c5879b104e42e441c85b30b7223b435186a5071a14e4160871301be238432f89dd133a490c4dd48e1930a260c921899091bb37846f288f51bd6237403b80710cd6198433688e911e223841c583b111d937ae14288a28d131a242174de58cb623c433188e911da21043f4807700e2199447084310cce228c03a88430f2a37942d782349bcb199c451866311d2196c47888ed107a209c6f1c58f032216ca6f0c07100ea378447a86670cb6198c45188f111d223b442187950465378638b88d69bbf0d541a54ddd8c124afa6edc2770389375e412877a9b9b12dc0764dc98056005c0d54dc785de070a6e1c175038536fe2cc865d0b9536e693f86529b6f) (ReplayFast.packedGroup 6 0x279a19ec3f9067a199c331866507624cc474e8855085e27c44d48a34885f4cc447689a919022d6462b8a9f18fa2f840ca808518ca1e74414842f0c0249324d4c71514da2f645ed8b2f032a181414d831526f923b6581871515b510be3c887e7046e10bc140847f0d310ec619e86650cc6199c37f83f9266221541d888ed223636d46348cb520b62ae2476d03913e50ec619e866510aa3a7433183b111da26a452c8a3f145a27fc50c819513624b946324a598e2a296450849a98cce27a4333871513c523b642a87eb93ea1c544f643b1867a1bfc387835d0cca215474e93311dfa198c33383f907621fac47689a90b1e065482d9133225526a685480851fc923b60738715207a163c82d90568fd7039c3f58ab51532298455b8a7b0b1e0e3c14d89db0da60c443ce8797105220fc3d193291e2219123f5c71518fe129c3708e6887634cc433286630cce1c0437f8fc5202a2bfc58c83b1010a0e3c0fc843111da1fac09d89a89f8b40545294f2581ce3c949464f238a5a42da6f2c0192231290635a870c867b0cf42aa8a4098ff039c53d8a7514aa29bc4e786cf0b220a6c8c44c7b8b222d42629c50927c12d5e2c686d316a30a6c89f89da953b0a6c369872494831c3c38486b50d5648342a54a33a42a1a5a4c4c5d10b960e8c4c44a3185360aea517c6e70611149629286db0de528ae374810f0a01263e07382c3131e1e7c1c3876d08b602040ae46ed8dda16ca4fdc6310de9279e248858893cb1244349499186521bd247bc61d26550cf66f293311d3a264447b833d13ca28cc51889fb141628bc4f881950b2231943ce88290b66181442a8a34867b37944c888f71d3a4cc41fc89e7067a2a746298c7f16ae31ec5ee8195010a1634632879d10521e443f385b3046e10bc3008fc4867b3a741fc833d17b229b45e38b2f032a021414d8b510f3a27f618982ba867b3a741fc871513fa28ac5208195010a2d443ce8c65067a2d62632c29b06220aea5a8c58f10521f9c2d98f23085d290619e8a9e947b0a6c1888195057528ae42a8c5693fb0cf463e49e79bca264447b8adb0e2a0cf45814991828a404247bcde51d3a4cc447b899116a228ac4f38a4113fa28f450a838f032a163414d8311247216da5a8c3f91d3a2d447f5858f18ca0e3c89c87090d921b5c37089ff146e0a6c24b87709fd70cf451f4c6590aa28b25a8c7151422278c52cca09200227da4c8c9ed0e2a0cf44fa48f7a66237941fc88f714b226445e78a7717f630041c78195010a1634218931d0b6d26461fc8db501ce42ec4c8838f16a202142a88fea96a30cf455c49919d3a4cc45a88c6518d20a6c4ed86d30b1a26442a887a10d5245f424a90c8a1770cf465a4db59b6a1c545e78a770aa2416e1c780851fd536d638a8bfa94b3379447b80e71d3a3bf41fc905b21762964895838f22721e743fd84bf097a142435384971b6a0b040ca8a6ea25721545e94a599d3a3bf41fc912b071e44e43ce87fb097e12f428486a7092e36d415e82c10622065452c513990521f9c9948f23085944ae2c78e9d266244ac0ca885522672d4c633829b06221b4c15d87970e4a125c8468c5aa2570cf454c50c98682152a85dc3f926623a746f288f720b642a485d8085067a3f960738fdf19662da42c886d305364b8c2a88fe4a177215455a50a990aa318a82dc0e726621c542a8903d0b1e415c1c78feb010a29d452a8605139e4b949945057979a2cb45358605139e0654973503d81ce2cd45398bcb17f20a6c36789cf010a16447f2c7970f3e1c943b68fe491ef4cc41fc88f720732bf45288b1716360e3c042858d08621f9441385b10c0e2bda47bd33100fe0fe480a9039207a0e3c82b808508621f9441393290c021c3c384869306ce1b5c23988f70169415e19e8a52a07b0cf457f503996320cf63608f3f0dae264420d855107060e148be833d0d7d405638a8ad915c2292c5718085071e1814218931d2651404679f841aa00f013404b5001832a0a6c18a923913613ff614d831505753fce24b84ba9fe30e0c9a14fef836a02147544fed8c661a4a7f5c0e708621f943f587f90ede12f47f2c15b092a04ec2a54fdf96d20c445ff4145805e006c0a24f3f81663cfa7eec08508613f5e35787049f8b0a0423f869a9f270a6c16043b194a62c6457f8085071e0ec44924f3f851e3c320a2c38506ee051279ac3a90b9d3cce02680949bcb0d5c6f24f2b85d2422c9714f25905620b43d087fd1e4a0b024d6c31f135937962a88de49e5311cc2c44f258d4e12f2791c47f1e2b18043494f1388fe1622788c5d705d13c3e2cb862d0b953c3623986969e0f12bc0a5854a9e0b064c9264f0388e6106a77fc38f21493bf61be847908353bee38a88f6926b24d43864ef9826a0c2277bc6e10d7d3bce36c85fe9ddf08ec34b4eed884211cc22d4eeb80fe1334267837722ad3b9e85f833a9d370d5c74d4ee596423b8e38a8ae49db720fc4924ed7803606aa76ac31f062a2cd2766c0df0579301e38a8c069d8f044c2824ebf8276481274ec3651d253a6e8298e998d561c2274ac8770d2d3a4e37187109d1b1b7c2cb85fe9d171ff44154e698a4613f2732c3071cbf034c0a74e4990be1e643fb82bd0d4e12ea71fc62f0b2e38fa4d7c62f135d26ee36989ba9c7f1b642fa4e35863a0c4c59d4e1580620acc6ffc4ab0d7d)) (q (ReplayFast.packedGroup 6 0x483e190920ea85306d40f951f5895a106a637c2750521101e83d91f5080e1de2616cc6f0a2214346164c6f9846143c63754278e261c545e18beb0a162f7aa12cbb70a1e2f52a11d3f5057550869628022a83f163c9924c078e26301a9a0d34120a1507655b81951639506e1ba83c6a833123c944541787fa316aa0ac00112f9504e42f86eea823126424b8c8aa81f0a6c9b5540d8e2a1c4c53c540b8932125c5f154098e261c545ef53f1871e4fc2a03c7171811501629686f2a80712743925401a23a121a9ffcabb032a2c8a9cad39504c94ff61f88cc49e27157478953fb95d21c5c59153f9a6e208da9f9c7d90fdd1dae840876aa7e30e3460c53ef8c024fa629693e0a7270e3c9f44a3d8daa4e4c51e53ed97c21c5c642492f925e0c3c00053e9871a303a9f3c499093a31c29f1c001125d4f7e1b3870a8917122c05a53dda67241429d1d3a305754f6e35c85f6a7b31b9435f88718b4221c22d6c6cf0b5942ee85d8030a3130e1c8c453d78732134a9e9c055075600bc0d453c78aba1c229dec55d276f0fe429953b58cca116a9d9d3310d2a467c34952a1a542208a2d6c29b062a1c9497985ad10ba0aec2d786eea7030a6c18a9380a70720943fb92db270612ea4fdc6d913f54b2e96584bca6834d0494652a3a5461e5a427c6d50536213a9d8c38f071a305a273c49d09cd4ebe28487fd04c94e9629593e0a7474b9494644e789ce14d2985c6d727c21bdc300830f26154e86416877f20894e56745928c93a7274c216472d8e5a208a977d2ef0979157e054881b0abd44fe0ca829b093a1b5489f8c64a7270a6c89f538988fa2152629c60118a54e1e14d86d510894e160ca828304614e0e06f818905b14dee29584cea6e31e54416536b832a4c32899c5910da619c42f1c1b50bc5139e89984e6a6d34ce43225367805e12c29b2c36721854d8625e8e8b26514d7e303924ca6930ff42165343832a28c29a0d0b910454cf68e483caa65f0e3c82b52cd853612649665323890210b298fc59125e54c6e368849725e54c261db903a91c3165c47052f18aba2152976c81324714ba61ae90c2a5af0a2453452c588f6107295fc4a90d7d3afe1fc8ebea54742e429a52a1a17248e24fec29b031e27f2949c47b083549fe1c490a6a16b42d4828527b82ee0872937c6631e1d49762ae8532a48715749984ded87fa37b291cc49920a148be00c802f0751488e361859724b948661cd85cea41f0c6c1918abca41b0a14118520385361b3c17451e18626478246dc00111b5191e20e862388f62152306c5910ce2191a159c6230c1a2c72158c2b1056600c28f9c6cf0d9a2cc28f1c0b30521478618e8b3c9ddb3bb422c421d84ea08728ecc6c325d9473e1bb841aa3971b0c158859d0d7d471614c82baa3670ff463351a38cc645f28c5c18f0575462624a84cca2f705ec0d251718276455e15583650699451e1558365069544e61bb841ea267200c409512b8cce484a88dd2e52499432618e8c0880470bac011855714b2484285dc6e72153168c35f505b86a20d3413e821c9fdb1aec1a54ef1a0b21bba74dc0df25c5375e33185970c5a17224f9c6e50d7d008e17584a10aa6152c01184912421008e4f9841b005e008c00d85291dd527ce239921090e71b9c43949258a12133a217c5530942015402884d2828b198c0a242eb885e0bac5ee871510aa320a474cdd703e10bae42a82ea867b198c7f642eb885e0cf477893311d3a23a45f08bdb165e0c542c8829b124a198c4f98e9b083a0bac2398f14924b10bc74e8b2f05364cc45ed8591062a0cf45ec860505d71b3c5eb83f90e121c3c370835d17aa127442786a90e4a205c395885d0a660bac26e86ee91d30cf44748ef1085e0cf474e83f90e121adc36486e10e2a31dc63e8b5918e2163c14d8311093a213c3548845102e1e8441e85390576249409d819503f2425c54f4f3f85021a5a78ec2ab06a53bc6476842f867a23a442a842f1d3a0cf477886651d3629642ac85890a123b9479f8c0914ee2fec50a89ad1e393cfe38a8b71157232d482d8a449e3b06544c74ef1885e3a74998833d0e121b8420e841f005a0444059802f038e0ddc00d832d035603f47728ef117f62ce45e781931e393bc638a831d196a31a4522838f01ce3bc2217c33d10aa10bc474c66313e60d5c74d841d083e1c24786802d070a0ddc35b814f132a173a217c33d14b223a43328e9b1e7e10ba82dc1950622263a82bd015265140f624b9039871a4cac80ad2f1105523a619e841d083e02cc384802f005a1adc474821d1e7e1c040a78350a003126463fc497191923a619e841d1d3a4cc4059841f005e071c38486b7211a0ddc00d802d14b20fe433383570d2618040a780fd065a425c0fc8c7f202a1c544748bf9166a284476a9000a02b4054474c58f11d2249280accb316d228fc7ef900181ce06d476f4c7f865a40045748ae115ba2b6424b850d18fd400638a8b19163a2b2457f8317071e06d47cf49f38cc627ca7f5c601273d3a6e3328e9a9fcb0e3c6f64f1d871e3c727e2c81d0f9d3c460df85fe94b311cc52c442f884210bc8fa47bb904e1eea734c055075936d61c7922e98ff0e3c25c87fb10521f9c41f89b1086224940c4808103f2097252cc491083927ce0a28f3f084127c6059828e93cf1aac35685f4885f006c04943b18ab2) (q (ReplayFast.packedGroup 6 0x155c28d952180a61332859d0a5092e42ca96ac49d25a9547e3308211069e0d2c35d80d9048e195aa8ec59f2939546e33485d0a38f12448e355199fea17647ce54ad8da606d4a56551788ea0f22a8ad5172a3254547f081c91f555466a8c81e1039e3e42a8ccf6103aa3d42a8bd51703d607940ec8f4eaa2f54540e581dd1f3154567b68f5903a23dd2a89c55b09a954461c585b0923f149c37948d3923e039c469550b80364192658ccb12a15543e00b9064aa1b063c0c88b1894bb5434561818f14b954360c98191149132c6309861f0c4a32c28bdc04722f5542ea858cb70c1e32caa85c6090c3632eaa84c621196d541e3218974a5fb4bf405a5505806e01aaa81c3dd1ec954060e281c105ee0602a7fc0290755021e0198086a9fb032408154fba54e086aa7cc34723a153de28786cd0c520c8437790cf231553d623d9352a9e714bc0a7437b86f60eaaa78d2a7215553be2f586bea9db137c28954eb86e6119c1dd54e9806601aa8e7c473239d539e33386651516021460c54e1802e5382a72c2a10671538601683aa8f8b00bc01682b521311cfe3e2873ea9bf165c31785ca82fb05f413d81bea9b309dc14a54bf88f20df41e54f298cba52fa345c2ed29b2016c3454f0f882247ea54bc5510ad2152a549c5671e52152253ec0e725c5189e31394de94d7117c242451d8a3a1bca313d4e114d629f430a86270c422a4c54b8f0f1521422e8458c64a9c3180429386f30db2538454954e383760692a70c61514f953761aa82d8a6eb037c4d352738cc62ce2535d273152e1c5c5355273a9ba1b7ca6f94dd26ea18049398a910c4229f2939d0b70b2e49bc6eb866303461a544f890df0bf60dd493983c2a9bb1804549861315320cac9cf53758c02537454c832726e953763098a930dce1804a6e94df953218a453e54dd864e1bd2a6dc6b90a96153c1c29292a9b30ba417681650205535e23d8418a4bf1b1c92f4f0d9e1a194220bc4170a91535602a8eb6a17f42fc29a543d80d250bca1e511f8bbe175c80450f180f643c2046c37308ce017c03b815f0e961d0c3ef87830e760ffc88f81410119534e332866d052d13de060914c89eb13dc27a92a6a9a306040e154cf8be2419aa66c1a5279642aaa65c16709ba51baa64c46d26b1531e23084df26b15316030914e843f119c1b983b8830b087c10d81850ca1530e06982468e9f00d43a7517782ce45daa60c36f079e12dc1c854bf8b32194a447c553111d179e0da85e68fa71fdc3e952c786ba4b1aa5ec193131952ee2cf94a6a9730f4c81554b789be3d5aa5ac605249952ce14e8724a963381c2ef8e36a95f0a6439254ad85420d7c174520986ae4822a19c59700ce0194a1954ab8cd652a614385cea94f198490554a5835606a4a51c35905460c9416a498388c2260aa4ec65b0ca5273633689cca44319a491054178aa236c29e5c355282d49162a99244a6031b7419492f6a01f117c80748e180b64f2a22ac6d911c1114e22a86ff08a542c61f2803900d538be0398e2e96df20a49804b6b8b420f0a5b3c56d0e112ce69d98f5294bf039c88a490f86b21c12486c05307510db61b68b388f77055c858911486db2dbca4e836d293a1c221b6c57d29362dc437b86f3216e0c3c3198b6b16ce1c2c2bf856d121e24341ae92150d2e2ce43338a5f050637743dd836ca94314a44d3549f8ad21c3aa4ec6d729362dc25b7c71716dd526e38a8b38a933194c2fc85fea92f01e403f8458a92b01ec03f854ea8c324a472794611ccd524e0858308a9231ad435b80dca91f166c1ce85c8a90b52145f0548d86322afaa0ac7152829522e24c84bca913128425290d49d83167476052bf8dd24afaa43c25d04be0a341115485978a142c5f65483863a2bfaa40c32115b151fe1908adea4bf0a8c92f547da8f21a5a118c1fd046151d63098bbea84b509428685111771517620e89f128b93f263d088670ddd3d7656c838915ad3cd61ce84a309a537fe3728dfe9d83198c79a4eb780fe51d2751cea31f923b041158f6a9d473a8c113822d1d6d3a8e75182291eb951ee055828e9e1f198c787547984ea194a86cc27504353c3e6eb90d91e1d511e2cc85cb288e51de02a85c8a1b3015486c83a8913300f444c5417854a0b528fec02b23f932366469417193151d61bb8030a8e73c3420c5471883e166c1bb85ce9e6b00640178f34a8df0314081546d8c860812a35c383083151a629484d485170a2c71e546784fe0702a32c47d0789518e2718e2e881b1034228546187a2395a63fd3e718fe31daa2fc5df23d55176786841ca8b71b9ca2086be9c4700d403547dd8c861f724aece231bea25747a85459961a515e18e8beca1934324590545586460c8456e545386420c8c56d5451831e07c2a27c18f222151361eb83f11c6d512e3748dfea893172c35d82d2a88f166432b91270b95511615382a9006151061569444a21b013c8864e23a882388aa22c2af0061510e98c82d9054e00c2a20c1df0392381aa1fce41287b3f840e98faaa877043c515850509520f12a1cd43917c1434e37490d29c473e444ae8e22a8730c74581528fa51e07bc0f581d91c0950de06780d10d7d50d63308704a86718bc36c85faa85f50bc7c881db1c45264636e8990a8630c74605542f83aa07b4703542da41e47868f08ac9062e2ba2a15c49d0a71) (ReplayFast.packedGroup 6 0x21e600e861f129121d60fe807f00f201f403d80851d6a3a441fe8141124d212638a92bb12a51d962ad839f292d1d6600a802703551a3e38a801c8bf71c543898956869f0ff49b48532840309ac87b401d803a07fe0568029211a0f0a0d2c6b70d7617d209ec1550469023630083df0d1d00769f7801c810701e403e825b00f2005403e80270cd606ac12a406f83b607b40f38f4e803b020c0f781e703da076c055801500fa009c03d806f125a394c00e8f1d0eb20a3c0d28f4f05e23d8200ec08303b6079c0f7806f125a394c05680ab003a0054013860125fa0cb4a1e8f51088a0a3c0d585fb011901be450813d13be020c0f781e703da076c055802700de07040df86e71fd607fc32488f922221e5c85c87a92606444c1ae91b525a61c344da89c50aba42ba0ffc0ab00fa009c03d828f119e07f47ad8fc71e762124759413fa89e4594118413d80fa567c4e886090c362764a8e89e080df2284041806f027a01e403d8eab1e72055443a413d81060f7c4c0406f80b201fc03c806f00fa01ec7d18ea91e6e3e847c680b7006604f409f846706e607fc10090e88107020c3008991069d1d6603e807b0556425a1a7c34f13b218544c0434f81061d9430089a0817302ac14a40838eca1804918808328f61d94335864927de023603c807d122a276419688f923c2256c36981b5011a0a6c89b835706ba0974174818921150236055836b004e071c48a895b11f224b44ec831106be5462041d1ab0eca020c05c8e19069e394c046434f80f201f4335915c811b005401381a5011a230c30a88b081731d9405580270c0206fc2fd408d80f201f46d6808d1b56089c6d7408d845208ac6f940838eca567c03f807900de01f403d860112e2430c43c891513be256c704834f256224b46f4835f1bce387c6d98e471c4a37640ff81fd040202e4233837302be032404680a921d20ff43ac8083028d0d3e055807d00f60d3c2fe87011f1d38263b2959f13be256c48a80ab00fa009c03d860113b2071c2c88e09125a394c1a9834f11f21af435d87010e0652542e589c5031231943cb8a9d093a46d44da4e099bd20d7c2ec8e089bd301f403d8e211c8a37a27c7c8af278525c6300897112b62454361860122f624b41af8f8ea2f7007405680ab25fa01f403d8e5306a644dc19686bd0d6e45eca8a4f8f922a0c5c00e80ad01564bf4acf89df00fa180491889d9036a54647c7832d03fa19244675231803a02b405592fd0bf7165c36f85faa2bb0d5c12d4e1981560daa3b2d1ab0ec925c69f08137273d242e03e807b06ca3c723b2c765121625c42ea85d90156009c0e08e189c07380c3218e188ecb1d947a9513780fa01ec8ae47658eca18049cf8feb93a218844c04e5d92b61c5c4f04e5380fa01ec1aa92309be3215c89b89068ecb180405580270eca17f26d6cdad1be208b470d49c98dbe167c2fa490b8c02242c4e486df1ca539161998e449ca701f4710807f1ca639742fa86430b3e277a4e4c6010db21bd419480ab004e06fc7068015039e2722485c97126ee18247f580ab002a009c0e08e0d039e06d46fb890b064e06aa9bbc60913a127269bb8df692e327243108970931319a44c453c9a7920afa777c7011dde194aad3c9d72382115a15ac02f005a0ad2ad2c6690b910a1e2ad839f050e4882854c6df2151568e20485670a9156862cc94a6ab3f01f403f9196939719ac1d289caab3b08441ab809504b9566e2ce8199244156662c486ff0d25565e3898beaab2b0e3c994558d99ba56346cf5371846e4dc42db55938e2e2ba2abbc3d907ca55daac8c31f062a27daac7c40b0ca155deabb8d8eab1b0f646c75457818a059c0814d1b8d82346cac6832128ad563636086c7161a0c8c56e4d1b8a4628ae36086c7145650b268acd151a36346405f91eaab1702f40354d159a3a1a4468a55899a721a4469655878d861b0431f554da11a5532ac2c43d23ed556e36186c5074d5536aa687152ab5560e38a8be4ab0310cc98e85b8aaff1a9415d51078326441aabec7c7100955ee348863ea297452c10f55798b1a420684085b0aaef361402a9554aaeb2f843898bdeaae730943898c26aae3111c1d3556f9016144aab6c7c70f7d55ae21e83aeaad3111c8fb556782ca51baab2cfdf1631558e05f90b0aab71b04363955aaac31b0436286c7184e2becaafc0e71451557638a942494571abc2b58a2aaab72c3436086c518e2039c51b45738ae61c22aacc11b0a01555e0249100aaab1b0c3629100aaa71c5c5ff55518d2a553e13c870aa9830104a60554d8d8a1b1c5ea8add01ce2832aa5c6612a85552610882190351178e36985e2aa8f445ca285545905e1e5aaa1c59f0ca555060c9831305364c32a9ec31d22210be62ff953d05f21afaa9fc4ed210554f613f934a87070e0c2a18420aa770604a9d4dfb9bf60f747c0518180324602a9dc27f05f206faa9cc04b012d54de13f82f1269554d615382d2aa6719ac0cf93c2aa6319ac2e54455a186115442a552f8ab60e7c26652738c5a49caa96c47b23d921cea208872aa57129ca355529836a0a841744e31aa5238c47005529aa52074c0e68f6caa533d640ef8f988a07127c374810f0a05549e42a919f2185549637f870304b51f6e1b884010fb60e4a11fc23f052d275624f89d48e5b12642c7838f0b620ff43965523a5c2))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec05a4f5b884a29ac3218f598fde1f642004e099bd2092c11e8d2b051a0a0469c958919fe0f6c6a0826d1eb234d42378e089eb301e44294de9849601e41468281013e028405f8d392b120f6c6f488531c1334cc6a08d3f0cfa34d41b7925b0baa4f143e74de98d861b14ab847818df61ab411282391c12194c6bf845b1aaa361c1ec826d1af637a42f88efd0e72351c6be878102e251b2759d39d2241367602980fc9a930ddcab54a6b884a29aa3eecefd0fba364a697c6c30d823524624861f18791f761b884290fb933fe36186c519fe0e9a691c6c30dfa1b1c33388772292345603c875904b933fe34883db0cce089421184471c8e08e48908ce68b5f33fc0938d2f051a00ac35586b119fe032c36386c11a2a50b418481c10ba60b7406685af0d863724333867d1b3a344c0f186c30d8a34446918d391a6a43ac23083d923d61d7469987f322de456a6cec28d00561aac3588cff01961b1c3608d15285a0c240e080250d5a1a4442985f49a5f1aac3588cff01961b1c3608d15285a0c1c2d7802d002e007c0128667017e02dc37d86c30d8a4854094848f0b1233cc1d6847b08a2025268ac5af002e007c01288771a2a02fc05b8d6d19d6123404a4d158b5e1b1c3618dc91a5e007c012887708ba00b400b86c50cfa123c6b683ad1ad234541f291ae9a3b123c75a8d6c9a2b541485883db0d2235b2689c5f10d2533fe67f811d0d8e1b0c6e485af19fe007c0128877091e34ec01680170cfa344c69c845d0d861b141d68d3307ca46bc8584d1381861b1c3618dc90b5e33fc146801f004a21dc2478d3b08ba00b400b802b0d8a19f401b8d1d075a344c1ed8eb29a27117436186c1050218ec6898d150e5e54140e690b107b2351c2f88d7a9a2b1b04361863b08ba1aac3a987d7039a34546ce847d0e1136762e986ad0d5619f478882dd0202028c33c4d158ba6361c6a891eb0be23642689c5d31a2a17c40e68d129a3b16bc36386c31b9233fc00f802510ee123c69d802d002e34747ac872f08ba016436186c10d8a0eb46bf81e71b3e18ec6d085d323d6362423c847d0be2364c6ce8d4b02ce09c494f4f598b5e00b400b86c30d821b14a8281cd07b6352c1d6863b0be235fc1e98d889a7702fc09a8d6d03c634e267fccff0b5e01a436386c31b92030c69d80371d560b7408581391a3e3be4080908f0e6a3d6403580bf03ce366c3488da29eb316bc01680170d861b141ed83ad0d2236041f28d9a9df305940e68d7705e23532755c6c10d8e0cb4a168d6e99ff16bc00f8025051a19f467f848f016933fe28486c70d86372400f80250df6162405a847d08ba3aac08d8ed319fe343401b8eb49da700d4aa68eb51b12137c68e4eb5817e0fbc759c489226a01aa755c50900d21b1c3618dc900561b0409c810b285a06fc6978e1f839a35122d7c01720ca16ba6a4cd490bae17646c84d499aa217546a445af9c3e335c34883db0d22337436386c31b92331400b802d0d821b141d68cd10b5e3a465de8e318e2a310a70fc017005a1b0c36283ad1c3e11fc333869319a2337c232847f1c4a042c66082dd01861b0c360863b0ba638c4669836f07761f3484781050162137c66d857d19b138c6085801f004a1bec35586b10be20c341849215026a1e9a70fc0171c4a042c01686c30d561ac436086c51c3e0eb431d8cd1079a0f846698cd90be23be2712c6c10d8e0cb4a168ccc932f447424243db9c3e265c71283db1b3e35fc6c483df21ae335a1edc9971c4a38c435686ab0d621bf433385f51d2236146bd83db07be3604668813722be048472283089d231b0c3628e6989220e9a723c6c30dfa1b1412e89851cd1391695792ad04b938c636086c7065a50b47228d6b1ad20f7c86b8ccc9c4b389433386929c4b389400e828d10a538964cb8e1f051a36146cf8e252aa9265e71883e907d6368c09a8e3107d6387c6cf83d31b1e11d4722899707d2368c35586b1051a3a441838e4700f24852748c47509e60f0c01488529c8f38c41f586c71c3e367c1e98d8f08ea265c36186fd051a199c8a4825d0eb2214a718c6ad0d561ac437e86671c8e337472290f522be38c42fa825d1b1e4abc1e78da3026e04841844e478d821b1c1e88e47065a50b46b58e311999391e1f383d10d5a1aac35886fd0cce391c6698d8b026e43d48af81210bea0c24957825c9c8f007470f828d1c62214c66b4e458d821b1c196942d1ae52616017801b130938c614686670d264194712c01510a5388600d852320bd387e333847f0d25385e02795549c131bec36186c5074e015422b8377075937a623f845b19da35ec77e8721084e35f233bc26d0ced379e87788e11bb3003c1dc41cf839e3dd47d581cd1c81073e6ec81db039e37d26eccf5103ce381a6d9cdb31eb207bc6f74db383c6079470b4dafa51e50bca1f406f9c6236cc0378daf1c6236cc0378df29b6738c40f081e7039e38126d7c1d51bdd13961db849d09c936b60a090c09b570f641e68e5093e748f41d3453d887214f4a7a468f8cb64f8442a857b0d250076300801d0d1e27cc38a81ff129927ce309801c93c30ff40428ed29343164496c41ff8b2e1b7c0ff85f492e3127c4f948798d9e4e02347c68f10f1221e44388ac92af0c949124927810a039c0ae48c3892e143425d47658cd21d92443c88712a6251449b88751231) (ReplayFast.packedGroup 6 0x1b1436386af1c8a4abc95680791d3233246628139197e0ae48d282fd0b122a4c667834b08f6053c66f865319aa330c321833315a11c86022820106c6333466c8cd719a60f5468d86c50d8e137c6608113197e5584286945286c701141008ccd1c4a1b0c35586b10d82199c08e83090b0e346c390836319a51c8668986778c761a4a1b1ccc109c615f466d404586c601140998eaa808b1b1c3608363285a0cb408c8d17008a341403086772a990d8e09883630e421f760998d6e8e4301141b18d0500c2553408c8d170cef137c26e8d6b1ae20f6e23e8d2286c70464099836300c21ab435586b10612348c92c85f50d221bec2b6858886c71aac35886fd0cce457c1ed812106120c1c72283631a250f6e08c90650036457c35586b10dfa199c1848a2b1c8a417c689436386c6388411e43638d22080471090651c4a337466282f103ca3332175d50b20bd08f636186c702ea06aa100c6c70d820f6c19682dd06c608f403c82eb0b5e1bec35586b1044a19f40938135023619dc390830d228a1174247858908fa3b4c68f8ef91aee366c06280bf1ab601d4100472185e200dc33e81e7039a353c6a686911a9635442328eb48cef1ac437e8d0319f61c8467e814d0cee0d2a390c16f05ba43ac3aa87830406341c33bc2f1039a34021edc2eb03c60d8c03c82eb006e0a3433e83db023a46946b7845d1a390f6e36386c50b5e0d8c74c8d05047a354c175867d0cee1a441ed87dc8cef345c0348139031235b469d80590afa35c423187210e5e1fb433b8423090d1c866b8816700ea20841368d748cef1b0c36290b119d10d8e1758037031216bc37e866704ba0d8c39080bf00d61cbc3a98cf119d61b1c360832d05ba046c33b8ce321d63392675c1e319d533c639080bf06c60bac01b806b0e621cec112912123a6108c67a81e319e133d61b1822510961c8405f82eb006e01ac398873b23a6448433386fd031209742d78cf5024e0d8c1128721017e448421182eb006e01ac398873b23a61b0c36283a71a1133d621181550d861b1433b83a71a4919de03e929d0cee053a678c6c30d8a33a61d38d688e430d8c33386fd05d6062412e85af044a1c840948127022633c436286c701fa004c0298ce899e31aac35886c10d8e0c1ca16817d1c3d33a637d926d091e33cc2c480b7224211ec67847218d561c8468689858afe1c22390c3630cce1bf4175818904ba16bc11287210d22078c3ee869100fa1ab435586fd051a199c09a811b10a617d47228d2f1a42368c6c784df2a9924f61be905e8fbb24f46b94781a42a0c1a390c07d19e6212c0aa8d27253a053c33b81e31ad919de37d86ab0d621b0436386af065a04d408d830d152645121b1c2eb0d861b041ed86910c760d8c0e68d4b0be236241ee8d9b03c604d46b6436387b60bac1f783d90d821b0c31d81cd03c60d8c2f88d8b026a35aa1b1cd45026a3532175c6c30d82199c69587210cee11fc17583db07ca1e0431d42eb8cee02fc69587210472261436186c70eb20a3433e82eb0fba33a467690b10e6e1fcc242845d08c20d8c05a4ce99a561c8411c89850cee0bac3ee80bf0d861b14363867d00aa06ac0ba8ce919f21194880848519de1fc42ef90fb0e6621368a0884c8fbb1b0c36284230fba01541d747dd817e19f467690b10e6e1fcc67c846509110bae33b847f1a561c8411c89850d8e16bc37d86ad0d8a1abc33382250fba116c67a8427085635f432982ea99eb02fc89047dd817e1b0c36280551d6519de69587210472199c72386c30d8e1c843ac8d2b051a1f7433b8cff19e633e4238846f19ea0d8c8a74cff8fba19dc05085af0e4234ac11c8985044a33fc89084231a2233c42bf8d0b1b3211c46ca4d0b88d610a46c34cf19afe10a46c947dd8e4208e469586fb0d861b04333867d07b618ec34885d32a3a1e046798d5908b636841e9826d0fba362233bcd2b0e4219dc67986ad0d2233dc36186c70eb21aac14688530bea4ab46974677844a02dc8908d2b0e4208e44c286c30d8e1d64356828d0cce108c33b8cf319da1a4401c8cf70ca633e47818cf106e201ac39787c724b6214c6774677884634ac3908239130a16bc33e8cff1a22342c2148d551b0e00cc035872f0fae19da685c6c50d8e364c3488d97138224f46854d118df61b1436386af05d533fe11c86ad0cce194a175d293083e0bac0a6854a8e4334ac02c86fd051a199c112825d19ce01f403880b70066352403591210e5e1c8469c8cff0afe35046998d3d085211c469b8473234a34440b3882104e609c46988d2900ca49b2390cd2b19ce352405b8225224210ac6998d491a56339c05b86c30d8a089433e83a7084635043908465132d352669586670dfa097437d86c30d8a0a041ed86912b120f941ec8d331a6a0d8c1d3845708f24522695c24b1c12352469583e51c2e34ca695cd491c1237a4125823d0cce19f47ac8091009e34cc69586ad0ca6350477e84651a6e0dc47ad4f599a92019c704847f0df61b0c362828d0cce0254880845108f247fa74cc04b01f924f636186c50d8e558430f893c9a9338241258d3507b211846f4823d1a5619f46a08e991a9234dc32183732ab6108c7ac84849a93013c36186c51a913a66125823d1a5635047048d3507b211846f48079051a19f4699836f1eb634dc74c806528be34a274cce991f1f)) (q (ReplayFast.packedGroup 6 0x3a1c02e90891cf90176738805d08de1d0c6888d291d0109c61038773014e1c7c73a82771ce209e473c82751ce6241c73e885905be09c2483c0a70e3e39d4069827901aa02cc01683cb213a4802103c0d31cda029c38f8e7504f239e413a8e73066609dc738817109d602cc04f80c3005a1e0c3b0820702921904321852f084239fa38fcccd1ce2543c6d4802b01aa035c67081ed03d23a1c73b82f5038617bca77420183920802275c0a70166034c736801f004a058473c8105242a09fc6d48e7503a639c2255c47b1cfd09ce0ed91e71d0d029e0538e71020a36a40eb8271823639da131c67d052908fe0ed8ce91b51029e0858d50813f027c74440a38056070204fcd4904e20984015826d04ce39cc73a809f038247b432d823e813f09c4130802b037e35241368e730c9e099c73a82731cf2098c73e8271014e028c04f8261018600ac67082dd055e0bf417f86bf1cd612bc0e085d30bea341c8f581011cf6423c83088410e6a3a0473783d92a09098e744826104e200ac0df82631cfe11e46a4826d1ce6193c0168ce1055e1c7a131cd4904e2098401583f9095639e41318e8904da39cc855866123da0702255c2731d11098e1978d5305ba09c405180c305fa39ac1318da902021d543b084ab08fa3a24742826d120e39cc1a38e6c8957009468942639aa609c417e82af005a13ac740826308ea39cc1a380dd09560f0a275c0a31aa609c417e8e6b05ba030c1788101211e1cd49e582ff055e0fe47448d4904e2005c015826d04ce1a147398e75042213ac0d68d009aa709c41308d51805606fa6a4c27104c200ac0df82711d1209b4739899d04e60d9473c4d41803e009405a42719ce209c47444d3d8e1234ee35986509a6f423401783c69a63190c7394cfd84e2138c2ef8cfc89d7344467090b11cf6426403583d907e20fbc73e8e871d0609bc2f884eb078d34be73c8165023639aa410c8211ce234a4695cccd1ce9208601c836f08de0f3c2e983bb0fa21cdc3e6908f1042562c73a482184ee44c44108e871cd644bc66f84df013a3712694c3b3020a36a46708e710bfa0734737929b109b0934124906c904304146d4913102363a1c3a0c1ef1ced07961ec846f03ca05a40b38e791cd609e43a085d310411d0613c83d908de1d04410cd11052a047433e8e8309b641cc1de47418bbe39c417e8dda83cb0f64688846f00be09b403a80a90e96423c3e888210e82177c7388ddb05ba079473584e31bb245da3a0c07504da11bc02f8d110e81208602f8d110e961f44410872f07b2174c4264d278c8619ea691d2af038239cc0b58d1f84da51b268dcd1b1a3b53647384d1b8bbe3a22470c8e10771344e1308ce88e471c8c6db4d11817e341a686c06b00060eea685c3cd2339342605e8d07820a36a2681c5f10381340601b8e6e99eb1d743e883bc99af155c2694cc389c60ef2535c00b1ce60efc2e992ae8e3f512c1e1468185ba06fa131c26d1d11079613b92ad038a29ac7374105826204147438e7703ca0802082c10504c639c4a858cf4820b041473e45d7a3920f12131d0f5198506de2eb8e888183174c0068e8104f639cc13b8e751d12016c13080b304c609ac40e90fb0cf219ec33e86810c863a1c73f85f11cfa0efc1b78cd70925003613d8e7300ea09dc73a8e8900b6098406084650d0e3ba2004c16500b60b9c00390fd22121dd400681b6800f001c004871e99ff098413b82791ce239e40b882e719fb06dc873934499f71a1c6f543c19d1202cc237847108d639f47428e7f078233ec2cf85651b7133ee2b7909a99f311947404cc39cde072c6614cf58be249641e24ce980c202d2135c07504d643f2672c2e11cf9338e2328e88999f472482f4a6b83c6073473b82f51ce113de84c926085c7044473542e188de3a22100d0f51cdd04167448ccf023239ac1718e75026239dc6668e7102663a0c23790d71cf60f3c9ac87cd21f6423c3f8810505ba0b8473c827f19c904160308105020e499c0b2816700f639e4742827f298a02d4740847b040213da171cccf08de435c73d81331d060f3c9ac87cd0f9e43ec84787230fe204c473b8a6b1ce209c42ef82e3036e00340824a6ba1ae39ec53582dd19c529ae9a281071cda02740b3807b228a3a1423d847729b239fc740867d14d5333e66784df19d133c616e810499d70f641ea8da919d304cc74147d781821f5c3f6846f07b21222672d35d20c9338e6f2906499bf076c0f38e71115e39ba66dc26d040a49d433a438388f60e0a666c1c903a633347374cd9886a473a66bc4351cf533562a3909a999f04647354ccda1ea36a20f5c1ed03d636a4661c1311ced33061ee83d91d0632fe2bd8e80945743d4737811f039639da3c0d21f22251c8633593be8b5f475c26744f189e2393c1ec902889e30f341e98e6089d713c427586be87b734e4699842b19cd0d8e5f08a1901ce2ba215cc2011e1610a474042018856109473f40458402011415c8127026a046c65f8cd91982553426f84dd19a6336c03383da857308040228e250d561ac41b182b90612018c691848f0b5e1bec36186ad0d561b0431d87a70bfd16be10080450572331c66681d919b90ae602282011c4a1aac358828d00ca0ae43488cdd003a123c8d2878085730d8c10080450b5e0a3433382b91a261c8215ccccd1c4a1bec35686b10dfa) (q (ReplayFast.packedGroup 6 0x35c8f58e7c81af11f438840d583020702069c461079a112a060d2ad1cde03040f38e86818334dc68140a388de099c68480a31ce601d402e80a79d060f748768dc31cf20bd473584df02ca379a051d2af00b9027e2cc85ce813715642494009803a344474080690136214c73e8e6b0012137c74181350e81002600e8d111d0201a404d80091d0a453c23b8065047e39c2004ce6b003a344474080690136214c73e83df0142027404f8009198601942ec8e70813f1f34847810705ba337a04dcda91a1239d413b801f83b639c2004cd111d0200747448853016a39f4239800906e639fa006c5f11a6e0702004c3df24b5001e0068e7d05c23a2400480071d0a007c0538e6d014639d48ac8e8101aa026c738809f001a39f42ef8025020a02d46758da908f627c414a88b3039a39fc33e87cf1cde207411c8d310ce9028e04d805d999a39c2004c0d5013639c40068e7d00ba39ac04f80a31d12177c0048e7904f234aa051c0b301aa026c73880071d0a003473e805d1cd6030c04e8d111a123a0473a84eb04ea04247448e730eb6177c391409b800e3a140068e7d00ba39ac06980a300ba39ac04d82771cea342413f8e7902ca0302051c05d1cd6001c742800d1cfa028c069c4df0afa3a0a051c09b04ee39d4684805d1cd609fc73c816504f639cc03a809f018600ac069409b81aa026c0068e7d00ba39ac061802b020a36a41ec80a30ba60ef43e6908f19e206fa06ac00d1cfa017473584df1d06001c2be8e848137001c742801f004a02d423b8e80800f00ac0038e71013609fc34080071ce2026c13f805d1cd6059c0068e7d09c6029c73680db01b2027c061802b19c245dc3ae87d101aa442403a8077001639cc73f83bf068e174c4ce81c70c9e0bfc35f40d58056035a04dc0071ce200ac73c809b01aa342473a827701af06942e981c081ab39e406a800d1cfa030c02e8e6b013645dc3ae87d10eae001c738816709c6029c73680d900b6027c015910904d6002c73983bf04f6174c0e386e3060d03560068e7d01860174735809b22ee1d743e88757000e39c40b384e300b6027c06a910904d629aa06ac0a71cda036c6708d091cea09dca8085d30349026e0038e7101aa39d468482dd00ba39ac0b3800d1cfa138c01581c3018206fa003cccd1cea003473e8e890bbe035c02e8e6b02ce138c0538e6d013e081c03a809b000e39cc00482dd1cf20d1c1b54207999a39d40068e7d1d12177c06b805d1cd6098c10381a505ba0b9c1b58e7881af003473e805d1cd6030c13a82791ce639e417380d722ed098e7448ccd1cea003473e805d1cd6030c197826304f239e417393470f6a45da131c1051b52333473a800d1cfa3a242ef805d1cd6081c68881a51d020b9c1398e78840f0174735809f02ce003473e84e3018643ba100c46d28c5029e74480a71ce20174735820704c639d4684820105be36a417389071cf1098e103800d1cfa029c73885df00ba39ac13a82791ce639e40b88cff05ce33f426f82df1d0a3a0c6888cbe840f003473e80a71ce2177c02e8e6b0186007c012820704c634440d280b51d020b9c23b84731cf23a1473f916d1be1098e0538e711a56017473580a71ce2003473e846f02be027c039805b0e9220742ef82630cf10b7e00683331cf9081e0068e7d08de029c73885df00ba39ac0af8073013e030c16e90f7034b003473e805d1cd6030c00f80251a2202d4740847708e63a144b98e7e814f00ac0d280a71a12023c73a40a7834a081c01580a705bd081e0068ce4834b003473e802b034a09fc10381bf05ba0f02103c5d3001a39f402e8e6b0186007c012802b1a22342405a8e811cea11dc23991191d0a39fc16e8972834b069474382071a2234247408e7504ee44c2103c5d31cf2069474385eb040e003473e83c19d120cce23782df80ba39ac039815f0186027c87b4207801a39f4744846f00ba39ac0af807300b6027c061802d00560b7406a8e751a1206fc0be87430e9202cc7398761103a0ccc0a4852f1b7210846938e7e834b04ec006805d0c0252440d285f50d720372006d50f1b52081c02e8e6b003e00941e08e7105ce39e400681671d0a11f490a871e801b01747358207078239c41738e792a1e36a400682df0ba60b7402d809f005a005c00f802519c2241c5158e7510a63a041b58d110dbe0ac40ed81cd1d0e39bc2f486bf1d12036c73680730e92207433c867b0cfa190414b8357132928aea8781d31b51241e13c871f83a639d21e0d50f1b520b7c10382dd005617c488c8e8703da39d2006c00d0e3e39e2006c0a505be174c10382dd00ba39ac016802b05ce39c40be81bf0782003482f8e808e3f117416f802d003e009405a926d07823a2482f8cf889d70174735801f004a13aa16fc02d05be0f12275d19f1cf245141738e7085bf0174735809f0186117423e847908ea3a1473f8e8102ce01dc68890ef005a135c1e34207840e11f4742805d1cd611740b384751d023444061809f08f239fc03b90f6840f005c10390651b51081e1038e75005a0f140e98e710be209c60f68e86840f017473580c3005a350413b827904ea39c473c8e7307860f1426b85d32676035e8738db681ab09dc015868081a74424053c2dd0385017674484eb014e034c736807301ae035404f8ce10e3e39d413b8e71040e09c45158da903b6) (ReplayFast.packedGroup 6 0x18c459c42e3868e1512170c02b002e06a216fd3f90b650ae64a585cc85231984108835704b909ee332905284eb2c3c5278ddd162109ce1ac944505b109c62e685d10d761c0416c426f871e16c2135c6bd0d72068c1d282d90e02173a134c2a3064a03d416b426383f20cda11fd2e50b6908be151832521a508b60c9930c844f0d64915420788b6115c1bb8420840711cc21b841c83df01fc7c7401f803e3b0c75282271d7107ae361938e83cb13c41f28e568373199c3368492836f0ff44e992d4834b196c342837b0ca106065b380b482ff0e741d284cb288505c62aa8108824708bc8b282ba82131b1c48741078cd6173a082c75101d5030635986b70422028c75f8350814f143477f40a38cc2084432b409b882246b202ec19d01f60b6201cc0cd029d007e00f8fcb04563db200fc22d04523d7a006c40b0cbe47b2004c2a529b9001e004805d001204146d4800d04c23a240038e8108ca1a1c00f8e7d0fae00e42e98678807304146d480091a1200341308e8904f639cc0038e81003e39f40ef8e6f03d63a1c140846500ea07a473b80a70de218ec31e86630d2d007e0038e81001a09ec7398e890166002468481051b52026ca6785f11cf6275c01c8e7e800f00240828da904e200240828da919c2001c73e85f10f9647041c0801f1b864afc0bf81e91ced007e082801f1b51001e0828da9000e3a2400481df03d239bc73b81350145001e0068e8904f639cc03a827f1cf2098405980ab00ca00242f781b9018239fc0838e7b06de001a083c16b2a3a3362060ce891ce601d41b980078ba611bc68481051b5201640038ce103be07a47378e77014a39ec1e9882107763a0c87d812321fa059473540a580aa17148c384f6801b01940048d09020a36a402c800d1d0243cc73f8077014a39f4233837303be07a47378e771d124a9487688af05ea099c2e98e791cd6059487e90fb0776215c6608e84814b0034740806508ea02d4014801d1d0e17c48e0400d801a026e0828da91d0e07b4004400d801204146d4800d1cfa118404d85d31d12099c34387d70cf1026e00481051b524a9400fc1df1cdd00260828da91cea00247438107003e39c413b85f10181007e04d8e8119c63a2473a801f021239cc134809b1d0234440828da900b2029403a90fd0eea36dc16e874b103e06040838067000e05c473f807f016a09e473c82e71cd6044426b84f90ac23a120b8ce75003e0424739826901363a0468881051b52016405280750e961ee469340a5830204247398171020a36a40eb8e771cea041c033801f014a34bc13c80b5052a0a3c03f8e890cfa089473f864319b506060848e7302e209a40828da903ae39dc04d8e811a2239d4083801f00b202cc22e847d08f23a1473f8e890302046c0b38e6a8303190c03a874b0e921ee43c386751a3e19f41128290821304146d481cd1cde050c73a409b9cea0024743810708ea04247388067229239cc0b8869101363a2494c801f052a0a5ca698279044a39e40c087730eee1e0c40d8d1f040639fc736908309ae275c74485e92a9649ac66a852f0ac63a120c0c297020a36a40e68db71cde075c16e82491cee45f431f819f0659042613b85f12669041e0048e87020e1a440848d1c82d710d424941098012041c7438691020a36a467081cd052e21347374107820e39f400f80091d0e04146d48e811a220f64230816b1cfe44ec87d87f1034a39cc03e91451ce2060433e8485250e210408441a583f205ac73f8e7d020a36a474083d9020e002474381a51ce209bc8a286592a0e3a220d2c01f020a36a489d87c90f0605c4134872703ae39dc7448d2f1a3e09e4896416b9cfa3a0423081051b520f646888107003e0164003807f228a39c40b581811ce6075c14a8e7704f23a2473c8d2f04d643ec3ba83bd10b2135c16e82e705c5060613a829482d7041c03f91451ce239f40828da900123a1c7448e8103ae39dc0e68e6f0d1a33840a18e7303ca3a140b5870504920b340d390db1e52171422d929282d704146d481cd1cde050c73981e51d0a1184688801f0a7a47ac73d414384ea4db2083ce7d003e002474380b308ba050c37f870313e244c414a8e891d0219f40838e711c8a05ac73f847b266105ae0828da907b23444839913a820f089422e81051b52073473782391ce607940b88106828739f44f880b3088a0894004801f08ba02cc74381051b52338489882951d123a0433e8705047609247398e6f02de0794083ccdb1d0a190c255401f803e39c42e980091d0e3a242ef8e7d13ae041c7408691253241a423a829701364772083c01f1ce204146d4810704ea0a3c11c8109839a39ba083cd1100123a1c744801f1ce2177c73e85d313ae39fc0828da91ce600e473d80d786ea42341e340398c8611fc235803907ca0ae41b887db1eb616ac8c6401f80123a1c13b801f22623a0200fc5d300123a1c9578e731d1209b403a8277266a035c73e81051b524ab47378037038205ac22e8059000e34440f28e851a3611ec3468e7f06e627c41128e451a460d5c3c287890f06053438e87df0e8639b40a18404801300242e9801f1ce2035c73e85d51d11035e13b8105018236a200fc1b7001304146d4800900ca007a004c01d020a36a40038ce103b6079c0f78e711cde39dc8a290df02ea0bdc17a90ed08ba0bbc00484f71cf6)))) (q (q (ReplayFast.packedGroup 6 0x29342cc85a5075618ec0248055009e2ce2695c69b145a0d648468357140a210451d87031a5228a44fa8a19063a0e1c14e8a3707fa34743cb87e11a220aec2188a3f031202041ce926f04aa0f1c52192af076e3eec0e48fe89a3b127485c92d50aba4cc46e68a42908328644fa8d2b0f2e34744204d2b93ea286418e911501be4c4a694d4f520c2484268ec35f1a3a27fa693c6070b1a544268ec35d0dc615a438648418f521284889813b152d10b61fe87030e4a21143f08813085a3c4c96a469b94320d6468e88410d3628fa691ca191a3f1c5c5234d138d6a1c22590c3691ea526362b085fe8d370d644fa8357140a0a7450c81931a221e743cb88290f521a6c523898d11e2344c521469b86b227d40c98357140a0a7438084910d36291434b849106b227d450c8357140a34443ce882903261c0411d824f2a3a41dc52183870b1a18242da469b8e061c0498693a30c020e1c590869a90832274450959b1082068482685292a5d21061cf889d11421c0c91086b91081347618e89f49a3754bc35c92209a270d644fa8357140a0a7450c87010b16163c52282630ca64fac4ff4d11863a4eaa420c4d3020e03dc4204d0b8c7a36fa684c1932615341e0a08c549a072b7c4f681411595340662a8cffa5722bda103c7030e02081a67ecfc9222933e600a94fe84c74d34131954a99e31c0477790610ca133ae0a0910699cb15ac93e47a78e0611d43d34ce3805a006c07e4ce18c3e18a45de4cdfa8ca4f02437c6fd24de165c1ce943710dd336e0a08499199b42fca724cc380aa442a4f5c9eb063e27fa660cdcf10b132fe24f924898ab0d7ca724b9f853a08b227fc4a709fd2ce612a92af00dd2b4e38187010b9e027ca6d4a03973e280c0738ad289ff13fc2a44b21849e116a2b7c4a70ade36c437091df0a0113fe253924723be13fa58bcb17264d2c6e2cc8701247a244258bc4ef23be491a585c14d0a9d21ce07880f70061042e08588728e97167c3a547db8aa61f6a0ffc62d03fd0f5e1eb8daa92e31b144b84afd86ae547a57bc31729592a4e2a88a9295cb196c7864995932a3d4a568c55726f52b1e2308d0a84d703ec13541718cda05c217ec2fd08d501761ac805c958b156c9eb4a878aa2568a424c8490bf52a0633291c694d702dca7445038a3e140a52bc4db299123062a988c094a319748d445738dc215ca526c65b23d928ae24f952293a7155ca3449b78cce521a4cec6d9163d26569b993b292e73b547ef440d8aaa1032487c65b28f9241e18a920291e7373ca3748efa106201c22b48b3834e06ac0bb95248ec74d3c3b1896090df0144865485982be53f2043c229010d05ae239816a89e3151c3bc41e583ca13c41ee83d5079e39320f2c1e510b20fa41f08e5490b3407c1f78e4a83cb0794810485784fe07123c4c58d0c0a14343c4485388d63d4a28ec6db0a39179e30a85e6909b1b4ca94484181e2252a3c4c789214907d630981b503e920860dd81868bcf1b541db85e6903f4c04088481d8f12371a40dc6e322ae0aac1b28e648fbf420c8b047dba48a336446047d78a2221ba3e7c66d24251e0e4db87831dc6215459047b989221994384870f0d2e1aac371827906d612442ac86652256008c8e3803f08ad1ed6362924a8f073b942b587828f134b043fd47838a5a2c2c85b8b1b0da22bdc92a83b727c218cc58b86d715ee41d418786010ada42dc58d878311de23cc86187890d2e21dc13c8a51034e33a40c88f811bee0fbc7c1478986ba163447788f30922453c57e836927be54445628ad110461e8ca9447878c2a06d47e047838cce2b942be856b161615b45288663162e23bc4798783242a3b8c59090b715ee49540d38b1b076e0a0c0c88f648f07430c38a8b2083cb079481a442f894210bc8bf47778ad221523bac4930b111dce1d383ad009e41ea3add0c906420c8c57247118e222b9c5918319158d1c463888b3b063e2dca388c311062a302a2b8c0b50ae21c4437f8d3c8e2315342a491d10d6a1ae474e871124a619623a5d1ed0cb219842fc473f8ab61332391c73f149a4c0452b829b06261d2c3cb87a30e464fa43188a87036a1b4c97482e88e9f183c899474b8e7e29349808a5706263a6a3a0c6330e811d2614e82c08e87446c161473f8e7e14b492740d5860e0c2413f80d48e7f0cac39f47418cc6172a39fc73f25662a0239fc72301f2295c36a8a7f092e421c53282a114d20d7c18b939f0c6618c45428a870bde1caca9447238e462a22322c3fd27ba1912393c14129c91c8e38b8a68813f197404f41f38ef607ca131c35d04c51c7e1508850807b00f41c8873f01111a1e0ca88250f321a06abf85b28cf30ca495943338a4a0cb20e7c1cf066519d69d88c25071631522f7c58d0da21aa22eac29d2845173636f8b668ac718149be4561a3920f0a275c02b005e48bc4c483ac89572bcc575838f15d91216029830088ef116c2aa842108a502863e4873107720284035446b84fe0daa225c47308311116063874e880b11a493b43c1862608fa1dfc2a324be42ea1dec94b033e041a1ddc04b01290e068e483c682ff067c37f870302fe48dc16c41d9895e12b482e41cf839e07646d9437b978a2d3c1888afa8667073c6d981d70396380217fc65f2759088601784c7044108fe0c9823f05850bde36f86d70c750bbe20891a685cf) (ReplayFast.packedGroup 6 0x3fb40514ed3812e4aac026809e9d7f3afc1a38f0e9d7f197c208865481371554208809b29f2153275ccc2727e2310a20bc0011b32105c0184eb38d663a92460c00122d51f6e0008553094215a42948a971d4a2a4c92488c10b123bac35987db086a124c10c949c9d57557c6134ea58ad21c2274dc55522d13a261c78bb69d0f1694a6b4e858c1e186c61e4e838cb61a52740c66520ed39fe31c93e08e7f0e6439f4ce5a91a2bea4bec59f0cc219642fc8ef292ef0f4c7da496f833e19aca24402180420b621b0c6610ca506ce15081b306c20ba24b4c8d505b125961db8fbc903b0e342c6881c925f021411b49138c124de2480c609272d115e1fc845691b71b0c32e870491ab1af44d340678aa24902032c5532459018e0e68f1e80431af4269400191aa244c000830f06525052009c52d24750006489830f00023a0c4be832b12260c3c000890127d2244c18788db0002235400980210c0224bc4b28063031206ac632863328661e744bb896f0efa0a24822406392261bc4187800111aa39fc033806500c618cc318896912de064c0da8f55296e3c62497c9130de2339204ec09d00d5244e46a92f9282a3a0449788d50e2a4be446a831712253a0e38a88d49d03235497c8efb063a235273bce771ee139fe38b89769cfb07446f946f78c721b6437b4e7baa920a946f24e799ee23d4473bc5df1eed25663338108925f1b8c9b148fb871e1e2246ac95927c623ec73b93e312b224bc9b1832111a939de371895927c623ee18d88fa92b3256436b892f25ee256273ac0df09a939ce28690a49ce3077c7094e6f8b1a180c2d84e6d86aa09ea735c4a1209d36b624e8dac9cb71b54618496b92d632cc3108c4892d718543048c4287af0f5c73194b9206d0f5e4b583d71cb539967b086f11ed521b6334839f0ab621b272ec13321ae135270ac6c32396385272bc3650e15391e3218fda96ab01ec05a45f396aa0c445eb40618be606f40309065002a02d423e93309c8b1bec2c445f38be6454c0df8e2584fe1c2a710c7950461387e70f89218c3e24843148c409c3f387ca848c4e9c3f186c4904e0988f254ac8414df1810a001a6f3c3ad075219a49e146db864a1b6ca524487890e2f0c3898bc48c4b0c8c31244878e2a1c5c627408b8116121a470d42517da142c5f0400b9bce002c47045438a8611eca354cf599ea040a312c62505123f826f5c5fb1cb937a65ff8717196d36a60ba8da89bcb0d5c1a54dcf905e17926e6c3fd1fc9371614182891575022e88e808a9b6f155c26a4db3a09a134a100c073040136c66d8831706362fb26d8cb5f06462cc26d5c323165d36a6a33934c860f0a8c19283069b4312745eb4d9b8d7e366625784ad006136566ca8b6906462cd26cac31b062e2ffa6c9cb7318160d7c5d94d7f9afe27dc18d8a189aff0c5c19189fe9afb50c45914d77a9062f4a080c10109be33d236dd0cd0e021722253c4a725661b6c2b295589aeb131483e4d5b8b2219c41a749c1938236742e746dd86521b74983444d889a47da6a9c5c10e1d354664d83b71975352627188f29a8319842d3820f0ca534de1ab821121f134c60a783529a5f17e40d78304917301e412a88b898c3137442c4c51982631441c68c609a5716942d388729a53181482b4d238d8a454268fc0231181337e66f90789a3b01241d74567894e140220ac13b082a1ae454b44158276105413e8f290266049409886530e02198432d90750ace33ee2b493308acf09fc13c81310ace18dca8a4567808e475220ac061082a4b4c05a4415882a159a678c46519f5159e2a885670a992ce688b81f696371564488c4910fa50b7e141819105bd227635b86bb0bed1f4e22b803f08a11a6e57d8bc5172a31240c98d110c12446a322c0e7092e0e3c97744c3893a0504322442d9452130c51f842d146a423451b835913ea0d5c5028a191b8e2ce43ff44c39a461a6c516908d146e10b451a849706b227d41ab8a05053a227445087030e0228a4285927309221f4c521824f0da2116c1c392f30b16130a3e9c69b145a348c24887010d2d0fd628590a70fa60fd234dd08d146e244452186d1085a28d424b835913ea0d5c502829d163628a428583890d36162c9794b1b86ae28141ac89f5211a28dc2168a3519e228fc4888a430da2108c24b829d1a3a28a458d8389263e291268ec50b145133c68468a371222290c2168a35092e0d644fa8357140a0a7450c85ef16731e846884911885a28d41ab8a0514320d644fa908d146e2ce45238a2924fe1ffc3d089111a2228fa488d26f031254f234dc601085a28d48468a3724fe1fec3ea83890a16125c1ac89f506ae281414e8a430da2410c979863d08fe130e2c88eef148910b6381842d28d210b438184c30a521332261c4a11476130c25180df1672291c34d8a2d06b227d41ab8a05053a28648468a37063a44543cb8d1d148a33c4092891099e31c04a8e8a4d047651ca488d08d146e0d644fa8357140a0a7434d8a2d14761e5c68e8a450f3a20a42168a2914860f1c69381e5147e112c4884b398e2e2862216ca19085a347a420c1930c361752216c35913ea28641c3869b145a0d5c502829d211a28dc3818841147634a424e8b39047609248d38a451a3a1e5c6888a3f24de290c36885910a5210b259cc7030d360d641ab8a05108234a46958a4519e2)) (q (ReplayFast.packedGroup 6 0x11be6138715176d04060a98e91074e0e3c24c86230ba61b7c2cf9331149a3d4ca8e855d29ae0fe4837826d04fa14cc01693cf05f243541b5881305fa361c68c8d7b1a4a0b743fc846f0192057c08082648c473a441c78623178a2efc3c4908d1771188e0a984fd0c46196638a896a8c9b000432d86931d064aec69e8651233e1acc3854623800212641c792bb0e2a3124846858d272e30c441186d10e4a0a845a786e3269a0da40c045dd80021b8c9a6919f0e1115168468c2a89fb054c5c68b8717162e541c7849909fa2e441fe8545171e4cc4311855d217915161c787890c0a2e24370818289fb2e1c24c862304ca1fd485c908d17121e245c79331277a293227ac71516e90fee151826d0d7d054e60b8f771e16121c0a98f5b070b0ff41c78499070a18049f0850904ca1fd485c92f10a65054e0a98c4b0e2e2f021c2d2f10e59060e9e3872c82a7305c0a98bb71dd2054e0c183fb09ea054c785838f070a30e461a8e6f10561ff473f850909723bfc24a926318510e1624c8f0b071e0e140c183fb09ea3e04785838f03060fec27a8e84870b060c1fd84f5070a2e1227ac6d70d8221542cf854524ca1afa1fdc18307f6167c36f87090a8a4354932802d0d7e535c37c865087f73c4cab981830c6a32c40a9813b074e3be41c78f2f09ea0e3c61c8c4707f64e5a27ac153071e3cbc326838f027639bc78683fb90561ff441190b9093248141328535097a0fec26e81671b76532a0c1c1830d5e1ad435c86bd090e09b427e885523da1d2c7a9930512fa198485591c909ea11f44ce44fd982e3d6c0c1848704da17741c284951e160e3c27e8c471f6a142477b84b889fb3d7c27e86031f1d17767ad848703061254785838f0cb2177478c8e7f186a142480a8e6e8cb33c2c2438c39188e3c642c686588c9f00ac9b34385971a0e145c34623970e14348468b8884db1ad42a187088307060c37f826d0c46167c8f6906f1de5188e60b8f5b04da3c2c1c783850c4630e462384991ea9188e1368f0b071e188c61a8e6f10561ff473f8509214a148461446239e16186c1368f0b070a0e3c1d3863927c23d1c284814104ca1fec4148e6f144913f61c783a70c724f842ba8efa870b0e3c5c58b93171e2774737426d83061bec37f826d0dbe167c8f6870b066341bc17c426d9e2655cc31a8cb1074e09b48378ef9071e3d1c78784fd066109b631a8cb1074e3be41c78f4704da30e4198cb930282289a136cf0d071e3d1c77d867b0661060e0c1906f04da1b0436b862308320e1435f82991de6193c60b4ef38d821b5c35f8ef32a76430a327c64f1eb53ba638b8c248c9f0fe43278c33187230d49c9858d1cde20ac3f484310cb22a0c0428a208cb31984084908d0cb1193e24c864f1e160e3c7748f81988e3d567da850904ca3bde3fd882912013ba61c78e848bbb1984084908d0bb9193e24c8b8d17262e3c1c786030b1a39bc840882b0da61ff459382650a124cb2136cf13030641bc136863f139109b60c1906f1e1e55cc136863519620e9c24c864f1726313c6238c410cea1b2c2c68f471fa20cd4840464f8c6a32c41d38ef9071e3d1c27ec67b09f919363898c4889fb0e3c5ca8b8f06621e247378b8910561b849d784fc84db193c32695730c6a32c41d3849904da313c6238c410cea1e242c686cb1b0a30bc84082991ded09b631a8cb1074e3be41c78f47204640c413685f91f72177c5c7867b82823e02136c38f1b0a3d540a08ee90e09060e0c1826d182e4c1433d8f77260a3c2c7ad8f1989320e3c7428b931512311c78c8fb5988e16349f0932d0c022d3413782a120813c6628482650ff620a46ee4e859d0a1c5c5df939713bb20ac3fe82650a1239fa33dc6610212195c2c5908d182e196632c8c33183a30e46149393092e177232ccf0b1eb612641c785dd1726311c5138af9185e0a7436886448bbb3c647c7860313ba1c5c14e8ad684db060c7899305074e3c3c65886351df255cc3208499071e3f4477d8f47204e0fec19883350cb240c42c585a504da4204a3290230bba19eca754331871e2e545c787890ad62e220c1c18321860cc27c7c717177d27762c690810e2e1b445dc43319e26060c4ee8f0f1ea618d465883a71f1e3be41988b8714fe050404280991d2d0cc624c838f20363d1c0a08f5506613e3e1d38cb10c6a3be4ab98499071e406c7a38f81066119ee7e2867a86632e4c6278c4706621b2cabc4f818e2628a27aac713172927767898f551e2619848f68ee90c6a32c41d389dd1df13ba62168713144d2776ab98661071e3614382418383f20d7477481830d821b5ca788661021247b484689dd182f305c38b8bb493bb27747bbcc391ebf1c5c5dd49dd9e1627747adcc250e2e2eda4eec49913ba1c5c5c98c4715f230bc368858d053a19124eecb7515ae2efc4ee8bb89eb31b442c691749e17310438b8bbc83073ba413e8f131eb2086c0c18f5b1e163c3a7add0a90df247b2785c27d0436169c1d38cb10c6a194437c94fb0e0e3c2a7accf131eab19848f68f0f074e55cc31a8cb11df20e3c7a381411e3f2e4c78cc71716e93c4e60c8713182d3c3e61c8f0d8e2630ea785cefb1d723c2c3898c249e170e3c77c4efba05e409c2988f469df3310c3898c409dd72bec5768af509562bcc3c48aee9dd3281c38b8a269dcb1c545034ee38422) (q (ReplayFast.packedGroup 6 0x28f414186870b9a162c76e877b19c607c40d8899c894f1c5c51380ff090e27bc57c80e7188219d432c8c2f0ad614849598e9d094e0c3c5a68c3914fa12649654659944e2be40738497097a1ffc3d089db0cb127be19592f891f719b408446778ad2485a322c569152e47d42a640ff93de03fa0a9c7fd118503fe07f8a830cee054a2b8c001257610441778645041a15c233bc6650ad2124499886768c8b199420882ef05fe061435984ee82a7054c237456fa3da167c27ad0830bfd029e0538bb482a72a0c27a80ff0ad21544998856f0c8a25640a98e908c8b03fc2b48551266215bc27a8e911dd60a74322871511f62ed2322cc191862312451486d10b1a19122b7c6e1162e15ba0a9c56926622a140a98b4b8dc63a9244bc8971d49054e5a58153176a2f1447dcbb911f62efa0a9c71518622d3c626849706be054a053c0a717712d2e534871515152a162b48ea51d661c3c35a86e3293a494c54b476b8b1a1b443b54a8393de121a519d1d10a99054e2c781fd02a528966da94128eeb15442b48ea50eea1ad454944f589ea27be3bb80fe907327bc4898a249007163415086d322ea3152273c35d0e15081e00092dd0922199474a40ff800203fc10384e70cca4b7436b8b67092228cc385477182823402376c6b70d760a9c38590ab29390b060ca80e7218e1fec3ff88290f420b0416186a50dd9081e103846e89fb088c277c27d0e15081e27a84e701fe20e44d882070ab21244332835b0ee209ec28484ef1c89081e4d88e91040e13f2315c559092219941d884ef880e024c3e9801b0ef1081e24c86c704f6124440181410c562f0453484ef16561b8c5b3820701021c2450dc55d266518ae0a084990922199438a8a8b189a18ac2ae840701024cca315d3310c5631224d8c4910cca131c84686930d2e26c42b683c30c760bdc4eec59f293126c638787090dc649c244ec3f9150120e607f855909ce13d44ac88390ee31dc427e483980024b7424886650a120ec42b68e948ee31dc440180e7218e1ffc3b7815690073b94514477195f61c5456b44f589ea2e52354d21b29c9139e7ad848709ce3c7a33dd083293119669808b4c89cf139c7bb45458a8a4b6a273c4e717864c045a6835f0cb2289a273c4e70e2e281c9748659828212649788ccc89df0a842c781fd06761eb484688450daa2ee2273c71707f74c04595415385420cdc3d68845211a396a080c4ed0bf903fe080815301fe303c5c28c0d18222ed424c83fb182a163c277930109cd18ae6ee819105061516710882c89cf2ed45c286d70d822cfc2738c13216e18c4429889d0bfa11f4276856089df163c24c93311826139c9808b3e89cf0a8436986a90f6631540a08a1a87f7257c36b86c10cb61c2c42a8c1704fa0c9c1c2c00116ce453c74a432784fa061413694f081ff04040a98385183a307c07f8c23170e2edc193849d106e306a193c00107fa258c1938c2105ce4cc4333855d14fe14cc99c92d0864f00042c783fd12c61b5c30488550aba14cc40988150f36209c41f8b671a22377496d864b15da29fc0c481f90cce0d6443b825681ff2e1c60e86d712fa1c2c42a8c21182e09f4957836b0cf6163442a855d0dae1c2c1ae83fb05321a8414e8aed249e0c9c284830901fe13bc60d84e7028228721fdc8390da219621c2c0010202054c1d38545071e0fec315838512ce30dc4018c35216e0b9c2848667150626c4852877093631fec41481911361200e1fd862b070a2eec61b8803092e30a441bc56b10a9200e1c78803168a182499793290a1220b492787a11a222bc21c2c38f070a20dc7918c44906f126440193011695200e2c682a10da64bcc62990808c572e2c1c28b9087f70e3c36b86c10cb625f4347870b10aa18041ae8c1703f209f41b5880307f6208c415862b0f521ff48c78af1066e493c353850909710fee1c7826f272e16e42c581930ca20fec57a480397162e3c9cb862b90561ff413285092719151600086eb0cfa30cc5c6896d093215142e990b705ce4cc43188f5312fa1424333855d258a30fc54281af07fa07f42998fd51f9e204c40a862b05e615ec401883f106e30ac7e9864b0f8e034c954454580022e34619849912da1b5c61e8545187e0ff42c890c310aa15748468b6718561b448df82a1212a2d1a2a2cc3d1866215460b81f9255e2774368854493bb21542ae86d70e160d7432d8b8d093227746928839066e162c3d88651102e4eda692c55d05320a74579924f064e142418480ff09de30ac27381411445305e8d38e87293927761ae8b8d168e0dac150827d1072162ca4e410182022ed438a8c1892fb00049988f530cb65474a96926c8bbb3a0c2ee8692907321148df87ad07f20cdc0fc91a68ee30bcc614474b85421b3c42246238cb6167c526952d20de188c20c467b893a19668468c1a8c4700bc7884101820213f661d87151775040627e81531d22040423784990cb24cc42ae8623178224cc1fe872d0a66180440a8995107e199c9688a688c474cc42ae84990c460ff438a872d0a6626043008815132a20fc33392d11515196624c838f0cb22f145e08bbf1a524234a1246598cb219ea19ac58f07fa12641c78dcd1dfe4bcc3fd83351db519ee24c838f0c460ff42c7872d2652157441188290e1242e441c86c92472192c19a87708c471c5462641018202) (ReplayFast.packedGroup 6 0x1a6ea5086b5067111be06082e718864bd42948c31168228a461d846f172a2bec14e849d18ca1a6a237c2e701824bd46188529168230ec24e8b95095628a40a08557188603e44ac84d51516200c1c38191189a18ac9a08c1885cf1c5423782e690f311f42b0446f92662ef425580c10d8a155c97a87db22562ee45dd8a69093a11bc56b819506721b8c36f8b2b177e163443c446f8aae1b141aa82a501f2490400481f121410ce69ef818085cf03044d88715177a2b5c5ba829d0aae4bd42948bb9140e2d043668bbb028212746328bbf0b1a17bc23788450f660b9c40983390dc64b1c29a4c6582824cc47a9855d18970d74860446f8d9a0a742c6860508dd310624a9374840f15b410349b189560304362855712b23b9438a8bbd16ea29a407c85292626528426a8bbb092a1ad41c38141136206445e0862b26822ed24beca850ad2347a401c0c125ea30c461d849d172a2f1425586c5136225f43718c4910062d3a619d3dd25a126c632d8a8513621c2c3848327864e305a5c6c141254512ae5c684ab1266121c611c6d710aa15b44c6d3df016912ae4c6848720ea0cac9f086390c020c3c06086dd0dae2e34362871718822be45a695410326312c63294bb0f3a155c97a85cd1512069c3be828328a212ac0d882de8fb74c4c07b87da971b26340608b8d140e121c36e8b2b16ea4bd45a0885517722eec2ae849d02824ba46664b8d931a030424390750dba0cac83a830f01822d0438b8b931882289c57c8b4d18720d7c6754b4781822d0497a8b8d18562d1c619885505420d7c610c49d028215748604c1d939e133a5a0c4a1246629fe8eb8a9693930504828498d8182149c243402186b2134c01084a5094606740cb803086f7131c1e189c885cf0b9c1bd496392c6109c2128ec492c73fec2158ec88e470a5412a44ab899e133406f8723070e4fda237c5ef21021e841c38e752229115e5a485ef16850b9e1738b2b062a2b5a173c31f19c90ad615a856085bf1ae435e898c83e3053c01c82e1001103fe514850d143d030623786c101822edc60f896303e203fc4f784ab0cca12442ac908d10aa0b9c8958c1b0aba15a46108a7f183a16346ee860910460b7c85c808108ae411a255c777018203fc0f88c1f143a366c6118c0d15da064c36b8b67183a10741fe84ab14fe069c04280991d4112ae07f81f10182307c6068aed176e258c1ab866705ce308418e81930956182498688232a821a9c85c8b4122e241426cdcc0d176e258c32d868f150a366c173860114fe30846e6c58d1b77021416f446f818211ba6dac32b20e936ce19f8c169b37084460b885489571824480924d032612aa000c0011b652d560008b549b3300046cd4d8780023662695c0011a5534a60008e1490e70004439486f800221ba085c001021505fe000817e8573000415c4273800209ca0ecc00103b10ef600083bc83df00040f744eb800213aa438c00110e1349600093d885cf000417343bf80020efa0c0c0010301314e00090f289ef000427b40a58002029261fc00129a930d6000945a929700044a54c29800249ca60ac0012a4d304e00090f09823000475b4c0f80025112245c00109152e460009418970b0004a2042b180020ac24c4c00113112d5e0009148967f00049364b1780024a22579c001242921de000887695d700048ff49f98002417205ac001016900c60008030939f00048264675842219d2137c667132903060608837000203fc0f880c10dae4f7c13792dd030109be060852d27c2180497c830f03e242dc98089f901fe2bcc4e786d716ce4f7c42a856904de125c24c8c2884df09bc5758b3f1226304a137c38f162e12f43fd87ff10521e8413793970d4a0af457a4b178002039c46f80b493f32bcc4e781f10182423450f8497107314b498090b7107227e2579c9ef0181273e0f880c10dae288c4f78af30a5a4c0497c908d216e2d1c1878c2b187a0a6c53e86d50cb306d43cb87a309ce0ba2160c83b106103060f880ff01822ef45e28a070cb21e2456b80e7211a2ee4a1288c30ffe1e844e78b2b0dc63a745b385691776081c1608a688f131b1c7364659976a0e3c8468bb9014e1e243fa8bbf21721b7c9988f5327be3a942ae836517764b543118bc0818307c407f8e3101821c545148afb1d56423461884970cb219942488b170aba15a42b68c3b040e2a2c5ab8387097a1fec4148f1527512d5e2488a811d020fe4040853310321dbc0ae4b17a6623a74541cc4916ae2d3a32cc0ff1d72125c25e87ff0f42276c5a784a78dc6395a060ce3103e203fc36383551ca6129c13d83a70e2a28a460c8eb91862125c06084bd01be4f2c00483250312196437f855118762a0c36f9331132a4f7c2ae86010c461cb46264a83969e312431d896b1b8606d47dc46598d8e256438292411516539c62682830b1e4dc2060c3550d8e09ec60c87fb0fea20a43c890b90cb21bfc2a880c11516021498a40c19876394c1aa80c1189a4ca4300899512d5030610880c10ceb305c38446598f220d5436389590e0a2a2ca7393148a430d948da44a780020a941aa86e10ae646d49ef928883e33d6c00081f11266121c36b80ff0a5a4f8431c85cd27be02d20f8c4870d8203fc38b8c41144e27bc57c80e7094e15643e78837151230bc0ca84970a5a4c049f08b4d1c6a18e40d382970c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13462c7882510a24ca424a84d0a09b00e41a85047a5c62b8281ec50f2079410e1cd8c0ea08338844fc8988821319ac084501b8fee125c4288591177e49fc5e640a78966406c99580a6a06f1bbc2869596a06b143c0605015a02a2f62810ce6f1791407e33493bf2a35406e5ec8be5177a49fc5e55015978e507c5db50038e2a2cba7fdcadd14de503c5f24d01853634027f6c71325ea2faa7f5c05111c51036334839b08193fa60c98a309fcb1c5455e8b3503264b6c41688290f42218c350c2bb0d421bba552c28315493f861428a6e9fbf2f7c5128bd09fb716440da85e5076e42345064fd5873a303a7e9cae31f9f16447e5c1b5076e179219bca1116fa39fc150833706760d7409d814117de2a5c2b48a408d1343840be86889f9315444ac4fc5a5b63f060c9819114953ed638a8b349f031c543898b3a9eef2f1c1fe8bd69a030a845654c45810202147408b2c877b48843b28d01050d01761ac9319077a041c35d805c92d7165c62248b980fa22e23edc7db12d5021e05b808689d7009c27549899c4226221a2c6b706893a062488e809dc70d5c7714d7586f235d20ffc1ff185138862cd8e20958b128c56243bf8d8e0efa390cdd70e4133c61338cf09eab05dca66442f8d8a10ba275c01909d516bea4485ae9e3f0fc4abb4f198cc2567278ac65d288d05fe324817e877b19241de4f138e2a1c4c5fe868728192a0e3898a829e231c5456c4f0f8c521e0c1b686cf1e1b0a6c86886ee9e17217c42e8eff8b1e125ca579382911f1ad416f45538aa6106c8eb888e868b1af41a28a969df7426477cc053075d3bde35f9099098a24325cbc38d07162e5a58bc367162d36866d08bd481e7128c0794ef397ca230c5ec4eeb86ce3d4a6ccc6df1b313ba607c92e08497092c04b4ee797fa18146014ee5805a106a76ec32306362cea76dc355170116b628684970b5930ce0a08c3282a7039c0a98a7c9d8b39ac84b4eb782524f2a4b7c35912dd1536011854c9d57199c00e860110ee1a52750c19d01ea002274ac59107fa200a692c6cb1a49184e30f8613175526b64d687829d230c8c18d8b36939312644e44ded828237b2743c2790d313a16536819517b1200e15088029a4b1b343678b5c99bf1c545e64b8999be095a314cb890c52349272ac71515c531461c48c509c9703e40044d29894a27e2237c2a108dd32fe2a99232945719b469143458ad20d12498c5970dca127c28d8a2b197e0e746944345868a1c32046c08d1262392c1f18e549c77513471d83df200539fe5398bfb03fa2df273ac71515c139be361866920a539b652f80e702a7054c3cf4c6d8a1e1444636426f803a180413743199daa2b0c18c8ae099c31b0c2df8ce09cb71b343658e458e2a2f9a71ad1b70e1138c638a8b809c430e6cad24a658e26299270ac5970bed36d600e8d9b9a3e1b8c0c04d258e2a51d2632c66918c9347e1b4934c971f0e745c74d11873e56925c4c01d171230a43758629090d342609485889a03166c2ce80f2925718a4375892b0c26311a675c325143e27e25c7c597074a2e3a672c9cf10e65282670c4c10d7d337e799825a999b1b0c00e8601129613dc9cd4c65803a18042e8839b131131162cd8cde9887123405a4c3d8b220d3a61bc01d0c02177632d85dc9617154438241a9805e006c0d4488f911e11ec2a947db8c3e18a43ed4185830a19522a9c4a10aa6153e58580cd0a9d307e36284a10d7d2e3e36289cf18692e368aa8304971704d408e8308895f1c0434a44ad895a12bc20d814d0a990cd6366833497131c546704b6b8cca2c6a5a4c6ff0aee1a4a5a3c01d016903ce07d80f28733156c5a284cf099a0e644394b458ab6128c4e78873074213522d1c5a30d72168443984ce8bfb17f42fb847d16d52d0e12b82e704b52c9e615850d183d1dce3b98a808b031bfc2c0869295eb54842674af18c02279633289e4959b033486a4a838e2a2b9a532c715142d288e5c6911481e703cc0184a1f855e524a50ec7130e2a2ff24d8c32306362caa254c4a91a4925b624c92cb2229247e016814c9207146c65f48df81f24c4a41cc55911f503fe07f8a1c89eb13d48f644ab8542115e0fe846e85cf01340d540c185ce030436e8456861b397c186445785ce030429593e10c0220e425584570dae0ce495d896d11be240caa08974907314ac6da445781820b9c36e8456864f196c193870a88af0b9c060852720ea0c3c25586d7123e180485b877725ea155c4d88a1f0d8a2994566845710720d6c9208a8314452b364f782e694cb2dd45938a65171e064455fc2832742377250fc4ab01820b9c50f89b088af2cac55f8b4516860a74688849d0f42115a50fc6d70aae149c97a8777123e180436e8a1e94472bc45cf8c3694431b5c5108854943f42dc4ac86d70e12288c41c8a1f14422a0c5789541186d2a0e0a08a83159a55046224acd854216346844a8395ae340457a4a21840e199c95d870b182e09f41c24a1f97122e2c5668b8f093a244a41cca1f1442127441c4a23964e2d2455f858d053a34224d8cbbd0182288c17385270dba2d1a4c0c6670f6919ee32d86df0b3e19ec526480383fa372a3edc613187911be1fe849d02823b9c29c42e788de0b9c6218bc50182200c57d898125ea1f6c34d8c3118760ce406f849d0dc61b7c541480388de0b9c4c080c101f2) (ReplayFast.packedGroup 6 0x143448392bd17d123de97a88f68043423401046a38d4612f2010c0a7179e2fec4a986cf0c522fa447d8021127f2f74286831b144900861ac85290aae03e401094a112d2128c0ce83aa91f7029c5f48a150d9e18a44d687830536301c47b8bdd0a1a289247bcbe90d8a14a42ab912b16fe2d045f9849d02821eec06f94a10d6a1c242ae8c4b0e15219e0d080008fcb01f403c825c84e7067c33682d904e61aec90c4273833e192416c82730d7627323f1c66700fa3452053d08d014d1d2e5ef8bc317a21f5c5fa468b87163a222f1c1b51d61029e38a80a68b5b438c740405d81f20172172c19f05c913462cb8d9885cb0b9485244bfa4a61c3a24dc7030e0252a2237c46f0a22143c580446f95de1434576433b8ab219a468d952f02e60e7c86d84a10676544a1decb870a1e2e6a1dace391c86190c70e433ba1c63bb20c5c32d0b6104f66368b268237081c1d840a786361b3c053811b03160ed431486eb0e262f7c50b8beb206e217c3c687ab0fee39cc4618387090e49fc5e88559203e39bc47d818906aa50345c082a103fa04f419d43b58dd614a446f855701f2017426a839f255644e43898fed281a121c50b8bf517a207ee28789e08317046c36786290dd6062c389871115ce2f7c50b9037219e29f20fac6df068a1afa0c5c11b0d9e18a4375920f065a1c4c7f684870b622b9c28780df1e1905ce3b2959b168a54ba08dc31b0236029c23794250cc61b3c31486ef10be218c42e87f70efa20cc3d183bd09a224fc5ea8a0d14de2ee40ff8be70b2206d42f283b503ea12e425f86a709360394345818b03f605ca0fac38907a62f240fa84911e7d1346431883310be1fdc33186cf0c5223dc24b90a511860e1c06f8dd709a249fc2d685e309223a0488186968bc7217c3fb927f10c620cc80d8bcd0d4a3f2a2d6c6630b9e00242c586b30b361c7c5bb8a811d4a2d9c21044d190221b3c5df859110a21c7c14c8b7506aa1e2400490a123b22ed409d855120a22eea1dec85f0fee50941ac819f1f9249bc67e83bd17aa2ee425c838920410ef60cf88631066217c3fb86cf077a39cc172c8c3070e037c6948106823711bc05386630d9e14a446f855701f201744d38f3509aa12542528387073e1ed42d6835513f216c493783c7023629bc5f38be317923a545bd411b85ca143c08d42e5940e2efc5ba88670b221d2c3f2411b861e1b3c31486ef10be218c3f1883309a2046c43382e514ea337c2f18bf085cb16441db88511e620b942f2486794d22eec5da85e387fa3f72237c6eb285a029c367862908de18a405385e30d9e1bac19685b101be25f456e8a6f17720a6c15e818f03fe41cc3d08be7105e219c2c881b50dde17941ee93c892fb155c29486cf17fa143c56b829b057a07fc8ec8797177e0d6c2c8897d0e4a12745dd4bfd8d9e1bbc80b885f10c618b43cc883325c62ff22f1c6cf0bc611bea1286ef10be218c3cc87f7106634042378bd49a0323dc85283871bae134453e8bfd9fa62b5a47bc1ff0779178e375832d0cfa1b0c36785290aae3f3c89585b101be178c15e87970f3e1e843b688670dde23dc5068b7b1682055c5f148f78a52143c0ff8b41177e2eec2c894028bc7155c2948add15ae2d0428785af1a063d0a2d8c5571cba16c2268ca071fb6284a237d04f15b90cde81e80c0814f0c6c23784d10d9e18a42f18be517b21434377885f104a1eac3fb871317fa23dc19b8789014d23de363835904f6029a2f1c46f09a21b3c314858f0e26178c5ef8beb206e125c286885f10ba1c7c76d8efe8bc713442378d010d9e18a46d088f71062217c37785090a1a283453785e31cfe2f222f1c19125b620b43ca882b0fd2163c1c78085086208d41fe864317c6178c67d8be69b4318a46f18da09cff0ec42b4862a9bc729b44128de29a031c4c367862906b234045ef8beb206e143478548f7904a23dc0604d018cce0d6436386cf0c52414c6808da190be50943774d018c521fdc41280a7202933f6a058da088df134418d852901f2237c38984f719fa25245f28a1117de2ff434d862b1cfe2df42378bca99fb14a407c86cf0aae133c26a8387092a18a4994905710520a8443186ef0182143c4a0869b16f516b6729888689ef155c26784a50d7a1ad426a86c706b225644b485fb032e13da268c6eb285a13442d68ae114222f6467e80e70f3e1ff477945ad8c5213443678d011ff616b456d850d0dde41647e245ad8b1e0a6c98685ad1d09340638986cf0c52340456e8adb15ce14345128ad9208f081c3dc4d01853608b267ecae1142229f45ec44d18dd650b426845b18a52269c09c84a50221134629486cf0c52030467e8ffb0a1e1bbc42f88250f321eac2d880df134e340426886b512920ce419b45b18e2618a482392e30b1e16c4a0f8ae715b20e1c922862a99fb1c4c2ab85290d9e3f3c67e80df134e135424a86b5070e415c4a48bfd03021c24333828d0afe1a5a67ecfcf0aae1b14367907320ba41dc5f28ae117fa143c8958cfd16f941de2c785b123121c9282ec6cf105a20a43d0886320b941ce367879710ba417697186ef0a1e2b72680c29b1a02236434d50578b1e42027e7c5570d8a0a6c680912b15cd34a635d8226877b2edc7e78bda86070e7c032417f873e0ef45628d29060501760bf8649033e01741138f35074a303a827ca7d1419)) (q (ReplayFast.packedGroup 6 0x300c7738beb054212742c693d112090c9e1938708813715a475986770136290220bc5690aa2235420b4b418cbe414a59bc65f1a452c9e01c905a923716640c3891a964b02cc0e34b21899e1ad49ed4aedaa2e1a4a50dc9e11436184462847a78f4e0f22180c30115da0e9a580c3a51fa92bbe5d681fd15692bb61d686b3044129d653a8b9894ef4724842933c94eb2f4c5a98a991b8231a21ebc5a5044308841eb4a1b8c22187463c49e193c2286c63e4a558aca13fa207c52901f2103a1fac6b307e928ae32f865094370e241c68c6293c30e2c1c68c56936f233c0fe892c91ab1544783440f91aa0b520c2c3c513ae02cc0c243f58cb61942172c2e518f90f5e20791ac83d30e3c64241d183a20fd498781e907ad26b677e951d13ad25d631e8a5087c725d41f183f307ce0fb4726497da8c224a46de833a8953167c6ff84a9006125de4eb868492e3167c4b8497587c625d41f483e11cc525d672883ef205525a631e85ca92cf00b41d6489d899a1bfc2e743e3913a259c1f183e51ccd259e73083eb207d0ae6962870884e3420c52c808c81f709c407d82b892bf05f479448fb91f6381a4a8c0550755253e2ad8458927f38341e78e0a9237027c6089196920f5474794863a91ff238c45848fb9f420f647d248f7a1061a12461c847018122c6329865500fe230244ed02d20520fc4727488991124dfc6fe81d31ed522267cb8e711ead219e6fe8f8707b23e0a41dd3bb039a0f947bd483380a60eb23eac3a703c90fde7b883d91ee50ed64ba895f123622c4444887512cd075e7a88ea904563e320e8c1d703a2074c1da41d783ae3f1c7238fe283af075c1fb47958f2a38441ea8e0c8f2b0f741f78fbc85170a2c3ca81d103ae38b23cace1303d23e5a2ecc5d91c251ca67098fbf07b23f0a325cc99196a207465c441f985a3264641850b189900ce019841e8c8729146418bb119b632b22f3d02d1cce51841f29517207d17667db83d31f7d165611c927a8b270f0c0f24515a39242142b044f783d2078c0eb8f4e883f384470583cd1c190fde7148e330c86386a019c03307ca0f647d8403392ee3ef2003c0350066001a1facf8b1f363e521ebce031c1d023604683d6867724a49f243379c76390480983d920110c6e92a885484e709cc7ff42e5947e2eb45b48cdb19450a1e8058fad0bb24062139ce3d07a6401211ac77b03ed08c62408389076e0fd2000c2870eca0e7c2ad86691e6a3bb402680012b36024a0d9c1b317b107ee37192dd1a3e06020d9c50d17c9062e2e68b210169008636586cd17cd0046008949b211a00447c0801103660cdc13982e50042062c31486eb03f635fc3758db11b56125c3c489b10a1e0c3c38a8a55164a07fc59b8591076e08d43fd8791106617940e881cb046108d63c48b2503fa0c6c25c80df070e2a0462283f91b96192c14c884305ae1e540c4823483f709cc37581b3031636c44d8850f002200843148715165e2cb40fd81ff07121fec74887d5106616441db83f703ae1792172c33704e60c3c0c581b300220d640cf80e50a2a0b6c843922f01ea3e0404a89b684e700447c08629002206cc0c5833704e60b943c4900306761b3428686ef0e2a217c52a8b2503fe1fdc41d81fd166e39cc2c88387113a192a172d00305ca0cee38a8b3085cb1b3428686ef0e2a217c59587f703f509ce7c0819f24de3494801871504e62cc4377872905c90cde0c580110c521baca168715157a2cbc13991f313ee1bbc073885f0fee0c6a070c0e110b90c6e59788c3166107ee5978b3124fe2cb20c5c1b3002214a42ab818b02fe017446f8ee901f23cd426a841f25561c545988b2d13ee295459581fb1665062e97a920f03161bac29481b30676004438a8b31165a27dc52a8085065a2cac2d8850f21c63b2a0c5c1b300221baca1687150a5219ac361855724262d043758abd13ee2ccc59287bb01be062a0d9c0110c5206cc38a8b35165e423419b8b3084e72cbc2868b30836714a40d988df002209cc4b4862b1f0109ce29480f929421ad424a88df0e2a13dc47f8b2d166a27dc599833914aa30cc59241b3a41e004431487151fca423481a8b3081cb0d641398649033e145416980f5208503862c894b2814f219ca5540218d9a1bac6d840118e2a0c6c05388f711f600840bf8bdd142a25444a786cf0c521c4c603908d03fe1e245f48c2d18022dfc5e084970dde0edc42f886310ba1fdc38f88330f46200446185930b2a4aa42f381b301c2039400884712305008618d80a7004229dc5e788fb0d9e18a48468be912fa2f046168bdd279a49fa47dc715014e241c053802114ee1e0c14d94f7178105fe3b280f902fd23de38a8021014e1b3c3148bfb11ee24fc603908d17d226b45ee850d13c2217c47d49e1a6422f024d6c52911be18aa49fc8f7014e008453b86cf0c522f3c8468be9127e25f64a980f90a52237c4d3869b17e6285424a86b516fe1c240428141143523de053802114ee1b3c31489ad0f060a6c0ca86870ac6217c60086ef05e62fa42878bc0804323dc1ac86c720aa00824b4c359145523de0538021208e301a432c55b0d8a1f3a010c715014e008447b805d17ba2194483d08d17d1219636786290a1a0b943fe886511f70c6c37748f78042029c3c1829b135a285460381ff180206d447b8bdd14fa039c3cb8f0f0f46) (q (ReplayFast.packedGroup 6 0x230c008945d188a047c135c26b08ad11de89e84770b8a1a4a1fac59907ae0fd2461c5b1034616647948f550c1a1c3c2bf890e909b037416b82971b8618f43d1d0f51b5d0b363898edc81bb0b3406e46458cb6469c32886b309dd183694a8ec104350b3629785690aa24c4c3068a850022192c24784910c8a495c1669517074e31e43ed863b20463c048178f2f08da059c6a442cd9d6615442b4866323b20b342e78cd9112d192e2a88569026a1622306d313061e230c0c3809b0182004430693ed1962192c602881d17d9192e00893ed19620044306864b265631b438b88231b2632ec5b987a31099230e2b481871cde19a431e82cd0b961acc3844187826a1dd206ec18701ba33fc66f80dd030e33fc0088c45023e384c6de8457118636ec255c609095536ee2c78191050615146dd8b989c27061c31d865699ff33fc6e0c63b13c933fe363863b1675230e5d88e1316e1061e06e81871186337e09a862a9563384c5d848c38922198c2cc8ab0830f037466f8663118621d46228187023e517422b8a3b9006370c13548038cc63b04a3881c304d5115e51d8a2d146e281452189ff148a4f9c1fe86d1100509ae08f898904d6386c1508e131b8233fc22b4e1b969e2d4c5af8b6516e237b61c4850b1bd9384e6568771197109ae5d78b2917522e645d881b507fa021404c8eac830f198ca5087b50d6a1ae413589cf059a13bc0c08e25030d337e33180110b32230c2488ab1921e299e147869691871a1479485990cc61b1c928870f29ea173c16692950ed741ac48742d997ee2ffc53d8b3d180a2fb45c18c0b093a1daa06ec2d901ba18dc32b8c4f1bd2230c53d8b3d180a2fb45c18cfd0ed706443b548c385b2037431b8657116b1c5c6274657a94214a435a84a30e1246dc098857f11850b6600880dd0c6e0c3c16c867707ae197ca5085290d6a03040c28709026215fc42342d98022037418786770a52155c32b84d527a60b6233bd4270ced195e3818701294222d429486b904da135432b9181177d047e5308ab714ce27a43b88ab081bb03741668e6f023e337a63bc9cf2941047e06e82cd1cde1b1c2cc865d0ca2492c08f4c65836a0214753498998ee2d646408771174113ae389940d0e2a3e04a138a1717a2300c04281b51d5d047e31e923c81bb0b6438082971a1600447098e1b0c7a407c2e5838709d61ae43598bbf1b62070c0a8811f01ba26246328079003d047e08f806e9c37342c66fc01119bd384ea5086b912d123fe17088fe97f305345fc44bf897e3ca2401c591100538460da8141010a3a3a707cf3503510fd61fa8491293a243c94a4e0ba5a6062a701c59f05f64f3c1bf84b09bc72dcc64d8cbd190a1c9c15084970daa163c8ba4ddfaa963d4c106836a9a2b1b7c7a9846b0bed18365ff8d1525861832210c779084202cc6a94dbd97fe2eb46598c7d16d2345465a90010da60a846ef4cdb80ae173a636cb830e2e2eca627ccbb19362ecc6428cb716e61c9c24b8cda8e4f291c5d98d9316e61c9c65742e597fe31b41724acda00212f2354c3870d52506c56684870e2e28646028bed17062fdc47083b7028204a47a446a9948e326c5d98d93190a2dcc65786a9189d36c65308a6713d229ec5458a9f154e2ac41af86a9a14e05043544dab8916101a277c4ef1b3136869e582a506aa15442b48d090e1e0d9c5c84c7993c23ae253ac9e1188a346c63c9001097a1fec3fa88290f5229d46938d2295a71c0456985cf00f6252a2a7c6b50d6e1acc16987010e06173c2a7922f1821115e22b8bae89572ebc5218c9719522db463384ab156d36661b5870a9a5315a42a8877523ae152c35a8c3295df2bbc0604d23975e290c6548d0716d907a60f48c6a8ed70a843b54c6d975a0d7c5b44aef8c6a04a40928c6d07c5183665a8cb7196618345778cb49a2b34545b44d1b98c632d45d68a3f16d2328c55a84ab1921115e5218c971952319c22b8ab69a2b32d45d68dc1156934061d380c10c6a32c44f08d011e023d1c0aa8ece9a03290c51b8a35103a28fa43ac9df114224b4467899310ea271266fcc450e2e300216dc2db0e02194a63ccb5918ee31c46408c7d174231e49f38cdb85423d6263ccb5919062a7c6e08ba098db545c4be4c519dca053259dc64d064e2cec625c6b32939311653d8a19167a2f4c5f68b8317ee12ac6044c338afa1c22616c7171809300665e8c6b16e6326c55d8a47195e12ac5d94bfd8ce2130a5fdca7b14322f4c5fb8b830282021474b48b58aae1ad435988b509a653848c08c110ca12fe635a8a968c9319244a54bcf93fe2d945b68b71010a0ff48f441af835e1c2a5dfd0ab0e1522d600d86b3116a194c928870e8cab194c32a85a5083112fe38184bf0a95231e38b8a7a91771c5c5e948b99e32012c1484057a132015a45bc6b70ca20d14a7a8708916b535c32845238ad6148ca1d48a992fa030219acea3117222dc45a88bf118e22a419a88ba918300a41d6949684432304110803087eb196c1fa83270d2e1acc86c949c87eb0c9c22583f49777535c6a94b9b918200c47f88650970f2f7c2868bea97031c543898f8117a22fd45ef8c03054212641c79578968b1c4c7184a7f868a3a9416b86178d6a29fa305cee70c2e182c5fc4b3b8cb63a0c34990d9005e112a33bca1d0e2a19dc3898b808cef34943898b3b17ea) (ReplayFast.packedGroup 6 0x32f46358141093a0a8436a858f21690b1e0ec811f107203740a881af0b9a107402e82a918da1c5c59e80dd023e06bc41c82c1854222ec50c8bed18122fdc36a858f0282127485a42a9996a2eb451f8ca318c605041fe863f1e99076608f818701b906be41c83590dbe1b1c2cf8661266247b45858f530a860cc20c3cddf0021047e0ec80dd023e3d4c99886df09de54740088e19185211ac1ae855d0ad20b940c385fd0c0231fc06081af0552064414192db0a8a20ac5d28ba10ffa371a154ca9f071a36c20d7cbe111c240e20c3c64306d9047e06e86df1d4a0a5c08f80110dbe06bc0a8818704d72aec5d98a47197a302c65781fd02820a0c79d41878022231c0088297050a1c5c50c8b831812061c5fb411f8dbe167c429811f11ee17fa0ecc0dd1ea60dac059846b0dbe1b1c07c82df2941061e0fe81411e75047e2cf863f1a2903ee98b82c10e9d0376154811f01ba061c00888391f920b2463f81d9059609ac07d8b6d165227fc5a98b650c120504950959481f7163c07d82c705ae0a841688845180a1eb469142d7871e163c5d78ba5175206d43048901265e1cb441184db1b9d0b2e00880fb18fe0b240ec8667033e3b04a3881c305962ca470d89fe85970b1c16582d11486325c6548ded18910b4615085910e3e21143d2881315ee2fdc4e48a1885972ebc5d28ba9172a06d41fe8389076e3ecca0d8fba858f2e645168c6717a61dc462f41878552047c06e835910720b1c1a281871a520b52163c01101f631fc0ec82d10b220b1c5af8b2913fe2dcc5a98bfd16c90b1e2c88c6d05420b2c422860f058d0b466168cba859706d42c88745108a19c4163c7ad0e4d0aa606e82a90cce0d643da426b84d62eb2154c0dd00ba18dc06e805d06b203e432b840e854f070c6e19534823f03741ac86c70cc22c2c08f413d89b20bb208fc13d054e1b1c06e83591682047c15482c719620b2413580fb18fe313c16582cd8e2e2cf2165c2a111760e3c840858d18590b262d88be0855304f41638c6c827b0b1c16482a90d8e03741ac8b41023e0b2c09e42c7854e1b1c06e866106b21c145a0811f018218ec1d38aed0c9a160434982c712f90b2e6928b8085930a9c3ed413d854e1b1c06e866106b21c145a0811f143a030431d83a7027a19342c086930bce0b1ea85844a85530a9c30986c701ba19841ac87051682047c8928b45018218ec1d38b970b0240b428883bc854f03742cc8361041a083c15386b71b310a9e0cf809f0d8e0d645a0822700a603bc68581a598220692135cca3147e32cc5b4877117fd047e06e86c70cc20d6492540fb81f62d7c3688b6c81f71b4c36a8c9681bb09ac08f80dd0d6e0d1407d8c330c5503ee06e834504d603ec00882d9116a037407c86b70d7a30cc4d3426b81ba0a9c35b811f0d7628ac2088bbf07ae102c6dc411f81f603741a2826b0022346c622811f03b20a0c25581910a8a1082135c0dd068a03ec15386bb0d6e1af43768bbf052e18dc658826b058e0b6408f82c9055222d2164c2cb2a72007a163c2c701f60374376834505990b1e13580fb01ba1bb46588637052e0a9c35b8bbf0d7a1aec15482cb2a72007ca0642a98aae134c16d8e0f12a109ae07d80dd0dda18dc1a2830f058e195c16b40fb81ba03ec13582c91cdd0006181800084d719a435d85cb0b9e0e8c1cd8c0f25ba18f207dc0dd05520d1407d82cb04d6004443a89f90c1a0b162ab8f3484d703ec80380dd05920b14154834521aa1b1c35e86b729a21bb432e924b0e0a19142c184ea81f703741a286bb04d6004407d8875188a198c33b85cf1602200c22b40fb81ba09ac1a280fb0c1909ae35d865d116e027a07dc2a904d6004443a8b010c7a03ea135d59f1602027a0ecc01116e230245588a4481bb03740ec82218c2e3a920ecc22101ba03e40ec80df0d8e030431d89e51676004453a422181ba03e40ec8221002209aa110c6c701ba03d407c81d904420f5c1e38301018218dc832812912f908861d38aee83b3076406e84771cde156433482d114fe08842a784911a12438c203454f8442004406e84771cde0b440ec8a7f01f21aa480f422181ba11dc73782d101de19a407a959f1b7e08844af863d1236124410a8a6688ef037407780f901ea076436384770c1a3acc2a88d2923b20b44569854f1ded18360088c45023e115c38b8c010cc6517451d45b1931228d223bc65d0b32037407c86c708ee0b442d8949d24a218343b5870e8c8b191433bc11f14f5191614b86451afe31b433b8bd3167a30147088bf68cef1c5c18b8b728c8b19145e98a19167a3fbc602464585061c5c75d8c6b010a291a2d8c0dd08ee066c2cc865d0ca203bc61f897488ef03bc07c80f5013e342c9178c110c8910865d78a05173237345c143f5836a0ff40428eac85af19dc135cc4f0e2e0b620ecc12701bb037416a870105ae076417081a907ea09ac2108bf91d4910862488cff0c561084294877284d7037416a82d703b20fd40d487030e0209ac2b48a85202228ca135c0dd05aa0b5c0ec83f51b861c0467f801128ba311408f85b104d50fd66e182970c6e1e8a166c2cd0ced076606e82d50e020b5c363819b034621340ec84911636230c1fa809b081211da1fac3f50841230e1bb80931d010766381870111864b4c2b481d9150a152c2a4891f2021230e2d88dc30e02)))) (q (q (ReplayFast.packedGroup 6 0x6a431b82df064a0a8c3718a1f09620b4402380551716047a13ec00916961b1c00482a30dc60c9450f82d50e02255c0cd81a305ca0b7c02b863d12ae068c0cd832505460b54381870129461b6c4a5949704f9015e2df805685cb567c5cd42df8012528c4ab86e305460b7c60f842f0b7e019216fc009064a0a8c16a870312ae0b7c02a946885bf0b7c004832505460b544ab94a30dc60c141b482e505db529401387010dc6274c9e98709012636aa172c00912ae0b7ca51832505460b5438088fe85bf002419282a305aa1c0c4ab94a31c1e1b8c50f86c719d6066c0d1817f015a567c53b84930c7a0ed4832884719c2023216dc701132a51ec25742d980fa01e4055872285af221c38a887485a31b1c8bf42cb804a00a425842c9a66221e49e7427d8bf621d2122c5930181089e2d28bbb234d07c6242897c823f03044be91c107c6030202ec50713161402004d08d001100ce21d8e0d0392389a004c05d1ca6002408f819d0066065c6c382a506aa1b1c2b48b0b0aa223542a482450062104c58b834a801300cc02e80090aaa394c2b4870f06ce122c3258eb70b11002602e81f1023e00cc00482a506aa1b1c2b48b0b0cde089c1a583671722192c6d0400983e200cc02e82a506aa1b1c164921d0cc2052c74d8009033a09f2004c8b900110b26019805d06aa1b1c74d81f10596196c14b805d0066047c80386890ad24cc465886370592017416580330ad207c432d93310c6e0b4408f8689052e0b6416b93ca85b334940f88cb1061e0b62168c8df00650b2e02e803306aa1b1c58542c78dbe15ba13ec05d2a9222c20f8c03300ba0d5436381f10aaa458a113d09f0e1d07c60f88011023e067c0d1809700ba394c0198355054a1b1c0cd84d10d122c2c2e18663052e0b420f8c05d1ca600cc08f81a30336105a07dcdc501f6302a08fc05d04fa002207dcdc5023d01be2cc865d0dbe13d2019c05d00661e2402e806f06aa1b1c82a803280df01bc163805d054a0d5411381f1209901be02e835500661b1c82a82c70c6e01741528355044e41340be8033052e0b2c07d8177210e04ac03742cb80ba0d543638b40844f017401983550d8e415402e800900660d543638227058f017401983551cdd089e16d8177168203ea019c05d00661b7c72985cd131907c67f5805d054a0d54826817d0dbe394c3638e4b01de03d443886bf20fa47242ff40fb854a0d540f8905a806701741528355006603ec82680f904220044113866705960e9c31d80c10fb62bb463c9023058e409c52c8692859f199c38383848597067c13ec127210d09c61db9032844f03ec019805d1d4203bc1138aef01f20e9a113c66b033e19244b440fb80ba00cc07d82370022199c15282270012394c34d827d01821f6c1d38aed18f2408c163902721ea09c2163cc8d076e32a48d98cb884fb017401982a5044e18ea11bc211189619d207dc23700ba0a9401982270c6e32c4750827d00220b1c07d82cb078e00b404a814f1a010b2e0608c7920461c5c6a842c7854a089c1d3427d854a089c0048ea11cf60d9c79982951a6d08de02e80330012065c7508e5318ed00ce01980f900ba0a941aa904d058e08dc593802f02ee421c760812f02563be431d80c1078e25f211bc05d054a0d54019904d058e1b1c92082cb028727c45ab403380ba394c34d82cf00ba00248038dc303120b1c152835505ca27c40a190a1083a07c40a7819b214608741e490f506960d9c5c882df050200cc60c8b4f1516312461d83f5189900ce01982ed04fa021411b42ed956e06d45304237846e2f3c3c781b50ff2320493f8c9682870174172814300110b7e51489ff05be290a172c2e506aa002415290a10d8e07c4331906d0d2d0b961aa86c70596490216fc1b500650b3e02e8009058e0d54363801124820b2c0a1c1431e520b6a165c65b1d061a5c2478577120e2cfc38742c780ba0b1c1528355209a05f414b82cb059e18f416bc1251b5d0b2e843812b0c7a01ba163c29700ba00246e1900705ae0b1c00882cb01f7004460280fb18150b5e31e805d0012401c6e193cb061e0a5c65882d705910b6e152835503e20d4216bcd2505ae32c416cc7130e2a2874a138fde85af155c29493d309a90b1e02e86c706aa1974925863d0012401c6e18297058e0b4616482cb180a183c60542cb8e2e2aec5238c6b16e632ec1418c6485930b2450c8bd3180a2cf453d80850bc50b2638b8abb16e632ec14181b51f310b1e0049007279624ac38a871317a22fac50b8bdf14f2021428681351db103ee6048b3d01f62f4c60483fd17ed0b061cd901e855305ec2d4427d96a606d4633424b809a092a12ec63d12dd07d632d869683b318ec74141afa54e13f20c1c3fd01f5047e1428a7a81bb07e41fc919680bb423406e811f06b201747a9895906d60426333828d04fa2e2412d84490d2d017606e8cfb00ba037408f8839035e04240ec818303ea0aa20c1c05d03b2037408f8839035e042436f818303eb09740fa418397622e845d48b9903062eb2154cbb30c362eb212ec2a91bc507d606e811f035e20e402e810903b237a2084c3590dbe54cc335819f02121c8491784fd089a097202ec0dd0d8e07d402e42a98e2e0b0459e41f589423acc0fa405d83b2047c41c80dd035e01742e6841d1c3e054415482c718da32bc5b98a471936) (ReplayFast.packedGroup 6 0x845ee8b7917b62b6c67e80e10ddd0a2e136806f00ae09f40bf940884db4234aae8117211a18a413686cd092e1bbc42f87f70e2a07fa0a5c6e305560d5c1b291571d3a44ac29f814a84db1c54136417f813e347c542817e84fb013c04f426d95ba068c506426b8e2609a638a832115cd0976a13821b8e26299438a8bdf03462b9a02bc05700de086c5a586eb0e2650342438c0714ca1c543a58bdf17a22fd43fd8389010a0ff491a421b80ae01bc33186e3022e2d2c5b394710a460f2410d871506421e0c56d89ed15ae2b745258ae315b22b7c7ae83b7010a0ff480e92ab1da1091636686cb00420c7c584421baaba015c08b86290e2a008467e86ef10be1fdc0ff8bd5176e29b45ee8adb17b60edc7bb818f1efd07fe25c84bb1eba039c5038389141107f62a1865083f709b432841f1a8a61434a2a4057822e07c432e86c306b62c2c02b41f180de0d949a6806e83b310ec0198df6837b32fc919924506ee154a087c49f13aa140c087946512d60e7444e41b9a86e27020d4c2ad1041068e073869f1c921bba08fc0e7259629f207cc5cd0dbe47b4752935280df004407c806f0cba1664370920b0ca608346cc406f802236fc375809f034601bc07c408b8176022a037c95f0b3201bc31e811f0d0a3bbc21c91d8809f3c640278290834700440d18a850022068c32e86c3161615a43ba8c330d6a12fa0d1c0f900223ca4108801101f2027c7948011041a05fe0bf83770d0905fe5dd868481f3004407c895f211a01ba07cc011013e03e40bf8599023e243c32e8a6681f3004404f817f150a03e20cec6eb0e2a1c4c243851117bd065e32e959f0d86492c0cb835a80af027c9178056832f3ca410c8ce482ff00440b6c6eb1a15052e186935a823f10d434240f98d0a197407c869713e24d4a08bc6eb003d03e6830868481eb144413240ef8aa2152a06ad0d91e5101e60b388f280af3ca4342821b01664d4a00fc0090dc60c9400f8e5306aa0d948ab90872796206c8a388f5029605d407a8079255d007e8468009003e347c15186e300ae07fc06a94a301f203d4333895906b24cc47a986c70b9a20e4167906b0aea3bec01490650489035602b80091c16007c02b81ff01aa06a40048d1f252a547417086e30b9a03bc25882d1002a02d2077cd1f064a047a06ac0570012382c00483250dc60a8c363801f00ae46e438082db01aa34bc0ff895701f209a468f85cd03f6025c20e80ef03020b2ca3d887520ca1afc19a85eb02d903be004812912ad03562cf89dd0be20b2202bc009003e347c15183250dc61b1c02b94a306b2199c07c80ef01ea0b4c0cf92a5032e0c2453b8117022a03540bf8171033905fe00486e305460c9468f92a50612045408b86c702fe35d484c82a8833b3bec0bf40d583b24a5c458405780121b8c7528057003e03540d482e10012347c15183250dc61b1c0fd8327055212c408fcd9b01f2103c00a82ec81ab015c00482a3064a1b8c4ab80d50612045c08a811e82ff18ec454411f81f2002468f82a30dc61b1c0c0863b090a00a408f405780120a8c00f819d0336068c37183251a3e4a9450f8ccd0d8e0b7c53b817f037206045a581fb0596015c35f85bd21ea0ed4494833b1ccd06e600482a30dc6347c0ce92a5171505fe004832505461b1c371819d0346347c9528a1f03360b7c6cd88df02fe0b5a0cec009064a067453f80d4833b002419282a312ae1b8c089830882db074420f401fa11a07c40048e0b0d8e002415186e3003e06f40cb819d294603e407781fd0a2a43d40cf883902da3bec454416d8d8e007c0de819f0012528c37182a301f220e477d81f10b9a065c1ac81fd21ea03bc0ce80c10a2a02340dc816c83fb007c0de819f0c7d06f600482a302a2007c0f886e30d8e09742fc81bd04fa03e407780f50e8e3ca417280570cd254e46da8297090e07f45fd871704d507f6a068c070e2a1c4c5a281fd17be2f441c48fd084fb007c12e90f5051600220dec01f04ba43d400481f1037a0a8c37186c70bd61afc13e82cb06010a2e19286e3269a1c2417e935084fb0c9407c934d05fa14a409c425d80120c941518151003e1b8c1828369252a097407c81f1145e045408b86c7143e380c14b848704fa09ac145871711c109f6a13828a84bb002419286e3143e007c0f882a30d8e0b54380825d04fa0b940d484b106060054168430383e2002419282a30dc60c141b483018b9a02d2172c59700ae172213ec009064a0a8c16a870303e209742948b2084bb007c0f880090546097413e8027002a0b2c91194a484fb18fc36381f100120a8c19286e3143e007c4fc91c91d190976004832505460b54381801f0dc609740138015294a17145c584d484bb002419282a305aa1c0c00f8e0f0dc633ac31f40799b0e0efa00fc009064a46e41ac827d0bf21b1c15181f112ae03e4077870104ba0a5c31f82e500f2007400f88cb119e189445642e583e2002413e85cd037a02d213ec00905460c940f88957022628ba12ec6e30b2e382c66d41f1a11a00240f88da9001207c45a580d592ae03e437180d505fa1c2a06ac32505461b1c18380d50c9e519a0f8c27d04ba18dc00486e305460c9418480f90d8e045408b8709232a07c406042df8cba0b9212ec009064a097414b86e305460c2413e81150c7a36ba13ec00916960024a51895704fa)) (q (ReplayFast.packedGroup 6 0xe9c04642ff892e142c81c42fd876e1b449e390b285db420c477845884fb1b8c13e42e5891e1a5a170c2ab06ca482216fc093129d0b6e3718e57064d0936336824d009d0b668af90650092116a16bc17f01690b462ad8978859702cc58f42a98ab2525454380b484fb0d9447a41f183e23c5c0b38f4483e3057c0b18f2c8353131c9348219006106760f88d8a830f00bc76b4009855200220bfc65f2b1d019672f813880131bac004806481370e1c2da406583520b2c168829b02fe0194008865f0136299438987150ab206743628b37242650340ca85631806550c19f8f5281370b2c168829b0d9e05fc008806505ae1c4c38a809b17ea067413e8b37093a0d6c0c38529180616342f790810f420e1c97180df2a25067638a871317be06740d142d782fe2992168c17f15050b2e0bf8f8085170fe469e422d8922197ca8e8697008a08ec13d41c18ae20bfc35c86b31d7e1c2a0bfc0650022423416385ab02fe27920d4c61d034b16ac06040a38822028c77186b91d7d01962d586eb003e019207ac38d01e9019638a861f241e069402781a90022069c1568661031242346a081fb0356014402a8cd703820a6c2b18bdb00ca2f9a0e0cb2f00ca2cc20d4c011009e1bac55e871315ce423454281a71b920cb4163823715c6370c68190d525d506964f6959113da013c0c489f70536158c5098011055a069a07cc28b0b71013e375801f0e2a013c01080f91292366a027c02101f22844570812b17ca004418c81a914e60ab40e0822d034a013a0e0c6eb0382182a0d2ce6d17b2155c3308a1d1a8214a40fd94a115ea492407881a483f71ae40fd41a9804203e4095831900222f94375822503520b4450e8601166a2b8450889490cb62a14165899517b233f45de8a1b023d0b4601080f902562f945088ae1063208940d48011045a2874165c9490cb614a434d833901ee03c469586b5116219449248219182108b65ec81b3034506a618c801114222b845be835b1cda2f64362855724822872095c71525ea04aa027c04f16f904ae375801f004203e45088ae10c520c845ec81a9177903e6095805701f1083e1c784bc825704ac07c8715126e366a0dec5290379052e37192bb041d04ae375801f0256129c07c412b8e2a08b4165814b01f20b442c78db50042155c97a82d502564ca4411882d10521e84431911501be0b5c36689411b350b5ea5986ef092a249216ac9191b350b464a98d9a845b1c54165814b01f236d4168829d045a2f7450a8b4b071e039c4b68bf285a32dfc5008b790b1e0e3c073823e85971c5407c88d91b35052e38a864101f236d4010814b0e262124168819305ae1b8c3208849041e2d120a5c0f91b6a00841ad814b05961c4c16a819305af04ac2ea42d58dc60b520a5c0f91b6a1b8c38982d50326052c34585d482972de41c7814a85ab27b45258ae70322021454283270132339a168cae70dc6083e68f820f0e110b2e5a2865b0f69052e5658a630296280207cc6eb01f2002490740f98e2a03e2164c52f20dd03e607c8b2d00221bac00f8ad903260a6c2b18bcd0e262f4417982c681f31c5407c42ada976377a07cc0f90c3e0084156819304e21e74414812b0b710ab607c86cf0c3e0044375801f0e262b9c84682c7055a2b5a163c65b2a3a05f416340f98c3e004401086eb003e0cb455e81931f023dd432d8b2b071618ec07c8f6e85530aa49074227844e5272156c71515ba2b8c2878ef11a4d0aa6375800885231434583428b8b5604aa13ec7151fd909c61898fe884db0c447f4426b8b3e49a2122c4a30e7d086e4f7801e84234d9400f420f8cce0e12104c86f1bad07fe30c881c81c303846bb41f187a636020e0c01d0c02196c4ca87da835314440d1419784222bf449a417f8dd618ea032c50d0345013e78c804f1172005c03294a70d76053c90e414b81ce4fda095c38b0181041e86b812b09a9008608b802124de09ac010859702fe041c037926f05b2052c5c781a904120c020bfc02124de045c135802124de05fc0cb81bb8dd61c547f6850f090d065e010926f022e18a4482885f0f3206ec3898715281a065c5a241bb804201bc2cb82ab244606ec2e787011d3a476c8ab41bb80de0084373817f0556488c485836524de0a5c5c784c103762e344444197a89e2b9a0bfc02124de045c135814b804249bc8469427004249bc08b86290435043e72d86ee81c30c8ca40402180de008402bc1170dc6347c0c0832306422362010c06f0042015c04fc6e31a3e060438a89410a1e24ca010c06f1696008404f86e30c52241442e88010dd61c4c38a9337090e1c247f68c0317ea1574272409f80de008404f866300ae2d2ca3886e316ce0f245a585291b361c544248937128a2504499894d07fa09c204fc06f0dc6008408b86c32b3e027c2cc83a5073a2e1435f89cf1e52083c0cb405780de008428f810e804301bc08b805700420384846814b048a05fc3898c0714ca1c545a28b4b15ce2f446018bf5053a16440a0940928222114976417f861e0d5c5a5881a8297045c010908d01c2015c03786c30dd63b04a29875b28aa07c424b8d1f0382052c38a8b4b02fe1fd40ff417fa1720c8456c8d0324722b7a070c117004201bc02b827d02fe09aa010c26d28124234aae86c300de015c7608d1f051607040a5811704da423431487151696) (q (ReplayFast.packedGroup 6 0x1c5c65d801f163a2adc14585ad09a90576042815c85170e1c1cf8af1275232ca12dcc050e2e32ec00f8b1d156e096c52185eb05861e7c3fe876d124e057463380810cca15642488e81131e0e1c284948b076215a4654425b803e2c740c78ab6837b06f409dcc0502760c120decc05060a007c58e85eb037a32cca0e91110f3a1e444148ab7065e30142b09385197207e4a4e858b0d6616cc3858601186e49c474141bd956e007c58e829d0bd630142b0918b19721e5c79487a903f2463c825835d037904ee09d835d180a096c5d7835f037b4d345b6413b837a320412d8a430bf604ec5d741bd803e2c7433386c50aae484c5d784330d2e12446338a43211a325c1458ca9037a199c362855724262ebc00f8b1d08661a5c2488c671486423464b828b150a32a2145c141093a444c3d8881720a214d429c8cb90aba0a2a09dc0e7096617ac52f87970f3e1ea43fe9113027605046549417192e104c7f945eb8bd63012219c28d04b6276443b83bf8ada354a12dc66706ae1ed4640825b091e1a5c022827b1616319c6548a430932007c11b8b670ada2c7427e8cb90dc6008c0f183fd16da0cb408f900d1dea0e1c1dd896284b7276443b866706ae1ed464089d90d2e11fc2488c4918ce0e2484683bf0ff61f9c219808104b6082c05a45fb803e2c722fcc5b70bdf1ff435145eb80ae0c5c5b645e780ae36522f1c7d501811756319801e8b9327fc0738b58806700cc44445bd8a8e535a2dac075234116c63ca87288b3b069c69f848b891654340c98a528917543455a42c18dd60b040104345861e4be2152c71715ad0846108827d8e2e03ca108c05713620c3c97c8bc481e703cc243419b8b2e18bc36c85f7115e02cc1e18e3e81e7030436b859d15f203cc195834481e7167457c8bc309162e4c10882a50dae0304360897b188e16c484393cb273e41d40c4819f033616f495280df0c02142454486bf04fa0a0c24a80f3169a411461284bb0fee1dea2d8c59d06562be22cec59d178516a60da85808b3b4fa4060859d184a4c045a6831105361b5c3178c470b5229f451345a98da619622ced301169a122c5c980c10a564f84300862f188e06d42c08a890cd6164e1ab87b48b030c444fe82832a8d122e5e19301065e1b5c06094050c5e1ddc245454b8a962ee22bac60f050a06d4aa389fc8a970694615854b0e2a30c42b8c63327d11586141813e8aa70a1409f454f832648343c7879b104e462c35288f0827f063c09f454b8e2e30ba165c27f059514561ec800689a3219c6fd83ef07aa37da24fc515093e1af435c86c5260213442e680b5279e3d4c1b3846a8a8b37cc7b283dd1ed5145697d8329004e02ac24f80ad09461ae40df899c8a0f53d48308588847308e47944031834206640184007800e01aa281c057241d13f602b942c89ef0ac41a944f58d7e05ec06c8c3e89d713ac79484f50e161b5c38784f703ea15fc38744f7803e08e486d856929ad13d627585990e1e11ec33185cf0ad24d4a277c66321ea435c2e744eb8e1e15a496244d99f822b840c78a72897b1b6431786f2893718bca9841cb839625721bfc35716520d64196942d085a423438187010936420ca8b941b06fe0f1c2288b6500362d4c0a88141012a258c7a0449ba11a2d7c5b68b4f076e18541ac832d285a1c0480484d90c7a18ec5a984eb09363dc42778fa1097a55a425f44ef839a435c71b449ba11a2d7c5b683b706b250b419684eb0e02245420f85cf1ff2166c1c48b5910e6126a26ccb6d169e18548468b5f076e0d64196942d201218ec31e84d909d709246e18fd91f4243d40e98e3689b32d3c8468b5f06b20cb4a1687030cda49bc5b68615076e1364272d0832a2e506c22844d9a4de19b47b8900909b23e840e184bd097e55a420f44d9839a072471b8fd921ae457c34893b489a712443328696856b0ad41e144978e9e5514971446d88764fcc3db40a599f253848c080a48877117c212886080c71d4c3e384e308da3764058403380c610ec24b81c90066137c6e944979bee137c6e8443b8876077c0e9938a80c7125c26f8f1b00c637521f1c3e3199e25f2268c6d927121582242c4851fc22faa235c46b2185131e0598294897f376c34b44bd82fa376c12a44af802e259a255c279218512861ea8e2a892f00cc7b2448b944e311c5a68b930ee230e2242c289154911de42b90c284e7266c1394459a4aa1c22157c2af2159115e7d0846d1f51112e03f807d03a2277a224c9b713bd06de9e381b6877b0c841de4439a8aa5162217d453287109a61348d7c8843519c861439d899a0e74439441f8cd616740cc85ce882f1ae44e589ce882731242858c80881f2874aa94323864651fa205c5570a5233944e7839d0999101e1b28f5287eb129c1ad437fa4aa52fc1e3837f0a910efe6248c97190249fc63343bd96320c745ff432186460c845704385870a167468843b58dce375c316926f1c2a0154a7143859c4221cc436434b873e407a1a2c62f0de9015e980801f2602015c6cd88f9063a256a19dc2971c3e18fc7b64335853a36b2198c5ab0c420302192c60914850c7e52280e71905078e64080e7148507760c98191149d072e0e584f71cfa37ba0e5c1dd0396078c702431982822c52186c14122250c1e412935e85ff181c17f42fd871a0bf2182c71719750c0e285931a8603) (ReplayFast.packedGroup 6 0xc7cf80e51f4e00e41f4845c8073000c7cf80391f5215fc7d281251c0e012e0e886a8807300e479b80e51f4e1374630875d211e203439a8513096611745358ea921c6040c1dd403980b6000c7cf80e51f4e02b47d484dd02ce049470380391f4a118c3544039a3ae000c0728039248a0494703852f003a3e846a2847516aa098402580fd06aa0964064404b84c2012c064cea900e202dc2af84711f5902b612380391f4614bc0018f9f0afe04947d2846d1c0d00760018f9f01ca3e9c1e7801d0966155c26680d102263c8426f94ed100a1f1c3a98063043e21647d485eb1f450076056801d1d52438c0648f210196040e41c8e98819303947d380031f3e0f3c26f908d0a9500760728fa700063e7c1e783b3003a3e940898f2109be152c2bf8504815b0eec754801d1f4a0ecc0898f21015a15fc22b40ad87763aa40728fa700063e7c1e784df233a1f343e8880b0e6e1464535804f21ea381a00ec0e51f4e000c7cf83cf08c208bc05d86a90906381c3f8811521f6531c790400381ca3e9c001844d0aa23aa40568fa1020600747d190610a7a3e947d484571f5a02ec26d803902263cdc0f88f210402032423e8cf50fda19cc2444103841202b6001855909960dd4486401d88ba119c001844d1d5203947d38a6b0c8a1cdc26d87f31f52040c2bb8fa4800703947d380031f4200747d295691d5202b47d181251c0e191426d82538afe3ea2104cfa101ca3e9c1ee86a2815b000c7d080e51f4e435c70383dd003a3e9486b8e0706ee10d4ab48ea900063e845358735101602b4259890c815b03947d394ed0cb100760018fa101ca3e9c1ea801d0fe21ccc0568fa304123aa4535845c841310f41dd401d80063e8400e820901ca3e9c1ea8461024a381c05f848308462432104c0e51f4e0f5423083771f4602b43f886a3020702fc1d68531090502b60728fa707aa43ec337821e803b3e840728fa707aa118400e8377048a3e8c8fb8ea90176109c12984831c0e1fc405690fb0c2500762598fa1003a02b470380e51f4e0f5432b40ad9f4203947d383d50c3e152a00ec4b31f4203947d383d508c2135c289880510121f1c3f8821f1f463b1c2b2847b29ae4d542118ea90176120a001c45d020603940018fa5100e4acc05684c5003a1244a978222803b040c05684c520d2201c372847500a6448c24991d90c5a082400e8faa8007000c754810306ea014c07282530846109c7d1807f08f230448379067015a46041e1893114a9094e0728fa707de29ac39b87f3016e120c0e8c4651f59000e0728fa721c60eecab4843d08463e947d1845f024a381c05f83ef075a1fc43f787330fb254140358f510006440c12181d10801040e1ba80e51f4e030c06580cd1e423cdc0af82531d5219dc081875d0fe61a8c1d6d5691f4a0eec0728fa7017e0fbc306425386ea032c79080cd1e6e057c06880cf018603947d38d450cee040c8478735024a381c53583ef07e609467d28fab025b11d443540e59a8a0944072812d1f3e014c2648375015a440448680cf0ab219a417695a70b2e37fa096c14904a204b470386a908c6117c7d4953f1f45039607281498b0e3e92072c3bb0ab2438c128847f01ca146c26487de81cb11fc1dd855921c609440968e0701ca3e7c8b086a908c654fc7d440e584a60eec211804b04a20dd405683ad0056030c06580cd1e423cdc0a480e51bcd094e1dd855921c635141294251825a381c7d085871f4a23ec23080bf0d523e7c26486bb084614e424185d30fe21ccc2018a6b2a0a3aa47a890e3089e15642e2825122fa18ea35dc6a91f3e02fc8fb890d1d520ddc5358fa30e6e109c9c846a9845e558c89a88608d47435c703460d884610f430640879f1a021c7c8469f9f4a381c1f788fb09e63e9a345ca6b016e46c2344cbe70c122f92169c2d31c0d14c62138ea888fb1f1c3a983b9001e040a22ec1251c0d11268f888588807381c39982d394d63aa46d79103039d08be211842b07763aa2111c63f1c3e3eaa0a4c15f06ea275c1e383c528ca25dc7d184d7016611747d488590a621d543b087d90292100c1978223261d03960658f2102be034406783751a8a21ac844886908ba11f41e38fa31f52135c2988cc0815b02b4029910106ea0ea43348d9d2082303c4fc811701ca0b4c87187032b4e18bc31680fb052e3e42056c05306ea0ea4880802700fa0094056801d2b3e4d5c7c68d9d07863eac31780e51ca608bc00884488cef135c26e83c308fa3ea233ad5630e6e1fcc39a880b0a2610ec26b860a8caf195c337c4df0cb3044c7904657aade260a326c45322c243fa325d57d0a2d19161ee86448c930f7426f8645a29629aa321c0bb132e0222312c11d1e4100f6215803c8c3f137c08a8f208c2f06941c9461389ae087a306cfa308be120a305d0831f4504860908f208bf7238c7c645eb848e3cda2d6c56520c1158636b8d988a73118405f84830fe243ec3998d0c8a6b343c38244d59886222a219c8e91bb9104e0d382971ed90c1638b8c9a851706f43388d9284b72cfc38541e3937a2c8a0dec01118122dc41af8bb081bb297c3cb90b90f52481406e89c682bb12640738b50827704ec0de8baf13b2007c58e815d01be1a6c0f1415d803e2c7455b818f003e096c6408b1d156e290c2f582c30f3a1e7c414876d02ba319c2948557180a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c06c850109523352065cfa700063e840748f9f019e3e941ea80ca81d33e847d381191e42000c76f83cf01a6094c06540d3a996424452b40cb9f423e9c0018edf1f4a001405d81551e6e0464005cf2109be11840018edf1a8a032c7d4854703de091c2bc815104c200b400594d70ef205948b483411f39032e2308167019502260018edf1f4e351403d84351f3e12dc1be84792126420c1fc80891f52159c08c80c39c0e02dc00740898a5e000c76f84f90a8e3c8479b815f0ec501ee1be84792126275c8418efd20de124c704859f135a505c2b285510d7e0d2427f405fa11a420a01ed15f1d51003e7d38fa300063b7c7038035001e3e942318eb50d063eb2007cfa700063b7c703800f086a544c2488f9f07d212dc7ad400f88e6381c001803d20c248cc007816a807b3e9c0018edf006a3e7c1f484b700d61cbc39a87c71016295c2898fa109ae24f2007c377001e4e9c4f983a70b7e073a01dd14b00d5003e00786910395003e00180550b8a00ec248800f074e33e48c089cf0b0e133a01dc5c50b0e1bdc111400f8886155c1d3400581a600146d780051f22034c703800f011201540018edf007a031c79b80c51e42171401d884b044a08a42fd403b9c0e015403d8fa51a8a23ec1f7869f06ea330c7d383c724ae1304085400581a6000c76f803d018a3c84007810500be089400288fb0d3e0dd48f183c2800b034c02f82251c0e003c044805500063b7c01e80c71e6e001406181051f4a02ec01d868b14d6108c21387331f460ddc60885bd02ee3ea47c68463239a3eb47ce81690b690226069810501d2017e70380031dbe00f40628f211f4a212c1f7811d1f4d00f600781051f4a000c76f803b007a3e9c02f83770112034c703868b14d6212c211873121ca03ac259919901d3089404081cb18de075a069d0d7001d02261ea80791f41017e01e800f00063b7c01d8fa51f4e3e8c21386a307de1a2a01ec00f1f4a02ec0018edf007604cc703803d1f46109c93c868b0e7a23ec3a88757232603ac7d484b30226007201ec1331c0e003c7d280bb0006020408190831f42145439787530afa3ea40588624801f3e947cf885b1c0e003c1f080fc801f3e947cf88990e7a1d4442d8e0700063b7c01d81151f4e003c25984b5007a03a402f8fa10112007202fc8990e7a1f0c87d8739085601c402f812d06de2b1c06983930e321b440c68603053e441201ec0031dbe0314090400f91321cf43a880bb007600f400780ea822b226439e8751017612dc8b9800f007904167d280bb00063b7c01d81151f4e05847cf83e1096e226401e873d001e04120b0c1151f4e19f47d280031dbe00ec0b08fa3084e117c32183ef0d4505860b08375022a3e9c33e8fa500063b7c01d807903a23ea423186431d6a108c703906f009239620e8c16100f20dd4351816380fe000c76f803b14d61a2c211906f0b7a14bc0438f3682c304547d3867d1f4a02ec0018edf007602047d083d508c2190c21184271f4601fc1bb81610a7a16f42a194f525263cdc267852f02c6381c043851482c70ddc20a84eb1a3905867d28fa108c23e9c1ea867d1f523ad42448e070fda018c0a3c1191e4104560998114825b118409640898176000c76f803b09da13cc7d48f21022603143aa873b21ca226404480eb1f3e108c2598049230904b621583cd0c85045633e8fa50176000c76f803b1c0e216c7cf811514d61a2c39b84270fe63e8c08190831f42118424441159f4a381c42d8f9f0cfa02ec47d80791f46403c93c84272801044e0018edf09ae13cca2b8f208207135c0018edf020601e4a9f84f31f523c840b3946f211e1cd453580c8820705240818e070a3e044a081c4d706ee3e8408180bb00063b7c01d806b0e6e1fcc230872f0f8e0ee400786251306423c23080031dbe2164ab380b11e6e3e747d481ef0b7a09e42118fad229a3e42089d23f1d5202ec08183771f421184099811909ae3e847908505278211ec0f78261001638bc0b28f371f3a151c2788b3f1b71040e23f8fa107aa23ec07ec1331f4d01e603c80fd0d4501e67d4807921ae040a03cc37708f2424c4eb908300063514089906f1dfa382429785410b3e13d403c8fa502d649bc97083a680f3135c0018edf08fe118c08a80791e41045600184f30d3e489c02483a88227420c26b8479086a10f47d28ea90176118c0898f2121ae1a7a089c07100063b7c062816721de09845aa41039c0e420c26b80031dbe00d479b8103084610d421e8fa50d3e3aa405d8f2102aa11240444103a106505c83740fda10654fc7d383ef0b5a3e92072c4f92105021e0018edf02aa031c39787310ebe1cec043814681c73e94068c5871f4d021e0018edf02aa058c0b08fa91f3a11ec59f8af3010d033e1bb80491dc10336297906081970314071401d803a02b61ba941b0b9a0f0a00ec01d1f3e3e9405680c98266381a056c0390c15012e799804e8073558c89a843a803b000c00e8139003a3c847cf8fa51f4e0f840018edf096e420c60d8fa309ba10947d48c0d0af2193200ec1191f3e3e947d383e100063b7c25b86751c0d000e32c801d1f4203947d38d45007200b406780d1019a3cdc056812500063e9409682d30e5e1d4c33b885880070494703800300963e7a056c0d1019e00b400e8fa100063e7c0728fa71a8a0f841f382508073) (ReplayFast.packedGroup 6 0x16e02d855506ae19947eb854880b7028c0b88022809b11fc4bf404b81263bb2021cc430d2d010651b83b7145100f6375803c801f0c74007403d8012365201dd075003e50b201ad4b11c8500b64d794df1c7e01548c2401d87d20fbc7b190691ed1005e00b8713002e287400b940d002e2a0c27e8017003a1a1c38a885f120a42340dd8b86803b248400bc0fb034e122c19d400f80ae0c5c524400b838a1b7c9a54005801e447c1434003801e381c00b8f9f00060fa41f280e2800700b47d4801d002e3e7c0078e070016000c089908f0e6a558c0a44003803a005c7cf800f001600147d180031dbe3e9c91484b7027213ec01a84291d52108c97b8c271e6604aa01ac01d0006005c76f8f9f1f4e12dc0078139021a00147d1802d1f5211a41b88e07006a0e443df87bd07fe1014297814f1e6d00b600e800f0016000c27c84ed0271007600e802d1f4a005c7cf800f1c0e0fa4068401d805a3e94005801d0786006c0018edf001e381c6a2803b1c4629ac05e8ea91f22470c049830b05a500ee0028fa30076005c7cf837100063b7c0078e07006a1cc43e086168077002c00e83c30036005c7cf80051f46108c2148086805b00147d180171f3e0dc40078e07017e0f9421281a52731007600b8f9f001e381c00580051f4611d401c8fa4802f4234056800a801f435c0018edf1f3e00147d1800f1f4a10940998fa7096e0f8400b8c0d22be114a00bc133000636da007c13321ae051c7d38f9f21ea3d4401e80031dbe031402d80051f460dc40208077002e1c6c3aa800e802f00147d183710852000c76f84b7008200741ca80c5031a03b400b874c803b000c76f87bf002f1d4c007d4cb04a5002e007800b1f4200147d180031dbe005c7d281191c0e23ec01a80bf0075005e007800b000a3e8c7d0837300063b7c08c8e07023a00d47d3864507ba3aa410f80a12ad21f343e08f9f1016530425b84230096145a007cfa1001e3e9c26d8fa9001600147d184670afe3e941ea8017000a3e8c0018edf006a02fc01c806b1f3e1cdc3f984830846109c016400f823a002e7d08f21001e002c26f80fc8017003c7908fa100163ea40018edf02663e9c06990d71f3d002e7d080051f463c84005801d043e15fc2be8fa507aa3e9a00ec0031dbe03140028fa306e6119c6a287c90f9a1f64847840101622164ab386411f523cdc7ce930f05c60d1c38381ae801f3c847d080051f46000c76f8e07006a003c00e8043043d00767038fa111f60f74068400f9e423e8427184df1f5215f47d3400b80063b7c79080c5000a3e8c7d084670846003c7d2801d1f3e10a475491e52622002c12940438f9a1f448478737013a51ba00ecf21001e3e947d0801d1d521a8c0028fa30b0e19247d3401d801e55a47d2400f884600147d18427084a3aa48fb8f9e800f4cc41e44005800a161c7d28043003a0014312800500be001c7cf804d1c0e558c39787530162003a02fc0031dbe0314312404d82660012021c0071f3e0014021872f2ac60322021c4d7000e3e7c00287c70ea62b1c7d084ed02263ea200ed0831f41002e05884e30eba1f448ce4007800a000cac28ea90206420c7d0800b1f4a02ec0998e0711f6001c397811d1e42018c007c57d1f51002e2c38005809a0014754800f0086002c7d48fa700063b7c04a8437087a544c7d28f9f07c212dc02f851309ae007202fc0031dbe20143a994cb028d01360028ea9001e010c0058fa91f4e000c76f8fa109b602542118437087a3e947cf8ac72ada5302007c00b1f5200147548fa707f2381c0078079017a3e947c8843700be092c7d083dd09b6000c76f9569009e3e7c25b864b14ad002e0018edf000a3aa47d3807b084610dc21e8fa51f3e002c70395630e621f04a608fa101ca04e2005c07b000a3aa421e8f9f086e3e942118fa700063b7c0058fa129821efc3e394c7028d002e03d80051d52002c048806c8017000c76f80051d5201ec21e8f9f086e3e94211800b1e6e031c04980031dbe3e9c25b804107c2010c0268e071ea2558c39887c121ca0e5c0c9898680f70014754809900063b7c03d8f9f0082002c79b80c700e6001475482250112006c021804d2526381c7a8864100b207bc130820d1f1a05bc10287850e3a0dbc02f8fa081130014043c0951d5101ee002802da3ee3aa200bc1191c0d002e0028ea900fe000c0058fa908f6151c05a824702a200ac00b802d01b24f2c04a809309e24824220820b06ae09e43d78b428017001475483f900163e9403c855d23ca10fc2c440799c0e02fc007400b800a3aa41fc8d4508e610dc0058fa923ca025404c8e07001e006c05e841b1f221984127906c801710dc2a385bd040600b400d85a521aa529c04b40059f4e01fc0018edf00f6381c05b80791f420f74535800b1e6e05542228087000a03347cf400b80f60fe40618fa90afe0fe403d80c31f52381c7d380791f420f7405b8fa52986002a03cc3f900f6030c7d48e071f4e000c03c8f37298604e203cc37d016e000c76f8155088a058c03c8f9e80f73e9c0018edf1a8a032c1be90d71f3e12dc06d905f20c601ec044811909ae3c840678f3712c245e442c40cfa136167c60980cf24d2085c86a40db8196000c76f8d45000a055479b811906fa11e48419093019e091c2b3814e819f0df423c909313ae420c03f802b002e)) (q (ReplayFast.packedGroup 6 0x7240e68889094207620b8c31915a905be894825e82d705d4173416986ba04520b1c193071e0afc3ce879f105217e20b0c59f20de1942023c25f008e22ca012c02529c1057e2ec893f07d20f747d8415d878e0f240178b2482ab0a14497414995e61c2a0a3c90510be1e6416181458e260342099c09f0021012e0b9855b048a00041cf866901ee4914025412d816a1c2c13c8696825703cc14292d6825315cc2eb4121a18609e42b041198f0618a496d4025805600941cc84ae822b0a6c79541138b1a09c40c9860925cd04363048283032210ca085c2a70005041e2d582b70326069c7c2410581ce064c161823f0bde1e7a081c50b05f903f62cc8d10801b00341bd40ef8d5e223a076c0570be503ae02b89ea807b015c01e40e9862615d2072c67d081d038e5a28c6c81bb001451040db80ae25ca06cc0571da903562cb849a81a71d941c240d195062c8a067c1b11075033609b8106814f107c05340cb8c3a40f2064c0e70932050451192c70f01031e00980c0805b18bc0cd8e2121b619aca47802c818b550ca5d820d0ac1030e36b8e56817f0fdc6fa40bb831e2ce48c540b783260a0c343823481630e2c310819327ea09c2056c193060d028e18981b50005001667d8004814314a4671409d99ba363c011c3d31b09001600282210aa215a475286b50a922a5c011858918260d9c3874023825200165a58777000a527c00f8a850ad2154475286b50a922a5c011836b0166008c3dc8c50800b15a4002870e812f007c196408d80122872002c0971d4a1ad454b9253013a09fc1b3908d1d4a1ad454b92570aa215a42a494bf0d66215400f8097262605340468131002e0d84008813b018218d40028711085e10e40ff9564811b007c0468587065a04e2046c0c10c6a12bc046409da11a15442b48ea50d6a1524a5f885525a602d41548c53152614a409980c10c6a0c0204bc5690aa2225c2b4855110aa4234752870f297e1ad454b9257013a007c00984fd065a0a4c04b409d8266162460983672a1e053204bc5890266121c31e8336812b0b0c3a480571651024e4898c908123488401040879b8e3a2c693407b8ab21f3a03cc6d502b9019e14d830280cb234c4414063a8ee172a01dc01f09f900d62e48ac88027198c3618013010e171401a855922863a0201ac01321ea15c40318663006a1c0c2a885850b0615e434b8595003e1c2438786b70dc60cb49388351209a019201ac0350b0e019c18780570075019e01a80870d2215fc247801321ea18b42b880630cc6019c03c870f06ca43741b3832d0022112c05a40678d86198c01a806720da15c400f835a80cf00d4361912b00ce004c0cf806314b23c0c48f807a80cf1b0c8958013033e021c01a857f0b0e43d42e2862d0ae20624031908d2a2e1c2438788970dc60d74196801104e6019a01ac6630d2e004c8ec8249237a1c3c009806323b209248de85710ad2007c01a870a810f198c043857f0d25021e3318693010e1c3c0098695049246f2043c6630d8641b201ac6b70b2a09248de91fd1a620d6a009c663006a18cc0094035803e024493780630cc6021c2b584fd24aa024c385934d0d66004425f832d09de04ec01a80028127024433180870aba15ac2b486970ada15e436191bd06ba2bcc89582070042228447c89c5136a0cd449640878e12018c3dc8021012249bc33186b30dc61b842e784bf2836435c27e832d000649bc09d8035810e00d2048d26f0cc615fc38486b30dc6172c2e78691065a435c3878857039501ee2c2857f091e12442a684ad01dd018e331806309221a5c36180630ab245a424885991dde018c2cc8491121e0a3a031c0630b322b947948685167e13aa033ca29172a2bec8878c3a80c71a1403d85990cc651e40318f2900ce173c1bb83a90f6a08ec14740679e5208e4893406380ce01ec3428a8500c608dc4f84067803201ec34285990cc651e436180d51e5208ec03383bf00c502260a080dc80f717546df819f0d0a46f427540638b32198c20c9353028a08e42e740438cca010c031855500f2070486d8b6b00f613c4011407b8cca155403c81c10ad21532031c1c10aaa199402d91d900f2018c1a08569004629042a440638aaa199402d86c3094e004493780790a9a018c27e832d027601ec04486b90d66166ca689465010e000a044d26f0aaa1994008854d00c604ec19684fd0b9e0e6c1d19465010e000c82481c510ae02ac27b4087839a39da03dc05b24de129c2aa8665002201e42a6806302760cb427e857f081a1a4ca3284bf00f6173c86b803480f716ec01a915f2769018e33286330e82174435c91fb19b20cf202dc6650aaa018c177805b00f215a4011406b93ea291451f954113fd016e02d86650aaa01aa02dc05b18863bac02d8c4300c60bbc2aa866500f2010c68f93df05ee1b5c27e832d0fb600442458f7480d7005496488c080c7018c035840900f60bdc9ef407b80fa02d203cc6c726dd01ae332804300c61044035821300fa1994621869280d7087434a40638aaa010c332891080bf122c38a84d880b7010c2aa86650fa5010e332855506ae47640b887050fc6011402d82570416010a02dc05b0cca15541ab870523b205c43f1805f0416090c26a405f808a1ac41ab86651bca1a5c2468b1680b7016c1ab86650aaa151c204870506ae1ac49ad8b3f06a1) (q (ReplayFast.packedGroup 6 0x4cc40808104803b003c05d804728f630544f881ef0c4202dc36b801d005e01b49cf402f982a1b5c017806d8d1a04b2017c6f3029a041a00ec00f008e27c40f78621016e007414080bb04360c6c06b83c5025200bc00d8421017e0c3c036868f066614747be82ab071a04fa036c6f100da3d5c0678dfc817f41d42768854816f003c140804703de086c4738b1115be3054303924d105a1dfc4f890451582015c68f8ce9065219e418d80be803b003c02380bb0dae14249f0868d0d2251ec4f8812c801f011c0f7821b0b56057c05b8607001e2b7c52780ed1582015c0d381dd04ea20b4141877f1eda07dc732801d2a0503b610d804703ba011c10d800f149e2b7c0f780b70c0e2afa007d08d0222086c02381dd016e07bc303800f249a20b43d085ab034e057c18d80ed061e4d0c599814716b503b60f7815f0636044423b821b008e07742d581a7016e1b5c0ad92fb076e3dc408180ec828f0a0c1db8f6482234e340a386f125f1003e0a380b7008e07bc36b800f271a1bc497d92b31536040c550400f828e011c10d8a71001e07742d581a7016e16340f7860702be11dc52d80ad01461b4c08881b510621bc42f283dd1ead051e05d868f03de02dc303815f008e086c0ee8147105a1e840b48a7113fa264459941698436011c0ee939f061e07bc05b860702be02ec3478147105a1e842d581a71eda0aec14c81291f0a0edc2928283154104a636b86c102520c6a05bc15f043602dc588415f817618c40af40b782d2011c0f7821b0b562fc45558195034e0c7405b828300d23db47b086f11cca00742a241698c4207ba0afc6d70de602ec998857b0d3105367c4813707b238020a3d2db194a377455640478176011c090c20710a9011e84680cd01761b5c5b38667043616ac36081210a5a44ac1ab90b70aae1f8c18d85e310ee011a090c0bb019a199c98081210d2d041636b93310c6217f2023d15f008d03362bf885480631c5c01840b9817202ec0e18030817300c429684bd063602e40cf8031260207cc0f7852d0dae4bdc9809405097a11dc38b8bf1036a0edc7df850b17ae155c066815f0b8a076205cc4c701721b5c0a44031a6022fd40188c750a5a041208ac6150b51041610d8b13038a2d8c05d8ca10dae12f465386d3036a28e407381690e1500c65b180bb194226fc10d8b130d8207bc97d852b061e2fd49d284bd0c02329c23b86d3036a1604557866b25ea322c18d83b70aae484c5d3835f022a3ebc06f927115a20b144e990d703b2129401840bb829a051c10d8b13038a07bc05d8c75071a1b5ca028601020a28e20e2c05706222d8a0a6c717028f2fd405d814704362b7a0a3c1ef0c32051c0c9838d0b7220b43d0827126022cca05dc5ab03de07c430c814d01761b7429593e10c720ab438b8b332a822fca05dc14d03de07c430c85ab04364bec36e852b061e0a5c0e281dd034e3dac38b8b3314e20a6c9a180bb0f3a0fa45b7414d83e2086c0a641f38e2e2cca0f8c52b25ea086c58993e10c0216ac36b81ef0dba2d8c31c80b12a823174655826b0cbe05f42b741ef9ebe075a09fca9b18e604fc5ce41d7818e03ca0e8c71515bd073e1568010832f0d5c0cb41c986ba039c08a41c5850a0a2453841c38e2e2fba0cfc71717c5053638b8ade822306d430a80ad032607ca085c3590656042a059d54d1a09025600586df0dae04ec30783130dc61acc35b821b065a028c42b817d1bca0d8431e8ff705164062005c6df0dae04ec37186e10d921acc35586b70d6a086ca188b73193606d414d832d0146215c0be800b038637941b080b3005600bc6c98bb3197a053408883cb05d23cf47e685911e4e3fd43d284e1252100d651880350129056e6448b5b01462c120acc21b068a13f20a3c71717ad048e10d84b3015e099424c87f50ffe1ff485c87a12376157409180d104d2051c846870919361b8c4278b72828f086c06886a503c60af2091c0af04ca1fec3f39323090d02be9418bf680ef1824782407595fe27d40428a5280e7004c314814680e301c438a807100e61c4c4aa407380e601d410d88d7015e048c03b821b11ae004c0c98946824701c40048013128d02be0388057062a23f203bcde1094e245a038c21b015e235c09188fd00ee22ac038807513fa063c8b340af80ee02bc0ac821b114505660578077033e1c5c4648013117a4c0429688a7216e14ec13686090f3a20a478240af80e201d41418233015e1e4c3b689b882474c040cf40af833e02bc980887e815f01dc43d8885043621f4188829b00e201d4141818f024501de0cf86d704360014360807300ee01c4057815b0aae484c384855d02b2206429b889311ca248c90388c482b3086c057815b033e1b042ab921300e61dbc3d981c502b2231462a930111a10566039807102b222020adc19f00e601dc0ad87690ece1e6c85c81c925e214da0e4c19f04360014449894311ca266407389db260224220adc21b000a01cc03881cf0392224c472815b1331073e0398071110a235c0ad89388393086c0cf807300ee4c044dc887d111a21fc90288130f3609b444a80130e2e226a0e2c8d7118a245a0d8d1570a7e3a720cfc19f113e01cc038880f00e601dc90289a325ea50ac4d941af86ce02d20d2c0050c8d067e00289c28337086c28141919b6a015c37786a10d3a4b9a0c6c4d10b62) (ReplayFast.packedGroup 6 0xacc118401d810e2bea005c0350016058c10d86d70dc61b7c35986ab1682007409d806b1632024ca4e84d30476294c574814709fa0432049c6d70dbe04ec10d806b16321b8458680d103fe2bea035c6d70026086c9fd401d806a1b5c10d801d00d6217c01a81630dc61b8436b86c904362a0c4f286010076002414886ee80d71aac0058b410cbe00d40b180050dc61acc10d87ab102201ac541949d0ca20fe400481f904362b845618b0f209646ec567855d067e1c3a035c21b0dae00d400e40678e2609a201ac21b0dae1b84371800502c600d403380130081019e01a8163000a1b8c370800901b2019c286871517de2cd40a28a1080cf0024ac14063800a2f2c5f78b351ffa1e7c3fe87d70181010653287130e2a509c7c080e704d24b345fa40358dae001400580670cba004c3708c7f0dbe04ec0b186e30d66086c4af88f70c7a29446df8063070e3ca40c491272b42056401a879f0ffa2b3425c80e70b9203fc020878680cf1b5c36f806b00ce033c4f240678dae001437086df001601ac32d86b30ca252fc371949d2092024c63f813b02c6030463c83a7076e3ec485390250bb61fd454e8067010e2d4a035c0930dae1b7c09d81630dc61b84060907119620edc0358c79074e429c81187fb02ba20a48188fb9272e176c033406b8dae086c00b86d70dc2058c36f813b018241c465880930ab2002c32f84e500d61aac5a083b7043610b40738f09025e0284419900920460e3406d40938dae1b840028c7f0dbe04ec371809316bd01ae285930880cf2da40338c9080171b5c37180110dbe04ec00586e102c6086c0358b0d16321e0c17f8afa80d7025436b86e30022001436f813b0016057c3708c7f02c6086c54e879709fa29f451f832500d5025636b86e30022002c37086df0276058c1b68b5f16d20bfc5a7400b80261b5c36f813b012a32f42c886d700260014370821b01a21b7c09d8c7f0dc62dcc54e8797001627f455d400b84361b5c009800b01a1025636b821b02d2067c04a95931cde1b5c370800518fe1b7c09d86e3043606445b28a61085a0d5c2e484fd0f762ca20c8c5910d92064204ac0130dc61b5c10d836d0f06025455c419f8dae501c36b80050dc231fc36f813b04361b8c364819f15922c540c18afe833f1644166819185362144418874e82d31b5c10d95930dae1b8c16686d70dbe03a409d416382c6004ca0486d702c6004c9f64163800a086c36b86e30dbe1b8409f813b18fe2c0c5ac891318f9057e2c685911969056e10a88b082ab155c29485072491020e0418759049a1f920a6c013004218f20a4c3830e11051e0da8ac881632f9c0a3814d191e086c58481551356056c2a5930116ba02c4aa08c591926124436b8b67029207d20adc14d191e18842a541559c8a04ea0a6cbe70026051e38b8c94828b039c966413f8e2a042e0569575260204fc5ed810b015a2f7c5db8145178e12040888be1027e2f6c5978477036a051c42a856d0925051e846811117c204fc5ed8bb717aa0c6c4b24145815a2f7c09f8bdb165e0514536821b01d22b6a0a2ca0b0cd204445f086c1027e2f6c5db8b2f08ee00148298559106e06d45eb835709ca2f545bc8151076e050479c413f827e04445f0413f815a2f7c5db845517b218640ac8b2f04362b6c14d813f14da4dac2a780b117ba07e41358bc6827f115410d8bd9055a2f7456d80ad17be2edc30c9541165d0446056940882172f640ac8b2f015a2f7c10d8adb053652f2056c01317b202b40c9821b15b502b60568be102162cbc076885f104a004c5ec8111296a2f6a085c0ad17c2004c5ec82dd001102b65db801317b2044409f815926022f6c59781b5021602b456d413f80262f64536821b15b604fc5f0811117b6377441687a113fa4c04597413f8dd6007c5ec811117b618143758a6d15b610bc34389a910be03b2088cf23003e3c8c5f0893b022229b47a99331059e0da40e741119e462f840098bd9176e18742178adb0d0e217c17980ed058e0042056c6d3015a1e94974811082531664a5387af0ac104460ac90c4820f2d9caa880b48123018c8934043808601967898a828043101c0488105056e03b442f879900ae0194010818922220b0c3898013140501960488065031249bca13809100ca0624937810703161c4c4cf41078cd2165c03281890b9e0e8c1c3926f05820414076885f0fee36d402b81a30b2e1b0c25c90a5092a224461a40658122041402b80ed10be1e6488882b7058601943898c291405024608282b70b2e024408383b501da217c3cc818900ae043e8888b44820f041402b80ed10be1e642cb80910312444495a86c30dce066420b91c50d7d0416009810384362a0a080c1a1139a0082076c0ed0e2a36d402b80130202086c68f809f0dde043c3668f53266225045f28add059e040c53741018dd22d9c179852281db129c07687150e2636d402b821b0dc624140028a8317ea040497a940901922992081c195032104060dd942681db1c5416a40d78d8606e2038c07119e102a603880a8819f18ec05fc0130c7902de2b6825a80db0e3c0c9815902c61a9435385b71d16083a023c417073a133a017c18f02a900760098144801f16ac10d80bb008e003c0d3802f03ba0072017c6d70d824cc47a98631216e27ec13c802f2a6e0bc49d284e90c9e06fa017d0b70c62)))) (q (q (ReplayFast.packedGroup 6 0x51ba01cc6c30d82387a01bc05500361b0c37e86c50df21b1c0d3818723de0ebc223816e80471b0c36086c50d8e0ef4217838f01c1006e0118003211a1b0c36086c7006e18ec3ed8cdd1b4e435c8328d850032006c04783c71a9e363c2ef83cf0276368c28181371ae500de01b80230d861ab435586c10d8a1b1c31f8045034e00e42ff8095211a419400d89f1078500e636180370d8218fc0228090806f008c36186ad0d561b0436385f713ce018466e8e1f0c5201140d3848b1989008e01b908d0d5a1aac01180c12a2e11d401c8493008a02442fb40398d8600dc846802301821b0484188071502387c04380c68047423401b90830df61be4011809f05d9008e035803f211a00dc84180230d861b0436283a70072387c02286268073365c6cf80391b0901ae01f908d006e420c36186c10d8a108c1d3806b008a387c6cb8d9f084a3612035c6c50d821b0c21183a70d8e069c035808107b6013c245403fa11a00dc84186fb0d861b0436286f90d8e18fc31d8045149a069c01f82ed074e022c01683da8117008c001908d0d861b043628a8d15322a4454a80cb151d00de01180030d861b0436286c701ea03fc6c493d507e20e9c6c784230c7e19f402281a71b2234d40358465006e022a07fc0f500061b0c36086c50d8e0f641ef8d9f0c7e01140d3802d1a7103d600180c101ea363c1ee85871b4503d606086c30d82279c3ed40238d861b1c11281a7004503ce1f983e91b09036e6c083eb1b45027604e80db123a334a06dc3d107be334204fce1708a1008e06d86c30d821b1401180f321ae457c04f80f519d903ce11280db004601ac36186c10d8a1b1c04ac02d198901ae0358003211a1bec36186c50df200fc67983d907ca33bc67682ed074d00fe36186c10c7600fc69c80950be207346a540958d5a1aac2ff809184ee0a3a01fc00307b2024401f93d48123423437d86f92106385c228809880d7000c0488d9f19ee457cac68cdd1c2e01aa048c0030d861b0436386290916339c69c915f27f9008e06d82250006423436186c10d8e030401180910c52279c245880705d60252048c22501820242011c0c10006423436186c12a2e1f6c6c78cf722be44340118cdc81b708940a180da81231b1400e809081b70204001908d0df61b0c36286f901b60e9c17680f3021a0f7c86b80fe821b1bec84686f901021b0c36280db074e0bb4079800321ae03fc1ec810d045634fc0608d38821b35740608d5881ff33241158cc481b70204001908d0df61be406d810d05da03cc1e880fe821b1b0c36086c5020b007463c40ff81b6020437d86f901fe116c082822b01823572082c0c11a7d03fe36186c10d8a03d60278c7881e734d41158d5681b734cc1158d54819f014411e40c78d560244022954f0529030636186c12af5027e37d86f905b1025666283eb1a65024636186c10d8e1672043c6c5003901fe36086c709f901ae1f28d84805b007424540038436000c01680c100263e3c079402d810e01fc03580c129be18bc292802c800701ac060801301e61c5c0028f5f04362b5c0018bb5010e2cac074818314d204a45e040478aae011a043d30100d5000e03580c1002603cc38b83fb00d60304009855901e61c5c0028f5f0dae086c56b82110ba61b0416e80e9036a11dca028a6900061bc43e78a0716ea05cc064810a80ff075c10d82a500d601fc36b80c10cba2f043348bb50e021bfc0f58a69234603cc0d280051ebe0ff414b812b280a063c2e18f6680ff1bfc380806b0182468c13e407d819e1a4a035c0c7090d019e32e85990dd605b431e8090808301f403f91ac803b04fc00e8013008203b442f8db5033601ac10d80670e2a28444f1868713d9019e8468715003a010400980ed10be1fdc6da819b000a086c04f81a315c22b7c07a80c0803b01046da819b0436097402080ed10be36d40cd801d043601ac290835b1cde0192031d08d13ca0b1c0674041808200240cd821b000a1c540888b3515c228445f7908d01ce06cc96640418336086c00286eb0026121c389871515063e04532940917ea039c28892cc803b086c375801d00ae0024190801300cd007610d8041003a0104035800b00c6001410d804f031203b442f8105104a1c2c1b492951506089c38a808680c7002c72b40418016025472b821b000a423409f806300260102031c009009e062438a806281b300247da40a1804e0054acf81ac812b4234027806b000a086c04a8013034d025610d80951b6a010637580412811025604a885f284e241204ac04f03121e640874093a222038a035c09500d6024c3c58d9a8127086c035809505c2024c076885f0f32015c0278189021e2a0a04ac09300d603b442f87991b6a015c375821b28122a0c53281a314be04cc29080e28127086c009809325ba1d64027409380d6347c0058180810f0464570406b800a002c008806b0e162d9c3848207167e305a035c009143a086c00882ad0026257c375832d0e261c545418f810146300a00ec0090e2a2a0c0098ae08017007401a821b0016004c541400b803a00d436f821b1caa00d400e806b0436002c0b186e10d9203042378e751e22021ca2a8a2480d71844060401d801600d40b186d704362bfc03586d704361b7c09d86e1161a007458c406b8016086c36b803515fe1b8458686df0276058c00980d115f6) (q (ReplayFast.packedGroup 6 0x1dc56e40bd803a2fb203bc825017a01dc05840bd866205643cc819322222dec41292db0d0e2fa4a5d8a6e81772f940c98159016202ec5f6856305362cc4076885f104a01da05dc0a501622f9405d810b0a4e02f406f89a7092a244c060c6dd166102f65f28689032605643a180b0817702c424c891326022cc205cc0e709660074005800517da003c0648b7b01720b0c3ce879f0efa1ff4863948b0a124f84300803d17ca12f400180b126020fa4a148b3081730624002800f0326063c5f28a6f00260354ad0803f01862fac0588be91792060c59840a5800a003a003c007014902ce00382b4815f001c94540a9800e0aba04fc00705b5027600394348137001c8cd4095800e2d02048c007064d023e0038380811b001c829408b800e0bea043c0070f9d0206003924080ff001c17c407b800e1f12039c0072a6d01c6003912a80df001c0bd406b800e41b2030c0070d7d0176003870480b3001c90940538e2a2dfa028c04721ea00ac02380590b7e171c0288053002101660038051008e06240cd821b00561bac001855713a614a448180df099a1ad435c86bd07c6170c029813300e5014eacf865302ee102a028c04700560e9402889d2808f01bc0154031802600aa013c7150037006c59a400f804e003c01880ae808b14a402340378902000a018c00f00620112007c0130cfa01140ac80270436003c6518b0f260214b402990b7053632740da86d303de1b5c23b8b670c2a045484683c9155200dc06e83b7193e3efc2c885e5106220d4428872b0279003e013821b00b2003c58a4059804e003c02c813b022601745b2405980b201760078027138a366a02cc00f004e2d940f782f3058e1884aa08cac803300641cc4045804e086c56f8bf7260214b45998045002642dc5f7811317e1011602c804517dd01660138bf726022ccc2968a0f04362b7c0ac84bd17e21b4c0da80b925ea46d40e4810a808b009c05d8bf6804f007410d8323008a00240768db510be009c027818903a21e6441293b90576037c352809b13a5009e38980270a520e6496e89be804f009c0228d9b0011011e6a080468033001c895827b003218aa029cb6100262d8a022c71517de004c940403f800e01ea01ec38d000500de6438013191500b6253802b81b2006e16e80110056013c0168117003a006c0d3402b822e0b740048037143900662d3802b003235040d4835a807314a41cc85a70056006432f817f02b602d201bc2dd0e2a002401e8a11211a2f9457081530222004432f8949092200dc97180df294214a435a86b90762194423d812c806f124416e8715001242345f2829b12920044367879703822fbc24e87250b16243c16b402d85ba023200dc661000a2604124824105ca1952003c02d00fe000c01b8007003635ac1e790d71ad1006e003801b1ada11d401c950b078500e600384d7024a02ca00dc003006e0f541f08d6b003635a201bc00702621b0436384fd0fba001a016c131000d006e00386c30d8a555a003c007005a15fc01b4007805a1b0c3628039008a000c01f80071cd206741f483dd1af5001e00d803f0006001c0228039005a1b0c3628491074e014c02c83e900ba1f2c0e98d4680bb1aac357955880b31aac35795590d861b141d3800300a61f2c0e98d4c80a703cc06d401b807e000c01c802d00361b0c3628d651cd2014a01fc135000d008e00e8c70800f00e4022800700fe006c362811d1ade000c1f483dd07e635a46b5803f08ea330ca6781ca800f1aac357805d008a00e401680070046363436186c500060f4c24883a71b05008e6b880570d861b043628475100e0f2400190831b062934248801113c1001e0118d17008a00e401686c30d8a001c00183d309220e9c68c4023808a00e4016805909c60184003c6c30d8a124424783a70046001c6bd40618d861aac35886c10d8a35ac23a88070792420c0018d69149a2a041f58c79002235cc3e5830880b3011401c802d0d861b1424883a70006123c35586b10d821b1c21c8d6907a60fac63c8d6b1ae60f2484187cb149a0c24008404580721b1401686c109221b0c1d3810519a100e6016803780361be434b402d805a1b0c360804500721b0c36081ed03a600da022c01b0d8600b43608d4300d618fc6b34039998e01ac04340378c7e353a016c01b0d861bf436086c50df21b1c01b863719624abc01c8d3f04ae00b201cc01b0d861bf437c86c702ea011201bc08f010200e401b86c30d8e17c466e8d9f1b4e01640ac81df1ae634fc78f808b02d643b40308d8519ee35e4690842b02ca01c2047c6c30d5a1aac360863f0be9020600d80391ace17c400d8ccb006e358c6b083d9000500e600d86c30dfa1be436380390036020466581e71a59022e02a823c810307b400d86c30dfa1be436381e1198a00e60ba81a7168636d40be4037807200dc36186c10b0e18fc66e8d3f1b4600fc04040878c7e3372040c00300360f740ef8d6080a7006c66583e91abd00fe23a86fb0dfa1be400180f323f2555426b80532a9a14d201bc037007d01ae00d81db03aa332a030c01b0d861bf437c86c702ea0bd40be80459686069a01fc0032b0e0274ac380030d861b1c23a803919ba03cc06d8187078a0f0c26b84ed09e6369469081670036359c05e80590df61ab435586fd0df2369c2fb826708e2033c0548535211e) (ReplayFast.packedGroup 6 0x86c00c81a7009e197c00680090dd6000c3ed863b00560054559802d07ae06141688aa30a1e0edc294903a802b086c00c81a7009e005442f879900561bac006863b0fb60024008819b031e513c8c582c30532129c06f8ac50006197c0c28bab1f0a0edc02d8ba28033004c008865d0b32003410d80670ca500360048019004e0064008859f0dd61b9c01086bd05460aac7a9908d000a01fc0218661029600340b040438cf6005a006c01900221bac00e92f500190086008859f00421b9c03080ed10be204400c86eb0436007460f93c7002e003c24a93b71499008600c8011004200241168a1c8043007400886612a961ed4120804e801b18fc006401980324234010401980a20072008c0190012287400c80110dc6086c021804f0eb2366a021cb670cca124496e812c8033004c00e801903120044076885f0f32066c37584a70126040a00cc6eb0696013a004c01900ae002200cc0090032013c0218db501da217c412818901f1010e38a801904362b64021807716ed010e2d5802c8033007400c886500a6010c03bc00901da217c3cc93aa80a7010c0c980091b6a03b442f8077104a4b6c0294077803219b400e855b00b2010c03b800901da217c3cc93ab168901de37585ab003208b46e040438436010c004801902962a0a032c66d0119010e00c80091b6a03b442f88250f064ca41c380430b561bac371818b0c762a0c33681068087006433685ab01061c0ca4b40198086156400c821b06b60024076885f1b6a015c2d5809b00c9010e00c821b06b60024076885f0f3220946da8057009e062496d85b30d4a0aec3c1801d0b56155c040806480330074004804300ee16ac10d80571b6a03b442f86410031016e4b882d08033013c032884900b6006203bc21b008600240508d9a8087086c00480ed10be1e644128db500ae010c02781890d020462021c01d001203b442f8db500ae16ac02185290c560192021c00901da217c6da80570b56010a00dc009003501ce1c4800280d3142c00140198aae0062019c5e7000a003c51f8069006632d403b8bad000a003c97a8c91093a2ffc10d8b1913a2366c19c869b16d21b2436f80df18f604ea019c0330aae0014039821b13a2039465b80810cb60d6c0fd833900f7055469d403380e628fc002800f00662eb403b8cb50cc2179c10d8b190f76037c0fd94a080ef28fc002800f02824bd4648849d00e6318c5ff89d120a220643d98d9b18aa2da2039ca3f000a003c2f3807300d301a45d6800b13a20ce2039c00513a214a401c80e5196e01be08d862a80d3086c58c8c7d008f002c064403386ae27440728cb71302002c19c40198a520062014c01d190900962628832802b03b402340078a5a01a49c680070052086c36b8c2300f5001e9c6802508ee000c003907502622154861806f002a15fc8de818c804b000c03484bd004a00cc99f807680674234034938d097a009440f8007216e0a5c00190c300de0e1c00a93e10c0241d400286d704361564098807701be35d4419807300fe162c2d180af0a8a00cc24240af94ba4b7c45f83c1114901de83a8131211a215400390b7052e430c0378015000a1b5c2bf8077093e2b4203bc4b100e60632037c06906ea02ba034c0cd260201a436b821b10aa02c42b6856b00ee02cc01481af218500569f09075000e086c0d385c5019a01bc09880b0800f21542bf80070a5a086c00a806f030e02be42a80778ad64642037c4bd10aa15ac18d400780ee0054296907527c21b5c10d80b100aa17140d5806f02f2001c0578121093e18e2058c1e5000501de2968069826241d200ac06909561b5c29693e122620a5400990b716ce4234090887719f21164001801520ca0792034c6d700d2095405b870880d314b436b88550ada2bac9ef800322be4c0442a856d106e1b5c10d846b016601a4ab4818c80d34c0441b821b0dae21542b680b322be15fc0f240458946168403f400182b2031c0228beb000202ec79180bc808b00045f280030c32086c56e8045179219f405e819300ee02ec3bd80b1090a069c14b81f7082601a47b080031cca1bc41f783e90a8a3da44038f628163064c05e866d007e2dec5cf829d22222fa43cb87a904c60312022c0c700022f9400184810c320e2c002800f008a2fa4994931d269101165f2800307161864240804514de0654ac08085141901165f28661141a02e4085855700b221045bd40018002042c10d8add01722832000c0011792086c56e804517d202f40098beb0a4e12f40588671000a2154007855d134230f441e84950d4e1e6c7668ad0800319a410d8add017a004c5f5804517d2283405c810b073e00044d780df0162125c0604045818e01145068941017200e40854045941a086c56e80c301a602f432e94df0162004c5f589410dba2cc407480448187030c10d877b019e032a069c0b90215033e0d0819915ba250405c840b0215032e05e8455179229bc7698085016202f436b818900262fac86d8297090a183c71a8ebb03ee3b0c75e86f10b8a3f9c00140c38186031e10d8adc818728343c6801317d62f244a080b9021600bc022c04514dd02f65f6821b15ba10e400180bd00a203b442f88250f32030c5e4804f03120aec352932517ca1c4c0098bea8187031c5f28bed017a014407680c310bd031e05e8bed00a2053406940c38436))) (q (ReplayFast.packedGroup 6 0x1fe43f3883f259e000c0828d272a2210c49a4928d02220fb4115826f04ca020200ac0210cb614a40038011002600240028015005900860038021001a0042010c641004e001400783fd000e004c00480230dbe00840884023800a003c003802b02220ff4011402b8e16108c320800505722d9c00792f5000e004c004800307160ff4211821b034e017c7bc928d23f220ac0228f7f0fd20eac9a4804907b237e2013c005001e001c00883fd004e00cc3854027800e1b7c088802380260024010c00312fe11fc03e400d8846004c004865b0042052c156800d02221acc00586511302000c1fc804d1ddd00868468423000a004c10d809f0042002c384870b0122305c1b383430432188c0e3808f022213f40d3805f012e39e2010c65b084600143da80210e121c2c6d980908043196c211801d800a07ec03d400d800a08dc0a58d9916ce003200ac01300124234002800f0b1e02ac00e8021002a002c07f870b007a00d40274015804200740098009211a0014320800f002a163c2ab807100a1008600e8013001242340028641001e02ac00a83fd0b1e108c10d802100a20264a108023005601840238067093a1b545a880df0d35008e0098195010a2332010c013001203fc01180ad010628f4040401d80260024002800f015600740098009211a0014320800f002a163c03a8031004e008489f80a880eb03e44c040518436014421c80cf0f76310401e405187fa127401e80cb00a20a6c36a8b51237e037c2ae8d13134d00f614e814120a2204c40c88450f661b242739112805b423401e800f00de02cc00a80110436163c04980cd0daa12743f5802d0136045c15090b4805b4234008800f007a01bc05983fd002a086c4768557284201c404c8075012e13f476440158436003c00a802d0fd5005610d8d9b01b6005406a402d8dc61c2c00883650dc62d9c68f805701b200b4384829d059e2d1c9b580a8802b1b8c385835d01ba0a7400a40dd86ca4adc6cd40b38022163c84680dd018a02ec05e855700b2366c0614059893a086c05f9387147a1eb406080710162341c02d403da11a00f4007801100b202ac05e821b01760384259800b0b1e1c2c058821b017e039c3dd807900b60d9406140ab8966002c38580ab01664f1c396860116925662059c4b300162d9c2c4855d0e5a2d1c3008e8681570ff41c7847f2692000c3f0897f2172044492191ba80b300f4008800f211a01541c783fd0156046a029c67f022500f6008806f007a156400784b3043601649ca82650ff61ffc41487a1016603440818052816726940014059a11a02aa029c10701a209a43368059222a014a055c0030966238428581188117042c38b802880d700140078499043603441348113015e25b408f80e306ca010a02ac0b90e2e02ea01ac03506ae199c01f8b89006a199c1ab807102120d0c5c88696806b004c1ab821b00d61f8c43b4033806601541ab8071011626042bc80350e11022e10d8357051a036c05a806b96ce26040054055806649c410d86e300ae004c0a58b670012004443b8eab01b62e7c95b40338066199c34b89850b0e049c35a89a7001500ce08e8033091e124459f90f523ca0952019c0130012199c019803b023a123c248806b0afe161c59f858500060d6484680f90d2a1704055827f011609cc1c383a7230247dc46e8255001e19540c4805500224a3460e882b105a037c3b687a102ae0b0c04d408b8f4e201c82f85ed0bd203bc2668ce30166022c09c411d8cce1a5a019c66706ae01ac34b4009801200ca03ac00900e9046e0048122823300241824117801205c208ac0090b91044e00481e28223002409d410f80120dfa086c0092909041e00493fe820700244de4101801207a207fc00918fd03ee00480fa81fb00246c940f9801210b207ac00906c503ce00493f081db00249f340e5801241fa06ec0091325036e00488f881b3002445040d5801226d2069c0091935033e0048ba4819b002458640cb80122e0a063c009181503160048c56818700245a940c180122a6205fc00915fd02f60048c5a817700245e940b9801231aa058c009145902be0048a46815300244f440a180122ba204dc00915a9024e0048ac8811b002459e408380122d62040c009153d01de0048aba80cf002453d40618012233a02dc0091731014e0048bb280a30024594404f80122e82023c00914c1010e0048b728063002450c402d80122812015c009154d009e0048a36804300244ff401d801228d2008c0090022302200dc6e306ca3a4c7a982ab06ae4d6c009807123b606c4054814e8023086c3c1831d0022129c004821b0f060c740088a4516e2006c641831f14fa1e7c3fe8005001e431ca458509250a0024002801300660e3c634803f0c55006e004821b0f062dc418e801113be001497a8557001e326424e8717197a004c0388033157228f40af813b0b9a1b7c4c640118012086c3c18bb1053a29144ef8005001e004497a8c990f76037c6cd94a1037a1ad400acc210e1100460048005001e086c3c18a45008e320a006c661041a1952004c00d009e00740088015001206642cc81012b3e102a006c009001a1bac05f8011001203f400e4019a576041a004c0150022002450e87150296006a00ac21b002a2a0c01880090436006400a800d11d62a0c00886eb0c76177200ac01d0022) (q (ReplayFast.packedGroup 6 0x14005800319621b8c36486b50436156c97a80110026133c26680df070e4ca40008823105a003441787a10bc219c40074015801614a400580150d72000c00d801d808200e200dc00b002a0014001801d2a260e846f58709016e006a00ec00b002a1af400180f700420074735834d16ce2c5a00ec70102920b7a00dc4a30e1239ac2b681af09ed005600280030016156c00984cf048a2bd40788deb014a1c2415894f3016e15b40d78352802714a4005c005002a007400d8225000a005401480030016004a00dc005002a006c00ec01f01a1006e00a8005020601dc0ac818f05861e7c3fe8015000a040c01480a5211a431c03480d2802b1c5c10d8005021600c405080f5014a423424c80010036005408690c6802b029424c821b0142000c3ff87fd0f42213c046805714be0b0c071803f0029006e352806909761ffc3d0805a802b063c0334013800a086c03280a504d203e406480e480074234002801301a6004c002821b04d2029424e800301a20a7419780af02821eec06f811329421ad4384855d21820d749a680fc80270054009800300220074004821b0e2e006c050401d800a0154052821b00060044002801d02221b7c27e80190e2e37ac01880c90f76042c06f92f50aae029c0008037070e06da00ec003014a0ff498b88430f661644338800504361c5c00c8031061a130c1ae91b50001006e30d8026802b004c01a80110006008c10d80148027007433080a500361b7c7a9859f266247b400982c900fd006e10d8019003a00bc001829d022200cc00d80092b3e366a019c003053a086c1968111003600244af80a3021d00be3308225000a02743da804a802f001400b401d80060cbc10d800506b6007400b402d870e274a00ec005008a236a001c003005a00f4017803b000a086c00e807701a2063c14b8017015e0214497878f0f3627f4161804301be040c1b28e9d2942274c8ed8099074a3c748938e9e803b086c38b80a10e2e019c017818f003900be00280fa803b007408885cd0dbe00ec846800504363d4c1b28297002e0cb42cb8f6121b6438458f401d814a03a42e98717000a086c017879d102a00743538017011a3a742ae85331ab60fe4008863d1e2900be3c8802f0061000e002804d01c60044001804f094e4bd410d801906ae001402a8001014a1ed424e83fd0cd600242c780510e2e023414d86d5237e01242ae803280a3010c06386d516a1013e00192f5043600641ab8011000a037c2538055014a1ed41fe866b0012163c000849d00a21c5c027804280a3029424e83570f6a19ac004858f01be086c00c808d009f0a6c36a8dcb03f2528435e8ec48007029400880030cd6002401e83fd0b1e002c002821b211a1c2402880ed0aba204c1a788270ff2022caca8053041d000e00284a7043600641ab801100ba013c1fe808b0006014440987f900b1016e01d82bc80b301cca454003800a086c089800302290146005908d0e1203b492e404f800a02e400180c2809b0894002821b0cc200b400c8357009a012c02e404d8cc2164a016c00501c5000e2ac8002801f002408380d11f26010a001c21b0032003c16e821b00161bfc14d8003001201140268011017603d408583fd0932012408885970b9a035c01684fd065a3bd2024c59113764c5a001c055001e022c24c821b071e1c5c02480f50022000c9b0404d8e2e086c05c80af005209a40688113001e1eec24c80e3094e010c039811e8097002c024821b008a002438b80af005209a403b8101001e0324071806b032d012610d8045001202ec2ab80f500da042a022c557008a012437f821b0b32002c06b803101ea02ec06595a11da637c40334049808a166402494a701c5012602486ff043616642ab800b01ae3b4c38b80b9015e040c6f880768093086c00c40458436006410d84fd0089011e018831101d501160078557008a011c38b8030808f003c2ab8089011501160578089005100f600280548003046400040358e2e019a019d3310221000e30c8002805b14bc20e402b8a5e0542007c551001d009e0ac8b9e804b14a4025402382b2154a010c379004900760ac918a80370564a5e4019800a034400ac7170141004e35c81fc801b0edc0014005801a124496e8665000a002c5b3812c800b003400280150a5201ba006c005001e001c0068021000e004c004821b001a02fc00c80c1032a005405880070436031405f801101e63c9200cc0070026002400a80110b1e0034002800f0436007405f80e1017602c400c856b017a008c00580c5019201e402d801b0185008e002800f000e007400680218026002400a84b3016500660038033000e001400e800d0176004c00480150022163c007870d236a3a4c00580bd0186155c02c4015802a006400ec4d3007e081c1468d528033001c0098009002a052c15681110b1a086c846800d000a003c05f80bd046e02ec05880c3093a016c14d938702820d7c97f40158cb6001400a87b5003200745b3870b01220cfc32a40198032001c03140198cb600543da821b07e90056003821b002a02541fa8062802b196c00580190c021c24002908d000e03fc00680130012086c05f80bd013e030404880c3032a4f7c36a829b0c464414088400d800e003400a800b000e004c0048005001e108c008858f07fa423407f87090aba14cc4098815104e) (ReplayFast.packedGroup 3 0xe000c000800b004a000400587650071000600592f5000a00440888009001a0002004c00500164bd400080150012086c00180130032003c0088005001618d4658801725ea156c33684e502221634368801b0e2e0014057829d0016029424e87bb2102037c016401b806202940a0802b1e95005e005800325ea156c33684e50222086c21c800d0032011c0528529028216bc7a54015800a003c07140138436005a008c0030016156c0028529048a37ac2e685290dbe4bd42d180b505963d4a007c0030016156c043800300160054359801d0012005436f81110b1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37189 : (runProg 6 (evenMask 217) (s37189,get4 s37189 0) p37189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h100 h112 h119 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u76 Z791 76) 80) 112)
  have u78 := (R u112 (R u80 (R u76 Z797 76) 80) 112)
  have u72 := (R u112 (R u80 (R u76 Z802 76) 80) 112)
  have u96 := (R u112 (R u80 (R u76 Z803 76) 80) 112)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37189 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7746,(R u1 Z5 1)⟩,⟨Z1041,(R (R Z4966 u78 78) u96 96),Z1041,Z1041⟩,⟨Z1894,(R Z5643 u96 96),Z1894,Z1894⟩,⟨Z2666,Z6804,Z2666,Z2666⟩⟩,⟨⟨Z247,(R Z4067 u78 78),Z247,Z247⟩,⟨Z1182,(R Z5249 u100 100),Z1182,Z1182⟩,⟨Z2042,Z5781,Z2042,Z2042⟩,⟨Z2885,Z6896,Z2885,Z2885⟩⟩,⟨⟨(R Z514 u12 12),(R Z4322 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1386,Z5373,Z1386,Z1386⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨(R u126 Z3208 126),Z7150,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4508 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5518 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2491 112),Z6614,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3517,Z7547,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z7799,(R u65 Z26 65)⟩,⟨Z1074,(R (R Z4994 u78 78) u100 100),Z1074,Z1074⟩,⟨Z1923,(R Z5667 u100 100),Z1923,Z1923⟩,⟨(R u20 Z2682 20),Z6822,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4116 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5277,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z5825,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),Z6953,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4386,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u20 Z1409 20),Z5413,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u112 Z2274 112),Z6226,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3324,Z7217,Z3324,Z3324⟩⟩,⟨⟨Z909,Z4582,Z909,Z909⟩,⟨Z1756,Z5549,Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R Z6686 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z7590,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3808,Z7849,(R u1 Z44 1)⟩,⟨Z1107,(R Z5047 u78 78),Z1107,Z1107⟩,⟨Z1960,(R Z5695 u100 100),Z1960,Z1960⟩,⟨Z2719,Z6846,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z344 7),Z4235,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5319,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2164,Z5962,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,(R Z4436 u96 96),Z609,Z609⟩,⟨Z1476,(R Z5444 u100 100),Z1476,Z1476⟩,⟨Z2330,(R Z6398 u119 119),Z2330,Z2330⟩,⟨Z3382,Z7357,Z3382,Z3382⟩⟩,⟨⟨(R Z966 u84 84),Z4642,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1805,(R (R Z5594 u96 96) u100 100),Z1805,Z1805⟩,⟨Z2598,Z6738,Z2598,Z2598⟩,⟨Z3633,Z7616,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z5738,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z6874,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z447,Z4271,Z447,Z447⟩,⟨Z1347,(R Z5346 u96 96),Z1347,Z1347⟩,⟨Z2204,Z6030,Z2204,Z2204⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7099,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4475 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,Z5482,Z1564,Z1564⟩,⟨(R (R Z2426 u48 48) u63 63),Z6506,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3443,Z7512,Z3443,Z3443⟩⟩,⟨⟨(R u20 Z983 20),Z4724,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1829,(R Z5615 u96 96),Z1829,Z1829⟩,⟨Z2634,Z6760,Z2634,Z2634⟩,⟨Z3671,Z7695,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,Z7752,(R u1 Z13 1)⟩,⟨Z1050,(R (R Z4980 u78 78) u96 96),Z1050,Z1050⟩,⟨Z1899,(R Z5648 u96 96),Z1899,Z1899⟩,⟨(R u20 Z2670 20),Z6809,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z269,(R (R Z4076 u78 78) u100 100),Z269,Z269⟩,⟨(R u20 Z1200 20),(R Z5255 u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2055 u48 48),Z5791,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 Z2898 64),(R Z6900 u119 119),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z519,Z4339,Z519,Z519⟩,⟨Z1391,Z5385,Z1391,Z1391⟩,⟨Z2242,Z6138,Z2242,Z2242⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7156,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z864,Z4535,Z864,Z864⟩,⟨Z1723,(R Z5523 u100 100),Z1723,Z1723⟩,⟨(R (R u112 Z2501 112) u128 128),Z6634,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3525,Z7559,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7808,(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5000 u78 78) u100 100),Z1079,Z1079⟩,⟨Z1931,(R Z5672 u100 100),Z1931,Z1931⟩,⟨(R u20 Z2686 20),Z6833,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4200,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),Z5286,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z5830,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6961,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4411,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u76 Z1430 76),Z5429,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6350,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3337,Z7249,Z3337,Z3337⟩⟩,⟨⟨(R Z913 u84 84),Z4603,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1760 u100 100),Z5564,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2556,Z6713,Z2556,Z2556⟩,⟨Z3589,Z7594,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,Z5193,Z1113,Z1113⟩,⟨Z1965,(R Z5700 u100 100),Z1965,Z1965⟩,⟨(R (R Z2743 u54 54) u61 61),Z6852,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4243,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1319,Z5325,Z1319,Z1319⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨Z3018,Z6995,Z3018,Z3018⟩⟩,⟨⟨Z625,(R Z4448 u96 96),Z625,Z625⟩,⟨Z1490,(R Z5449 u100 100),Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z6422,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3388,Z7379,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z971 20),Z4676,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1816 u100 100),(R Z5599 u96 96),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2607,Z6744,Z2607,Z2607⟩,⟨Z3644,Z7639,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u7 Z1141 7),(R (R Z5235 u96 96) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),(R Z6880 u119 119),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4291,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1363,(R Z5350 u96 96),Z1363,Z1363⟩,⟨Z2216,Z6050,Z2216,Z2216⟩,⟨(R u121 Z3060 121),Z7107,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4490 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1597 127),Z5497,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z6538,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3454,Z7517,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z987 20),(R Z4935 u78 78),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1833,(R Z5621 u96 96),Z1833,Z1833⟩,⟨Z2642,Z6772,Z2642,Z2642⟩,⟨Z3677,Z7712,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7759,(R u1 Z18 1)⟩,⟨Z1058,(R (R Z4985 u78 78) u96 96),Z1058,Z1058⟩,⟨Z1905,(R Z5657 u100 100),Z1905,Z1905⟩,⟨Z2674,Z6813,Z2674,Z2674⟩⟩,⟨⟨Z292,(R Z4088 u78 78),Z292,Z292⟩,⟨(R (R Z1231 u72 72) u84 84),Z5262,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u112 Z2070 112),Z5805,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2923,Z6920,Z2923,Z2923⟩⟩,⟨⟨(R Z545 u79 79),Z4359,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1395,Z5392,Z1395,Z1395⟩,⟨Z2256,Z6178,Z2256,Z2256⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7166 u119 119),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u20 Z877 20),Z4547,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1734,(R Z5528 u100 100),Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z6650 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z7578,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R Z7817 u119 119),(R u65 Z34 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5016 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5678 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2697,Z6837,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z329 71),(R Z4208 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),Z5290,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z5854,Z2131,Z2131⟩,⟨(R u121 Z2953 121),Z6969,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4423 u96 96) u100 100),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1459,(R Z5434 u96 96),Z1459,Z1459⟩,⟨Z2310,Z6366,Z2310,Z2310⟩,⟨Z3352,Z7274,Z3352,Z3352⟩⟩,⟨⟨Z917,Z4614,Z917,Z917⟩,⟨(R Z1764 u100 100),Z5582,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6721,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3595,Z7605,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,Z5204,Z1119,Z1119⟩,⟨Z1971,Z5712,Z1971,Z1971⟩,⟨(R (R Z2766 u119 119) u125 125),Z6861,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4255,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,Z5336,Z1331,Z1331⟩,⟨Z2186,Z5998,Z2186,Z2186⟩,⟨(R u57 Z3032 57),Z7016,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4455 u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1498 u125 125),Z5460,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6446 u119 119),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3415,Z7491,Z3415,Z3415⟩⟩,⟨⟨(R u20 Z975 20),Z4688,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1821,(R Z5605 u96 96),Z1821,Z1821⟩,⟨Z2612,Z6750,Z2612,Z2612⟩,⟨Z3651,Z7665,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3915,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5239 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5759,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,Z6888,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z470 76),Z4299,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1372,(R Z5355 u100 100),Z1372,Z1372⟩,⟨Z2223,Z6078,Z2223,Z2223⟩,⟨Z3117,Z7129,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z823 1),(R Z4496 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5504,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2441 127),Z6558,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3477,Z7524,Z3477,Z3477⟩⟩,⟨⟨(R u20 Z992 20),(R Z4942 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1837,(R Z5627 u96 96),Z1837,Z1837⟩,⟨Z2649,Z6794,Z2649,Z2649⟩,⟨Z3691,Z7723,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7768 u119 119),(R u65 Z22 65)⟩,⟨Z1067,(R (R Z4989 u78 78) u96 96),Z1067,Z1067⟩,⟨Z1919,(R Z5661 u100 100),Z1919,Z1919⟩,⟨Z2678,(R Z6817 u119 119),Z2678,Z2678⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4107 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5812,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2929 u119 119) u128 128),(R Z6931 u119 119),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4372 u96 96),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1401,Z5406,Z1401,Z1401⟩,⟨(R (R Z2267 u12 12) u48 48),Z6202,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3317,Z7202,Z3317,Z3317⟩⟩,⟨⟨Z897,Z4559,Z897,Z897⟩,⟨Z1743,Z5540,Z1743,Z1743⟩,⟨(R u121 Z2538 121),(R Z6670 u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,Z7586,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,Z7827,(R u1 Z39 1)⟩,⟨Z1103,(R Z5033 u78 78),Z1103,Z1103⟩,⟨Z1955,(R Z5684 u100 100),Z1955,Z1955⟩,⟨(R (R Z2715 u84 84) u100 100),Z6842,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z337 7),Z4220,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1302,Z5308,Z1302,Z1302⟩,⟨(R (R Z2157 u46 46) u58 58),Z5864,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6980,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4431 u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5439 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6382,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z7325,Z3372,Z3372⟩⟩,⟨⟨Z956,Z4631,Z956,Z956⟩,⟨Z1787,(R (R Z5589 u96 96) u100 100),Z1787,Z1787⟩,⟨(R (R Z2586 u54 54) u58 58),Z6727,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3613,Z7610,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,Z5213,Z1125,Z1125⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨(R (R Z2771 u119 119) u125 125),Z6866,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4264 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R Z5341 u96 96),Z1339,Z1339⟩,⟨Z2193,Z6014,Z2193,Z2193⟩,⟨(R u121 Z3046 121),Z7032,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4462 u96 96),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5471,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6474,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3427,Z7499,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z979 20),Z4704,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1825,(R Z5611 u96 96),Z1825,Z1825⟩,⟨Z2623,Z6755,Z2623,Z2623⟩,⟨Z3663,Z7690,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3966,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5244 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z5774,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),Z6892,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z482 76),Z4308,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1378,(R Z5360 u100 100),Z1378,Z1378⟩,⟨Z2233,(R Z6098 u119 119),Z2233,Z2233⟩,⟨(R u126 Z3204 126),Z7133,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4503 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5511 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6594,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3505,Z7540,Z3505,Z3505⟩⟩,⟨⟨Z1023,(R (R Z4954 u78 78) u100 100),Z1023,Z1023⟩,⟨Z1871,(R Z5638 u96 96),Z1871,Z1871⟩,⟨(R Z2662 u119 119),Z6800,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3710,Z7741,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7749,(R u1 Z7 1)⟩,⟨Z1044,(R Z4976 u78 78),Z1044,Z1044⟩,⟨Z1895,(R Z5644 u96 96),Z1895,Z1895⟩,⟨Z2667,Z6806,Z2667,Z2667⟩⟩,⟨⟨Z265,(R Z4068 u78 78),Z265,Z265⟩,⟨(R u20 Z1193 20),(R Z5250 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2052 u48 48),Z5784,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z2886 64),Z6897,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4324 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1388,Z5380,Z1388,Z1388⟩,⟨Z2239,Z6122,Z2239,Z2239⟩,⟨(R u126 Z3209 126),Z7153,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4515,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5519 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6618,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3519,Z7548,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,Z7801,(R u65 Z27 65)⟩,⟨Z1075,(R (R Z4996 u78 78) u100 100),Z1075,Z1075⟩,⟨Z1924,(R Z5668 u100 100),Z1924,Z1924⟩,⟨Z2683,Z6829,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z314 7),Z4191,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1265 121),Z5279,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z5826,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),Z6955,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4391,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u20 Z1412 20),Z5415,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6238,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3326,Z7223,Z3326,Z3326⟩⟩,⟨⟨Z910,Z4583,Z910,Z910⟩,⟨Z1757,Z5553,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6694,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z7591,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z5049 u78 78),Z1108,Z1108⟩,⟨Z1961,(R Z5696 u100 100),Z1961,Z1961⟩,⟨Z2735,(R Z6847 u119 119),Z2735,Z2735⟩⟩,⟨⟨Z387,Z4236,Z387,Z387⟩,⟨(R (R Z1314 u30 30) u58 58),Z5321,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2166,Z5966,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6990,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z612,(R Z4439 u96 96),Z612,Z612⟩,⟨Z1484,(R Z5445 u100 100),Z1484,Z1484⟩,⟨Z2332,Z6406,Z2332,Z2332⟩,⟨Z3384,Z7358,Z3384,Z3384⟩⟩,⟨⟨(R Z967 u84 84),Z4643,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1813 u100 100),(R (R Z5595 u96 96) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2599,Z6740,Z2599,Z2599⟩,⟨Z3635,Z7623,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5222 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z6876,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z457,Z4278,Z457,Z457⟩,⟨Z1349,(R Z5347 u96 96),Z1349,Z1349⟩,⟨Z2207,Z6034,Z2207,Z2207⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7100,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4476 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),Z5485,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2427 u63 63),Z6514,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3445,Z7514,Z3445,Z3445⟩⟩,⟨⟨(R u20 Z984 20),(R (R Z4924 u78 78) u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1830,(R Z5617 u96 96),Z1830,Z1830⟩,⟨Z2635,Z6762,Z2635,Z2635⟩,⟨Z3672,(R Z7696 u119 119),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R Z7753 u119 119),(R u1 Z14 1)⟩,⟨Z1051,(R (R Z4981 u78 78) u96 96),Z1051,Z1051⟩,⟨Z1900,(R Z5650 u96 96),Z1900,Z1900⟩,⟨Z2671,Z6810,Z2671,Z2671⟩⟩,⟨⟨Z270,(R Z4082 u78 78),Z270,Z270⟩,⟨Z1202,(R Z5256 u100 100),Z1202,Z1202⟩,⟨(R u112 Z2058 112),Z5793,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2916,Z6911,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z522 76),Z4348,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1392,Z5386,Z1392,Z1392⟩,⟨Z2244,Z6146,Z2244,Z2244⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7158,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u20 Z865 20),Z4539,(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1724,(R Z5524 u100 100),Z1724,Z1724⟩,⟨Z2507,Z6638,Z2507,Z2507⟩,⟨Z3527,Z7567,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,Z7810,(R u65 Z31 65)⟩,⟨Z1082,(R Z5008 u78 78),Z1082,Z1082⟩,⟨Z1937,(R Z5674 u100 100),Z1937,Z1937⟩,⟨Z2687,Z6834,Z2687,Z2687⟩⟩,⟨⟨(R u71 Z325 71),(R Z4203 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z5287,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z5832,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),Z6964,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4414,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1436 76),(R (R Z5431 u96 96) u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u76 Z2284 76),Z6354,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3339,Z7250,Z3339,Z3339⟩⟩,⟨⟨(R Z914 u84 84),Z4604,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1761 u100 100),Z5572,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2560,Z6717,Z2560,Z2560⟩,⟨Z3591,Z7595,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5195 u96 96),Z1114,Z1114⟩,⟨Z1966,(R Z5702 u100 100),Z1966,Z1966⟩,⟨(R (R Z2744 u54 54) u61 61),Z6856,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4244,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z5327 u96 96),Z1322,Z1322⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6997,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,(R Z4451 u96 96),Z644,Z644⟩,⟨(R Z1495 u125 125),(R Z5450 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),Z6430,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3390,Z7381,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z972 20),Z4679,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1817,(R Z5602 u96 96),Z1817,Z1817⟩,⟨Z2608,Z6745,Z2608,Z2608⟩,⟨Z3645,Z7641,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5236 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z6884,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4292,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1364,(R Z5352 u100 100),Z1364,Z1364⟩,⟨Z2217,Z6062,Z2217,Z2217⟩,⟨Z3071,Z7120,Z3071,Z3071⟩⟩,⟨⟨Z811,(R Z4491 u100 100),Z811,Z811⟩,⟨(R (R Z1600 u79 79) u96 96),Z5499,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z6542,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3455,Z7518,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z988 20),(R Z4937 u78 78),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1834,(R Z5622 u96 96),Z1834,Z1834⟩,⟨Z2643,Z6774,Z2643,Z2643⟩,⟨Z3679,Z7713,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7761,(R u65 Z19 65)⟩,⟨Z1060,(R (R Z4986 u78 78) u96 96),Z1060,Z1060⟩,⟨Z1908,(R Z5658 u100 100),Z1908,Z1908⟩,⟨(R u20 Z2675 20),Z6814,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4091 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1232 u72 72) u96 96),Z5263,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R (R Z2079 u72 72) u100 100),Z5807,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨(R (R Z2925 u119 119) u128 128),Z6925,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4362,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u20 Z1396 20),Z5394,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6182,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7167,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u20 Z879 20),Z4548,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1735,(R Z5529 u100 100),Z1735,Z1735⟩,⟨(R u57 Z2521 57),Z6654,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3533,Z7581,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,Z7819,(R u1 Z36 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5017 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5681 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2703,(R Z6838 u119 119),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z332 71),Z4211,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),Z5298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z6971,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4424 u96 96) u100 100),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1461,(R Z5435 u96 96),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z6370,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,Z7283,Z3353,Z3353⟩⟩,⟨⟨(R u20 Z922 20),Z4615,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨(R (R Z2582 u54 54) u58 58),Z6722,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3596,Z7606,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z5206,Z1121,Z1121⟩,⟨Z1972,Z5713,Z1972,Z1972⟩,⟨(R (R Z2767 u119 119) u125 125),Z6863,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4260,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,Z5337,Z1336,Z1336⟩,⟨Z2187,Z6002,Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z7023,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4456 u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1499 u125 125),Z5462,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2380 126),Z6454,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7493,Z3422,Z3422⟩⟩,⟨⟨(R u20 Z976 20),Z4695,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1822,(R Z5606 u96 96),Z1822,Z1822⟩,⟨Z2613,Z6751,Z2613,Z2613⟩,⟨Z3653,Z7673,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3931,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5241 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z5764,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2832,Z6889,Z2832,Z2832⟩⟩,⟨⟨Z476,Z4300,Z476,Z476⟩,⟨Z1374,(R Z5357 u100 100),Z1374,Z1374⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨(R Z3118 u128 128),Z7130,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z833,(R Z4499 u100 100),Z833,Z833⟩,⟨(R u1 Z1672 1),Z5506,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2444 127),Z6562,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3500,Z7526,Z3500,Z3500⟩⟩,⟨⟨(R u20 Z994 20),(R Z4948 u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1838,(R Z5628 u96 96),Z1838,Z1838⟩,⟨Z2659,Z6795,Z2659,Z2659⟩,⟨Z3696,Z7727,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,Z7774,(R u65 Z23 65)⟩,⟨Z1070,(R (R Z4991 u78 78) u100 100),Z1070,Z1070⟩,⟨Z1920,(R Z5663 u100 100),Z1920,Z1920⟩,⟨(R u20 Z2679 20),Z6818,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4111 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),Z5269,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),Z5814,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2930 u128 128),Z6946,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4376 u100 100),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u20 Z1403 20),Z5408,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u112 Z2269 112),Z6206,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,Z7204,Z3319,Z3319⟩⟩,⟨⟨Z899,Z4570,Z899,Z899⟩,⟨Z1744,Z5542,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z6674,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7587 u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,Z7828,(R u1 Z40 1)⟩,⟨Z1104,(R Z5034 u78 78),Z1104,Z1104⟩,⟨Z1956,(R Z5685 u100 100),Z1956,Z1956⟩,⟨(R (R Z2716 u84 84) u100 100),Z6843,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z338 7),Z4224,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5310,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5866,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6982,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,(R Z4432 u96 96),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5440 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6386,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩,⟨⟨Z958,Z4635,Z958,Z958⟩,⟨Z1788,(R (R Z5590 u96 96) u100 100),Z1788,Z1788⟩,⟨Z2589,Z6731,Z2589,Z2589⟩,⟨Z3616,Z7612,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,Z5214,Z1126,Z1126⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨(R u126 Z2800 126),Z6867,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4266 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R Z5342 u96 96),Z1340,Z1340⟩,⟨Z2194,Z6018,Z2194,Z2194⟩,⟨(R u121 Z3047 121),Z7045,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4464 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5473,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u126 Z2391 126),Z6478,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,Z7501,Z3428,Z3428⟩⟩,⟨⟨(R u20 Z980 20),Z4711,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1826,(R Z5612 u96 96),Z1826,Z1826⟩,⟨Z2626,Z6756,Z2626,Z2626⟩,⟨Z3665,Z7691,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4055 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5245 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z5775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z6893,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z486,(R Z4318 u96 96),Z486,Z486⟩,⟨Z1379,(R Z5361 u100 100),Z1379,Z1379⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R u126 Z3205 126),Z7145,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4504 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5512 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2485 112),Z6602,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3509,Z7542,Z3509,Z3509⟩⟩,⟨⟨Z1030,(R Z4956 u78 78),Z1030,Z1030⟩,⟨Z1873,(R Z5639 u96 96),Z1873,Z1873⟩,⟨Z2663,Z6801,Z2663,Z2663⟩,⟨Z3712,Z7742,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,Z7750,(R u1 Z9 1)⟩,⟨Z1046,(R Z4977 u78 78),Z1046,Z1046⟩,⟨Z1897,(R Z5645 u96 96),Z1897,Z1897⟩,⟨Z2668,Z6807,Z2668,Z2668⟩⟩,⟨⟨Z267,(R (R Z4071 u78 78) u96 96),Z267,Z267⟩,⟨(R u20 Z1195 20),(R Z5252 u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2053,Z5786,Z2053,Z2053⟩,⟨(R u64 Z2887 64),Z6898,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4330,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1389,Z5382,Z1389,Z1389⟩,⟨Z2240,Z6130,Z2240,Z2240⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7154,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z856 65),Z4523,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5521 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6622,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3521,Z7550,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7802 u119 119),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z4997 u78 78) u100 100),Z1076,Z1076⟩,⟨Z1925,(R Z5669 u100 100),Z1925,Z1925⟩,⟨(R u20 Z2684 20),Z6830,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z315 7),Z4192,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),Z5282,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z5828,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),Z6957,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4403,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u76 Z1423 76),(R Z5418 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2278 76),Z6262,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3327,Z7244,Z3327,Z3327⟩⟩,⟨⟨(R Z911 u84 84),Z4590,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1758,Z5557,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z6702,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,Z7592,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,(R Z5052 u78 78),Z1109,Z1109⟩,⟨Z1962,(R Z5698 u100 100),Z1962,Z1962⟩,⟨(R (R Z2740 u54 54) u61 61),Z6849,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,Z5323,Z1316,Z1316⟩,⟨Z2171,Z5974,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6993,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,(R Z4440 u96 96),Z620,Z620⟩,⟨Z1485,(R Z5446 u100 100),Z1485,Z1485⟩,⟨Z2334,Z6410,Z2334,Z2334⟩,⟨Z3385,Z7359,Z3385,Z3385⟩⟩,⟨⟨(R Z968 u84 84),Z4644,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1814 u100 100),(R (R Z5596 u96 96) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2602,Z6741,Z2602,Z2602⟩,⟨Z3641,Z7627,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5223 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5743,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),Z6878,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z458,Z4283,Z458,Z458⟩,⟨Z1355,(R Z5348 u96 96),Z1355,Z1355⟩,⟨Z2210,Z6038,Z2210,Z2210⟩,⟨(R u121 Z3058 121),Z7102,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4478 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1592 127),Z5486,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u112 Z2428 112),Z6518,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,Z7515,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z985 20),(R Z4927 u78 78),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1831,(R Z5619 u96 96),Z1831,Z1831⟩,⟨Z2637,Z6769,Z2637,Z2637⟩,⟨Z3674,Z7705,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,Z7754,(R u1 Z15 1)⟩,⟨Z1053,(R (R Z4982 u78 78) u96 96),Z1053,Z1053⟩,⟨Z1902,(R Z5653 u100 100),Z1902,Z1902⟩,⟨Z2672,Z6811,Z2672,Z2672⟩⟩,⟨⟨Z271,(R Z4083 u78 78),Z271,Z271⟩,⟨Z1212,Z5258,Z1212,Z1212⟩,⟨Z2059,Z5794,Z2059,Z2059⟩,⟨Z2917,Z6918,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z523 76),Z4354,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1393,Z5388,Z1393,Z1393⟩,⟨Z2245,Z6150,Z2245,Z2245⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7163,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z873,Z4543,Z873,Z873⟩,⟨Z1726,(R Z5526 u100 100),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6642,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,Z7568,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,Z7813,(R u65 Z32 65)⟩,⟨Z1088,(R Z5010 u78 78),Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5676 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2693,Z6835,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z326 71),(R Z4204 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5288,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5833,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z6965,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4416,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5432 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6358,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3341,Z7254,Z3341,Z3341⟩⟩,⟨⟨Z915,Z4607,Z915,Z915⟩,⟨(R Z1762 u100 100),Z5575,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2563,Z6719,Z2563,Z2563⟩,⟨Z3593,(R Z7596 u119 119),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R Z5196 u100 100),Z1115,Z1115⟩,⟨Z1968,(R Z5703 u100 100),Z1968,Z1968⟩,⟨Z2755,Z6858,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z418 65),Z4247,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z5328 u100 100),Z1325,Z1325⟩,⟨Z2183,Z5990,Z2183,Z2183⟩,⟨(R u57 Z3021 57),Z7003,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4452 u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1496 u125 125),(R Z5451 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),Z6434,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3412,Z7386,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z973 20),Z4683,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1819,(R Z5603 u96 96),Z1819,Z1819⟩,⟨Z2610,Z6746,Z2610,Z2610⟩,⟨Z3647,Z7643,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3875,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R Z5237 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5755,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),Z6885,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4295,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1365,(R Z5353 u100 100),Z1365,Z1365⟩,⟨Z2220,Z6070,Z2220,Z2220⟩,⟨(R u64 Z3089 64),Z7121,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4492 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5501,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6550,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3456,Z7520,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z4939 u78 78) u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1835,(R Z5623 u96 96),Z1835,Z1835⟩,⟨Z2647,Z6775,Z2647,Z2647⟩,⟨Z3689,Z7714,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7763,(R u65 Z20 65)⟩,⟨Z1062,(R (R Z4987 u78 78) u96 96),Z1062,Z1062⟩,⟨Z1911,(R Z5659 u100 100),Z1911,Z1911⟩,⟨(R u20 Z2676 20),Z6815,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4099 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),Z5264,(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨Z2083,Z5808,Z2083,Z2083⟩,⟨(R (R Z2926 u119 119) u128 128),Z6926,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),Z4364,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1398,Z5395,Z1398,Z1398⟩,⟨(R (R Z2265 u12 12) u48 48),Z6190,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7168,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z882,Z4554,Z882,Z882⟩,⟨Z1737,(R Z5530 u100 100),Z1737,Z1737⟩,⟨(R u57 Z2522 57),Z6662,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3534,Z7582,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3792,Z7823,(R u1 Z37 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5019 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1951,(R Z5682 u100 100),Z1951,Z1951⟩,⟨(R Z2713 u100 100),Z6840,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4212,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1282,Z5301,Z1282,Z1282⟩,⟨Z2145,Z5858,Z2145,Z2145⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4427 u96 96),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1464,(R Z5437 u96 96),Z1464,Z1464⟩,⟨(R (R Z2318 u46 46) u61 61),Z6374,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,Z7288,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z926 20),Z4616,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1768,(R (R Z5587 u96 96) u100 100),Z1768,Z1768⟩,⟨(R Z2584 u58 58),Z6724,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3609,Z7607,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3839,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,(R Z5209 u96 96),Z1123,Z1123⟩,⟨Z1973,Z5714,Z1973,Z1973⟩,⟨(R (R Z2769 u119 119) u125 125),Z6864,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4262 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5338,Z1337,Z1337⟩,⟨Z2188,Z6006,Z2188,Z2188⟩,⟨(R u57 Z3034 57),Z7025,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,(R Z4459 u96 96),Z657,Z657⟩,⟨(R u126 Z1533 126),Z5465,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2382 126),Z6462,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z7494,Z3424,Z3424⟩⟩,⟨⟨(R u20 Z977 20),Z4699,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1823,(R Z5608 u96 96),Z1823,Z1823⟩,⟨Z2619,Z6753,Z2619,Z2619⟩,⟨Z3656,Z7676,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3939,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5242 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z5765,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2848,Z6890,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z480 76),Z4303,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1375,(R Z5358 u100 100),Z1375,Z1375⟩,⟨Z2226,Z6090,Z2226,Z2226⟩,⟨(R Z3119 u128 128),Z7131,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4500 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z5509 u96 96) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2481 112),(R Z6566 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3501,Z7529,Z3501,Z3501⟩⟩,⟨⟨(R u20 Z995 20),(R Z4950 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1839,(R Z5629 u96 96),Z1839,Z1839⟩,⟨(R Z2660 u119 119),Z6796,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3707,Z7734,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7797,(R u65 Z24 65)⟩,⟨Z1072,(R (R Z4992 u78 78) u100 100),Z1072,Z1072⟩,⟨Z1921,(R Z5664 u100 100),Z1921,Z1921⟩,⟨Z2680,Z6819,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z304 7),(R Z4114 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z5273,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z5823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z6947,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4382,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u20 Z1405 20),Z5410,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2271,Z6214,Z2271,Z2271⟩,⟨Z3321,Z7207,Z3321,Z3321⟩⟩,⟨⟨Z907,Z4575,Z907,Z907⟩,⟨Z1746,Z5543,Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6678,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z7588,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,Z7843,(R u1 Z42 1)⟩,⟨Z1105,(R Z5043 u78 78),Z1105,Z1105⟩,⟨Z1957,(R Z5693 u100 100),Z1957,Z1957⟩,⟨(R (R Z2717 u84 84) u100 100),Z6844,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z340 7),Z4231,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5314 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5869,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6985,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z602,(R Z4434 u96 96),Z602,Z602⟩,⟨Z1474,(R Z5441 u96 96),Z1474,Z1474⟩,⟨Z2323,Z6390,Z2323,Z2323⟩,⟨Z3375,Z7353,Z3375,Z3375⟩⟩,⟨⟨Z961,Z4639,Z961,Z961⟩,⟨Z1790,(R (R Z5592 u96 96) u100 100),Z1790,Z1790⟩,⟨Z2590,Z6735,Z2590,Z2590⟩,⟨Z3620,Z7613,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨(R u126 Z2803 126),(R Z6868 u119 119),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z436,(R Z4267 u100 100),Z436,Z436⟩,⟨Z1341,(R Z5343 u96 96),Z1341,Z1341⟩,⟨Z2196,Z6022,Z2196,Z2196⟩,⟨(R u121 Z3048 121),Z7084,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4471 u100 100),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3430,Z7508,Z3430,Z3430⟩⟩,⟨⟨(R u20 Z981 20),Z4715,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1827,(R Z5613 u96 96),Z1827,Z1827⟩,⟨Z2630,Z6757,Z2630,Z2630⟩,⟨Z3668,Z7692,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4059 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5247 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z5777,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,Z6894,Z2878,Z2878⟩⟩,⟨⟨(R Z491 u78 78),(R Z4319 u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1384,Z5369,Z1384,Z1384⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨(R u126 Z3206 126),Z7147,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4506 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5515 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6606,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3512,Z7544,Z3512,Z3512⟩⟩,⟨⟨Z1032,(R Z4962 u78 78),Z1032,Z1032⟩,⟨Z1879,(R Z5640 u96 96),Z1879,Z1879⟩,⟨(R Z2664 u119 119),Z6802,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3713,Z7743,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3726,Z7751,(R u1 Z12 1)⟩,⟨Z1049,(R (R (R Z4979 u78 78) u96 96) u100 100),Z1049,Z1049⟩,⟨Z1898,(R Z5647 u96 96),Z1898,Z1898⟩,⟨Z2669,Z6808,Z2669,Z2669⟩⟩,⟨⟨Z268,(R (R Z4072 u78 78) u96 96),Z268,Z268⟩,⟨Z1197,(R Z5253 u100 100),Z1197,Z1197⟩,⟨(R Z2054 u48 48),Z5790,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2888,Z6899,Z2888,Z2888⟩⟩,⟨⟨(R Z518 u12 12),Z4334,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1390,Z5384,Z1390,Z1390⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨(R u127 Z3256 127),Z7155,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z859,Z4531,Z859,Z859⟩,⟨Z1712,(R Z5522 u100 100),Z1712,Z1712⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z6626 u119 119),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3524,Z7557,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7806,(R u65 Z29 65)⟩,⟨Z1077,(R (R Z4999 u78 78) u100 100),Z1077,Z1077⟩,⟨Z1928,(R Z5670 u100 100),Z1928,Z1928⟩,⟨(R u20 Z2685 20),Z6832,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u7 Z316 7),Z4195,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),Z5283,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z5829,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),Z6960,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4408,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1424,(R Z5419 u100 100),Z1424,Z1424⟩,⟨(R u112 Z2280 112),Z6274,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,Z7248,Z3328,Z3328⟩⟩,⟨⟨(R Z912 u84 84),Z4602,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1759 u100 100),Z5563,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2551 121),(R Z6710 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,Z7593,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R Z5054 u78 78),Z1110,Z1110⟩,⟨Z1963,(R Z5699 u100 100),Z1963,Z1963⟩,⟨(R (R Z2741 u54 54) u61 61),Z6850,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4240,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,Z5324,Z1317,Z1317⟩,⟨Z2173,Z5978,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6994,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,(R Z4447 u96 96),Z621,Z621⟩,⟨Z1487,(R Z5448 u100 100),Z1487,Z1487⟩,⟨Z2336,Z6418,Z2336,Z2336⟩,⟨Z3386,Z7375,Z3386,Z3386⟩⟩,⟨⟨Z969,Z4675,Z969,Z969⟩,⟨(R Z1815 u100 100),(R Z5598 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2605,Z6743,Z2605,Z2605⟩,⟨Z3642,Z7633,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z5233,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),Z6879,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z459,Z4284,Z459,Z459⟩,⟨Z1358,(R Z5349 u96 96),Z1358,Z1358⟩,⟨Z2212,Z6046,Z2212,Z2212⟩,⟨(R u121 Z3059 121),Z7103,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4484 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1594 127),Z5495,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u112 Z2429 112),Z6526,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,Z7516,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z986 20),(R Z4933 u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1832,(R Z5620 u96 96),Z1832,Z1832⟩,⟨Z2638,Z6770,Z2638,Z2638⟩,⟨Z3675,Z7708,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R Z7758 u119 119),(R u1 Z16 1)⟩,⟨Z1056,(R (R Z4983 u78 78) u96 96),Z1056,Z1056⟩,⟨Z1903,(R Z5655 u100 100),Z1903,Z1903⟩,⟨(R u20 Z2673 20),Z6812,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z272,(R Z4086 u78 78),Z272,Z272⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z5259,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u112 Z2064 112),Z5802,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2920,Z6919,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z529 76),Z4356,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1394,Z5391,Z1394,Z1394⟩,⟨Z2250,Z6162,Z2250,Z2250⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7164,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u20 Z875 20),Z4546,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1729,(R Z5527 u100 100),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6646,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,Z7569,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,Z7815,(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),(R Z5015 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5677 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2694,Z6836,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),(R Z4207 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z5289,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z6967,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4422 u96 96) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,(R Z5433 u96 96),Z1447,Z1447⟩,⟨Z2295,Z6362,Z2295,Z2295⟩,⟨Z3351,Z7270,Z3351,Z3351⟩⟩,⟨⟨(R Z916 u84 84),Z4610,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1763,Z5579,Z1763,Z1763⟩,⟨Z2576,Z6720,Z2576,Z2576⟩,⟨Z3594,Z7598,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z5200,Z1116,Z1116⟩,⟨Z1969,(R Z5705 u100 100),Z1969,Z1969⟩,⟨Z2764,Z6859,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5334,Z1328,Z1328⟩,⟨Z2185,Z5994,Z2185,Z2185⟩,⟨(R u57 Z3022 57),Z7014,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4453 u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1497 u125 125),(R Z5452 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),Z6442,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3413,Z7490,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z974 20),Z4687,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1820,(R Z5604 u96 96),Z1820,Z1820⟩,⟨Z2611,(R Z6747 u119 119),Z2611,Z2611⟩,⟨Z3649,Z7661,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5238 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5757,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2821,Z6887,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z469 76),Z4298,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1369,(R Z5354 u100 100),Z1369,Z1369⟩,⟨Z2222,Z6074,Z2222,Z2222⟩,⟨(R Z3095 u58 58),Z7124,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4494 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5503,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2439 127),Z6554,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3458,Z7523,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4940 u78 78) u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1836,(R Z5626 u96 96),Z1836,Z1836⟩,⟨Z2648,Z6793,Z2648,Z2648⟩,⟨Z3690,Z7716,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7764,(R u65 Z21 65)⟩,⟨Z1064,(R (R Z4988 u78 78) u96 96),Z1064,Z1064⟩,⟨Z1914,(R Z5660 u100 100),Z1914,Z1914⟩,⟨Z2677,Z6816,Z2677,Z2677⟩⟩,⟨⟨(R Z296 u72 72),(R Z4103 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5265,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2086 57),Z5809,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2928 u119 119) u128 128),Z6930,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4371 u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u20 Z1399 20),Z5404,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2266 u12 12),Z6194,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7178,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z895,Z4558,Z895,Z895⟩,⟨Z1738,Z5532,Z1738,Z1738⟩,⟨(R u121 Z2535 121),Z6666,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z7584,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7825,(R u1 Z38 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5027 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1954,(R Z5683 u100 100),Z1954,Z1954⟩,⟨(R Z2714 u84 84),Z6841,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4216,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,Z5305,Z1288,Z1288⟩,⟨Z2151,Z5860,Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z6978,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4428 u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5438 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6378,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z7322,Z3359,Z3359⟩⟩,⟨⟨Z943,Z4627,Z943,Z943⟩,⟨Z1773,(R (R Z5588 u96 96) u100 100),Z1773,Z1773⟩,⟨(R (R Z2585 u54 54) u58 58),Z6726,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3611,Z7608,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨Z1124,(R Z5210 u100 100),Z1124,Z1124⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R Z2770 u125 125),Z6865,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4263 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R (R Z5340 u96 96) u100 100),Z1338,Z1338⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7026 u119 119),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4460 u96 96),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5469,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6466,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3425,Z7497,Z3425,Z3425⟩⟩,⟨⟨(R u20 Z978 20),Z4703,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1824,(R Z5609 u96 96),Z1824,Z1824⟩,⟨Z2620,Z6754,Z2620,Z2620⟩,⟨Z3661,Z7689,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5243 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2849 u63 63),Z6891,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4306,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1376,(R Z5359 u100 100),Z1376,Z1376⟩,⟨Z2232,Z6094,Z2232,Z2232⟩,⟨(R Z3120 u128 128),Z7132,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4502 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5510 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2482 112),Z6586,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3503,(R Z7530 u119 119),Z3503,Z3503⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4953 u78 78) u96 96),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1842,(R Z5630 u96 96),Z1842,Z1842⟩,⟨(R Z2661 u119 119),Z6799,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3708,Z7739,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,Z7798,(R u65 Z25 65)⟩,⟨Z1073,(R (R Z4993 u78 78) u100 100),Z1073,Z1073⟩,⟨Z1922,(R Z5666 u100 100),Z1922,Z1922⟩,⟨(R u20 Z2681 20),Z6820,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4115 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),Z5275,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2112 121),Z5824,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),Z6948,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4384,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1407,Z5412,Z1407,Z1407⟩,⟨(R u76 Z2272 76),Z6218,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3323,Z7216,Z3323,Z3323⟩⟩,⟨⟨Z908,Z4580,Z908,Z908⟩,⟨Z1755,Z5548,Z1755,Z1755⟩,⟨(R u121 Z2544 121),Z6682,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,Z7589,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,Z7844,(R u1 Z43 1)⟩,⟨Z1106,(R Z5045 u78 78),Z1106,Z1106⟩,⟨Z1959,(R Z5694 u100 100),Z1959,Z1959⟩,⟨(R (R Z2718 u84 84) u100 100),Z6845,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z341 7),Z4232,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u58 58),(R Z5315 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5958,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6986,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z605,(R Z4435 u96 96),Z605,Z605⟩,⟨Z1475,(R Z5443 u100 100),Z1475,Z1475⟩,⟨Z2325,Z6394,Z2325,Z2325⟩,⟨Z3380,Z7355,Z3380,Z3380⟩⟩,⟨⟨(R Z964 u84 84),Z4640,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,(R (R Z5593 u96 96) u100 100),Z1791,Z1791⟩,⟨Z2596,Z6737,Z2596,Z2596⟩,⟨Z3632,Z7614,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨(R u7 Z1981 7),Z5730,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2806 126),Z6870,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z440,(R Z4268 u100 100),Z440,Z440⟩,⟨Z1346,(R Z5344 u96 96),Z1346,Z1346⟩,⟨Z2198,(R Z6026 u119 119),Z2198,Z2198⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7097,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4472 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z5479,Z1554,Z1554⟩,⟨(R Z2423 u48 48),Z6502,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3441,Z7510,Z3441,Z3441⟩⟩,⟨⟨(R u20 Z982 20),Z4716,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1828,(R Z5614 u96 96),Z1828,Z1828⟩,⟨Z2632,Z6759,Z2632,Z2632⟩,⟨Z3670,Z7693,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4063 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5248 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z5779,Z2030,Z2030⟩,⟨(R u64 Z2883 64),Z6895,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z493,(R Z4320 u96 96),Z493,Z493⟩,⟨Z1385,Z5371,Z1385,Z1385⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨(R u126 Z3207 126),Z7148,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4507 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5517 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6610,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3515,Z7546,Z3515,Z3515⟩⟩,⟨⟨Z1038,(R Z4964 u78 78),Z1038,Z1038⟩,⟨Z1893,(R Z5641 u96 96),Z1893,Z1893⟩,⟨(R Z2665 u119 119),Z6803,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3715,Z7744,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37189 ok37189)
