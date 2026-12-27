import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s12537 : Store4 := (node (node (node (node (node (lf 1138821) (lf 1026932878448541828) (lf 16510730462) (lf 8265006130714777223212)) (node (lf 14161191059) (lf 14295916691) (lf 16644137080) (lf 8486466144289054965814)) (node (lf 125906229436579) (lf 1876069) (lf 100066027552796) (lf 1026937269984641108)) (node (lf 12550824099) (lf 132507192090855) (lf 126455917625396) (lf 12550824099))) (node (node (lf 13221666949) (lf 48933703852101) (lf 3490145) (lf 864790090541957172)) (node (lf 10256632915856606773254) (lf 53332287348821) (lf 1080962875676033076) (lf 918839883140268096)) (node (lf 58827831877675) (lf 108203214782563847118798918) (lf 7084369465202851627036) (lf 7305793433487435923464)) (node (lf 1107989974220161190) (lf 1657386792662138960) (lf 12885491776) (lf 1107989974220161190))) (node (node (lf 42334217805837) (lf 1053955576127045770) (lf 3408249) (lf 9150539922645040398388)) (node (lf 10537361557) (lf 1117015867454570708) (lf 102263910105146) (lf 1026926274868363328)) (node (lf 130304007577765) (lf 66527500755017) (lf 918820091930968092) (lf 8781397859094644441110)) (node (lf 12953575611) (lf 1859763) (lf 15435874376) (lf 12953575611))) (node (node (lf 1433759) (lf 16040845519) (lf 1116978478555529244) (lf 864791190053584950)) (node (lf 1581201) (lf 14967038111) (lf 1008918476045942860) (lf 1053958868151468104)) (node (lf 864788446912544912) (lf 1071986469458493610) (lf 98967589650476) (lf 8560081977201117233194)) (node (lf 14161600707) (lf 16712130743) (lf 15301640282) (lf 14161600707)))) (node (node (node (lf 1204363) (lf 127008023109831) (lf 135255903944894) (lf 8265096202707324796972)) (node (lf 99516339626131) (lf 12544182333624451366932) (lf 1116987274916986924) (lf 1080963973643976758)) (node (lf 810742502000967812) (lf 1603338648727093284) (lf 10469720092) (lf 9150593983432754987092)) (node (lf 1387137825643986964) (lf 132507192058063) (lf 105565330604086) (lf 1387137825643986964))) (node (node (lf 1237127) (lf 48933166948361) (lf 3424613) (lf 954862082686779444)) (node (lf 7896026205551422750854) (lf 53332287332425) (lf 100064618414134) (lf 7896161332227578953792)) (node (lf 129205167022243) (lf 128108608413863) (lf 7896026204447548293148) (lf 7969885227341442498568)) (node (lf 9076653868811560468630) (lf 132507057660081) (lf 12885639232) (lf 9076653868811560468630))) (node (node (lf 6346382602072256233604) (lf 1062962225558880396) (lf 3416479) (lf 1026919677798596660)) (node (lf 1564831) (lf 745501) (lf 105562444988480) (lf 8486511185782886891584)) (node (lf 1062946280693858444) (lf 66528037642313) (lf 954848888949997596) (lf 8781505945485701529622)) (node (lf 12953575583) (lf 2007269) (lf 13690945612) (lf 12953575583))) (node (node (lf 9731940489) (lf 62127843385361) (lf 12214919222) (lf 954863182198407222)) (node (lf 11208532131) (lf 123709958062288) (lf 116557561413716) (lf 136347495645256)) (node (lf 1080969475564880016) (lf 15906726117) (lf 11543461932) (lf 7674737344151785357360)) (node (lf 8338874188302428700867) (lf 16577781943) (lf 126458870415456) (lf 8338874188302428700867)))) (node (node (node (lf 1597603) (lf 44535120453701) (lf 3277079) (lf 7822239241346715402292)) (node (lf 14295474325) (lf 1098997070629994644) (lf 98965375221812) (lf 8855464076158700388406)) (node (lf 8412526040113556504708) (lf 9003074085041039229092) (lf 774704903854850076) (lf 1117015860944044122)) (node (lf 1098977826827436180) (lf 131407411994831) (lf 117659958689846) (lf 1098977826827436180))) (node (node (lf 1138699) (lf 57729796874249) (lf 3309935) (lf 1116991671688036404)) (node (lf 118757323341960) (lf 123709622509781) (lf 963870384875814966) (lf 8486457142587358347328)) (node (lf 8633913990596238000266) (lf 8781695141208057757862) (lf 7527136358968959959068) (lf 8560262102494514708488)) (node (lf 8120705077) (lf 1085497268139327664) (lf 128655746220096) (lf 8120705077))) (node (node (lf 1187979) (lf 14027448519) (lf 810733703893778460) (lf 8412724202890844700724)) (node (lf 14966841503) (lf 696397) (lf 105562445135936) (lf 8855464081656258527296)) (node (lf 11745452199) (lf 136905372803301) (lf 1008892084881145884) (lf 7453340374375221149722)) (node (lf 12819292319) (lf 8121147495) (lf 14227816532) (lf 12819292319))) (node (node (lf 1187977) (lf 123709085556881) (lf 13691347020) (lf 7822338321638029361206)) (node (lf 11476983971) (lf 15504023779) (lf 136348502523994) (lf 8265096220299510841420)) (node (lf 3959857203) (lf 16175177933) (lf 105565196386356) (lf 8560226106682844512324)) (node (lf 117111747289283) (lf 136905708437736) (lf 131956697071716) (lf 117111747289283)))) (node (node (node (lf 13221568645) (lf 44535120453641) (lf 3522869) (lf 8412535051706494795828)) (node (lf 99516339626117) (lf 135804250415303) (lf 98965106933812) (lf 105559156654144)) (node (lf 819750800901554310) (lf 1892455) (lf 7527082315773431414812) (lf 1103509466550960216)) (node (lf 3691307031) (lf 16040911055) (lf 131953610063926) (lf 3691307031))) (node (node (lf 1400971) (lf 129206509478091) (lf 3482023) (lf 9150503893848021368884)) (node (lf 711654513434574986) (lf 16711885015) (lf 1080963975187660854) (lf 963875879414054976)) (node (lf 24741897609229) (lf 1908841) (lf 8412580074508629049372) (lf 7453250294686092181516)) (node (lf 102816283967642) (lf 2023651) (lf 14227767368) (lf 102816283967642))) (node (node (lf 1302667) (lf 14966972619) (lf 85771235688476) (lf 864791188845625398)) (node (lf 1286289) (lf 15101321431) (lf 116557561364552) (lf 1008918473160097864)) (node (lf 16040583343) (lf 136355549880550) (lf 8412724189696705167388) (lf 7305766428382346068006)) (node (lf 13624713411) (lf 7986667575) (lf 136353669906516) (lf 13624713411))) (node (node (lf 14027202705) (lf 6107603027) (lf 15301959780) (lf 954863182601158710)) (node (lf 15235113123) (lf 15772475619) (lf 1117015862219309152) (lf 8412724216084984234060)) (node (lf 12148170899) (lf 15906480301) (lf 117659824472116) (lf 12148170899)) (node (lf 117111747289221) (lf 1999084) (lf 136355548954736) (lf 117111747289221))))) (node (node (node (node (lf 1204357) (lf 1026937276495052932) (lf 16510730430) (lf 954857684640268332)) (node (lf 46732801122309) (lf 14430134467) (lf 819749699241558060) (lf 1008906378532306998)) (node (lf 99517413499013) (lf 1603338648727339076) (lf 105563585773596) (lf 1053958868151517268)) (node (lf 12550824083) (lf 16175194347) (lf 128654940913716) (lf 12550824083))) (node (node (lf 13221798021) (lf 57729796874309) (lf 3514795) (lf 8265006135112823734324)) (node (lf 12282159251) (lf 66526426882133) (lf 1080962875944468532) (lf 8265060184905422045248)) (node (lf 102816082665643) (lf 108203214755541699262988326) (lf 819740898920677404) (lf 7674728314962298044424)) (node (lf 1107989974220161174) (lf 1657386792662138928) (lf 112163071557696) (lf 1107989974220161174))) (node (node (lf 81000833945388945089052676) (lf 1679437) (lf 3449251) (lf 8265105214304626065460)) (node (lf 10537312397) (lf 794715) (lf 1053944576715079738) (lf 1053947873035239488)) (node (lf 1062946280693907620) (lf 66528037642341) (lf 8412634117704157593628) (lf 6494019608349008805910)) (node (lf 106115691372719) (lf 1728691) (lf 16107044936) (lf 106115691372719))) (node (node (lf 1695903) (lf 1712209) (lf 1116978478823964700) (lf 8265006136212335362102)) (node (lf 1843345) (lf 1008928926440472734) (lf 1035940073810214988) (lf 1080980466318344264)) (node (lf 1080969475564880044) (lf 1062978719843958954) (lf 105564659515436) (lf 7453340383171314171946)) (node (lf 15235342531) (lf 2023655) (lf 16107044954) (lf 15235342531)))) (node (node (node (lf 1335435) (lf 963883583311200390) (lf 3482023) (lf 9150593961442522431532)) (node (lf 117108525670547) (lf 1098997070630109380) (lf 819754097288069172) (lf 1116992771199811638)) (node (lf 1026919682631049378) (lf 125909316706469) (lf 123155772080156) (lf 9150611997831264501844)) (node (lf 99517816152213) (lf 16175194319) (lf 12214403126) (lf 99517816152213))) (node (node (lf 1368199) (lf 57729259970569) (lf 3539301) (lf 963869282075738164)) (node (lf 1237141) (lf 66526963769429) (lf 918834388602028086) (lf 954868680159297600)) (node (lf 6862972516324592599178) (lf 131407143526599) (lf 819740900128636956) (lf 8560181037701221892104)) (node (lf 4362526773) (lf 1085498367919587536) (lf 123158187999296) (lf 4362526773))) (node (node (lf 7526974222789667537028) (lf 1062963875027648652) (lf 3383707) (lf 1053941275965472820)) (node (lf 1826975) (lf 794709) (lf 918839886428602432) (lf 8634085138372831739968)) (node (lf 11879702699) (lf 132506789404901) (lf 8265096193911231774748) (lf 8191246163922941165590)) (node (lf 12819325111) (lf 2007253) (lf 123158993305676) (lf 12819325111))) (node (node (lf 1187981) (lf 123709085573325) (lf 12483387450) (lf 100061598515254)) (node (lf 11476967587) (lf 6913040483) (lf 1080980468130512980) (lf 1117015860944044104)) (node (lf 1080969475564863632) (lf 15906726093) (lf 123156845821996) (lf 7969885260326791331908)) (node (lf 1613893) (lf 16577650871) (lf 131956428636256) (lf 1613893)))) (node (node (node (lf 7158066364012550996100) (lf 48933166964805) (lf 3391789) (lf 7896026217641687826484)) (node (lf 12147925125) (lf 47834326425623) (lf 918833289090400308) (lf 954865381221662778)) (node (lf 1026919682631049348) (lf 9003056068993060733092) (lf 6715425576528734748700) (lf 1117018059967332442)) (node (lf 134152566636692) (lf 131407411994799) (lf 123157516910646) (lf 134152566636692))) (node (node (lf 106507) (lf 57730333745161) (lf 3408241) (lf 918833286070501428)) (node (lf 50031738724379) (lf 136903762043093) (lf 1008906381418037302) (lf 8634031095177303195712)) (node (lf 8633913991695749628042) (lf 9076843046387410583718) (lf 7822284264148849655836) (lf 6272586616372495335436)) (node (lf 104466155454634) (lf 1666396739890462770) (lf 131954281152576) (lf 104466155454634))) (node (node (lf 1302673) (lf 14966989007) (lf 819740903148535836) (lf 9150593965840568942644)) (node (lf 1302685) (lf 696349) (lf 1053947875249963072) (lf 9150639008433912496192)) (node (lf 12819226795) (lf 1117024664621465828) (lf 1026906483659063324) (lf 8560054952304818077732)) (node (lf 7084410014100092207262) (lf 8121147479) (lf 123159530176596) (lf 7084410014100092207262))) (node (node (lf 14026940553) (lf 132505178579089) (lf 14228185172) (lf 918834385582129206)) (node (lf 12013854883) (lf 15772459235) (lf 136348770959450) (lf 9150539935839179931724)) (node (lf 12282405043) (lf 16175177901) (lf 12080185396) (lf 8560262135479863541828)) (node (lf 125907840311491) (lf 136905708437720) (lf 136354743648356) (lf 125907840311491)))) (node (node (node (lf 10000375941) (lf 57730333745223) (lf 3547567) (lf 864790089333997620)) (node (lf 117108525670533) (lf 9076798002144061571222) (lf 1008905281637974068) (lf 1008911876090298432)) (node (lf 1035923583015338118) (lf 57731273252903) (lf 7822230220953321111580) (lf 7231916385199915925512)) (node (lf 30239992635415) (lf 16040911023) (lf 136351656640566) (lf 30239992635415))) (node (node (lf 1663115) (lf 129206375243971) (lf 3359091) (lf 7896161325630509187124)) (node (lf 837756402579759242) (lf 15101272277) (lf 1080963975456096310) (lf 8265105220901695832128)) (node (lf 26941055082509) (lf 62129454243941) (lf 918820090991411228) (lf 8560054939110678544396)) (node (lf 35738356244535) (lf 2023635) (lf 737352) (lf 35738356244535))) (node (node (lf 1433739) (lf 16040714443) (lf 954848892238331932) (lf 7527136373262611120182)) (node (lf 1581213) (lf 15101321423) (lf 123154631229512) (lf 116554273030216)) (node (lf 62126769446957) (lf 136355549880548) (lf 8634085118581622439964) (lf 8191246172719034187814)) (node (lf 14161584323) (lf 2040055) (lf 123159664394326) (lf 14161584323))) (node (node (lf 1812127763) (lf 6107619411) (lf 15704612970) (lf 8265096208204882935862)) (node (lf 1351717) (lf 15504007363) (lf 1080992562758418538) (lf 8855446073854818779212)) (node (lf 12550856883) (lf 8855504637150434525356) (lf 12080332852) (lf 12550856883)) (node (lf 125907840311429) (lf 16577847519) (lf 810742496966901804) (lf 125907840311429))))) (node (node (node (node (lf 1335429) (lf 56630687899719) (lf 16510599358) (lf 918828888023990316)) (node (lf 12147925139) (lf 14430134419) (lf 819749699509993516) (lf 1026920777310224438)) (node (lf 125906229502117) (lf 1603338648727339044) (lf 10469572636) (lf 1080980466318393428)) (node (lf 1482805) (lf 132507192090831) (lf 131953475846196) (lf 1482805))) (node (node (lf 188423) (lf 44535120437257) (lf 3375461) (lf 8412580087702768582708)) (node (lf 12282224791) (lf 66526963769431) (lf 1116991672695062580) (lf 8486421113790339317824)) (node (lf 129205167038635) (lf 128108608643271) (lf 7527091322972686172188) (lf 7969876220142187741192)) (node (lf 1107986125593821334) (lf 1657386792259289136) (lf 116561118134336) (lf 1107986125593821334))) (node (node (lf 112710479093893) (lf 1062963875027697860) (lf 3473785) (lf 8486466143189543338036)) (node (lf 86321998758028) (lf 745557) (lf 1080966174479351866) (lf 1116998268757950528)) (node (lf 1062946280693907596) (lf 62129454227529) (lf 8855355975473992138780) (lf 7305766419586253045782)) (node (lf 12953575607) (lf 1108019663920054450) (lf 16643981384) (lf 12953575607))) (node (node (lf 1695919) (lf 53331750395977) (lf 11543863340) (lf 8412580088802280210486)) (node (lf 1843393) (lf 1585320401457315920) (lf 1080976070084001868) (lf 1117009263874179144)) (node (lf 1080961229026328720) (lf 1071985919098699946) (lf 112161729380396) (lf 7305793455477668479024)) (node (lf 14161633475) (lf 2023639) (lf 16643981402) (lf 14161633475)))) (node (node (node (lf 1597579) (lf 1035941177349128326) (lf 3293453) (lf 819754093060210740)) (node (lf 117110136283283) (lf 1098997070630109332) (lf 864790093561856052) (lf 8412724203990356328502)) (node (lf 1026915284114751620) (lf 130307766132933) (lf 136349911810076) (lf 9150593984532266614870)) (node (lf 134152566751396) (lf 16175194287) (lf 112162400469046) (lf 134152566751396))) (node (node (lf 1630343) (lf 57730333810761) (lf 3457383) (lf 98962086887476)) (node (lf 10134659209) (lf 66526426865737) (lf 918834388870463542) (lf 8265096213702441074752)) (node (lf 8633859947400709554314) (lf 9076870068535266394310) (lf 8412535038512355262492) (lf 7969930263337716285448)) (node (lf 8120623157) (lf 1085498367919587504) (lf 125357211287616) (lf 8120623157))) (node (node (lf 7527046286980775231620) (lf 7449747535) (lf 10470088732) (lf 1080962874132348980)) (node (lf 12819095707) (lf 794701) (lf 954868683447631936) (lf 8855446067257749012544)) (node (lf 12819243183) (lf 136904835916005) (lf 8412670146501176623132) (lf 8781650060673777647638)) (node (lf 12819325087) (lf 2007221) (lf 125358016593996) (lf 12819325087))) (node (node (lf 11879456909) (lf 132505178595533) (lf 12886007872) (lf 1008906378532159542)) (node (lf 12013838499) (lf 7181475939) (lf 1117009264881107028) (lf 1080990361923141704)) (node (lf 1466419) (lf 15906726061) (lf 136350985551916) (lf 8560181070686570725444)) (node (lf 55530505183301) (lf 2039929) (lf 136354475212896) (lf 55530505183301)))) (node (node (node (lf 9463472261) (lf 57729259987013) (lf 3522861) (lf 819754094268170292)) (node (lf 14295408773) (lf 122610110881991) (lf 954862086109429812) (lf 954868679756546112)) (node (lf 1368103) (lf 9003074083391570215076) (lf 7084360458003596869660) (lf 9150612004428334268512)) (node (lf 4228309031) (lf 16040943823) (lf 125356540198966) (lf 4228309031))) (node (node (lf 1155211) (lf 58829174317131) (lf 3441009) (lf 8265060178308352278580)) (node (lf 102815008792731) (lf 14564384981) (lf 1026920779659116598) (lf 8855392024062220468288)) (node (lf 26941055131685) (lf 9076870068535266164902) (lf 864776896402423836) (lf 8560027917512914272268)) (node (lf 104466155454618) (lf 2023669) (lf 136352327729216) (lf 104466155454618))) (node (node (lf 1433745) (lf 16040730831) (lf 819740903416971292) (lf 8855464075059188760628)) (node (lf 1581215) (lf 630813) (lf 1116998269764829248) (lf 954875276826345544)) (node (lf 16040452267) (lf 131957033582820) (lf 1053928081825939484) (lf 8560081973902582349860)) (node (lf 12953567408) (lf 8121147447) (lf 125358553464916) (lf 12953567408))) (node (node (lf 1450129) (lf 1728595) (lf 1138778) (lf 8265060179407863906358)) (node (lf 15235080355) (lf 15369789635) (lf 1035951068926492768) (lf 1008918473160212556)) (node (lf 12550840499) (lf 15906676941) (lf 112162266251316) (lf 8560262136579375169606)) (node (lf 125908377182403) (lf 1121531563521933528) (lf 131956831289446) (lf 125908377182403)))) (node (node (node (lf 11074117765) (lf 48933166964745) (lf 3391829) (lf 7527136372163099492404)) (node (lf 117110136348821) (lf 9076770979996205891734) (lf 1008905281906409524) (lf 1116998268757803072)) (node (lf 1400875) (lf 56631493189671) (lf 810733700873879580) (lf 7305703361494888349704)) (node (lf 105015642841255) (lf 8855513644349823500462) (lf 123157785346106) (lf 105015642841255))) (node (node (lf 1155085) (lf 129206509461699) (lf 3391859) (lf 954862083089530932)) (node (lf 837756402512576650) (lf 16711885013) (lf 1116992772206690358) (lf 8486466149786613104704)) (node (lf 1351106279510458404) (lf 66527500755045) (lf 954848888547246108) (lf 8560081960708442816524)) (node (lf 35738356244527) (lf 2023603) (lf 15033172040) (lf 35738356244527))) (node (node (lf 1695883) (lf 14966972615) (lf 85771235835932) (lf 7822284278442500816950)) (node (lf 1843357) (lf 15101321375) (lf 128652189450312) (lf 1008922871206674504)) (node (lf 132504104607917) (lf 1071986469458690250) (lf 8855446047466539712540) (lf 7010555475006696325162)) (node (lf 15235326147) (lf 16712130791) (lf 136353804124246) (lf 15235326147))) (node (node (lf 10403094675) (lf 14430150867) (lf 16107266160) (lf 9150539923744552026166)) (node (lf 55528894341157) (lf 15504007331) (lf 1117021359777448042) (lf 9150593979034708475980)) (node (lf 12282388643) (lf 1957999) (lf 123157382692916) (lf 12282388643)) (node (lf 125908377182341) (lf 16577847487) (lf 819749696221659180) (lf 125908377182341))))) (node (node (node (node (lf 1597573) (lf 127008023044291) (lf 15973728446) (lf 954857685043019820)) (node (lf 14295408787) (lf 5704818709) (lf 864785695783780396) (lf 1053942375477100598)) (node (lf 125906229436549) (lf 1603336999258325028) (lf 116558702215196) (lf 1117009263874228308)) (node (lf 3557072917) (lf 16175194343) (lf 136351522422836) (lf 3557072917))) (node (node (lf 1122439) (lf 57730333745221) (lf 3391845) (lf 918833285130944564)) (node (lf 14429905047) (lf 66526426882121) (lf 864791193073483830) (lf 9150503900445091135552)) (node (lf 129205167055019) (lf 135805324288199) (lf 7822239228152575868956) (lf 8560172030501967134728)) (node (lf 1107989974220062870) (lf 132507192107241) (lf 117660629778496) (lf 1107989974220062870))) (node (node (lf 112711552966797) (lf 1062963875027697804) (lf 3506553) (lf 1008905279020679220)) (node (lf 2080595991) (lf 745549) (lf 1116994971498381370) (lf 8412724209487914467392)) (node (lf 1062944631225090188) (lf 66527500738633) (lf 9150503880653881835548) (lf 8191210135125922136086)) (node (lf 12953575599) (lf 2040053) (lf 116561923440716) (lf 12953575599))) (node (node (lf 7600842271574581133446) (lf 62128917192777) (lf 12080734260) (lf 918834384642572342)) (node (lf 1008911880251736208) (lf 15101321433) (lf 1117004867103031372) (lf 123151745499208)) (node (lf 8855301943827497320592) (lf 16175177963) (lf 116559775957036) (lf 7674728336952530599984)) (node (lf 15235375299) (lf 2023607) (lf 125359358771296) (lf 15235375299)))) (node (node (node (lf 1335443) (lf 1035945575395639430) (lf 3260687) (lf 7527091336166825705524)) (node (lf 12147990677) (lf 1098995421161226388) (lf 98965106786356) (lf 9150593966940080570422)) (node (lf 1026919682161262724) (lf 9003074085041039229124) (lf 7527046286976412385308) (lf 1053965465221333082)) (node (lf 134152566751380) (lf 16040943847) (lf 116560447045686) (lf 134152566751380))) (node (node (lf 79174032212100) (lf 48933703852041) (lf 3285391) (lf 1008905279020531764)) (node (lf 14563860629) (lf 66526963769417) (lf 954863185621057590) (lf 8412670166292385923136)) (node (lf 8633913991695816810634) (lf 9076870068535266394278) (lf 9150404801462079504412) (lf 8560226073697495678984)) (node (lf 8120705079) (lf 1085498367919390896) (lf 126456722931776) (lf 8120705079))) (node (node (lf 81605370723245044590002182) (lf 14027448523) (lf 774704907143184412) (lf 1116991671688183860)) (node (lf 14966579355) (lf 794653) (lf 105562176700480) (lf 9150593972437638709312)) (node (lf 16040468655) (lf 136905372803303) (lf 9150539909450900865052) (lf 6494019610548032061466)) (node (lf 12819292335) (lf 2023543) (lf 136353133035596) (lf 12819292335))) (node (node (lf 14026940557) (lf 132506252353741) (lf 12886040640) (lf 1116992771199664182)) (node (lf 15235063971) (lf 7181492323) (lf 123154631229530) (lf 954875277229064268)) (node (lf 3691421747) (lf 16175177957) (lf 100067638165556) (lf 7969930296323065118788)) (node (lf 55531042054213) (lf 1693419988264484952) (lf 126459138850916) (lf 55531042054213)))) (node (node (node (lf 11074084997) (lf 40136939708425) (lf 3375413) (lf 8264961099116549947444)) (node (lf 14295670933) (lf 122610110881943) (lf 963869285364187188) (lf 963875879145504832)) (node (lf 127005875298467) (lf 9003074085041038983332) (lf 810733699665920028) (lf 9150639026026098540640)) (node (lf 4228309015) (lf 16040943791) (lf 128655075131446) (lf 4228309015))) (node (node (lf 1269899) (lf 58829979623499) (lf 3457393) (lf 8486421107193269551156)) (node (lf 102814874558611) (lf 15101272279) (lf 1035927978913873974) (lf 9150539929242110165056)) (node (lf 26941055131661) (lf 9076870067985174806694) (lf 8265006121918684200988) (lf 6494019602851450667020)) (node (lf 104466155389082) (lf 2007219) (lf 13690830920) (lf 104466155389082))) (node (node (lf 1695889) (lf 13893198023) (lf 864776899690758172) (lf 9150639001836842729524)) (node (lf 1843359) (lf 53332690034775) (lf 112159514787912) (lf 112156226453576)) (node (lf 12819226791) (lf 136355080093924) (lf 1116978477548650524) (lf 8560181053094384680996)) (node (lf 13356277955) (lf 7986798679) (lf 131955623329876) (lf 13356277955))) (node (node (lf 1712273) (lf 5839167571) (lf 15033491552) (lf 9150503894947532996662)) (node (lf 12013887651) (lf 15369789603) (lf 1117015861950873696) (lf 1117004865827717196)) (node (lf 12148170915) (lf 15906676909) (lf 116560312827956) (lf 8560262142076933308496)) (node (lf 125908377247941) (lf 136905574121688) (lf 136355146301546) (lf 125908377247941)))) (node (node (node (lf 11074183301) (lf 57729259986953) (lf 3318163) (lf 7822284277342989189172)) (node (lf 117110136283269) (lf 1777753) (lf 1035926879402246196) (lf 7822338327135587500096)) (node (lf 32438747504683) (lf 61029808136231) (lf 8264952078723155656732) (lf 7674638242969750470664)) (node (lf 855784546461073558) (lf 1974385) (lf 136351925076026) (lf 855784546461073558))) (node (node (lf 42334217707533) (lf 927853687049044106) (lf 3375481) (lf 8265096207105371308084)) (node (lf 1286173) (lf 16711950553) (lf 864793392365174842) (lf 1008911876090445888)) (node (lf 1351106279510409228) (lf 66528037642343) (lf 85767947354140) (lf 7305658333195195957270)) (node (lf 106115691405495) (lf 1859795) (lf 15301640264) (lf 106115691405495))) (node (node (lf 1695879) (lf 16040714439) (lf 1008892087766876188) (lf 7896071254737473241142)) (node (lf 15101075613) (lf 14967038159) (lf 112159514902604) (lf 1026937269984591944)) (node (lf 132503030833297) (lf 1071986469458690218) (lf 9150593952646429409308) (lf 7453277332776530870314)) (node (lf 13624729795) (lf 16712130775) (lf 15033172058) (lf 13624729795))) (node (node (lf 12013707411) (lf 14295916739) (lf 16644104312) (lf 963870381855916086)) (node (lf 125905692565667) (lf 15772442819) (lf 98966515908636) (lf 1008922871206723668)) (node (lf 12282388627) (lf 13503516619794991923246) (lf 125356405981236) (lf 12282388627)) (node (lf 954875284410613892) (lf 16577716415) (lf 7822284272944942678060) (lf 954875284410613892))))))
set_option maxRecDepth 524288 in
private def p12537 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b1a410c1ad0d1919960d68664903f05740ea460d87b6101214dc48d094a06bc24542998c1a06bc31841e38532078a10fc2b50535087610e821e860f0cf4183433b86760baa3e4c3690f911e1e0a88786903b008c10041a182f606821a6c34d100d206e0e287f690330fa40d283c10665205e1e181a48a830b1416982d10a8120561f482f10659204e2e2833f0b8120462df83490be5203e17e8012885f03c4217476d86d60bfc11d835c85430a8435682a30d9d0a8615082a50d6d1dae24b8205093d1cae1878721877e0a3a10dc21b044e1c8210fc21f0ed608cc3b6421f845208ac3ba421d842e087c10e877285370fac14d42138e56084c393480d85e20c42405c3bf07720a7219ac35b06b20bc418a4331866a0ee4198480387c6200a404c0fd0611201e1ed83f0900b0dbc187447388e600ba3a5c02d005600a43a581990eb5200e016802b070e0cd2400c02b005205cc0d24473857a11ca257c2cb095d1ffe178833288e711dc16584728ffb00ac01481c500851fee1c882f906591fe60ec823e8fef0f9c20140f381e604620f3c1e707890fd61e68782874f0f6c1ee83a707e91fd61c387f387c610023f8c3d107dd1fbe1f583c48fdb07bc181c2ed06051fae1f381c508091eb606487e8886b05e404681908837106c21a4749806a00e41bb8105028d1d063a481950e810fce1f183f2873b0e74200445f87b6117615f8796880f101c06d845d05920394277445d81ca117a055c3670155101e06d82cf05861172013c027080d12b61b884ac8f1b0b5416484de88b700d401c815d08b513a615887d0895b00ec01a826f048d0c16176830488b70dcc0a24361837612b2055c03b00720d82054c34308f900260048059015602a427482b50f1a1eb4162845a8f5b0b24274c00900b202ac05482b70f1a117416784ee8157016400480a90f1a02ac3e887ad09d20b4c22e47ad80b20024054878d00b61fac0e987ad01cf016402880e68fd703943c682c90586117a3c6c035006e02ac062429b814e09f4145829b053a09743c640f781ee03e41e246ed8192019a065c0750196019a195c0eb02550c1e1a383430dd90a56176830683c70a540f18401065608323f4c03902a6019a3f3c36b06bd05ae011801282c70fa41e2405582d601540b147e5837e05ec0d942eb85d60c12027c2eb009d1f8e047818e8fc3025c0c7435187c20d423efc37707f11f7607d818c8fb705d40dc47d9820a06423ebc17503211f560ba818e8fa70fac0d141db877e0c44187802303b607fa3e8c27d05191f3e0b981908f9b07dc18a47cb879a0fe23e4c2f306b91f1e1f580a7056a0a6a3dcc3cd0f711e261e487888f8b026c14747c385ee0bd400947c1871a019a3dfc09d03210d461a883f08f7b0f241fc47bb82ea06ca3dcc36d07f101ae01a806b00cd1ede17c835c804f0b8c1f284028033006401347b5821604340bb818e88730da421c47b383c607841e2425184a208323d8c38b08011ebe0b9818c8f5b0f9416c84048f270dac1b1444b872a1002224c2f3061d110e1b3836187060d821d4c3a907f1053606881d280f30534068807888770dc41fc443985e60d8a218c25d041510a6008820081db03b40864423878e0fe20eec1d302b210020d3c1dd03b60f120cfc3e505b21002021c19f077a069a019c0330085106e22184288827112420944198836106220ac41b082910862118420885b10e421643b388960eca20fc41f08610ece21d83b281eb0f7c07a442f807210ba3c7c0390f1d08fe01d823e809b00d4026431187920c420c8c3cd032104660158118823700ac08d4133807204ca095c039025504b601c812c825f00e4097478780721e1a098c03902610a361e5828c841b00b410640a9805202a2025c03500950c3e1e4830e862f0f2418b431387920c4a18ac3c906290a461e5829085170f2c145428f87960a3a0c7c3cd031d064e1e6819287e30f1c1f843f5878e0fd205cc0370171083e016820e841700b410540ef879a03ba0efc1df0f251e261ba83f880d30dac1fc4015802a01a4013443d8706101a20ec0e90219103e01c878880f301e41298066848300ec120406f80de0522193c449087a0eca061c449083901260358048809f0c141d987ad08490096012804e8143005c013404f809e103c19380a0809300d40618048817700dc05d47ad889610ea089c03902a604ba085c10b000a044a024c01b009110de015815701d2046a205c40b086d1eae0038011021102f601b80bc87e70e1c20140f587960acc1f940f381e603d41e247a987b61e9e15e87968f4b0f2c1fc47a3814e06923d0c3d106820fba3cfc08f0f3b0f340b9818e85730f7c1e382b907e51e6e04783c702ea063a3ccc3cb04fa0ad4048828c8f2f0f1c1f943dd87b6100a1a7c3c7069e0f741f84795836a06dc0c0812c8f1f054c095442f82a204b2208c1df0f1d06361e6818c864f10bc2084325864a0c9c1e240ef82ea063202fc05d00be004a076c0ed01de0f123c9c02d04ae082a3c8c0cb05c50fde1e383f6805f0f1c1ed83f2804f009c017478f8076095c11f478d805a075c106478b820e0404009478982aa04ba3c3c0f102551e1622084278892109a3c1c37907f11e0613f828100251dfe0ad83a48efb1dec0d785938b260a942c8477b8b4e0a942d54599835e16623bcc15b0279) (ReplayFast.packedGroup 6 0xb2c3044275860a105421540f5878e017c15983f906e209d40db81c1016a0f74416883506fa03d444083a108370b2c38243a187420fde165889287430fdc1338345074210cc1658607084e03f4182870287ef0b2c16186da84eb0acc1e383f906e21bfc02f879b08360fdc13a88270da109d613a82c303561a221fbc05f078e1bfc15983f90f36106c1fb85fb035621e22fdc2c30d810fde13a83f7058606ac2fe43f781fa056c16187bb04ce0d1434383a484eb0b2c16186c30cc21aac176816f0f32024415e83f70d720a3421283d904ea0eca20dc37108360b0c326441b8c921a2c20d82c30bf5106e43482cb058618f4316864b04ce106c1fb46878866109c182868691030b2c440489385861c02440c2c30c791a2e1618620874f0f74130860c84b7096417141e784b6079c12042b380be1a2c0e0882d085e0f1c15983f9074e0dea41ac1c1004d1a2e16182cd0dfe20d434586a0906b0b0c166879b0c651eee0d5866a87ef0af4440883507ed0a0e141878a804f1eec013812d111f03ac077402780ca05540134887816a0984171484b82ea1f8a3f2c28307890e8e0ad83a28dff072c443405f80be1e2421746f5912e1afa0dbc1c1036d1bc617883128ddf0dbc425442f8dea1bba0ffc005002207fa0d0c7e5085e0f9c0d046ef8de20b3416186ee8de31bc416386fe82c70f24178816291171b5416686dc8adf15bc0d7857085531a3c154866e910719ec156866c90ff0b2c42dc2c50d7d166e2cd81ab0b6916260d881ad0b11214e0d885a48e0b0b0c382449d85861c1a24dc091057a220c14640b7893a126c05b4841854a18aa416c3db038222741ee826105c6016443f47959072194a02fc05f02ea1a8e04e818e80bf1e2402f86a28f230b0c31646a383d218d2186c585069215ca0f4c2cd058618ca02fc1e900be07dc06d86a283d3017c1e4879107f20c3440340b783d2004c05b887c8f23017c0fb81b10df919de1ea840880af015c17141e98302060c00941a9806e00d4062405f8f32214c33b83db08e606a444d8791051e026c045805d04b2097402f884103d106a63c488530352216c44981c1105919de33b88768183070406081b7836e06d401c83bd0f2919de3c488530352216c44981c110ea06c40d5867690a7214c43b477f84ce1dfa429c1a910b60eec44e8789105b21d4345c1ab081119de34582c70ced102616682c30ce50a5e416824883530f240bd81cb07ce222c0d980b5035204b442980f68353072c0bd81b3035201940aa840911260b8c14b828a90b7216c43b487f819e223a42dc85b11260704429887e90b721dc1dd889d10b621fe43f88810d89224e13e88a08f2b07043ca81b702aa100a43fc799112621da0d4c17b03960f9c43f81a89127227c42988a10382224a450c3c3077606d406782e304c2100a429c3c30776072c429489f90ee0eec44e889310b7072c42d489d8382101244dc3c903020bdc1e24899835a1a2244bc1ab0d0506860df81a090830efc17b82f510820a3a44ac6c5112706b40d886629123045c12fc333065e097c105488f80c203443ca46758d060b1c33a488d82f6214a440c2bd1101211e0df87e507d6211a445c17b039606d2444c17b03960f9c429488782f60f84429470385960b0c38148859012106e20d877e91070eec3d34555859e1552440c09105211c4607e856a8dfb1c4416382c30df91c4638882cd0ded214e42381b2908b0fa417e83c48e271c4c16187148d8b214c3674647908a1b122afc6470e220b242af464785860b3c2ab46358c6a0b1c323487f885e06ca43ec1b9036a054c09646498c920b0c328451f90fa147c164864690fb0b0c167851c90f706b443cc68d05861a1243bc091051d1a8e43a86a3058e1afa43ac2c3059a1a82439c78507dd15a607e856890e314d4161853690df0f2c21d46f9859e11822acc36f05e20d2c1874095812a004a2a1c559059a0b3c2a145598df20b542ac46098cf20b0c33d46078c0e0b0c304486d8ce20b1c33c454b90da0b0c164854a90db1bfc16785488d3f0b1c34f46f3858e1bca435c70705861c22343c1ab0d0d108e1b884228f7b0dbc3de48698672201a2b1c0fd0ac5154616985508aab0b0c2aa4551858a0b2c2a84867835a1a0a432c2cb058a1c42431c2d10ded218616282cb0c8d1bd616282d105961bd242fc1b10b592176168854690b70eec202452f836214ba190c445085a0c8242cc1ad0cf5215e13782e890ab09bc1d54847885e06823f6c3470fd92096168853083cf07940f3404b904a18fa00ec01d0095153e2a782d50de520fe34f82d50a65190641f8641108e1ada41fc83f0c49214e0d5868e8bdb06c42f64851836213fa427c1ab0ced21360d885b08d4b06c4352484b85e20d2c188482b849e20aa424c1b10cf9211e0d5867c908b06ac3454843868217ba420c08b002520b6120824f04951b4e41686d28f8b07e43e24829835a1a4214dc29b105213540d684a6907f06c432ec1ad0cb919960d88664907b06b4330483b83621b02312c61f035e184230cc6190c4920e630b86228c2b06bc30a483781a6019a41ac1eb06720c0a204c1cb07ce1022419c3e3066d20c61a483ee8c2f06bc30b482f850a0f12416c1b10bed20ae12d83ae905306c425ec1ab097918660d78618904f06ac34848258e1206c435648238362)) (q (ReplayFast.packedGroup 6 0x4ac07c835c84cb0bcc1af419987060eb20cbc19708e606620cbc19708ee06c40d682650586133a133c38306bd09963fe80db08a5065e13284950f5211dc0cb829b01b6194a132c2cb08ed065e24b8477052612941e982a5032a00ac01481a5076e123c13384a105ae111c210848f08ee065c132843b09250b5e1f787a10672191c24f4267891e125c25283d308ee0a944188267088e10840cbc19705c90a4e01782bd0c99066e167844c833311dc16184f0832b06540cc819b07b612941f384bc83370f6c26a4199832a06640d881af07ce122a0ccc48d035a0f9c253419588ee12bc0ca83df03360f8c1f381990882109c1da83f9035a12dc1498483059a12ac1b88375097212d407e833a85270de416684aa83370f9c23b82a5033506660cc8650833706b425841998f4206b4254419588ee0f7c24b8195032f0b5c24c419587ce122c257847707be00b40158029032a06643ad81970e7d06661ef83e30ed6123a0cac3e709160f8c24f8497054a0f3c0148657063e0c6c1f7843f033606643a683fd032a1d1a0cdc3e3093e0c741f3848b079e0fec149819b07650fee1ff83fb07c6127c18f83e7091600ac01487408caf0f9c245802d00521d2c1ff8199032a1d120cbc3ff032e1d62257c47707b6036c37c43df88ee0f7c25786570f321be232bc4af07d6195c23b81ad0f32114e16784528caf11dc3cc8653859e1142328c1ad096d12be1ef8477095e0b2c27644af895e193e23b864d85961252257c47707d606b4257464b87ce2002323c02d005600a440c460d86e605741d6455186ce18322a5c5510a95190e1ba87cc88bb0f8422e439b87c60e6c201463f8fea0e1c1f9834b00f20eb231cc0fb06110e2e15d828c829f0e2c3e040cb829e032a31ac35f0f0e0cda312c0350076092210ac21d0e4a085439844f782fe13da0e0c1c10c41188e17a81f5061d185630a86a105a21aaa310c89510710aae44582cb05a21b62040c2ab01010a160fe82848c3f0fac3f241e990ea06c40f44089820e022230cc10901d20fda30bc56f01a507360e682a3055a1a5a30ac2c50d3d18460fa827f051d18361c0835e8c0f03ac303460b829604aa303c065025518060a9813283cb079411f45ff813a0a3c2dec3c3031d0aae44182af05550a0e1e485bd079213dc141425d814e0fdc3e9811b82ae046a106c25d041917b643f85a48b7b05cc3f742178e3e1d9c10b8768842b0854394459b859616f2155c6690cda0aac33740898f161094044458987d205fc1e245878b1606bc2e245798b4206c42b9456f859613e21a1c3430b4d13e64298576811302240c744f787d620ba212c17702f2004a142c1f5050905fe0be817f00250d0e0d88578850b027421a819102ee004a069c3430af903161f5828502fe0f1205ec0c501a602f2154c08f03250206154867c80ff01fc04083c481b3036441b43438bda16aa143c2790b36161a13cc5890add073634a82a70d5106de3698656836b0d1c1a185c283430b14168867283070b141ec4181858a193207ac27904ee1ae2060c389075d02d605a82c50de502d6431870680bf073405a81b4809709c41358066804f009c02f804b01ea1c540d0817502f62084328404b884a05ec0ba804b004e017c43d8648816f199430c404b804e03d402f8712804f009c0d083bd00961e640db404b816e012c2ff40b7834205d40258183004e05ec0c083c31072030431a828f0f8a07c405b418381ea012c0d083c3004e13dc27c81830302180437e404b80961e64143404b83420ef40db804b034205ec0ba81c185860f62025c0f50342012c1e181830302181a0dbc1c1036e227444384028c0f0b0c37e84f309e218063e2801303e221da0d0c0db034210942ffc0f5111222522fec2fb101d17ee32182a70c5d068606d81a1084a03d435188890f2912760f8828e8403008c10080110219109616180db111210943f183d8884b0b0c06d88890fc6109407a8646884b03d432742a185421a9a1fbc3eb0f45068602f802700960fdc4258651084a06b40d0868c884b009c02f83f70096212c411865087ef017c01383f68097009c07a805f0e2a0b2c385402780960a1c24e84250bf6009c42382c510ce21822fdc2871096109424e885b03622182212c49d00960a1c21280270c7e211c42c4027838206dc05a8026884b0a1c24e86ad109610922e5c34304eb09d43bc449d850e03d44328708882f1b14329428785960a1a1ecc3d9036218521ecc83d0c410ace1c387f5075a01e41d542a1909e18e2143c04b01ea0a1c42582a1108e22040d682b285430f641f2888d05410f660e582a1854206bc42486108543197430f428781ea12720b7c2c50d05012e06d884b082e03d402582a102de06c444480f51096105c02582a10c2e05be07a87170c161c3432980fd02de2224347416f82de0f6414342a180961b3c30086cb0d76188c07e82a107a60a5419e83430d921b341f981cb0cc605bc1434425836218fa20bc2cb01ea212c20b849d111206c431244178d6e1aa430f85ff0d660a841e980fd052a0cf41a186b10d6a0fcc0e5865c852b0fbc3c2830481eb0ae441680f4850f0bb413b83b3084a105c14a8287031103d63d480f487bb172c16385de874f18341d382e281eb03d437f879b07ba218416286f487bb18fc33d81ab0d590e8607d81908567) (q (ReplayFast.packedGroup 6 0x18340da83c30026127407d81248197038404b879d03261f841e183bd0f4e0554203810502f212d40818013093a0a7c1c580fb0196036c03b813909720e54092c6fd024a150c1ee86770529032e1de80ca896f0d6c1ab881f01c212dc0794155812e1f841e1828c81ef0d741b1815501ed12e619c8235036907b60f68130896f0e2409c44b582ee1f821e2c37503ee1caa188c2f701d20c42170c1d105c10c761e2857c836b0c740da88110be112c637482c30dd512be2d0857303621712255c1e7048d12a612c81e4876b0fac14e880b0786187c1da44a78b22169c0d785dc894b05cc0d1427b84f61aaa152c3d30549128e2ca85f3035e16b2250c5010a1a06bc281449f8bf215b40ad85b485d3101403b82e8892f0f843d3449380c608fa210c4210a8a0b3c37d449185aa0b4429e448f8a9e0b4c42e448d839e0e6a243c321066d12161db83bf0c85120e13e819f056a0d1404381d7051511f61c787b688f701c4050447581920772238c5ad068e1682235c52f0a25108616682d50ab9106621082d3059614da172c5a3054306c42ba425585ca0a820c4c419031102564148654810f021c04a407780ee0952226c0690899049e1b3812685670acc1f9438585f20e120a1c15d02850d1615a834484cf0d9c133444986d2112216fc3e505bd0c7e1b3831e856309f415842b390060aca233c17d108911661a3884283c3075c0f0828e81370eec40b408b8136022c2fe44578fea055c1f9444f812e067a226c783004d111e1c3881a84ab095409c441d841e1dd20dbc1b7109a160a00fc01f010904ce17c82fd026504a609483b0831305c40c4441786de0c42065c0cb08090a0e0b98282829f0da40a74399814e1eac00b817f0c310dde07d82a881271e743d7809308390a96152829486c307ac1ff42db87c60b6c1cc840081970754065840286431ecc105415782ae05320eec1dd0809093e127823e86370a9c10283210f410c563e1810502d501f603e80b884a7188420b41ab8d3a19bc0d586308263059c1a38872801f0044095813102aa1db2001c00f0006043211bc383080508d61b9815d076106f60fc828e803f0c6c3d74017803e005c05841bb82e60fda0a4c379029106ce16886da826f0b4c29f4135826e1cf439a81350e75038e1e487de808301040718066818f00ac06341a784fa0eda0cfc2b50fa105ae1bb831482d307ac31c4167868e0c220acc103013e064209dc86510d504e60ac86ec826f04dc3b081390ea904de09d81370ea5031e07480c68297052c0b4414f85e60c52087c40107720d72063c1a702d502a6033814f0f62094c1d7407b87920f34074810e80830b6c3d8403b90be15fa01bc1b9019a06ca018c5710ac616b2006c1b108cd00260048475090600240188339007600dc178838707c600341964037806e111c1a08475058e138a01dc3ad006f111c1a08009006211d419c84ad006e0b0c27a4037870e067a018c44708f20d1c004848308e9009604e81a8801302a4012800909d60b1423a4025801211d422383490899002601280090992009406d84530f1a1162012c447069211f2004c4470012123c1a481b10945002622983fb08ea016c02c8051007600dc21f8749012e101c020816703a60024018848d035200fc0128565090a113c11b81bb01661d4201fc457090d00c61fd844709f60d2401f4025807600e4090802509ca12ec11b81bb0ec50096090803b006a00c401c803702b600941b0875c807f0fec26e402582421d7c3a787430e6e1d7411a80c700f600fc0de81bb00490106028805b0e92059c23e879f088e00d401c834908de11ec248815b08d60484238873700821162235c43f08d512463a4846488f70fec23d448f83621242246c447087e13141a484c088a70dd4229445788ae134c26884cb097e122e090803b006a00e401b80410e721ccc11b80b30985120e16382c309ae12b426d445383ee1892226c2c509b10eb61d684e10586137a1d6c2c7059a13ba1d4c0010016043a054c4790152111a0cfc3c906de0eac1d483ac801b01740068387033e082a223c339100e120221fc039006e1f6a026c3e305f20132187c375061d10a60fb87210c850ffe1a383d307fd108635682cf0a650ffe439830286770d1c19d43fd90e20b3c16486be87f700e401d843881ff0bdc07f8642824b15542ad82c90e1d03be07787d5003e04921fcc33703be0d721efc3470afd060e0c18640878b1c442f342df85be1ec2094c0cb075504960928129021906761c7835e81e70cdc079819d078909d6090827481e7055c079404d871e0cb2002c0050851006e00d804c879f0ddc082880c876f07dc14543b589ee004a130c38706960dbc31f83aa838b07143f5881b03aa032e13080ca85c30f9417084048767098412c87b6870b0f8c1c7832e868b09f41f580a705390cfe13e87c686771fb41568872856313a4158802105150cce17c8550862f0dd418b431f87021eda183c31d060e17c419f85ee863b17142f983450bf103de07b812a82a309643fc411981ee1e3a078c0f102a2046218dc173003e063a132c36904c9050e1b9814285cb0b9432d81b10c1d0b960d781ad0c390a4e149817f07ed0446011811085af045c0844085884a004c042818e85270bec1038332825f096411f412790560e141ae4123824e048c01340f9825e) (ReplayFast.packedGroup 6 0xcb2071c2f10ffe075c12f40c581560c34004831081571ef400f406d814e03140368273003e0dbc1f383390766046c004801f06160a0c0be80aa818b01b4139801f0672097420b406d80da007c1e4800905e20984062830d046a1eba036c06d0726087a036c39304e60ed400f8185067201b40ff80ab039e105a055c01f0046038c084406d872609cc1da82df05c2002407980670156007c1b783e707920ce40fd81f304da05fc1d883ab00da12aa1dac01f072609cc1d9c339100a097617b81cf87820972079c1cf01e50e660fb830e8727007c0048261062306c40e283108627002419c8313077e0bd417b8087051d0cb61c985c6862316841a485b285fb0bd417b8012853b106c2f5427384e60fb440985c284e70d241a085f4813f0bc41f4800906721bc40fe81f51122027a0a2c3ed0c2d028e004833904e6028c14e407f814611ec03f80b0803b00740a2427387820ee408d423583ca0bd414141a380120ce403bc60d046a01dc40f411b834a068c188811a834f0ad40d3426d84e609b4033417b87ce07440bd40ab80120ce41b3838301550bee0d88644800f0044003810c853f1c04164854c803f007c05cc459017211642df401f803e111c0da40a58ad215ea04fc3cb03320a7a021c0a50085007e0da8387073205cc1e683e90672027c08b801f05f61ecc196401f8012007a04fc173079a0fa4004833906620cbc3d982fd003d004e04f8012875f173416885d483e307e4146828b03e2021a0fcc27f0332021c0fc8290874f0bf41d3408b877e022c14643a7877e0bec043828c873311c40d883df0ae50e4e16a82c70a9109be1b888548253002419c837104de04a442b42dd865e0cc417d843085b31b1c1678538811b0b6416e4013811a004a1c8c2d3058a154a0dac3ed03690e362d081af0b150dde1bb8522862b0b14316423d847a0c5203ec03700f90dde16a866686cb199c166866c867b0b14335432187220e4c033425787221fec12b87b680f70e0c1b3807b046d0ba60d6832081e70e343fb407b81e601ea07cc0f90a0a0b242dd42dd85d21002105c0970f9d075604b879c809b0e3c02641ab8a460b24335404d8eda082c0264147828e06aa0e5c50505aa16da0bdc2dd080903e606d80f880bf05ec0e5805f074d03e607c849b03a9051e0a38659035a186a0eac1d501ba0cf425881b10d360b0c34c433d8f2218ba190c62f059a189a023c0470179075607c809d0f3a161c2d04195877e0f0c24340f9832a075407c40b9867a1702001c0b900fa000c3eb431589221b52014c02907690ba601482e8819700a406542ff8052120a043c029010d0afe0148398811700a40454077805201da00fc029003d04a60148128855700a418a429380520a4a020c029008102a601480a8853f00a42c4429d80521f0a130c02904c10216014808481b300a406c408980520222141c02905050a660148424850b00a4142404b8052012a0bfc02902fd01ae014806a83cb00a43c540678052019a009c029002506660148780828f06c414c40f9832a1a540f286dd033203e40a383c70539051e3728147109603e20f2c19503ca117c07c81950d2a1b944258146853b1134155429b82a608da11ec2d305a214ea0ccc2cf0a7904661e68173064103e607c81990846046207cc0f90b7104de1de83c102ee08dc3c7826681f304dc07c815f81be166a07cc19902320dc407c86e502be1a520f2c53d05921b6a07cc119033204e416280f883c30be431a40f98dd203e434c419d86d6067208cc11903c21b6c161845f0db907860f08118826f0b1409b41e1858a0b2c22f86e6823304640ca81d58db60b0c16486dd01be14f20cac2c50b7504660cc81190db61a4c37186df0dca1a54164853d032a1b840ea8603024206c42e583770c5107561bc815e832b0dac0afc7cb028f06c43144119858a1ba434c81af0cd60b4c29f81b10f3e18b2087c379008e051a07cc1b10c5903ce0a980f903aa046203dc443032a099a037c0290fea0fcc068838707c60d9c17c831f06660ecc20881d5047e1fa4419863501e6001c0af807b00de0eba055c15503c20eaa03cc02906ce0e0c1d581550156043c1ae8079077208da0f0c02907ce1fdc03c8400838b00a40e241d587760794254844a83670be41c7836483370f8c1c784028333066436b82c50da9066616381b2832f0e5c201419585fe04ba0aac3670331052e0ef804c82930e3c3f9407583e20a2a017c075029500a6017802882830dac3e540298052036c0cd8476805b027401687be82730dc43e5402f81ca00a2016c3c3051d00ae0238148805311b401581af005211a2015c02f08fd00a6325802f005a00ac014829b0136050409c8155032e065414e415581ba11441648498827300bc14d846d036204e406e8461059213c20a0c02f053600b40a08155032e0d143274155857612541628498828311b401781b102720aec27682c509e104e6017846d036200b40cb8345027500be01782bf08e504961b987ca8207148c0d685168197032c20387e102f20f0c25a809703260a3c01180130c221ed2065c4070fc205e425a80970326040c00981e1012e064c06581410f49032e1e587e107860ef41e087a702aa101c04b8193020a12dc065879d02f212d4081829f0716038406d81d500260f04092836d06ba0d7c11e87ac824b)))) (q (q (ReplayFast.packedGroup 6 0xf0408c8298828f151c16486f6823308ec3c94105823204141198227045a1c8a05cc215043a086c05c4143844a08643b24119820a046411482210e5d0466393822f0ee1041608281190446089439841198e5a08ac3bb40c581b60312065c38103c1031606580c480ef0d5c03b410986d21f2a082c7730ede08c439241038042080a03bc45b00ed03d61f6835a816f02dc2ec40c78e36084438e40c581ca152a05cc21d042502de16982c50aad022604482d502bd02ae05582d5058e1442055c50f0592181204fc0f50d420b24298408181021474162851a81030b4c164863c80ff14241628506809714cc16486aa80930e4414f403f8a160b242ef402787a20f4c35e401387a605a2004c009007e165a004c3ed010205ec0b58013001200fc06e804900fe009a024c0090026037415d803f07da01240a582d504a9004e01f80090026012c081808181ba0022025c2bb0096025c14881eb01ba031c0d581630cfe0b242944013816e00fc1f680130102060a04ac1a110d902061f687990101004e004803f07da04641e9810507da004c040c1430295004e1f682bb0f32024408c82910212051a004c03f07da027c00480b900fe0a1a004c03f07da05b400481850101002601f8009015605aa004c16d013e00fc004844f012e05640c08025018a025414a801307410616227859282db0fb40e0416b807e163a0acc3d307da129a04fc03f081219d203fc453012e01fa01fc1af0b6206bc01f83ed013e113c0b58419056e05ec0ac416b81ba027c01f844f0bd90566266808c81330b4c04c409f813e06b40ac409f81ba00fc3cc809e820b190419d8146813f0fb404f40f585aa0b1c29a403f835e00fa012c025012e060400987e28147028c15682a70c75028e31582a30c5101261ba848501fe07dc3d5829100920a5a044c519058e147201fc3ed01120414051816b007e03d204cc2c50a6900fe15d809701320a34308829107860a040fb803f03ca064207fc45301fe07e41db416985de05a207ac4a105a61692051c089030a028c29c82d30d5d028e00483d502d6061405180f5088207341f740f585da109c193830502da1f72051c0f5014506160b58101020900fe21f803e82d706b404481598a2a050e16483d8820b02241fe407f83ee050c0c0807f051d02663a4810501321f6430881fd053101f603e81b881130374044410f86ea0cd418b40898bda1dec2d5800907aa0fb41f78441021e0224143410f884e06b408781eb0bfe1a2a087c00907da0c0c251402f820a1d2404c81f503fa0a640c6402b805600bc08740898bfe00940fa8088804f009c29282c70a55050e321845305fa10a204cc435013205ac1e0815880270f0c009408d87ca0232016c143004a00b2035c2f500d5060613f849c82df0fac149416986820c6a0b1c2a707fd02663a482aa8113022404c415f859218ca0a1c025050904a60ef824482130a9c1b04107855205a42ff410382060b4c162852a820719e416485268203025c2de838a818f14b41648684802705dc00981bd053102e630480ab859605ba051c27b0d51027623a8404812b115416784b28097025c274402d813a00b41478107009500761b9801d028502161e88084811702540d7808a813f058c3204099831a064c04c8298812b20fc16988248117022c33882d50a4d022e16982d10a49002600482730f7a002405c408587a60f54340404b82020662004c04b0012007c1c6404b810a032c04580dd0095022e0048339010a03e404582e9010a012c19c8009003e03e404580dd06c901fe14081e48097021406580090672021400f80f90116012c0d6810305aa189a025c339010a002400f80f901160dda004c349001201fc072804a81170bc41cc404b809600241a4807f803e06d2025c0090672012c04282f107320d2406d842080970d1c0048349003e1a4403f800906920d1c00f808501960252004c009003e0ce404583cf009609e2045c04b068e028c04f406d856a09f403a8087033d012e0d18008804f0b5416486728013031c05580dd0156012c042801f00120ce401383e3070e1fd422b832f05ba0cc403681e3011502ae04280ab068e0aec09485cd058e1782055c04b003e0d1c05580c58a5a0b3c346404b810a032c1a3804b068e027a042c0850b72021408483490bad021600f8185071a06140af8185030203140e7810702020bc40048339010a01ac0e541cf830a031419c880d06ea08f20dac5990b6506161a48109058a178a0c0c181062a007c0d6833c830304241a4801f03020b1444c417b85a612820b1c2cb04a5052e23585208233197c0d8861282130314063c00904c103160da833900120acc1b880f9068e0eba055c1af05b1028e0d78470813f007c2ca407f835e1b42036c38904120cc2025c1ad0afd007e025801f001201b405580c502e60404083819902c609ca020c0f307ce05ec020406d809601b400f8339062607f404f827306de028c20b406b83e60c3a025c0ab04e601b400f8339018e031400f833900fe01b40b983e707920b6c08c881503ce012c1ba879f0211012e19c82db02e6058c004848d02f6076c025806b048d01fe055807f04e5046e1328439072a08fa063c369023501fe217801f018a05cc19c82f100da00241f383c907da0dd418782c101c6203403f80c68237052c23e41098a82) (q (ReplayFast.packedGroup 6 0x16143bf8560800f0c843f34005800a001c004c79f00fd001e034800580220c0400c82bb000a082c04b82010521001600c801107da0c0406e801b05760014145829104fe021c07480eb013602b4020828b04fe0f0c00483cb0f4a001c1bd401983aa01ba008c0650022039400880db0a96004406d801907961e0c00d401980220c041d481c4802b005405080730495004600e801f0602009c006802b014e013415b857900ce13e415681ef0e321dcc00c8103004200441038028803300640584067856205bc08b82fe809b00ac01383ed01a615bc1f680d3001a0f2c13e8467059a01b403e402b801a00ac1b98027003a0aca015c34307a60034013801d003e01342bc82a707de1104061806700e213e40f7827705120b4c09880fb030e00ac27f407187d20aec03a83a704be045c0f840678af20a9c1e983ed00fa07b407d80dd003501361f680d303d201340158080809b0de41f680d30686009c1f4801d003e03ec15281b70097095c026402780f20374013821f0095009e03c80dd004e01e400e801f068615e4153806701120814038808b05a613e2045c2bb00ea1072044c5af03621602033c01b01f6019a03cc06f06f21e940a2407190a2140a033c3ef0882109c17581ed0d4a18da00ec01d00cb0fb4001401d803a0394006801d0602010407a402d886e069200ec01d0f3e00b200ec089011e0dcc032801d011605140ae881f01aa070c070826d0182019a00ec089011e0fb4180806902ba01e440f80d50386038406d806700360074038835680cb02241e5843b00c901c607586010266049a032c3ed06020194038807c811f116c006408b86020fb41ab401d81c20072044c3ed06020d6a040c3fd0362147a021c1d10085012e04081b1009501de199831f024608e406c403f807e0b3c096406582ba01dc40f845b06e60f8c03281c901c202a2002c0050221006e00d808900c1006e3d780890116006c2d1408b81120fb416a84a081130394095407584fe01d2042c45f000500760ae801c80fb0b942e7407b86b604d203cc1bf103d01c616680d280df0fb40f480d280d313e416882a10c29014e3bd81b100a50036006846e80c3027c0d8808880af0ad402b402787a60f4417d802680af09f419f8345041a07d414540538bf60abc4204047839a06c4051401980e20062007c3670195000e001879f001d00de2b582cb0acd00be0d280af0f3900b60ea854a800f0be40ce8006801f003c04b807e800f001c0a484a90365009601282e302c20174054402580a6015a007c79d000500261ac80f90172094408280f880070314001400785f20e3c1c283251065000e001808f0011000e00783cd0f0600940038175001201f4016888f000500b60778006804b1e24007400382ea21f401b8002801f00240898097011500263ea8007818a001c092800f0012001c09c802c801f00940038139079a01bc03c800e804b1ef4003400f80f60182003c00f000e00bc0348025027500be007802d80d21bf2007c007011e0024016818f011e06a40bc8047001d00b6004802d07c60be41c7815f066e10440d9819b02a603240e9402d80d2001c016802f0c2a06bc04a402f860e1e6404284a30efa21cc083402d80d20024003842f005a00bc063406981ba001a032c1c70735018e2e882cb0bbd006e0d7858c800f01fc227800700360fd408940078036001c03183e305f20db41c7835f01e20fe200dc0c500ca001c00d83e301ee0ccc04c4065818a01a400383f30fea03440e9806505c6001c03487f507e603440e9806502ae0e1c1f183cd012e06541c54069818a006e00383e30036033c03480bb00aa15b42fb859f0a1a127c2f2812101661d3a034c0630037031400383e3003603dc199401b800e0e3c1f180bd06b60da40ac87c8800f0314034801b000e0fd408c40698202006c031c0c50011006e3dc8007818a001c00d80090abd006e0038009016e01a404b83bd0786027414640078282046c034806302ee0ef41e18137019a01541a98307015615b400d80070169006e0c5801b026902ae045806300d204dc183835300aa05dc1de80cd0786001c0c5801b026a02aa003c28f0326001c40e4063818a1e24034817900c6062c0848009028e0794308811880c701a41e680630237002408d406387820da4031814e80d303140c78097079a052c05b8069001104b61618508825700fc16182cd0b9101fe03f82c905a61742030c367070604b41dc826706ba053421e8259025e0b8c00880610255046e2f282c90a1901e61c1807906ae09ba03cc3cd06ae01e2063c36905e605441ac84490c461fe4303811a800f184400340bd82be0e12022c2170286031a007c179001e011405e4155812e02da080c1010abd03de067829b070603dc11b415186c60d741cb832a828f13f423184c70912139c24584f28227051c16a82c70aad01e603c812d02aa0ee4133409d85ce0272067c40f0226100a066c12b0f1e065a05dc0bb019a033c202414d8f1e054c0e98011092503de0a6840080c70f0c1de80f703b208fc0a8806303b9058e171839c811b0adc046415f871e0f8c0a48157080505561b3838302aa0eac3058011049d05660ef81e080f70e0c1f2807a825b0e0c03dc07b080100de030812d006d026600480b680970264025414b8116123a08cc009091d003e0ba8299001e) (ReplayFast.packedGroup 5 0x92406b8006803f04a4022401b83ee006a00cc013001e11743de835902261434013801a800f001c1204013801e000422e85f2801f00440078017095d003e008802b001e00640088021038a00b413080890026015c2b74013855e007c3f88445085a0f441b780f307ce0d0c102802f036e0bbc009832306fa04542008043004900be1f38383046e10043e481d104b500b62d981b10b0900860078001038a0b0c0104027804e0bdc1cc400f801e0044015c1c501a5008e1f4855906961bbc071802305ad003e008800e804f01ac04383c48033004400c801701a500661cf801100020b0c16582cd0bca007c157801709f201f401d81a706860f4c1f78445081600642d4402190761922008c497001100160f981fb02fd0006008879f000a00040aa879d002300140008481004203740084021800a00042868001000a0b242f2401d85aa01f200dc2d30bb100460e2800501a60004007c2c30bc9001622e8005092e0f1c3c1842e80171e5c0578173005a1292002c00506020f843cb817307c2024c017400580220f84007849700160d3c1f882b90672006c2a5857d0ba6176c2f4805f000a1672005c301100e0ae419c835506320c0407c854b085e00dc14e80bf00be090c00d857d0b56174c2ce81ef001609a4442401b85860b2c2e8401181b60042002c1710009003e1f087a706020c74165800e80230f843d3854a801f15dc07e8566800b09dc002400b81fa2024005842b01060622005c809084e10cc215841501fa056c44282750ef20e8c09f824d023e00cc1bf841f081900161eb804e8003001402d8051006a000401c800b0022007c1f68301021a003c3d7800d08ca037c00d84ad02ca01ea007c00f002f036c01f400f86020044002800100160434006820b0039001600280e5007e036c002400980c60b0c16285d2800b001400883010012024c0dd4009800a0234002830100220514004821f00da05f408b83f6801309f415a87990796029c1f5801b002e03b2002c00f0012001200ec79f0a95003e0ea8005800a0d0c0238011003e0f4c1f78441084e13e42bc81ef058a02940b34005801e21bc002400f86860f4c00780050022007c1f683010af20d6c153801d00e2022c1028088803b0fbc222840b07da034c00c83fc801f0014008801f07da0c04048818100420374029810b068615e41e98027003a0a540db800f01120d5c10782050ead003e1f48077063e077c007402781ba0fb406981b1058615ea010c0050022007c06e83430af20a9c1e983ef088a102c220842706020fb41ad80d300320074184829503d606dc43b836b05d60eec0258088803b0c0401840198362))) (q (ReplayFast.packedGroup 3 0x140018005000e0f8400587ae800f1e74002c01108ba0714002800f058a001a002c001002211740e28013000a0aec07f8007058e01f2009c03b0be5004600881c501a60b0c003400f89f21762003c0130bc9001600780dd038a00140038060802716a40d8857a800f00040e280050f1200ea002c00501ba003a002c1c50026003c22e850d0032001c15b82bf003a1bbc05383c906ea043c40681fb000a0fdc08b83290051001e00c801300460714007845d0a1a00740e2800f002611742b685f9093e015400c82f10a1a0dd4257801b021e0c3c07d87ab002a0ce400f826304d609c41d28433082604fc09e803d023a) (q (ReplayFast.packedGroup 2 0x1415c800a80030014003800108ba002a000c007000a0004006847906a2002a006c007000a000423c800b069a001402e8001000e11e400583e107f6016c02c816280170034240400781ca036c2a58005000e00140008478800f114c1d6400580160014003834d0005001e002800700021e7c04b80488017) (ReplayFast.packedGroup 1 0x18005000203940018005002e0002002c45f0009000e0428003000b0f6c3cb82bd001100061438001010a001c000879f01ce0012000c0070002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12537 : (runProg 6 (evenMask 217) (s12537,get4 s12537 0) p12537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h80 h84 h94 h100 h109 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s12537 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z1761 u100 100),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5240⟩,⟨(R u65 Z422 65),(R u121 Z2119 121),(R (R Z4184 u20 20) u84 84),Z5476⟩,⟨Z899,Z2560,(R (R Z4906 u20 20) u84 84),(R Z5762 u109 109)⟩,⟨(R u121 Z1279 121),Z2852,(R (R Z5083 u20 20) u84 84),(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z70 65),Z1829,Z3762,(R Z5344 u109 109)⟩,⟨(R Z514 u12 12),Z2243,Z4302,(R Z5600 u109 109)⟩,⟨Z1032,Z2634,Z4953,Z6856⟩,⟨(R Z1389 u92 92),(R (R Z2899 u54 54) u64 64),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z1389 u92 92)⟩⟩,⟨⟨Z267,(R Z1923 u109 109),Z3859,Z5380⟩,⟨(R u80 Z679 80),(R Z2289 u100 100),(R Z4376 u100 100),(R Z5626 u109 109)⟩,⟨Z1115,Z2674,(R Z5004 u109 109),Z7226⟩,⟨(R u127 Z1583 127),(R u121 Z2962 121),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u127 Z1583 127)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z2023 71),Z4114,(R Z5435 u109 109)⟩,⟨(R u80 (R u76 Z801 76) 80),(R u127 Z2446 127),Z4528,(R Z5668 u100 100)⟩,⟨(R Z1229 u84 84),(R Z2769 u125 125),(R (R Z5057 u20 20) u84 84),Z7641⟩,⟨(R u65 Z1700 65),(R u121 Z3048 121),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u65 Z1700 65)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1808,(R u127 (R Z3263 u125 125) 127),Z5270⟩,⟨Z472,(R Z2160 u58 58),Z4248,(R Z5485 u109 109)⟩,⟨(R Z911 u84 84),(R (R Z2586 u54 54) u58 58),(R (R (R Z4913 u20 20) u84 84) u109 109),Z5772⟩,⟨(R (R Z1313 u30 30) u58 58),Z2857,(R (R Z5089 u20 20) u84 84),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1833,Z3778,(R Z5353 u100 100)⟩,⟨Z545,Z2253,(R Z4322 u100 100),Z5608⟩,⟨Z1067,Z2649,Z4957,Z6865⟩,⟨Z1393,Z2920,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1393⟩⟩,⟨⟨Z294,(R Z1975 u110 110),Z3875,(R Z5391 u109 109)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u62 (R u46 Z2358 46) 62),(R Z4424 u100 100),Z5633⟩,⟨(R Z1128 u94 94),Z2683,(R Z5013 u109 109),Z7264⟩,⟨(R u127 Z1589 127),(R u126 (R u121 Z2996 121) 126),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u127 Z1589 127)⟩⟩,⟨⟨(R u71 Z361 71),Z2049,(R (R Z4130 u20 20) u84 84),(R Z5444 u100 100)⟩,⟨(R u65 Z840 65),(R (R Z2501 u110 110) u128 128),(R Z4560 u109 109),(R (R Z5685 u100 100) u109 109)⟩,⟨(R Z1233 u84 84),(R u126 Z2803 126),(R (R (R Z5065 u20 20) u84 84) u109 109),Z7713⟩,⟨Z1706,(R u121 Z3059 121),(R (R Z5173 u20 20) u84 84),Z1706⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1819,Z3427,Z5317⟩,⟨(R u76 Z479 76),(R Z2188 u110 110),(R Z4268 u100 100),Z5496⟩,⟨Z915,Z2608,(R Z4929 u109 109),(R Z5821 u109 109)⟩,⟨(R Z1339 u94 94),Z2863,(R (R Z5093 u20 20) u84 84),(R Z1339 u94 94)⟩⟩,⟨⟨Z194,Z1837,Z3824,(R Z5361 u100 100)⟩,⟨(R (R u76 Z596 76) u92 92),Z2269,Z4334,Z5612⟩,⟨Z1074,Z2662,Z4980,Z6879⟩,⟨(R u28 Z1407 28),(R Z2930 u128 128),(R (R Z5123 u20 20) u84 84),(R u28 Z1407 28)⟩⟩,⟨⟨(R u71 Z318 71),(R u71 Z2010 71),Z4058,Z5397⟩,⟨(R u71 Z751 71),(R u62 (R u46 Z2365 46) 62),(R Z4440 u109 109),Z5640⟩,⟨(R u71 Z1167 71),Z2703,(R Z5029 u109 109),Z7364⟩,⟨(R u127 Z1598 127),(R u57 Z3020 57),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u127 Z1598 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z2071,(R (R Z4148 u20 20) u84 84),Z5454⟩,⟨(R u65 Z849 65),(R u121 Z2535 121),(R Z4642 u109 109),Z5710⟩,⟨(R u57 Z1242 57),(R u126 Z2812 126),(R (R Z5075 u20 20) u84 84),Z7810⟩,⟨Z1743,(R (R Z3119 u92 92) u128 128),(R (R Z5180 u20 20) u84 84),Z1743⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1825,Z3570,Z5321⟩,⟨Z483,Z2223,(R Z4282 u109 109),(R (R Z5590 u100 100) u109 109)⟩,⟨(R Z964 u84 84),Z2613,Z4941,Z6694⟩,⟨(R u28 Z1349 28),(R u127 Z2868 127),(R (R Z5099 u20 20) u84 84),(R u28 Z1349 28)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1900,Z3830,Z5371⟩,⟨(R Z647 u109 109),(R u76 Z2278 76),Z4358,(R Z5617 u109 109)⟩,⟨Z1082,Z2666,Z4985,Z6976⟩,⟨(R (R Z1498 u94 94) u125 125),(R u121 Z2955 121),(R (R (R Z5128 u20 20) u84 84) u100 100),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R u71 Z2018 71),(R Z4076 u100 100),(R Z5431 u100 100)⟩,⟨(R u80 (R u76 Z795 76) 80),(R u127 Z2433 127),(R Z4476 u100 100),(R Z5656 u100 100)⟩,⟨(R u71 Z1175 71),(R (R Z2717 u84 84) u100 100),Z5036,Z7598⟩,⟨(R u65 Z1692 65),(R u57 Z3034 57),(R (R Z5155 u20 20) u84 84),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z370 71),(R u57 Z2089 57),(R (R Z4168 u20 20) u84 84),(R Z5465 u109 109)⟩,⟨(R u65 Z856 65),(R u121 Z2544 121),Z4668,Z5732⟩,⟨(R u121 Z1271 121),(R u126 Z2818 126),(R (R Z5079 u20 20) u84 84),(R u121 Z1271 121)⟩,⟨Z1756,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z5190 u20 20) u84 84),Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1762 u100 100),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z5248 u100 100)⟩,⟨Z460,(R u121 Z2123 121),Z4194,(R Z5481 u109 109)⟩,⟨Z907,(R (R Z2581 u54 54) u58 58),(R (R Z4908 u20 20) u84 84),(R Z5764 u109 109)⟩,⟨(R u121 Z1280 121),(R u127 Z2853 127),(R (R Z5084 u20 20) u84 84),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z71 65),Z1830,Z3763,Z5345⟩,⟨(R u76 Z522 76),Z2245,Z4304,Z5601⟩,⟨Z1051,Z2637,(R Z4954 u100 100),Z6858⟩,⟨(R Z1390 u92 92),(R (R Z2900 u54 54) u64 64),(R (R Z5116 u20 20) u84 84),(R Z1390 u92 92)⟩⟩,⟨⟨Z269,Z1924,Z3861,Z5383⟩,⟨(R u80 Z689 80),(R u62 (R u46 Z2351 46) 62),Z4408,(R Z5628 u109 109)⟩,⟨(R Z1124 u94 94),Z2677,Z5006,Z7227⟩,⟨Z1584,(R u121 Z2963 121),(R (R (R Z5135 u20 20) u84 84) u100 100),Z1584⟩⟩,⟨⟨(R u71 Z331 71),Z2030,Z4116,Z5436⟩,⟨(R u80 (R u76 Z802 76) 80),(R Z2449 u109 109),Z4536,(R Z5669 u100 100)⟩,⟨(R Z1230 u84 84),(R Z2770 u125 125),(R (R Z5060 u20 20) u84 84),Z7654⟩,⟨(R u65 Z1701 65),(R u127 (R u121 Z3055 121) 127),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u65 Z1701 65)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1813 u100 100),Z3335,Z5296⟩,⟨Z473,(R Z2183 u110 110),Z4254,(R Z5486 u109 109)⟩,⟨(R Z912 u84 84),Z2596,(R (R Z4914 u20 20) u84 84),Z5777⟩,⟨Z1322,(R u127 Z2859 127),(R (R (R Z5090 u20 20) u84 84) u100 100),Z1322⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1834,Z3783,(R Z5354 u100 100)⟩,⟨(R u80 (R u76 Z573 76) 80),Z2254,Z4326,(R Z5609 u109 109)⟩,⟨Z1070,Z2651,(R Z4958 u109 109),Z6867⟩,⟨(R u28 Z1395 28),(R Z2925 u128 128),(R (R Z5120 u20 20) u84 84),(R u28 Z1395 28)⟩⟩,⟨⟨Z295,(R Z1976 u110 110),Z3881,(R Z5393 u109 109)⟩,⟨(R u80 (R u71 Z740 71) 80),(R u62 (R u46 Z2360 46) 62),Z4428,Z5634⟩,⟨(R u71 Z1158 71),Z2693,Z5014,Z7275⟩,⟨(R u127 Z1592 127),(R u126 (R u121 Z2997 121) 126),(R (R Z5141 u20 20) u84 84),(R u127 Z1592 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z2058,(R (R Z4136 u20 20) u84 84),(R (R Z5446 u100 100) u109 109)⟩,⟨(R u65 Z843 65),(R u57 Z2509 57),Z4580,(R Z5691 u100 100)⟩,⟨(R Z1234 u84 84),(R u126 Z2806 126),(R (R Z5066 u20 20) u84 84),Z7799⟩,⟨Z1712,(R u121 Z3060 121),(R (R Z5175 u20 20) u84 84),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1820,Z3528,Z5318⟩,⟨(R u76 Z480 76),Z2204,Z4270,(R Z5522 u100 100)⟩,⟨(R Z916 u84 84),Z2610,Z4937,(R Z5826 u109 109)⟩,⟨(R (R Z1340 u92 92) u94 94),Z2864,(R (R Z5095 u20 20) u84 84),(R (R Z1340 u92 92) u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1838,Z3827,(R Z5365 u109 109)⟩,⟨Z609,Z2271,Z4344,Z5613⟩,⟨Z1075,Z2663,Z4981,Z6920⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5124 u20 20) u84 84),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z2012 71),Z4062,Z5401⟩,⟨(R u80 (R u76 Z785 76) 80),(R u62 (R u46 Z2367 46) 62),Z4456,Z5648⟩,⟨(R u71 Z1169 71),(R Z2714 u84 84),(R Z5030 u109 109),Z7510⟩,⟨Z1600,(R u57 Z3021 57),(R (R Z5150 u20 20) u84 84),Z1600⟩⟩,⟨⟨(R u71 Z367 71),Z2072,(R (R Z4150 u20 20) u84 84),(R Z5456 u109 109)⟩,⟨(R u65 Z851 65),(R u121 Z2538 121),(R Z4644 u109 109),Z5715⟩,⟨(R u121 Z1265 121),(R u126 Z2813 126),(R (R (R Z5076 u20 20) u84 84) u100 100),Z7813⟩,⟨Z1744,(R (R Z3120 u92 92) u128 128),(R (R Z5181 u20 20) u84 84),Z1744⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1826,Z3620,(R Z5340 u100 100)⟩,⟨Z484,Z2238,Z4286,(R Z5591 u100 100)⟩,⟨(R Z966 u84 84),Z2623,Z4942,Z6831⟩,⟨Z1355,(R u127 Z2869 127),(R (R Z5100 u20 20) u84 84),Z1355⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1903,Z3833,Z5373⟩,⟨(R Z649 u109 109),(R u76 Z2281 76),Z4360,Z5618⟩,⟨Z1088,Z2667,(R Z4991 u100 100),Z6980⟩,⟨Z1554,(R u121 Z2956 121),(R (R (R (R Z5130 u20 20) u84 84) u100 100) u109 109),Z1554⟩⟩,⟨⟨(R u71 Z325 71),(R u71 Z2019 71),Z4084,Z5432⟩,⟨(R u80 (R u76 Z796 76) 80),(R u127 Z2435 127),(R Z4488 u100 100),(R (R Z5664 u100 100) u109 109)⟩,⟨Z1197,(R (R Z2718 u84 84) u100 100),Z5038,Z7615⟩,⟨(R u65 Z1694 65),(R u127 (R u121 Z3045 121) 127),(R (R Z5158 u20 20) u84 84),(R u65 Z1694 65)⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z2095 57),(R (R Z4176 u20 20) u84 84),Z5466⟩,⟨Z864,(R u121 Z2547 121),Z4712,Z5735⟩,⟨(R u121 Z1274 121),Z2821,(R (R (R Z5080 u20 20) u84 84) u109 109),(R u121 Z1274 121)⟩,⟨Z1757,(R u127 Z3254 127),(R Z5200 u109 109),Z1757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1773,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z5260 u109 109)⟩,⟨(R u76 Z469 76),(R u121 Z2125 121),Z4196,(R Z5482 u109 109)⟩,⟨Z908,(R (R Z2582 u54 54) u58 58),(R (R (R Z4909 u20 20) u84 84) u100 100),(R Z5765 u109 109)⟩,⟨Z1288,Z2854,(R (R Z5085 u20 20) u84 84),Z1288⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1831,Z3775,Z5346⟩,⟨(R u76 Z525 76),Z2248,Z4306,Z5603⟩,⟨Z1058,Z2642,Z4955,Z6859⟩,⟨(R Z1391 u92 92),(R (R Z2904 u54 54) u64 64),(R (R Z5117 u20 20) u84 84),(R Z1391 u92 92)⟩⟩,⟨⟨Z291,(R Z1971 u110 110),Z3862,Z5385⟩,⟨(R (R Z703 u94 94) u110 110),(R u62 (R u46 Z2354 46) 62),Z4412,(R Z5630 u109 109)⟩,⟨(R Z1126 u94 94),Z2678,Z5009,Z7258⟩,⟨(R u127 Z1586 127),(R (R u121 Z2964 121) u125 125),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u127 Z1586 127)⟩⟩,⟨⟨(R u71 Z332 71),Z2041,(R (R Z4124 u20 20) u84 84),Z5437⟩,⟨(R u80 (R u76 Z803 76) 80),(R (R Z2479 u16 16) u64 64),Z4544,(R Z5670 u100 100)⟩,⟨(R Z1231 u84 84),(R Z2771 u125 125),(R (R Z5062 u20 20) u84 84),Z7705⟩,⟨(R u65 Z1703 65),(R u127 (R u121 Z3056 121) 127),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u65 Z1703 65)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1814 u100 100),Z3378,(R Z5315 u100 100)⟩,⟨Z476,(R Z2185 u110 110),Z4262,Z5488⟩,⟨(R Z913 u84 84),Z2598,(R (R Z4919 u20 20) u84 84),Z5800⟩,⟨(R (R Z1336 u92 92) u94 94),(R u127 Z2860 127),(R (R Z5091 u20 20) u84 84),(R (R Z1336 u92 92) u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1835,Z3789,(R (R Z5355 u100 100) u109 109)⟩,⟨(R u76 Z574 76),Z2256,Z4328,Z5610⟩,⟨Z1072,Z2660,Z4960,Z6874⟩,⟨(R u28 Z1398 28),(R Z2926 u128 128),(R (R Z5121 u20 20) u84 84),(R u28 Z1398 28)⟩⟩,⟨⟨Z298,(R u7 Z1987 7),(R (R Z4050 u20 20) u84 84),(R Z5394 u109 109)⟩,⟨(R u71 Z745 71),(R u62 (R u46 Z2362 46) 62),Z4432,Z5635⟩,⟨(R u71 Z1163 71),Z2694,Z5015,Z7291⟩,⟨(R u127 Z1595 127),(R u126 (R u121 Z2998 121) 126),(R (R Z5142 u20 20) u84 84),(R u127 Z1595 127)⟩⟩,⟨⟨(R u71 Z363 71),Z2059,(R (R Z4138 u20 20) u84 84),(R Z5447 u100 100)⟩,⟨(R u65 Z845 65),(R u57 Z2512 57),Z4582,(R Z5699 u100 100)⟩,⟨Z1235,(R u126 Z2807 126),(R (R Z5071 u20 20) u84 84),Z7801⟩,⟨Z1724,Z3071,(R (R Z5176 u20 20) u84 84),Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1821,Z3534,(R Z5319 u109 109)⟩,⟨(R u76 Z481 76),Z2220,Z4274,(R Z5588 u100 100)⟩,⟨Z917,Z2611,Z4939,Z5841⟩,⟨(R u28 Z1346 28),(R u127 Z2865 127),(R (R Z5096 u20 20) u84 84),(R u28 Z1346 28)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1874,Z3828,Z5366⟩,⟨Z628,(R u76 Z2272 76),Z4346,Z5614⟩,⟨Z1077,Z2664,(R Z4983 u109 109),Z6957⟩,⟨(R (R Z1496 u94 94) u125 125),(R u121 Z2949 121),(R (R Z5125 u20 20) u84 84),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z2013 71),Z4064,Z5405⟩,⟨(R u80 (R u76 Z790 76) 80),(R u62 (R u46 Z2368 46) 62),Z4462,(R Z5653 u100 100)⟩,⟨(R u71 Z1171 71),(R (R Z2715 u84 84) u100 100),(R Z5032 u109 109),Z7520⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z3022 57),(R (R Z5151 u20 20) u84 84),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z2083,(R (R (R Z4160 u20 20) u84 84) u109 109),Z5457⟩,⟨(R u65 Z853 65),(R u121 Z2541 121),Z4656,(R Z5725 u109 109)⟩,⟨(R u121 Z1268 121),(R u126 Z2815 126),(R (R Z5077 u20 20) u84 84),Z7828⟩,⟨Z1746,(R Z3121 u92 92),(R (R Z5184 u20 20) u84 84),Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1827,Z3708,Z5341⟩,⟨Z485,Z2239,Z4288,(R Z5596 u100 100)⟩,⟨Z1023,Z2629,(R Z4944 u109 109),Z6832⟩,⟨Z1378,Z2874,(R (R Z5108 u20 20) u84 84),Z1378⟩⟩,⟨⟨Z247,Z1909,Z3835,(R Z5374 u109 109)⟩,⟨(R Z651 u109 109),(R u76 Z2284 76),Z4362,Z5620⟩,⟨(R (R Z1098 u30 30) u54 54),Z2668,(R Z4992 u100 100),Z6990⟩,⟨Z1555,(R u121 Z2957 121),(R (R (R Z5131 u20 20) u84 84) u100 100),Z1555⟩⟩,⟨⟨(R u71 Z326 71),(R u71 Z2021 71),(R Z4092 u109 109),Z5433⟩,⟨(R u80 (R u76 Z797 76) 80),(R u127 Z2437 127),(R Z4500 u100 100),(R Z5665 u100 100)⟩,⟨Z1223,(R Z2766 u125 125),Z5039,Z7634⟩,⟨(R u65 Z1695 65),(R u121 Z3046 121),(R (R Z5163 u20 20) u84 84),(R u65 Z1695 65)⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z2112 121),(R (R Z4180 u20 20) u84 84),Z5471⟩,⟨Z882,(R u121 Z2548 121),Z4716,Z5736⟩,⟨(R u121 Z1276 121),Z2825,(R (R Z5081 u20 20) u84 84),(R u121 Z1276 121)⟩,⟨Z1758,(R u127 Z3255 127),(R Z5214 u109 109),Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1805,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5269 u109 109)⟩,⟨(R u76 Z470 76),(R u46 Z2154 46),Z4204,(R Z5484 u109 109)⟩,⟨Z910,(R (R Z2585 u54 54) u58 58),(R (R Z4911 u20 20) u84 84),(R Z5766 u109 109)⟩,⟨(R u28 Z1302 28),(R u127 Z2856 127),(R (R Z5086 u20 20) u84 84),(R u28 Z1302 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1832,Z3776,(R Z5352 u100 100)⟩,⟨(R u76 Z529 76),Z2250,Z4318,Z5606⟩,⟨Z1064,Z2647,Z4956,Z6861⟩,⟨(R Z1392 u92 92),Z2905,(R (R Z5118 u20 20) u84 84),(R Z1392 u92 92)⟩⟩,⟨⟨Z293,(R Z1974 u110 110),Z3863,(R Z5390 u109 109)⟩,⟨(R u7 Z716 7),(R u62 (R u46 Z2356 46) 62),Z4416,Z5632⟩,⟨(R Z1127 u94 94),Z2680,Z5010,Z7262⟩,⟨(R u127 Z1588 127),(R u126 (R u121 Z2992 121) 126),(R (R Z5138 u20 20) u84 84),(R u127 Z1588 127)⟩⟩,⟨⟨(R u71 Z333 71),Z2047,(R (R Z4128 u20 20) u84 84),(R Z5443 u100 100)⟩,⟨(R u80 Z808 80),(R u80 Z2487 80),Z4548,(R (R Z5680 u100 100) u109 109)⟩,⟨Z1232,(R u126 Z2800 126),(R (R Z5063 u20 20) u84 84),Z7707⟩,⟨(R u65 Z1704 65),(R u127 (R u121 Z3057 121) 127),(R (R Z5172 u20 20) u84 84),(R u65 Z1704 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1815 u100 100),Z3386,Z5316⟩,⟨(R u76 Z478 76),(R Z2187 u110 110),(R Z4266 u100 100),Z5492⟩,⟨(R Z914 u84 84),Z2607,Z4926,(R Z5819 u109 109)⟩,⟨(R (R Z1337 u92 92) u94 94),(R u127 Z2862 127),(R (R Z5092 u20 20) u84 84),(R (R Z1337 u92 92) u94 94)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1836,Z3823,(R Z5356 u100 100)⟩,⟨(R u76 Z576 76),Z2259,Z4330,Z5611⟩,⟨Z1073,Z2661,Z4964,Z6876⟩,⟨(R u28 Z1401 28),(R Z2928 u128 128),(R (R Z5122 u20 20) u84 84),(R u28 Z1401 28)⟩⟩,⟨⟨(R u7 Z317 7),(R u71 Z2007 71),Z4056,(R Z5395 u109 109)⟩,⟨(R u71 Z746 71),(R u62 (R u46 Z2364 46) 62),(R Z4438 u109 109),Z5636⟩,⟨(R u71 Z1165 71),Z2697,Z5019,Z7332⟩,⟨(R u127 Z1597 127),Z3018,(R (R Z5146 u20 20) u84 84),(R u127 Z1597 127)⟩⟩,⟨⟨(R u71 Z364 71),Z2070,(R (R Z4140 u20 20) u84 84),(R Z5452 u100 100)⟩,⟨(R u65 Z847 65),(R u57 Z2518 57),(R Z4624 u109 109),(R Z5709 u109 109)⟩,⟨(R u57 Z1239 57),(R u126 Z2809 126),(R (R Z5073 u20 20) u84 84),Z7808⟩,⟨Z1726,(R (R Z3092 u58 58) u64 64),(R (R Z5178 u20 20) u84 84),Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1822,Z3563,Z5320⟩,⟨(R u76 Z482 76),Z2222,Z4278,(R Z5589 u100 100)⟩,⟨Z958,Z2612,(R Z4940 u100 100),Z5848⟩,⟨(R u28 Z1347 28),(R u127 Z2866 127),(R (R Z5098 u20 20) u84 84),(R u28 Z1347 28)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1879,Z3829,Z5368⟩,⟨Z631,(R u76 Z2275 76),Z4350,Z5615⟩,⟨Z1079,Z2665,Z4984,Z6971⟩,⟨(R (R Z1497 u94 94) u125 125),(R u121 Z2953 121),(R (R (R Z5127 u20 20) u84 84) u100 100),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z2016 71),Z4072,Z5413⟩,⟨(R u80 (R u76 Z791 76) 80),Z2402,(R Z4472 u100 100),(R (R Z5655 u100 100) u109 109)⟩,⟨(R u71 Z1172 71),(R (R Z2716 u84 84) u100 100),(R Z5034 u109 109),Z7550⟩,⟨(R u65 Z1689 65),(R u57 Z3032 57),(R (R Z5154 u20 20) u84 84),(R u65 Z1689 65)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R u57 Z2086 57),(R (R Z4162 u20 20) u84 84),Z5462⟩,⟨(R u65 Z854 65),(R u121 Z2542 121),Z4666,(R Z5730 u109 109)⟩,⟨(R u121 Z1270 121),(R u126 Z2816 126),(R (R Z5078 u20 20) u84 84),Z7844⟩,⟨Z1755,(R (R Z3123 u92 92) u128 128),(R (R Z5188 u20 20) u84 84),Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1828,Z3756,Z5342⟩,⟨Z486,Z2242,Z4294,Z5598⟩,⟨Z1025,Z2632,Z4945,Z6834⟩,⟨(R Z1388 u92 92),Z2878,(R (R Z5113 u20 20) u84 84),(R Z1388 u92 92)⟩⟩,⟨⟨Z263,(R Z1919 u109 109),Z3858,Z5375⟩,⟨Z652,(R u76 Z2287 76),Z4372,(R Z5625 u109 109)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2671,(R (R Z4994 u100 100) u109 109),Z7220⟩,⟨Z1580,(R u121 Z2961 121),(R (R (R Z5132 u20 20) u84 84) u100 100),Z1580⟩⟩,⟨⟨(R u71 Z329 71),(R u71 Z2022 71),Z4096,Z5434⟩,⟨(R u80 Z800 80),(R u127 Z2444 127),(R Z4524 u109 109),(R Z5666 u100 100)⟩,⟨Z1224,(R Z2767 u125 125),Z5040,Z7637⟩,⟨(R u65 Z1698 65),(R u121 Z3047 121),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z421 65),(R u121 Z2117 121),(R (R Z4182 u20 20) u84 84),(R Z5473 u109 109)⟩,⟨Z897,(R u121 Z2550 121),(R (R Z4905 u20 20) u84 84),(R Z5761 u109 109)⟩,⟨(R u121 Z1277 121),(R Z2851 u63 63),(R (R Z5082 u20 20) u84 84),(R u121 Z1277 121)⟩,⟨(R Z1760 u100 100),(R u127 Z3256 127),Z5237,(R Z1760 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12537 ok12537)
