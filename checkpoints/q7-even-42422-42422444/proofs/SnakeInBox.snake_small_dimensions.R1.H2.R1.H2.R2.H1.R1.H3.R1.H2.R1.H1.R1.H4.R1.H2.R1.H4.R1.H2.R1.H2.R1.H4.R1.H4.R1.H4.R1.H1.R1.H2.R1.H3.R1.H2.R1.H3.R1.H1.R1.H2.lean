import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s21269 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8412634130898297126964) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 1103492970386636836) (lf 3691421747) (lf 3691421747)) (lf 14967038111) (lf 3342673)) (node (node (lf 1543675923) (lf 9371972910223507357750) (lf 1543675923) (lf 1543675923)) (node (lf 105015911309487) (lf 7969849215037097885734) (lf 105015911309487) (lf 105015911309487)) (lf 1941613) (lf 3473791)) (node (node (lf 86321998758028) (lf 15704457322) (lf 86321998758028) (lf 86321998758028)) (lf 130306155323595) (lf 2007251) (lf 8412634117704157593628)) (node (node (lf 3288670247) (lf 1080992561483350122) (lf 3288670247) (lf 3288670247)) (lf 1098997070630109380) (lf 17248952545) (lf 98967589650476))) (node (node (node (lf 581639) (lf 963869284357554228) (lf 581639) (lf 581639)) (node (lf 134152566636692) (lf 1103500668712976446) (lf 134152566636692) (lf 134152566636692)) (lf 141302345490593) (lf 3490145)) (node (node (lf 12147990677) (lf 918836586618650682) (lf 12147990677) (lf 12147990677)) (lf 1613893) (lf 16175177933) (lf 128653061865496)) (node (node (lf 14966579355) (lf 1035940072535146572) (lf 14966579355) (lf 14966579355)) (lf 7449731147) (lf 2007221) (lf 11543085096)) (node (node (lf 128655344107691) (lf 1103463281961631756) (lf 128655344107691) (lf 128655344107691)) (lf 1777753) (lf 3277077) (lf 123156845821996))) (node (node (node (lf 13758505101) (lf 7822257256844736544822) (lf 13758505101) (lf 13758505101)) (node (lf 8120623145) (lf 6493929528659879837704) (lf 8120623145) (lf 8120623145)) (lf 13134604257418382426148) (lf 3506539)) (node (node (lf 119307280507029) (lf 126457528238156) (lf 119307280507029) (lf 119307280507029)) (lf 14430101703) (lf 140203907735727) (lf 1008892084880736284)) (node (node (lf 1008894837821505680) (lf 1026937271326900308) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14027448525) (lf 16577650871) (lf 918836583665713192)) (node (node (lf 95119232770189) (lf 1103466581033435156) (lf 95119232770189) (lf 95119232770189)) (lf 14564384921) (lf 3457325) (lf 9371900847131911159852))) (node (node (node (lf 1695919) (lf 8265060179407863906358) (lf 1695919) (lf 1695919)) (node (lf 105015911211163) (lf 7010456383720266088468) (lf 105015911211163) (lf 105015911211163)) (lf 1892581) (lf 3449251)) (node (node (lf 102265185861787) (lf 128657222615126) (lf 102265185861787) (lf 102265185861787)) (lf 99740291179273090748661770) (lf 17248952529) (lf 102265050841116)) (node (node (lf 125906229502117) (lf 1080981566367072342) (lf 125906229502117) (lf 125906229502117)) (lf 8855446076609906966672) (lf 2089087) (lf 1026932871938015272)) (node (node (lf 12819226795) (lf 1103469879971020826) (lf 12819226795) (lf 12819226795)) (lf 6241820701) (lf 3350935) (lf 819754096281436212)))) (node (node (node (node (lf 1351817) (lf 9371864822732938641460) (lf 1351817) (lf 1351817)) (node (lf 12550840499) (lf 792724801734443046) (lf 12550840499) (lf 12550840499)) (lf 9371954918370892693662) (lf 3473749)) (node (node (lf 29139004497941) (lf 112162668904506) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551866527) (lf 7231979457584931782704) (lf 140200551866527) (lf 140200551866527)) (lf 7315742765) (lf 85772107743256)) (node (node (lf 2214846487) (lf 17046683768) (lf 2214846487) (lf 2214846487)) (lf 1062963875027697860) (lf 2023603) (lf 8486457122796149047324)) (node (node (lf 3288670217) (lf 1103469878763061256) (lf 3288670217) (lf 3288670217)) (lf 1098997070629994644) (lf 3482023) (lf 8633886968994110799916))) (node (node (node (lf 1188972293469052934) (lf 8486529193584326639668) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3691307031) (lf 1103512763743715396) (lf 3691307031) (lf 3691307031)) (lf 1153045214564843680) (lf 3424613)) (node (node (lf 1237015) (lf 8412724206189379584058) (lf 1237015) (lf 1237015)) (lf 15369609413) (lf 15906480301) (lf 8633995044390051610648)) (node (node (lf 1318945) (lf 1080976068808933452) (lf 1318945) (lf 1318945)) (lf 16040730831) (lf 8121147447) (lf 1080958476085461032)) (node (node (lf 33538393350187) (lf 1103472078054785036) (lf 33538393350187) (lf 33538393350187)) (lf 66526963769431) (lf 3195163) (lf 131952938975276))) (node (node (node (lf 11611119757) (lf 112162400469046) (lf 11611119757) (lf 11611119757)) (node (lf 8120606745) (lf 7969741112153366380552) (lf 8120606745) (lf 8120606745)) (lf 15369789605) (lf 3441009)) (node (node (lf 119307817394325) (lf 139651667968076) (lf 119307817394325) (lf 119307817394325)) (lf 1630405) (lf 140203773485263) (lf 774704905868115996)) (node (node (lf 2885984291) (lf 1053958869091172436) (lf 2885984291) (lf 2885984291)) (lf 16174948559) (lf 1007723) (lf 13690830888)) (node (node (lf 1062944631225090188) (lf 1103475377126588436) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101272217) (lf 3473717) (lf 1008900882584829996))) (node (node (node (lf 2214731785) (lf 8265096208204882935862) (lf 2214731785) (lf 2214731785)) (node (lf 102816283967642) (lf 7010555462912068419604) (lf 102816283967642) (lf 102816283967642)) (lf 61030211084387) (lf 3219847)) (node (node (lf 15944730714125) (lf 125359358771296) (lf 15944730714125) (lf 15944730714125)) (lf 15772262603) (lf 1007735) (lf 112160655638556)) (node (node (lf 1368103) (lf 9371972933313251541088) (lf 1368103) (lf 1368103)) (lf 1745107) (lf 14093884496544902398014) (lf 1008922871206674472)) (node (node (lf 16040583343) (lf 1103472079396962336) (lf 16040583343) (lf 16040583343)) (lf 53332690001951) (lf 3227975) (lf 837768494790950964)))) (node (node (node (node (lf 1613965) (lf 8486457135990288580660) (lf 1613965) (lf 1613965)) (node (lf 4094074917) (lf 1103489672254357546) (lf 4094074917) (lf 4094074917)) (lf 53332689952801) (lf 3408215)) (node (node (lf 10182836931263069331474) (lf 125356808634426) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1144019321196298414) (lf 7315693645) (lf 98966247473176)) (node (node (lf 4228112407) (lf 8412724216084984234060) (lf 4228112407) (lf 4228112407)) (lf 1062963875027648652) (lf 1108019663920054450) (lf 8634085118581622439964)) (node (node (lf 90067113590792198824411146) (lf 1103489669972656136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 103367511432038939215151126) (lf 3211529) (lf 8412535047308448284716))) (node (node (node (lf 221195) (lf 8855473082258443518004) (lf 221195) (lf 221195)) (node (lf 1107989974220161190) (lf 1103512764146368586) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7181475939) (lf 3359079)) (node (node (lf 100066162573463) (lf 1035930176930496570) (lf 100066162573463) (lf 100066162573463)) (lf 1876165) (lf 69826572574823) (lf 8634031073187070640152)) (node (node (lf 123705863954589) (lf 963886876543598676) (lf 123705863954589) (lf 123705863954589)) (lf 14966972615) (lf 7986798679) (lf 954862082686615592)) (node (node (lf 33538393350181) (lf 1103486371706159116) (lf 33538393350181) (lf 33538393350181)) (lf 53332287332377) (lf 3195173) (lf 8265060173910305767468))) (node (node (node (lf 918828892453732493) (lf 125356540198966) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1531963) (lf 7969930263337716285448) (lf 1531963) (lf 1531963)) (lf 61029808136231) (lf 3391859)) (node (node (lf 972861642219094152) (lf 126458065109076) (lf 972861642219094152) (lf 972861642219094152)) (lf 1777861) (lf 1974385) (lf 8264952078723155656732)) (node (node (lf 3422904355) (lf 8634085150467459645526) (lf 3422904355) (lf 3422904355)) (lf 14027432081) (lf 958557) (lf 15301640232)) (node (node (lf 7449468971) (lf 1103490770289606676) (lf 7449468971) (lf 7449468971)) (lf 14899888330) (lf 3178809) (lf 1035922480349102124))) (node (node (node (lf 10805715085) (lf 8265105215404137693238) (lf 10805715085) (lf 10805715085)) (node (lf 4094074925) (lf 7010483408616565243930) (lf 4094074925) (lf 4094074925)) (lf 109412288176133265261412394) (lf 3441021)) (node (node (lf 85837127663781805736280084) (lf 126459138850916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 44535388921925) (lf 1007699) (lf 125354795368476)) (node (node (lf 88859811084653856798556166) (lf 8855491123045232099428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 51132995625029) (lf 140203773386943) (lf 123153356161064)) (node (node (lf 132503030849709) (lf 1103503965234642976) (lf 132503030849709) (lf 132503030849709)) (lf 17114603743) (lf 3244363) (lf 123157382692916)))) (node (node (node (node (lf 882795696851353736) (lf 9371900851529957670964) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 99517816152213) (lf 936845487771353136) (lf 99517816152213) (lf 99517816152213)) (lf 12986944728738600452128) (lf 3293535)) (node (node (lf 117108525703317) (lf 12483231802) (lf 117108525703317) (lf 117108525703317)) (lf 4765294659) (lf 15906726117) (lf 8633913979596758794264)) (node (node (lf 12819112095) (lf 8855464088253328293964) (lf 12819112095) (lf 12819112095)) (lf 6376005711) (lf 958549) (lf 1026906485001322524)) (node (node (lf 129205167038635) (lf 1103500665089097736) (lf 129205167038635) (lf 129205167038635)) (lf 9076798002144061571222) (lf 3195149) (lf 837764096744439852))) (node (node (node (lf 42334217805837) (lf 1080962874669400116) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421737) (lf 1103512764549021776) (lf 3691421737) (lf 3691421737)) (lf 15772475619) (lf 3359083)) (node (node (lf 1677910037) (lf 116561923440716) (lf 1677910037) (lf 1677910037)) (lf 15369674949) (lf 132507192090831) (lf 1008889887468552216)) (node (node (lf 123705863938193) (lf 1008922872817385556) (lf 123705863938193) (lf 123705863938193)) (lf 1712209) (lf 17114783959) (lf 12214255656)) (node (node (lf 90673421238057828838834188) (lf 1103496267310956556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14564384981) (lf 3309863) (lf 918828890037256236))) (node (node (node (lf 1433745) (lf 12214796342) (lf 1433745) (lf 1433745)) (node (lf 94905178124558541550665754) (lf 7010483400919983849484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911015) (lf 3252619)) (node (node (lf 10404098780955983101962) (lf 139652204838996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1777801) (lf 16175194289) (lf 7527091322972686172188)) (node (node (lf 55528894308389) (lf 8855464093750886432854) (lf 55528894308389) (lf 55528894308389)) (lf 16175079633) (lf 14020074998952721350716) (lf 983080)) (node (node (lf 11879702695) (lf 1103503964429336596) (lf 11879702695) (lf 11879702695)) (lf 6510321749) (lf 3522875) (lf 1080958476622889004))) (node (node (node (lf 11879456905) (lf 8412724203990356328502) (lf 11879456905) (lf 11879456905)) (node (lf 69823216705591) (lf 7969786163542802956324) (lf 69823216705591) (lf 69823216705591)) (lf 1071986469458690250) (lf 3359103)) (node (node (lf 88521223397517) (lf 139653278580836) (lf 88521223397517) (lf 88521223397517)) (lf 44535388872717) (lf 679987) (lf 10469965852)) (node (node (lf 15436529831) (lf 9372026978707803340900) (lf 15436529831) (lf 15436529831)) (lf 102762974726248130400632900) (lf 1153061708313116862) (lf 1080992560946429992)) (node (node (lf 1080961229026328720) (lf 792723702625468452) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 140202833862863) (lf 3539277) (lf 131953475846196))))) (node (node (node (node (node (lf 548899) (lf 8486421107193269551156) (lf 548899) (lf 548899)) (node (lf 3959857203) (lf 1103496268921569316) (lf 3959857203) (lf 3959857203)) (lf 17114587343) (lf 3375445)) (node (node (lf 1812111379) (lf 1035927977907241014) (lf 1812111379) (lf 1812111379)) (node (lf 105015911309471) (lf 7969930279830390702118) (lf 105015911309471) (lf 105015911309471)) (lf 7584194667) (lf 3506559)) (node (node (lf 87971467526284) (lf 139653681234026) (lf 87971467526284) (lf 87971467526284)) (lf 114912724082829) (lf 2007219) (lf 8633995046589074866204)) (node (node (lf 2751782921) (lf 1144042956669255786) (lf 2751782921) (lf 2751782921)) (lf 1098997070630109332) (lf 141304291786976) (lf 7527082324569524437036))) (node (node (node (lf 1122313) (lf 8486511179185817124916) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1103492972534120516) (lf 1499191) (lf 1499191)) (lf 1153045214564909264) (lf 3514795)) (node (node (lf 14295474325) (lf 8265096210403906191418) (lf 14295474325) (lf 14295474325)) (lf 55531042086981) (lf 16175177901) (lf 131951596797976)) (node (node (lf 12819095703) (lf 8855491109851092566092) (lf 12819095703) (lf 12819095703)) (lf 7449862223) (lf 8523817079) (lf 918828887084204072)) (node (node (lf 128655344124075) (lf 1103464381473275916) (lf 128655344124075) (lf 128655344124075)) (lf 53332287348821) (lf 3162391) (lf 125355869110316))) (node (node (node (lf 95118293082253) (lf 8264979114614571089974) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120623129) (lf 7674584199774221926408) (lf 8120623129) (lf 8120623129)) (lf 13134604253569890156580) (lf 3285391)) (node (node (lf 88520954929289) (lf 128656551526476) (lf 88520954929289) (lf 88520954929289)) (lf 15503909063) (lf 140203773485287) (lf 85769960357916)) (node (node (lf 1008894837821472912) (lf 9371972926716181774420) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 123709085573325) (lf 8121147481) (lf 1053944574500093992)) (node (node (lf 97318390243469) (lf 1103469879568367636) (lf 97318390243469) (lf 97318390243469)) (lf 15101272277) (lf 3522861) (lf 8634040091381441675308))) (node (node (node (lf 113261375897744) (lf 8412634131997808754742) (lf 113261375897744) (lf 113261375897744)) (node (lf 104466155454634) (lf 7010483405318030360596) (lf 104466155454634) (lf 104466155454634)) (lf 1974503) (lf 3473785)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 12175328513094792527882) (lf 16174948529) (lf 8412553052910864777244)) (node (node (lf 15369347237) (lf 8634103170363527299168) (lf 15369347237) (lf 15369347237)) (lf 1728595) (lf 69826438225983) (lf 1080976068271767592)) (node (node (lf 16040452267) (lf 1103472078994309146) (lf 16040452267) (lf 16040452267)) (lf 6241755165) (lf 3547567) (lf 102266661453876)))) (node (node (node (node (lf 1613961) (lf 7896161325630509187124) (lf 1613961) (lf 1613961)) (node (lf 12550856883) (lf 1103489671985922086) (lf 12550856883) (lf 12550856883)) (lf 1843297) (lf 3490133)) (node (node (lf 46731190542357) (lf 116560715481146) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200551833775) (lf 8781623070961850581072) (lf 140200551833775) (lf 140200551833775)) (lf 7584194661) (lf 8486204919017992585240)) (node (node (lf 4228128799) (lf 8265096220299510841420) (lf 4228128799) (lf 4228128799)) (lf 936861435992506508) (lf 1859795) (lf 8634031075386093895708)) (node (node (lf 10920688686960707141640) (lf 1103472077786349576) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 52232775721043) (lf 3514795) (lf 810742498980167724))) (node (node (node (lf 1253513) (lf 8634103146174271488052) (lf 1253513) (lf 1253513)) (node (lf 93696104730988573316399126) (lf 1103500669249847366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1153045214162190496) (lf 3457381)) (node (node (lf 84022336846697872777953286) (lf 8855464078357723643962) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1679557) (lf 1957999) (lf 7896161310237346398232)) (node (node (lf 53328528777241) (lf 8265105231896812109908) (lf 53328528777241) (lf 53328528777241)) (lf 13893198023) (lf 8523800679) (lf 94566053412904)) (node (node (lf 26941055131661) (lf 1103475376589717516) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348761) (lf 3490077) (lf 11543707692))) (node (node (node (lf 13758603405) (lf 116560447045686) (lf 13758603405) (lf 13758603405)) (node (lf 8120508441) (lf 7010555456314998652936) (lf 8120508441) (lf 8120508441)) (lf 15369543845) (lf 3457393)) (node (node (lf 720660063086346376) (lf 117661971955796) (lf 720660063086346376) (lf 720660063086346376)) (lf 1712327) (lf 140203773485231) (lf 98966515908636)) (node (node (lf 3422855203) (lf 9371999948313946046548) (lf 3422855203) (lf 3422855203)) (lf 132506252353743) (lf 1007675) (lf 14227767336)) (node (node (lf 1062946280693858444) (lf 792714906532446228) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1008925627905638552) (lf 3506485) (lf 8634103141776224976940))) (node (node (node (lf 5435957257) (lf 8412670160794827784246) (lf 5435957257) (lf 5435957257)) (node (lf 4094124085) (lf 6494001593950499291158) (lf 4094124085) (lf 4094124085)) (lf 61030076604459) (lf 3375485)) (node (node (lf 18143888187405) (lf 128657893703776) (lf 18143888187405) (lf 18143888187405)) (lf 15772278987) (lf 974947) (lf 116558702215196)) (node (node (lf 56627600613411) (lf 1035951067651424352) (lf 56627600613411) (lf 56627600613411)) (lf 1761491) (lf 14093884496544365527102) (lf 116556286296104)) (node (node (lf 1450033) (lf 1103489671583268896) (lf 1450033) (lf 1450033)) (lf 12913153249393488019486) (lf 3293511) (lf 112162266251316)))) (node (node (node (node (lf 1351829) (lf 8634031088580233429044) (lf 1351829) (lf 1351829)) (node (lf 4094074901) (lf 1103492970789290026) (lf 4094074901) (lf 4094074901)) (lf 53332287299617) (lf 3490135)) (node (node (lf 10182981059645284720658) (lf 126456320278586) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1144019321196298398) (lf 7315693613) (lf 7896017195049270280216)) (node (node (lf 6375858207) (lf 8634085144969901506636) (lf 6375858207) (lf 6375858207)) (lf 1695823) (lf 2007157) (lf 1008892086491807772)) (node (node (lf 90068884478223274941366282) (lf 1103490769484300296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122610110881943) (lf 3227913) (lf 8633895976193365557292))) (node (node (node (lf 352267) (lf 1035926878395613236) (lf 352267) (lf 352267)) (node (lf 1107989974220161174) (lf 1103500669920936016) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7181492323) (lf 3408231)) (node (node (lf 117659959279767) (lf 1053944575440011322) (lf 117659959279767) (lf 117659959279767)) (lf 125908377247941) (lf 69826438324327) (lf 954846691940007960)) (node (node (lf 123705863954585) (lf 8412724220483030745172) (lf 123705863954585) (lf 123705863954585)) (lf 16040714439) (lf 7986798647) (lf 1026919677798285352)) (node (node (lf 33538124849165) (lf 1103489670241091596) (lf 33538124849165) (lf 33538124849165)) (lf 66526426865689) (lf 3260709) (lf 8412634126500250615852))) (node (node (node (lf 647185) (lf 126456051843126) (lf 647185) (lf 647185)) (node (lf 34638710399019) (lf 7010429357724455305228) (lf 34638710399019) (lf 34638710399019)) (lf 13208400242012121219142) (lf 3424627)) (node (node (lf 972865490711134344) (lf 128657088397396) (lf 972865490711134344) (lf 972865490711134344)) (lf 1613961) (lf 1657386792662171728) (lf 8486313007608072929308)) (node (node (lf 1351717) (lf 8855446079352376918102) (lf 1351717) (lf 1351717)) (lf 132506252353741) (lf 893021) (lf 15435874344)) (node (node (lf 7449468967) (lf 1103492969312894996) (lf 7449468967) (lf 7449468967)) (lf 14899888282) (lf 3277113) (lf 8855491092258906521644))) (node (node (node (lf 11879456909) (lf 8412679167994082541622) (lf 11879456909) (lf 11879456909)) (node (lf 4094074909) (lf 7010510435711887654948) (lf 4094074909) (lf 4094074909)) (lf 109412288167125515646877738) (lf 3473789)) (node (node (lf 85837127663780156267462668) (lf 128658162139236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 51132727140427) (lf 1007667) (lf 126454307012636)) (node (node (lf 88859811120685952352403462) (lf 1053967665184194660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 51133264076821) (lf 1153061708850118878) (lf 125352379449384)) (node (node (lf 132503030833297) (lf 1103473179177041956) (lf 132503030833297) (lf 132503030833297)) (lf 123710025162959) (lf 3440973) (lf 125356405981236)))) (node (node (node (node (lf 73735) (lf 8265105214304626065460) (lf 73735) (lf 73735)) (node (lf 134152566751396) (lf 1103500667773452336) (lf 134152566751396) (lf 134152566751396)) (lf 12986944727638820388896) (lf 3318163)) (node (node (lf 12147957909) (lf 139650460008506) (lf 12147957909) (lf 12147957909)) (lf 5033730115) (lf 15906726093) (lf 112160387203096)) (node (node (lf 14966595743) (lf 1026932873280389196) (lf 14966595743) (lf 14966595743)) (lf 7449747535) (lf 958517) (lf 9371972895929856196636)) (node (node (lf 129205167055019) (lf 972852294557827080) (lf 129205167055019) (lf 129205167055019)) (lf 9076770979996205891734) (lf 3244301) (lf 112161729380396))) (node (node (node (lf 9887652997286160605194) (lf 1144013269855305780) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3691421721) (lf 1103503968992739416) (lf 3691421721) (lf 3691421721)) (lf 1876069) (lf 3391851)) (node (node (lf 1677893641) (lf 117661435084876) (lf 1677893641) (lf 1677893641)) (lf 1630279) (lf 132507192090799) (lf 10469310492)) (node (node (lf 123705863905425) (lf 9371954912317672259668) (lf 123705863905425) (lf 123705863905425)) (lf 62128917192781) (lf 17114783927) (lf 1035927976698888232)) (node (node (lf 90673421238059478307602444) (lf 1103500665357533196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 119311441764505) (lf 3408169) (lf 8412670155297269645356))) (node (node (node (lf 1695889) (lf 139650191573046) (lf 1695889) (lf 1695889)) (node (lf 94905178124558541550600218) (lf 7010501415318493364236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 131407143297191) (lf 3375481)) (node (node (lf 10671595675) (lf 123159664394326) (lf 10671595675) (lf 10671595675)) (lf 972891882010476680) (lf 141303419363537) (lf 7822239228152575868956)) (node (node (lf 55528894341157) (lf 9371972927815693402198) (lf 55528894341157) (lf 55528894341157)) (lf 15101206673) (lf 2105589) (lf 17046683688)) (node (node (lf 12819243183) (lf 1103512760522489876) (lf 12819243183) (lf 12819243183)) (lf 6510321741) (lf 3244351) (lf 1144008871808794668))) (node (node (node (lf 11879587985) (lf 8486529194683838267446) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705583) (lf 7010555472807673069606) (lf 69823216705583) (lf 69823216705583)) (lf 1071986469458690218) (lf 3383707)) (node (node (lf 86322065875085) (lf 131956831289446) (lf 86322065875085) (lf 86322065875085)) (lf 100344827939109294114947140) (lf 111830139851395718072385586) (lf 139648446742556)) (node (node (lf 126456052433063) (lf 8855491124144743727206) (lf 126456052433063) (lf 126456052433063)) (lf 102762974726248130400632852) (lf 1148553160883421374) (lf 128650914381864)) (node (node (lf 131953275027600) (lf 1103486373316771876) (lf 131953275027600) (lf 131953275027600)) (lf 140202833862815) (lf 3178833) (lf 12080578612))))) (node (node (node (node (node (lf 1155209) (lf 8633995059783214399540) (lf 1155209) (lf 1155209)) (node (lf 3959873587) (lf 1103503965503078436) (lf 3959873587) (lf 3959873587)) (lf 140202699579599) (lf 3391829)) (node (node (lf 1812127763) (lf 9371981917422762115126) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866551) (lf 7010555475006696325162) (lf 140200551866551) (lf 140200551866551)) (lf 7315742821) (lf 983047)) (node (node (lf 1302559) (lf 16107110512) (lf 1302559) (lf 1302559)) (lf 112713566560397) (lf 2023651) (lf 918820093944234012)) (node (node (lf 3288670245) (lf 134699570651148) (lf 3288670245) (lf 3288670245)) (lf 9002984002601856041108) (lf 3318163) (lf 7822230229749414133804))) (node (node (node (lf 9740061028098951421958) (lf 1008905280631341108) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4228309031) (lf 1103496271069052996) (lf 4228309031) (lf 4228309031)) (lf 1013431976446263456) (lf 3375461)) (node (node (lf 117110136348821) (lf 8634031091878768312378) (lf 117110136348821) (lf 117110136348821)) (lf 1459212463857246274) (lf 15906676941) (lf 10201530392)) (node (node (lf 14966579351) (lf 1053954471044661324) (lf 14966579351) (lf 14966579351)) (lf 14027448523) (lf 8121147495) (lf 1008900880973791272)) (node (node (lf 1417261) (lf 1103466580496564236) (lf 1417261) (lf 1417261)) (lf 66526426882133) (lf 3277079) (lf 126455380754476))) (node (node (node (lf 112710479126669) (lf 8412553067204515938358) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557105689) (lf 7010510420318724866056) (lf 3557105689) (lf 3557105689)) (lf 107598678076771388835266596) (lf 3375473)) (node (node (lf 119307817394327) (lf 131955086458956) (lf 119307817394327) (lf 119307817394327)) (lf 126458200178887) (lf 131407411994831) (lf 94568469331996)) (node (node (lf 1008894837687255184) (lf 1035944470581657684) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 132505178595533) (lf 1693419988264583256) (lf 102262634922024)) (node (node (lf 1062946280693907620) (lf 1103472078591655956) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123709622493337) (lf 3391797) (lf 963864886311043116))) (node (node (node (lf 1140957193) (lf 8486421108292781178934) (lf 1140957193) (lf 1140957193)) (node (lf 104466155454618) (lf 6493992585651732906004) (lf 104466155454618) (lf 104466155454618)) (lf 1974501) (lf 3506553)) (node (node (lf 18143888236565) (lf 14362280022) (lf 18143888236565) (lf 18143888236565)) (lf 13893214411) (lf 9445818464107209818288) (lf 8633913981795782049820)) (node (node (lf 15369412773) (lf 8855464099248444571744) (lf 15369412773) (lf 15369412773)) (lf 5839167571) (lf 14093884496544902529118) (lf 112158239719464)) (node (node (lf 12819226791) (lf 1103496268250480666) (lf 12819226791) (lf 12819226791)) (lf 1826911) (lf 3227973) (lf 7822257255745224917044)))) (node (node (node (node (lf 1220749) (lf 8265096207105371308084) (lf 1220749) (lf 1220749)) (node (lf 3557187605) (lf 1103500667102363686) (lf 3557187605) (lf 3557187605)) (lf 53332690051161) (lf 3539285)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (lf 140200551833759) (lf 7584194637) (lf 8633778871607937433624)) (node (node (lf 2080595991) (lf 8412670172889455689804) (lf 2080595991) (lf 2080595991)) (lf 1062963875027697804) (lf 1859763) (lf 954848890963263516)) (node (node (lf 1400875) (lf 1103473177297993736) (lf 1400875) (lf 1400875)) (lf 52232775721031) (lf 3383707) (lf 100067101294636))) (node (node (node (lf 10268844169) (lf 8855464075059188760628) (lf 10268844169) (lf 10268844169)) (node (lf 105015642742935) (lf 1103496271471706186) (lf 105015642742935) (lf 105015642742935)) (lf 1859683) (lf 3506533)) (node (node (lf 100615985504407) (lf 1026922977675739194) (lf 100615985504407) (lf 100615985504407)) (lf 15369674949) (lf 62129856929895) (lf 8265096191712208519192)) (node (node (lf 10625473221738958618640) (lf 8634040113371674230868) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14966972619) (lf 8523800663) (lf 12080021544)) (node (node (lf 33538124898341) (lf 792710508083281932) (lf 33538124898341) (lf 33538124898341)) (lf 66526426882073) (lf 3522845) (lf 139649520484396))) (node (node (node (lf 13758734477) (lf 117659958689846) (lf 13758734477) (lf 13758734477)) (node (lf 1405152774043533336) (lf 7969786148149640167432) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 9003074083391570215076) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 123159530176596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1777863) (lf 8855513644349823500462) (lf 7527082315773431414812)) (node (node (lf 6644080675) (lf 1080980466855444564) (lf 6644080675) (lf 6644080675)) (lf 15101206733) (lf 1007709) (lf 14362001448)) (node (node (lf 3154468903) (lf 1103486372243030036) (lf 3154468903) (lf 3154468903)) (lf 14966939803) (lf 3522869) (lf 8855464070661142249516))) (node (node (node (lf 5436088337) (lf 8486457137089800208438) (lf 5436088337) (lf 5436088337)) (node (lf 4094124077) (lf 7969741119849947774998) (lf 4094124077) (lf 4094124077)) (lf 109412288176133265261609034) (lf 3391869)) (node (node (lf 33537319477269) (lf 15033368672) (lf 33537319477269) (lf 33537319477269)) (lf 128656686547147) (lf 974931) (lf 117658213859356)) (node (node (lf 56628540153895) (lf 1080987063925211232) (lf 56628540153895) (lf 56628540153895)) (lf 48933972369477) (lf 141304358887647) (lf 1008923970718318632)) (node (node (lf 62125695688745) (lf 1103496268653133856) (lf 62125695688745) (lf 62125695688745)) (lf 15101321431) (lf 3162443) (lf 116560312827956)))) (node (node (node (node (lf 1613973) (lf 8855392017465150701620) (lf 1613973) (lf 1613973)) (node (lf 3557072917) (lf 1103496269324222506) (lf 3557072917) (lf 3557072917)) (lf 12986944728738600517712) (lf 3211615)) (node (node (lf 10537345173) (lf 128655343566906) (lf 10537345173) (lf 10537345173)) (lf 1144019321196232862) (lf 7315497005) (lf 8486313005409049673752)) (node (node (lf 10805829787) (lf 1008918474770874444) (lf 10805829787) (lf 10805829787)) (lf 5436465227) (lf 991349) (lf 8634103132980131954716)) (node (node (lf 102816082665643) (lf 1103492968507588616) (lf 102816082665643) (lf 102816082665643)) (lf 9076798002144061571270) (lf 3260681) (lf 819749698234925100))) (node (node (node (lf 614411) (lf 8855491096656953032756) (lf 614411) (lf 614411)) (node (lf 1107986125593821334) (lf 972891876976427088) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15504023779) (lf 3424615)) (node (node (lf 1253401) (lf 9371999934020294885434) (lf 1253401) (lf 1253401)) (lf 14295867589) (lf 132507192090855) (lf 8265105198911463276568)) (node (node (lf 88521223381137) (lf 8634085149367948017748) (lf 88521223381137) (lf 88521223381137)) (lf 16040845519) (lf 7986667575) (lf 98964099989544)) (node (node (lf 90673421238059478307651620) (lf 1103490769752735756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 66526963769369) (lf 3162407) (lf 8633995055385167888428))) (node (node (node (lf 81605370723245044590002182) (lf 128655075131446) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576115755) (lf 7010456379322219577356) (lf 34638576115755) (lf 34638576115755)) (lf 13208400242012121219110) (lf 3473779)) (node (node (lf 972865490711117960) (lf 131955623329876) (lf 972865490711117960) (lf 972865490711117960)) (lf 1777873) (lf 1657386792662171696) (lf 8633886960198017777692)) (node (node (lf 29140078370853) (lf 1008923972329013334) (lf 29140078370853) (lf 29140078370853)) (lf 123709085556881) (lf 892989) (lf 15704342568)) (node (node (lf 7449600047) (lf 1103496267847827476) (lf 7449600047) (lf 7449600047)) (lf 14899822746) (lf 3359035) (lf 1053936878858616876))) (node (node (node (lf 14026940557) (lf 8486466144289054965814) (lf 14026940557) (lf 14026940557)) (node (lf 4094009373) (lf 7674593222366639472676) (lf 4094009373) (lf 4094009373)) (lf 131407411962059) (lf 3506557)) (node (node (lf 85837127663781805736230924) (lf 131956697071716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 44535388921869) (lf 811091) (lf 128653330300956)) (node (node (lf 12215238823) (lf 9371999957110039068772) (lf 12215238823) (lf 12215238823)) (lf 48933972254741) (lf 1153061708850118846) (lf 1080990361923141672)) (node (node (lf 97318457409680) (lf 1103475378200330276) (lf 97318457409680) (lf 97318457409680)) (lf 140202833862871) (lf 3457357) (lf 126455917625396)))) (node (node (node (node (lf 188423) (lf 8412679166894570913844) (lf 188423) (lf 188423)) (node (lf 134152566751380) (lf 972874284790382640) (lf 134152566751380) (lf 134152566751380)) (lf 141302345490641) (lf 3408225)) (node (node (lf 14295441557) (lf 7822338323837052616762) (lf 14295441557) (lf 14295441557)) (lf 5033746499) (lf 15906726061) (lf 116558433779736)) (node (node (lf 10671579287) (lf 8634112166567665778764) (lf 10671579287) (lf 10671579287)) (lf 5302214727) (lf 2007269) (lf 1053928082765594652)) (node (node (lf 102266259734699) (lf 1103503963624030216) (lf 102266259734699) (lf 102266259734699)) (lf 9076798002144061472918) (lf 3162383) (lf 116559775957036))) (node (node (node (lf 9887797112474236461066) (lf 102266795671606) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8120623157) (lf 1103512765085892696) (lf 8120623157) (lf 8120623157)) (lf 59930162520133) (lf 3441003)) (node (node (lf 2214797321) (lf 123158993305676) (lf 2214797321) (lf 2214797321)) (lf 12027664488512300269574) (lf 140203907735783) (lf 918820090991149084)) (node (node (lf 725166411895472272) (lf 8634103163766457532500) (lf 725166411895472272) (lf 725166411895472272)) (lf 12396716465226540220432) (lf 16577781975) (lf 100063611633704)) (node (node (lf 97318390292645) (lf 1103503963892465676) (lf 97318390292645) (lf 97318390292645)) (lf 15101272279) (lf 3162411) (lf 8486457131592242069548))) (node (node (node (lf 1433759) (lf 7822338321638029361206) (lf 1433759) (lf 1433759)) (node (lf 94905178115550791936065562) (lf 7010555458514021908492) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9076870067985174806694) (lf 3408249)) (node (node (lf 12550643867) (lf 125358687682646) (lf 12550643867) (lf 12550643867)) (lf 1663051) (lf 132507191877809) (lf 8264961085922410414108)) (node (node (lf 10773132750418941878306) (lf 1035945570093285462) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 16174948497) (lf 2105581) (lf 954875276826345512)) (node (node (lf 16040468655) (lf 1103466581167652886) (lf 16040468655) (lf 16040468655)) (lf 6510321693) (lf 3277119) (lf 100067638165556))) (node (node (node (lf 14027071633) (lf 8634103147273783115830) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705567) (lf 7969786164642314584102) (lf 69823216705567) (lf 69823216705567)) (lf 1071986469458493610) (lf 3408255)) (node (node (lf 87971467575444) (lf 15436021862) (lf 87971467575444) (lf 87971467575444)) (lf 100344827939109294114947084) (lf 2023669) (lf 7822338307344378200092)) (node (node (lf 2751782949) (lf 1080990362460094566) (lf 2751782949) (lf 2751782949)) (lf 102762974726246480931749908) (lf 17249067249) (lf 131949449314344)) (node (node (lf 131953275011216) (lf 1103489671851704356) (lf 131953275011216) (lf 131953275011216)) (lf 14967038159) (lf 3211601) (lf 139650057355316))))) (node (node (node (node (node (lf 1220745) (lf 8855355988668131672116) (lf 1220745) (lf 1220745)) (node (lf 12282405043) (lf 1103512761596231716) (lf 12282405043) (lf 12282405043)) (lf 140202699579551) (lf 3424597)) (node (node (lf 1220629) (lf 1144014369366933558) (lf 1220629) (lf 1220629)) (node (lf 140200551866543) (lf 8781505956480817807402) (lf 140200551866543) (lf 140200551866543)) (lf 7315742797) (lf 983051)) (node (node (lf 2214846491) (lf 139654083887216) (lf 2214846491) (lf 2214846491)) (lf 130306155323533) (lf 2023635) (lf 8265096193911231774748)) (node (node (lf 2751766537) (lf 134701181263908) (lf 2751766537) (lf 2751766537)) (lf 1098995421161226388) (lf 3449251) (lf 8412526040109193527340))) (node (node (node (lf 1188963496839159814) (lf 9371954894725486215220) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 4228309015) (lf 1103500669115629636) (lf 4228309015) (lf 4228309015)) (lf 1153045214564909216) (lf 3391845)) (node (node (lf 14295670933) (lf 954865383637680186) (lf 14295670933) (lf 14295670933)) (lf 14295867589) (lf 15906676909) (lf 139648178307096)) (node (node (lf 14966841503) (lf 9371999943915899535436) (lf 14966841503) (lf 14966841503)) (lf 14966989007) (lf 8121147479) (lf 1026915279751708712)) (node (node (lf 26941055131685) (lf 1103469879031496716) (lf 26941055131685) (lf 26941055131685)) (lf 48934106603545) (lf 3326231) (lf 128654404042796))) (node (node (node (lf 112711552868493) (lf 837769594302578742) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120606761) (lf 7674593206973476683784) (lf 8120606761) (lf 8120606761)) (lf 13134604257418382180388) (lf 3408241)) (node (node (lf 119307280507017) (lf 13691191372) (lf 119307280507017) (lf 119307280507017)) (lf 14027382981) (lf 131407411994799) (lf 8633850931400998748188)) (node (node (lf 2617548835) (lf 8855491114249139077204) (lf 2617548835) (lf 2617548835)) (lf 15101206735) (lf 1040507) (lf 1144016568389681192)) (node (node (lf 1062946280693907596) (lf 1103473178103300116) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14564368537) (lf 3424565) (lf 8634085127377715462188))) (node (node (node (lf 5435957261) (lf 8855355989767643299894) (lf 5435957261) (lf 5435957261)) (node (lf 104466155389082) (lf 7010510426915794632724) (lf 104466155389082) (lf 104466155389082)) (lf 16108011748) (lf 3187075)) (node (node (lf 18143888236557) (lf 139652339056726) (lf 18143888236557) (lf 18143888236557)) (lf 129206509478091) (lf 974965) (lf 837755300651417628)) (node (node (lf 125356406571173) (lf 1026943868396666976) (lf 125356406571173) (lf 125356406571173)) (lf 14430150867) (lf 14093884496544902529086) (lf 963886874261880872)) (node (node (lf 16040452263) (lf 1103500666297057306) (lf 16040452263) (lf 16040452263)) (lf 69825498701911) (lf 3162439) (lf 8633913994989921583156)))) (node (node (node (node (lf 1351821) (lf 8412670159695316156468) (lf 1351821) (lf 1351821)) (node (lf 33538661834789) (lf 972868787232243750) (lf 33538661834789) (lf 33538661834789)) (lf 53332690018385) (lf 3359063)) (node (node (lf 46732801187861) (lf 123157785346106) (lf 46732801187861) (lf 46732801187861)) (lf 860289795624386718) (lf 7584194605) (lf 10200875032)) (node (node (lf 6375596059) (lf 954875279242330188) (lf 6375596059) (lf 6375596059)) (lf 1062962225558880396) (lf 1728691) (lf 8634040082585348653084)) (node (node (lf 58827831877675) (lf 1103475376321282056) (lf 58827831877675) (lf 58827831877675)) (lf 103367511432038939215151174) (lf 3178761) (lf 7527091331768779194412))) (node (node (node (lf 106507) (lf 8634112153373526245428) (lf 106507) (lf 106507)) (node (lf 855784546461073558) (lf 1103503968053215306) (lf 855784546461073558) (lf 855784546461073558)) (lf 6913040483) (lf 3539301)) (node (node (lf 118209782161559) (lf 9371972912422530613306) (lf 118209782161559) (lf 118209782161559)) (lf 1745093) (lf 69826572574827) (lf 8486457120597125791768)) (node (node (lf 88521357631641) (lf 8855401042256591503444) (lf 88521357631641) (lf 88521357631641)) (lf 16040714443) (lf 8523800631) (lf 918833285130780712)) (node (node (lf 24741897609229) (lf 792710508485935116) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769429) (lf 3244321) (lf 7822338316140471222316))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (node (lf 1405189058061565976) (lf 7231979435594699227144) (lf 1405189058061565976) (lf 1405189058061565976)) (lf 61029808365639) (lf 3359091)) (node (node (lf 972865490711134356) (lf 125358553464916) (lf 972865490711134356) (lf 972865490711134356)) (lf 1630345) (lf 9372026984762097385646) (lf 7822230220953321111580)) (node (node (lf 2886000675) (lf 8412724221582542372950) (lf 2886000675) (lf 2886000675)) (lf 16174948557) (lf 1007677) (lf 15033172008)) (node (node (lf 4228243499) (lf 1103489670777962516) (lf 4228243499) (lf 4228243499)) (lf 14161633435) (lf 3424567) (lf 1026915281094344748))) (node (node (node (lf 9731940489) (lf 8634031089679745056822) (lf 9731940489) (lf 9731940489)) (node (lf 4094124061) (lf 7969849206241004863510) (lf 4094124061) (lf 4094124061)) (lf 109412288176133265261609002) (lf 3416479)) (node (node (lf 33537050976269) (lf 139653010145376) (lf 33537050976269) (lf 33537050976269)) (lf 1679437) (lf 1007715) (lf 123155772080156)) (node (node (lf 88858040197222780681601030) (lf 1035953266674679908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 48933972369429) (lf 141304358756543) (lf 117655797940264)) (node (node (lf 62125695672361) (lf 1103500666699710496) (lf 62125695672361) (lf 62125695672361)) (lf 15101321423) (lf 3195211) (lf 117659824472116)))) (node (node (node (node (lf 1613989) (lf 954862085102796852) (lf 1613989) (lf 1613989)) (node (lf 93091568025196665124454420) (lf 1103500667370799146) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 12986944728738600517664) (lf 3244383)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 1144019320927797406) (lf 16175177963) (lf 100065759117336)) (node (node (lf 10805829783) (lf 8634103159368411021388) (lf 10805829783) (lf 10805829783)) (lf 5436465223) (lf 958565) (lf 8855464061865049227292)) (node (node (lf 129204361732267) (lf 1103496267042521096) (lf 129204361732267) (lf 129204361732267)) (lf 8191327264458147414166) (lf 3326217) (lf 102266124582956))) (node (node (node (lf 1155085) (lf 9371999930721760002100) (lf 1155085) (lf 1155085)) (node (lf 1107989974220062870) (lf 1103503968455868496) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15772459235) (lf 3457383)) (node (node (lf 18143619768341) (lf 1144016568390189114) (lf 18143619768341) (lf 18143619768341)) (lf 15369609413) (lf 140203907735787) (lf 963853891194765336)) (node (node (lf 123705863938201) (lf 8855446078252865290324) (lf 123705863938201) (lf 123705863938201)) (lf 8781650092566125297862) (lf 17114783975) (lf 837769590141796392)) (node (node (lf 90673421238059478307651596) (lf 1103492968776024076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 123709622509781) (lf 3227943) (lf 8855355984270085161004))) (node (node (node (lf 1302673) (lf 131953610063926) (lf 1302673) (lf 1302673)) (node (lf 94905178124558541550665770) (lf 6051252709085342334988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 13208400238163494748198) (lf 3506547)) (node (node (lf 1269787) (lf 14228062292) (lf 1269787) (lf 1269787)) (lf 1712265) (lf 1657386792527724592) (lf 100066027552796)) (node (node (lf 55528357437477) (lf 8634103164865969160278) (lf 55528357437477) (lf 55528357437477)) (lf 132505178579089) (lf 761917) (lf 16107044904)) (node (node (lf 11879702699) (lf 1103500665894404116) (lf 11879702699) (lf 11879702699)) (lf 14094516378) (lf 3391803) (lf 9371999926323713490988))) (node (node (node (lf 10805715081) (lf 963870383869182006) (lf 10805715081) (lf 10805715081)) (node (lf 1564735) (lf 7010555471708161441828) (lf 1564735) (lf 1564735)) (lf 131407411765419) (lf 3539325)) (node (node (lf 88521223397525) (lf 15301804132) (lf 88521223397525) (lf 88521223397525)) (lf 42336231399437) (lf 811059) (lf 131951865233436)) (node (node (lf 15436464295) (lf 1080989262948466788) (lf 15436464295) (lf 15436464295)) (lf 51132995510293) (lf 1153061708849987774) (lf 126451891093544)) (node (node (lf 131953275027628) (lf 1103478676735262756) (lf 131953275027628) (lf 131953275027628)) (lf 123710025162911) (lf 3490125) (lf 128654940913716)))) (node (node (node (node (lf 319495) (lf 8634040095779488186420) (lf 319495) (lf 319495)) (node (lf 1098977826827436180) (lf 1103496270666399806) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 123710025113761) (lf 3440993)) (node (node (lf 117110136316053) (lf 8412634134196832010298) (lf 117110136316053) (lf 117110136316053)) (lf 5570650179) (lf 16175177957) (lf 125354526933016)) (node (node (lf 12819095707) (lf 8855473095452583051340) (lf 12819095707) (lf 12819095707)) (lf 6375989323) (lf 2007253) (lf 9371999917527620468764)) (node (node (lf 128654538801323) (lf 1103512759717183496) (lf 128654538801323) (lf 128654538801323)) (lf 9076798001593970114710) (lf 3195157) (lf 117659287601196))) (node (node (node (lf 9887797121270329483274) (lf 7527109351664846848054) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3691323417) (lf 6124994647185017716744) (lf 3691323417) (lf 3691323417)) (lf 13134604257418382426180) (lf 3457387)) (node (node (lf 88520954929301) (lf 125358016593996) (lf 88520954929301) (lf 88520954929301)) (lf 12027736546106338197510) (lf 140203907735759) (lf 954848888546983964)) (node (node (lf 1008894837821505688) (lf 8855464092651374805076) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12396716473473078771728) (lf 16577781943) (lf 12482723880)) (node (node (lf 97318390292621) (lf 1103512759985618956) (lf 97318390292621) (lf 97318390292621)) (lf 123709622509721) (lf 3260715) (lf 954857687056285740))) (node (node (node (lf 1695903) (lf 7896125297933001785398) (lf 1695903) (lf 1695903)) (node (lf 105015911276699) (lf 7969930265536739541004) (lf 105015911276699) (lf 105015911276699)) (lf 16175128805) (lf 3424633)) (node (node (lf 12550660251) (lf 126458199326806) (lf 12550660251) (lf 12550660251)) (lf 12175202411205714526218) (lf 16175177937) (lf 8412535038512355262492)) (node (node (lf 12148121765) (lf 1053959968602800214) (lf 12148121765) (lf 12148121765)) (lf 132506252353681) (lf 17181868268) (lf 1008918473160097832)) (node (node (lf 11745452199) (lf 1103469879702585366) (lf 11745452199) (lf 11745452199)) (lf 6241820749) (lf 3309887) (lf 7896026217641687826484))) (node (node (node (lf 14027202705) (lf 8855464076158700388406) (lf 14027202705) (lf 14027202705)) (node (lf 11732412989545260630046) (lf 7231979452087373643814) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1062978719843958954) (lf 3441023)) (node (node (lf 87971467575436) (lf 131957099724906) (lf 87971467575436) (lf 87971467575436)) (lf 100344827939107644646129676) (lf 2007267) (lf 8265060165114212745244)) (node (node (lf 22542605918217) (lf 1144040757646000230) (lf 22542605918217) (lf 22542605918217)) (lf 102762974726248130400518164) (lf 17249067233) (lf 1144046255204073512)) (node (node (lf 1466419) (lf 1103490771363348516) (lf 1466419) (lf 1466419)) (lf 17114587351) (lf 3244369) (lf 7822338320538517733428))))))
set_option maxRecDepth 524288 in
private def p21269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a5a1c0a5043d13360f484cc9683023c07942c7858e0e0259fc19908f52cf633582030baa0972577caef0a892cee0cc8262967302941104b37888a151459ac65f0c790d7e1af8062966710c42224035806a0c842f64b3180e2018a32ac4550c6e195220fc07d083d2bee08d807d15f52cbe21c8478965b0ca42664b2b87fa2ca61b583d0964f04740704b2589520c3a055c22701552c8e1e484249643042c0124b1f86d60fb41e84b1d822a03dc0704b1b80ce0be401f466f893219ba58bc57f162d2c6629d8572962f0ef41fa8422962b12fc2b94b13840e086a57cc08301212bde03f8af695d714e42bf83f50aed00f617c802715ea00f2572c12501612b8e24d847e957b125c25b847c8cf70a5433d829680ab0c6c02a441f883e0502547c4a10abd1dfe093828e8cf7082c1344145824e051233bc3b906ce2b3233ac4b900c504b6091812c812308540484669866a19a20a2c1e9028919be21b847e8cd315c4334466d8406095a270c2f90079137e27084df0abd19a60f484ce8cc31984147466785220a3c29c866183d215ca32cc49b0abd17762bf853907ea15ca11bc6730c421052117c22f0a1208da2dfc5bf0bba09fa329c54715c9193e18c865885c700d4171458d8a8e2b8a01dc02f007502de08480b688e7152c57544718a8e1632237c547157900a600d802888db152423844458a9211ca221c54908dd0afe2a4846c8327145c221416f8a2e111200fc01f02dd00fe017803e81b300cc0c9403180620362010c021057d0b8601a82e0857b008415e4173803e05ca0b8c01f02e102ae00e80aa85bf00d416f403d805e00f210bc51b042d0dfe28c837e86fb14641be437b8a320dea2b2c5470ac9095e2a5825684bb152c12e425b8a96096a12cc54b04b10de628c83788acf151c2b3456b8a8e15aa326ca8f0ded111e28b8446887f145c21f44418a2e1102321c6610ca518d633086348b9f19842e746298cc218a2311c66f0cd917b63338af88bc7199c2f645d98bc617622e6c5e30b99170e2f185c28b5b178c2d646218c461882309c6230c25182e311860a8bef188c2fb45ab8c4616aa31fc64d0c7d18de32686368beb19342fa462b8c9a18aa31cc67b0c9d18c633d86388c0319ec31845e18bc218022e9c6430ba516c633485b08ab319dc2ac46738cea1562336c66d0ab119ae33585588ce319cc2ac46578ce2156227dc65709f5195632a84fa8c9f193c27d402580d2006c012410d803e1dfa042c085003a04322b4c5470ad1087e290821e8707147c1c1444d8a3a11321c4c51f07110e1628f83848703147c1c043878a3e0e1a10ec5210439088629082208437148410d4aa78a422a9a574c57f0abd04b60f48ae8804b04b40124b11822e02fc05845c18c9a1702587c117018602c2586c40916170dac1eb461b896e15f42bc45df8c36177a584c34f0611116616c80ce816f020405b80aa82f7079c22c817a960f045c0314b0585860e6a581c24111312c061e4842a95ff0d9454f4afd80fe2bee193806295ab0d6421545af83ba16ba2d0c6430b411dfe0e68ad48bdf19a42f7477983ae018a3bac1f300c517ee3ba877909661dfa2cec35100c5015602a859d0cce17ec19e42e388d60b8a57cc59d00a91946337865109f52bde27181fa804f006c013465988220cfa2eec6430bb9179632c85e48b5f13640fd41f580e607d2096c5af025900ee00d80650076009c57ac5930b350646019819095e719f42ebc66f0bad2bc620988ea8e1701cc0e181f48d63023c469468d8d1a0224046870a8d1b1ac4047868c95df156432e866f0cd9162e2c5860a8cbf198432f4aed8c26188c34146058cde18122b4c52d07ce15a2575c20504f20962574c32900c516f633385bc95cf049c03145b78cb216da2d7c5af0b2719642c945d58cf617522ccc6690b312a7e27d8559153e193a572c6790ad12b8e28a8ac70cf3156454f867895c324dc3124adf88822b6627d8ad90c4917a632c85e895bb046414a4adb864a018a2d1c6670b452b4e02a8ad30b1d043608680aa8b6b199c2da45a98cd216a22f3c6670bcd167e334859e95b319ec32745b98292057610a815c8b0b16142dc4ad78cfa18ee337863a95ab053c0b74ad38cce1672568c1e502e9254e0f281768c971a0426a85898b12192a2c6c5230ace161e4a98544852719e433f858d0b0e191431a84d503021152148c29300ba0a42567c57d097a15d2566c51f054e0e022c5c58b0cc92b2e0578234959301141884ac78a462ae22e2c66f0b892b1604b8ac38a42081c10e4ac181a22afe167839a957b14bc2b44abb8a3e0d9c1dd809907052ae62a38568956f147c104809f0439194e32984fa8c0f1984303460f8cf6183a55ac19f04cd171e33085c6956707840ce4ab183be067a557c49b05d20c22556c4150c3f197c330861e955709941348aa983c2067a2d2c6430b492a9e104821a954b122c551c517088e0e762ac86290cc219c20a2c33500c504fe0a28057027d0e5e1ce8507072d107620e855e954314042af4a9f8cf619aa54ec65d0c4f19bc3134a9b836a2a662ac85c10c9a19ca54bc501152b12a42af4a93868e0d6c03149538cb624de33d8678925f24bc49b83a512a524be1d483af125d2a4637b826f112d2a3e13a87a8951b2a34120884d0752213a546c74d07521d3a2a2c5150a89) (ReplayFast.packedGroup 6 0x174070486f929208f443746ab87521aaa655c48b167932a624188f4994f1c3411e86da994b01341728c9b06a2328e155831096db2db431e4ca1890612144b24c9b832a037c0314a3b91a627c62a48c9b119d1f9e51d840f082627c23f2c80f0d9e1f9440987e70a2e1214218826f16d5327e2a48c9b890a326a64ec26b1679326e2188b6a967b152c59e4c9984d609cc3704a5d8a3209cc0478a5c992f240464ac23d10a9324e4c0848b12e5324622e846698cb1fdc24287f28fcf152c2a487e6989b0ebc1d18820947727bc2088a3a983b04540a0446d8a9211b241bc5470a9220da41ac7fb0fee1fcc3fe8c2308622cd4222482d906a20ac241882c906b122c2428834964302f45904a5b8a563132152c29b054906ae52d81aa96ab0dac5aa4bb38a5a2eca270c48518c90eae24e83aa80cf019c2704bdd83b62f7257ac57f15e900f6033803c8c9f01b432742e386420b8a60cc49d18392f462428bd0858f14e41634bad8906306220fc3d9175902de08d841e803b007405b4c8f8412098a25ec57d097932360ef819c99170044640419f833e322603082ec8af315742b985790a0e09841e94c8781ba0f52642c0dd19070f4c2878268990300345c24c7f866a078c0314c7d865a0bb263dc33b082931e6284826298bb037462e4c77841608c2588cc1b162131d61e18b9898e70f041cb4c7182ae124c5d74173891610fa0a3c50f046901d603a8050803f051c0be801e829f053c0b94c6f8a720dac1ff839498db0ffc5d04c6b8afe15da634c88b04de1baa633c26f0dd931961518bd098c709cc13a878a92ff14c4293852d12fd01e603c81fa98c3023c5d24921928a0a8c4904c5f8916111c60984d498bb0da41e94c5b824203822c3c5230b0e159262cc3d9075e2faa58cc29516320a3a5d8c5811761315e62b88cd074a23b262bc3a30752235a62ac123052d0eae0cc81c4874f0e9c1d583ad12712f26248843e88372f2420d4c538afa157a628c3c50279313e2858386989b12c42294c4b8a120e7a0b8c45102e1179606e85e4989318e432d4c47886212142204c45885e10fa621c5230ac931061748478987f12a40278310987b056c2498446987704a40654c0f8926303a5c7c36506f12c5606e80fc8be3129c0b08b8f04351796105826482e3051c0e98170854b0c5417882df054a17942f841118afa2c5205cc53b0ae902ae0888081017202aa0b9c1cd02e530e61728b2a986f004c2264a93877a2a4c2114c35865e11d417642c787ea15fc1db842306ce0b1c1ca4c3386aa04e42144c318ce218fc15f4c2f8cba189c21f44bd897a30b629b8572985714942a24c298a821442613c431087d309608c8bc69847148c2a24ba587b22e92610c0ff001a03f2187c2e9061d307e2fb862c983b10dc0cb847a983715041ca4b95891612bc2188b95057d30662568433057d305e254804f038d30561e28b8a982718a43244c1185420e12567c537159d303e0ab8446981b10bc28b8a9e98170cec11b4c099792105a603cb8d1759301649b856689f713ec601c60b06f1300630584fa97ff0f942c64bfd878e0e0a5fdc4ab0acd172631585c897f30edc5b44a5d8ab216b40794a5b835e069c52e41ab94b606ac53b4be588621102538c54b171918362e6860c88331a0c310841894c719c42c484d294b319c4315843e8cf319e42b34a558a9609b45f24a5394aa294c53180e914b1295652a8a7097ef182c1bd4af587ea109a01fc02715ea00fa5fac5210abd162e2c5837a97e7190c33f4bf18b1219c25a7cb4f0cad2fbe5c6837897db12dc2724beb8a2a151432e8a618c4e188c277844094ab29840758a5494a703940738a5297d3077c0bb4be783b205da5f2c489031e19ac2ea825697c7026c1104be1823e09840704bdf8a56159a5eec07b17b704640314bd980f6046c0314bd783ae06f40ce4bd589162eba5e9c36b16a12f46218816e979f13545e6c5890cc52f2e1998572979318843394bc783c2018a5e2c49b08f52f0e2bf85729783011c0e34bbf823a02ca5dec11f04c22eee0f0828e9773110c5dbc27703fb063413141f783fa01640fb4a87831e12bc5434bb5809e040a5d9c557175a0f9c30189370ac92ec6251855e94db089c5364baf885e11025d6c36507460dea5d2c36517492b7e2178ade9757155c1d183e70ad22ea620b8ba78c421a0a5d2c3a30ad20dec303867e9747025c10e4ba186d60f4a5cfc4af0acd2b361b48acc973b18fc5ac4b9b83c20a5a5ccc36907012e5e24b855e972b10fc5c9c6290c792e46338858909ad2e3e286844c971b182c3394b8b86d20e0a5c4c2e9163d2e1e3028627087e13d41bc4b6585422d925acc48316b12e161b483869707058410f4b81841208725bfc16104412df60278b7b81ba0402236c66b0c6211b25bcc0af0a820e7a5bbc20716bd2dd62a0823296e70d9c1c24b71855a0e225b7c5810abd2b562c08ad496db181c1bc4b6b8ce218fc2224b6986ce0e0a5b3c207043d2d961a68aae96c70f0c1c04b61856611325afc541015e08ca5aec161154d2d6e0cc826896b312bc2364b5785d20f425aac541015e0f041cc4b5385420e025a8c0dd07a52d3e303837a969b028c1c34b4b8c6219aa5a4c3af06f60de404382a102060c44094833908352d1e1b483d08eeb07c43ba4b458982018a09cc1390262)) (q (ReplayFast.packedGroup 6 0x11a467c82dd04ee09841e98ba10a02157c2c080ed0a3624b459b8ccd12962594378494f875e0e944a88c9f129d03b62c0818d04ee03b267dc48719662002076c8970fe61ff43fb80ed196533e606e83d30a02157c176858100b6017c024810101fe02540a14bc1865e07a45e04c4b99f2047c0918c4b04d133e613182670a1204741cf4cf78a9210c42428cf5873a1102679c3530b02157c28182630eea2f040f484e488d311a41728c8301be33b2678c485199533be3fe8c6519961fea676c775009a071a618c549086212146184bc18eea2f040314b1196220e5a675c5390a2133a616a8c3e83830704226461f882e187c2a24cbf997e1fda371c3690dc625261538b4c8dc70da41e9894905ca01fe1b48c9b008e0ad4188838700fe1b8a673c26b11313396123875a99bb092434e4cdb847a212a66cc2490d4d1a8e12486a2998b0aa461f4cbb8a522152599c485166531ce0578c72997304bc0314b498cba199430286211691326664c8cba95b314f41ca419395b2064a65ac60b0c5932ae29b845c993b32743fd4ca9811e1bd227cc4f906f5329611e8856993b09cc37c4c6187420e941ca881e9867146c64f86f0984b10bc2458a5897572e341be4b5988662daa5a5c52b0962159259ec07f03f528ee141823293e309cc37b497984e61bea418c4af096620c24b2c51b193e09cc662495b822215f4656494b8a3609cc0478c9f19b223e226fc4df0621251e144882c925b32dc51d46818b0222542af8c250d0122b61208754912f32dc65a48958b0210a2416c57d195a15da340c50304c911a634084688fcb07846198bc68d0320b402787e5125a035c340818d05ba22b40e58153034607840f181630a36225444b826b193a327c6544897912e15ec44c853b11571cfc44dc2411079225e45585551136225c4a38890912b225428d826b195522b63f288ac915f0b0c63748ab8a36327c4578b4b115524f61d7837e925b040445686e2905b1a043f2882d125a24f2416c04f0fee22b40e5818d05ba054c0b1882d0ffa1fe43f9894796b210c4664493d809e24f445681ca927b068c0f181630af614dc23348ad83ae068a3f2c04f05ca03745be80ff07a6143c1328bdd0dc7004c0e5468185ca11b402781a303ae072c00b834f187d11b602780dd01fe0f4c2878969184a0992234cca508d20f4c2858681031a0b7463489f1031a0b7466087e488d3329434083d30a1614041b18ba105ba24f423686e308d233040c68c991679180e257858688d3330464c8519031a0b742af8581193e32642a4851911ee237437888e911f22244293808f07ce080c20f86030c1624dc31c867308d21592371ccbb031a0b744a3446d8d020f4c28585070a020d8c0c682dd1296314c4ac857f1982326428c8c9f0a9232a4666846d0ab212ac2ec857b04ee19b44568cdb0dc5256655083d292971a0465d82dd07a6142c0c689479982146465c493d994a1a041e9836317421fdc49e86f511c2240c480808f12870e941bd860b0cca308a49fc0a9072124f62838ca10af624b60f081a28e370b4418847178cca1512340c3d30a1e142c28083631742063416e82650abe09dc340851b0e2e16042bf871b196e24b4469471b85ba1c6c6608b3d04e61bec37c86f70dda0e94238c4af08e11c6e65f8cc10a36240c47088ff11e6240424583a519951c5e0c68bab19ba1c5c13986f505ba1bbc13b86fb0dee1bb42b48ad716b11c5e5d58cdd0a3609dc16e87170e3624b66608c9f127e2d2c4a1471b928e252c49a892d07ce14b46608653091624f238bcbab19ba09dc16e8c611982146c64f896512b2256c047871b16961c5a4adc549174a107c4bc860b090619ca4accc9f12b22d2c4ad4c6191d609dc6304ce3802e0c42630c6f511c231844814cdd850a3374670c2730df2337e11e86d699bb0b7466e89f191a6330428d89f099bb0a1416e8c971982146c64f88f7199a1bc466dc3af0a92146c047837b0c1632a43394bab84ee15f45d58cb704e61bbc37d86ed04262e925d5c51b04ee0b746608bab193e233c47c88e90de2023c66ccba511b92eae4698b37920623ac37a808f174a2382340c3d30a02157c287826504ee142c5d0818d05ba2eac59b87f70ffa1fe45ac84af0c7e1a042b385230a5a208259bc2dd0afe33642aa8cb70fee33043f88c4d0fe61fec3f784310a4e2cda66cccd505ba33643fb4bab87a614042af850f04ca09dc2858ba1031a16042be87f719b632dc3fe80ed8fe21b2c3f78ba501da2eaa66dccd505ba336664f87f319830adc387c16308991a361d0837f06f21a340478365077e1c3a5a5c54716952cf628d8cc0915f146c4bc8b3d115d25a6023896899af190c31e4cd58a2a146440b4cd389622f7a668c11501c132860f181a2973b0454031496986ae07cc1888017039525966508549193e19c44b28b9d12d133366668ccf84e61bba666c8e90a36327a59ec48316792dae2a48b6a9997151c311865d184532ae65588fe99932e4c2204cc7890625da662c6f9048e1aea661c901048e1d52660cc9f0a9223e447a8b4b96b2120c5a54cbf84e61bd2545c4ad151532f632e854499771f8c13786ca9973327c3f94cb78fda09cc3754cb5901e204c659c517193d32966528948996323dc657c23d10a132b627e855e995723cc655889499230b2c64849498346) (q (ReplayFast.packedGroup 6 0x11942fc4a978fb62e343e848098ce218fc5c645f990121c1c0768a968b5b023c13982ff0be617e430385ad06fa2d041b18bab81ae0f4a54bc90b17562a5a619c5191783056c67b4bab8a32152413986710c7e0b7464180d714ba00e44648b8d08c6230254bc2730a32242c3cd8a970f45242e242890a952f0a8c54b480988ca20225c6c43309660afa3c1c489090e1e0a54bc4310a92252a4b4c2a3179120260768968900714643c1880904ea118c401496990021fcc3f5895b12bf09d43c0495b854610c42a485191297195c4a3c629179124ee138879c926b24d424984910f6924d63e58495122d242e24484870f6520b63c482750aa11c1e076819e8dff16b407a41b9953206e22a8c5190f1220ac4028495054611b601c86730bee0bfa076c95b01da15f441689470abe140427e83d30ae609845e040ed92b60b94076846d1906037c06e8cf30aa21a0634088cc8aa30f641f08cf30ddd11b64ad82e501da11b438385510d030f7437545518e0e256c4b482e50aa224e464d83530d011546383895b01da25a4172854d0aa21bfc0ca818d05ca0b7449d880d126a148c0318c9b12960f4c14183630a1621a46608201126610c466b8b328e0f03b41f083d912b625a4172846d0dde1bfe2c08a9719360f4a37ec6ff12161bf41ed870692170f741f1890a8dff0f7c1ec83e10dfd256e67c80ed12a311a444b494f8e1a0f8c487489791720f8c375446987be0f8437440ef99120a5a076c0ef01da15f410783cf91ae336c3f640ed81de234c2348cf901de03b465b87ed11ae146c64483cf166e0b7446c88b9090e225c5b7851d119e30c4259846311a1225e46c851b19960e8462b8897119524460ac87588d1b05643ad40ef88d203bc078c95b05d903be48880f108d233e40768cbf0a320b743fb8903118623ac2a3858116de320c28e80df11e61244151867301de182c3ba868d064a108a078c91108d233e407683cf166e03c437d86f90dd21bbc5b784fd0a3a1bc421882a312a20e841d283950dd9225e60d894e81e3152423480ed0a3232241e78b37112e16045b78c830a06147406b80df04c60a5c4af808f04e603c45bcc48716db121445f495f8ff6257c1d083a516b3306c3f74af1848e1d3a078c55914ba16b401b80f1038e04a45784801890e12144004af188520c943ba494f98960e5414b8c78927b330c3fb49118816225a1e7c50f079e09a244bc46501da11a467c82dd127a23ac37789110a9214643f888e9112e22f2488c487090a244249ec46919f2253c4808cbf0dea14643fb88f31206230c04784910a8e0a8c339860b1279253e076846919f20b744a786f91526152428c88f7118e1fec44bc2a304e619cc33885f70c56225a549c487090a246a4a7c469166e33e41d78a93075e14644af808f04e6253c67883af0a92146445f84870ce632bc124860b0d3e0dec20f836316f223724a7c5490a3223244a788f892bf1ff43f9895f0fd52a4e37886fb0dd2257e21882a312a32f2454e8c228e03121c2428700929f1214151881c925b08f442d489789c20bfc0a980370391200e4008803105312cc618481f847a212238ec7dd04821cb2076c46501d91c4612387488a9f0c9419784e485f70c9417640ef892219cc2fb82ff006e072c0a98aa281db06342348cf905ba03b42be84bd041e03bc67084bd01de0bec659854f1201172e2e585cd0c161564278837c8a9f32cc64a42fb897a03bc479851b129e22fa077c89701de155465f87f3166618f43148c2705461faa077c51901de32cc3fb420f850a14ec2bb40ef900220ac40f882881db06342348cf905ba03bc28d892d01de06342348cf905ba03b465f82730de21ba4599863d0c5213840ac86ba81db03b41b580ef0a3606540c68469166e33e416e820f1966153c1d08395072e306c28484fd18aa099406b855f0b02240c2a38951054612442ac86730b5a17dc17d895f0e3a0ebc388495f811e2bc40784951924a0ebc489454f9966230c15184911952146c1bf860b0ce6151c481420f81da0dac077818d08d22cdc67c82dd041e0e841ca84fd0a7a157c2c0854f12a225cc1d7896292a3146c4a7c81f11e1153e48d83af1221083e45f88f30a3615242438b6b0ce613d4305837b011e30ca076c0ef0a3606342348cf905ba24b4077851b031a11a467c82dd01da153c65f827312f21bc437686e90a5a10c459983650c7a190c314820f09c1207e2438b5881db03bc28d818d08d233e416e80ed1966207c4a789830e3a24944af8547011e0a8c24883651755253e1d0894f0b020d64211481f9966146c47086f51206230c1b2808f0a8e12445a7481d971a0dfa076c0ef08d233e416e881d0b0203b440f83a1084e108c03e83251935207e47985490a36237445f86f106ca121c0478b4e903b23cc28d818d0a9230cc04788dd11d222fc20f8487171903b6076894a81df0b742348cf9031a225c0ca8b370ff603bc2c0855f01da140427e894b01be2a4c40e8cbf0fd61fcc3f782a316660d941d28b6c903b146441b881d1056207c4028c6106ca0a8c2488bee903b146467d8c9f12a2188c40e84eb199b19741d2854481df0b742348cf9031a1fec44b85190fd61fcc3f886cb0fee31941518b33075e327c31e86410c0e17dc1bf80ef05fd2cde19582ec92a333ec5b5494b87a6143c13240ed831a) (ReplayFast.packedGroup 6 0x6cc13884a1093e0b742e5871901e21c122e5c27109420b742e586e901e315240784579990a0bb419785788b971574107849f195d06ce25187ab0aba083c25184f8835f128424f84a305ba1e042a484810fe61fac1ef81af03661b2c599818d190916b60c68b3289c30f84076855d05fa128424f84a309020b7427082730b5a190461988be8b5b083c3f244e187c21524250849f105209d43f981af0fd50bf607684a1166e127c251848105ba11a427082fd0e3e1c5436a86c70e06056c13883df0fad0bf6250849f0946120417e437f87c216b217ec3e10a320bf42f9808f04e60dfc0ad85cb124e151c2e3c6710cae18ac2e384f7842e13dc22045cb84e6023c1f085ca86ff0f841bf87d48be70f8441b882c85fb0f8428c891712ea20ac3e580390a8e023c1398a5d0ce219cc06b85f50b56182c5d082fd01ea255c19c8129083e22544b144e181da127c25184a108d225642f983df1006138416e87c292b317cc40184e101da128c25084810c8300e41ef854914ba035c0cf8c828be703b425184a108d217cc25086e88be7200c27080ed0942127c2f988be8c7b0d9431c45f382b60f84138851919ed138607684a3094211a427080ed09461b12270c4e10c7a03b4401848104e617ca31ec0ed094612843cd44e181da128c24f87a283670a8c1ef863d0c8218a42fb84e103660bfa401c9590a9203b425184a108d20b744ad880307be1b2c13a81ae9007128424f84a305ba1b341f0880292b7127c3f9495981da20a62518780901f0f9c2b24469833e3212078c3df035d03b62328469105203c440784ab01da0b7446788d30f3a1224218815b057e2e4c62348298fda03c623280f08fcb1eac27cc23d0f190dc61ec86dc81e311a42be84f901da03c437a880f095615f427c820f05ba1b2c2a48519097a1bc42428431057e18f431486c50de61b5c138815b0a6608046188bd106e2190a078c46901e203b43f282dd1052251e2be820f192d20a640784ab0afa083c13983e10a3230c4658480f8afa32b42b947e58fca1fda3c3c48509121e1a3f2c57d041e12f43f2835308461fec3ee824307921a423f2c54912be0f8428c87fb0fe231943fa83af0c461974615446981da11a43f2883b0dd51f96232846901e203b43f2858106a6108c1d088d90fda1e74467815b11a6311c31586631846235a3dec7bb10521ef23f2c0ed08d21f94139880f07ba2332407c79d11a6146c40747e58fda11a623284688e370adc22646a18a3221544268489180d18be1b58c1a88d311a407880ed0d421f941a98581084613e447b86cb0d8a09c40ad86f5092616041a982dd0862311c312862f0c62170c15f84ab09ca07ac0dd80370e35209e28c8bee8fcb1a8423480ed120223dc28c82dd0df232140c688ed0f561fec1ec8271193d1a8623480ed0d42209c3f2858109f21bd23f2c8f30dea03745e983d30a1e1e9c48188e111d6099413884930fc9209e350846901e203b441383530b02108c27c83a10de21b140ad8c470c56198c61186fa904f1a8423480ed104e20ee06e8c8507a6143c5548264904f209c41d889784e21b1241dc5190d8a056c67b883587b21bba417c62b188d209e37880dd17a60f4c28788f90f4623a446e826504e212243f2c3d907ce09dc2c646a18fee11a407882e50fca0d4c2c088950d961a84281855e8fcb1fcc24282dd0d961fc464283af0f13063441a46a181ba321409887e504c913e606e895888d303c407684690f122404479808f04e60f8441384f906a6108c12483c90d4113e63d3815b0926146448188eb0a8e0ebc27c48278a32160447587a712060ebc0ad84930a8e13e632b85c70c0e13e410b48058a8202bc1cc478981da03c4234878905ba23dc2a482730a320f8424286710c7e2f042428463152d1e2616e80ed01e211a413983e10a321e246188c330f5a12cc23187a48f1303b407884690bf3091c3a844698fee20dc23487f307c2146416e85f918c61e2461845f987c2257c242851905ba30c432b865f08c620141d083af0bf20d4c211480598561fd23c4c463107612cc41947858a7a0b0c1ca4707956231da2fcc8270966208a234c3e10a3216044af87fb0fe20ebc67740f181e211a22f9c3df12b505be17f8c1f02dd172e01c85ca8b5b0a8c01c85ac8aa30f844028789126a20ac41782a3007210bc17f89470be511a62a8870708d2321444b4469990a11a22a8c707190a1544375855111a6154407682dd0a9217e422f88d90f06146c1398785091219c431f8b8d11a11e162a487af0f7a121c40447838a921e143c1881119aa09d440445f98aa203b416e85f9102e146c139880f0f7d17e62fc8c4b8f3a2d0628a8273101f2f0446745f98a2a1e1440c880f04ea30c42598463102115463838c850aa217e437a47d78546151c55145f981da1c1c64285510d9617e422f85490a320b743628271091219c431f86fb171a1bca2fcc0ed0e0e32142a886cb05ba32142fc87c38a9209c437481af0de117e664286c4835f0a8c24385190ce6195c64f85f70c520bfc0d784e08aa31c1c07685f90aa2240c2a387a71906230c06b8495007229722e5c51902b60a8c2e582ff042e17d4279867086ff24d404782730a321ed43e587d70546151c339823d0c161e4c1bf837d07420e941b18c1b0f85154616e88370f1209d423285508bf3)))) (q (q (ReplayFast.packedGroup 6 0x8e43ac4965848e08f439c4963848e1a3a4afc23b0d21137e252851d0096137a2b7c7e5094a037441d895f0ade0994286804b056e30dc080495f81ba20ec40084a508120aa419382e50611256e123874a92b30cb420448858a4614a4292888492af0ab41b48b4c928f10cc25684428fbf14a429387de8d270824052821c83f31fc41da83a90d25033603981f880df04d4081806f019924b604c823a924b14a4293884c9247067c133491781fa040403881428477083c42c823b0d4924362ae8574893f147424f8c5291e312bc621489784e21eb23c1c783090e122424187b6912b10cc2598bb917bd1ed63da848909061f62437c86f090e12243dc486f8faa1254492482d81320f1c1c4482b890e12243cd48298962134a404c8ed100708f4427480180ba049c55a47e58a3a12942af47d787ce0ea42c347d384160a1413247cb84160a14131455184160a1429d85508f6b260424787d48f0f10bc5ea86250c5624dc30086631696296c1c68c2a8f071e0c49184950fa51e0e246848f0f691c1e383848f09161f2a383c97109261f4a2e5c0b1073d0c9613887a680ff03b428f807f0b020da41e980df18ba2a3c192407f80fe1fdc03f894700fe03b462e8cbf0b961194480836918ba1c1c1d087ae8e0f1bd4475851b07ba23cc46189030922332a381c2710f491b8e13887a08bef09c436445518e0e098a25ec2710f550bfe555850908ba154455881e504cd083e11e82490d2d04ae54e854481e7145457740ef8a1a098a03fc0ed06d20f4c06f8c5d01de03cc03f812b0ff61be424f851f0abe15f422f851b05ba09cc463848705fe23f203fc0f30ff603b41b483d305ca03cc077807f041e0b7424f8c5d0be6146c22f851f0f5623f42448c5305ff15244048908841f0da41598387093e317417f86e311d903ce07680f3097a03b41b483d301be3174107407f893e037c03f8cec8b9712f407640f381da03cc25ec3690f0d0bfe1a9878281e703bc07980ed18ba0da41e980df064a1bbc36582ff166e127c28f82dd0abe117c2be86f30df61c0c1f386ed0772306c66f42ff890e1ba2079c0ed01de03cc17f8273093e0da428f855f0afa04fc28a83a119960f1c66c42ff81da0da4243813f04920f1c34d40f381da0da462e83d301be0c94077849f0a3e0b7407987f10abe15f43fe845f0fea1c0c1f387ef077204fe15c838081e7121c3f540ef81da0da41e980df18ba03cc077878702570c9434640ef81da0da43c380ed18ba03cc37c80ed06d231741e980df064a0bfc218848501de03cc3fd82dd118e23b43d5803902b605bc1508c8107020f1c09f86a502561c7c52b42ff91ee03ce076836907a6037c62e80f30f0e083e19287bc81e703b41b4878701e503c624280f081e703b462e80ef05fe17cc28a83690a92242c07986570c521bc4362815b17a2083c5a940f381de0bfc16e80ed0a920da41e980d718ba17cc48580f30a2a195c314820f07020a84613420f8a2a195c32f83a1185617dc2be84bd041e172a2fbc5150cae197c1d083c718463362079c515117e1e8c33980390b5617dc07942ff85fe03b462e86ca85ff03bc0768c5d06d20f4c3c382fe8f13090c3ee478789420a9c1a783870f07003418842ff8f0e17d428a80d70a920b7433985ab0bee1fac17f8780864b0bb42c0805b064a2254628842285ff00e4079c2ff01e60a8404383868dc70f7437c40ef81de128c076836907a6037c37182e5094633b2077c4a301da147c5b78c5d05ba1e2428d80ef15261a3447b86f9086209cc3c1468d8d1a1c141ed87128d1b0f8c1ee891481df1e24076851f09462dbc62e868d0f7a03b462e8caf06d20f4c06f8cdf05ba128c28f855f0afa24b428d8b3704e630c465984ab0966063464480ef04c6142428685510b951a3628f84a316de317434687bd8f7a22f43e1c3e30ddd1ef61ed83dd0dd11a3662e84a305ba147c2af857d0d1a1ef4645871f039206344b247bd96f2082c28d851f06d2152416e86f104e619ac3188b8d11e214fc288842d0f072dac645818d0f051a3628d88c912f21bec47c83e30d1a33da3c4c7fb01da0da43c487bd0fb91f0619782ec8f7b090c34887bb878e1ebe15783808f1303b428f84a316de157c2be8801166e0da416e87f10f5e322c38f878903911ebe1d083a916b11e0e0e4871f86d2005c00983868e3312cc5c68ad717bd1c565568c228e072e3456b82fc8dab124c31146c7980618b2320c15b02b21c822fac95f0d9517ce13988968b9708f4429457984e2056c551455182ea1172270c4930f4d11a624882a3104d0dfe672890885fb12cc2958564841b0a8c5c341b384e22f020d7c20d153d03c624487a281db03b42ae84a3093e128407881af041e15e417e81b3194e1b3a17ec86f102506ce3f688d711720f8c62541af81e2234c07684a3094211a407886eb036606bc139851b01da03c424f894105fa056c1bf84a111710bf625187be836706bc07880ed04e6146c250849f094606cc17e815b11720dfe1f18cf685fb128c24f84a104e6146c16e87c10f5e0f8c23187bc836724343dd83e3168106be07684a3094211a407882dd10261b3c40c87ff07c6118c3c140f181da128424f84a30aba120416e82fd097a083c2bc80f1035e1bd464a892512e60dfc3ea41af8aa21b52078c0ed09420bf42bc84e1035e) (ReplayFast.packedGroup 6 0x4e64b2871c82632e6c11d830102621a4c02e83a1041e0e8456a8788826320ec180823b00ba0a1c09b813907420d3409881f8850f15945a9413987422b3418283a100ba0bfc5758289050e04e217fc57f05fe15941d688ca8acb0ecc4af43ad875a1a72182c3a1041201742bf834d0d4210aa180c23b107615941d0805d060215742ad8131083a0c142878b5086032aac54b850f0a062bfc180855e8263017406e81310ade143c5a88421125904c602e880102621092555c3a1155601722b2c05d152e143c2b24aab955610aa572c39b15ca0e52107c20f15ab2aec04c813715aa2efc07e4923831a248a57fc0dd07ad2b5604c80ce955704dc5554325864a1fda4a4c52b12b9248e16e84448fbf056c0ac872a833f04dc21541398afe067c211842b07f204e21afc34b06bd0afe21882be8477248c54b820904162b5454b8949152e0824287892300ba15945a883e515fe08ec3ef4aff8ff2180c3fe4ad5992a1fda567c285159d2a3e2578bcf184525661e48ad4929301742818581151e1f7a491ca9712461f7a496c0dd1841248e10487fb0477082c5a6823a8fbf143c02e80dd16a20f5c1f782ec8acb0fc45a843fd82ae2a8a1aac52d15da15921a1c52d0a5e21da182c05d01ba15bc0988c2085ff04dc0fcc34d160106a629a8afe834f12b40d3419f86aa0d0c031405d87fa01740cf8a970416082465787f280bb017454b820b10122a5c10487f100bb2a5c02e81a903f2082c64a41f980ba24020d6c09917f906a602e8a9704121fda02eca97035a01740d441ad952e082c28780dd035225645a883d708060c1404c823b152e082c10481a90a1e03744ac8b5108060f5c182809907fa1f7c0fc81ad07b625243f541ad952e08240d4850f01ba2d441eb82dd07fa12142a4820b0a1a25244918b370ae20bfc3fa8c2b153a03cc32e863b166606b43c043fd87fa24b455d8a97041608ec5ac405d95760374051805c925b2d6454b850f07fa082c62e80dd12b20f5c201892d060b0e1c080830505d92d6654b82090ff52c2625082a716112d0606e826495db2bb41c8490b810e242a577c48502ae2a723c4c7890d212aae11d87fa92170a841c447d3890a2a72383c2a110591a8655580f7043918f631e862487fb2a5c0d4c0dd0352143c105895916a20f5c1fe84010d4201645a08b4d05d908062a08aca8367124c24287d4835306cc0cf81a904021fcc11e855110a108060cf8551041221441218ba30d3d06ce0d4819f11ed06a652b81b2834f124c28b81a90c4619ac67b86470c6213540d38ab0835306a432386270c762f940d68ab0836720ec0d988ed0f4223ac46d8b590fe106ce0cf81b30e0e2e4c48541b396d62bbc41d80dd0fa60ebc28b8ba903661e7c3d3878d0a4e0d942a48431040231242a241b387b2145c0ad827118b206cc65d4ba981ba1f4c28b87f70fbe1fbc2a4843106ca151432e865103fe2a5a577cb6b07b220ec28b88e512021eac3fd83650a92121421882710cae2bbc42c8b9b84162a5a5c9c57d151e140c54b4b6b9076235c46587ed0f3a234c5accc570a4e056c2498a9d8a8a2a745f246b587660e9435a4ab58c4e18145f28ab506f52d4e34e8243109525261b489488c8b301432246e38dc61fc25a6c0dd15592d060a18c2095df080429a864295af2ea455c4ac7895e15945708be4956b021c48bc153043d106e19d841a8363054c10d41a9886213540d481b119922ac2383c7070906122424287cc80bb03f448b805d02322ad2558c4310885256606e8b5107ae20044ac439d8a920e746134aad812a012c0804a9781ba2aaa4c1c4330a6612b44abc16d08a91676153882c86830d042ce493586fa32d4613490b921624d2489c51719ed225e02d8408833f067c41dc0dd04122aaa41bc48309121ea234dc24b0d35207e1208696903314dc2ba481583de1d2a409c2091745200e25787c783de135230ec011020115be1348b9b04c913e625884d489bf07bc3a7441985520c220cfc19f0ff6067c20c80dd0fa61c7220cc4f912ae037426f8465033e20ec1f28cd50f063084094856f0aae1ff43fb87eb0ff20cec20c88f08adf20dc2b783d9075e30222b7c8370ffe204c40c881507b6244a27cc19f0fe112f6311867d0ac9067e28d895709be119406e84f910de12f42b787c718da235c1ec89051202231c472854906760e8c311861d01ba10541f28c83033e0f523e3c4df10de255c232883b07ca235c1ec86830c4619f44848901120a12bc2b5827710051a8614b8ab48d07151c2a489828adf23b427cc0dd09be255c2b78c6d093e1f4c3418cdb09f20ebc1ec87830a36329440f833b047a32542a4841b025203f43c680870d411a0e2b780dd0f8d15be28d84df12ae20ec1f284650ade1e0c4018277152e0f641d78683112e240c46489070a92302a341c58d158e09c4341879b0f52188463d4a978f0624ec554858d11b1200e06e82650a1e248c1eb456f952e22f41ef88ef0dc615bc06e858d04ee0994105880295530f6c45c4a9792ae2332549c829179a30aa52ec6630c6e115252dc3e50829244e257866b126e310a27cc27109f11f1e3e988028f6313b4413456f8ade121c24487b08adf244c24a87c689bf15bc26f8a5787fe2f4a4c0c4bd0ff521b6294852510d91f960f781b489bf1f942c182a909bd25d64b2897190b2)) (q (ReplayFast.packedGroup 6 0x2eb60d281f109c6259c2688bad137226a434580270b2e178432789bd05be26dc1e689a5020e00c400989a085bf0bc416f4bd189fe26fc23d831b18fa0cf417889b6975b06945d68a031636166c2c980bd004d2eb6345802700761644075859900262c6c4ea49678a4227a44f6870b134e2c6c2cd8593084a009a2d2c5a50b2a00a2499c51f0a42259c49983a30752205a499c9670a422f4449949678a3a2eb449983a512ce05643b84bad8a3a147c1d183a917591b4e27e85030a421b4a5eacbdd04652f4e11981f897a30e944124bcf8176009a384c0c70da708d40fc468b8a42109605a8244826704cc212408d8d161c2404686d2979b0f641ee86be97831cb43208750977304dc4ac441b87b6106a5cdc365074a0dea159c2b3189e2d325c3c549090e0f8c3114aed8dee1bec66986f2825704ac5a84713837e076c134811f00c51c3638683d90e252b8625382b90e1d2b6e5538acb80262e02560c27507ba188a402c3a9170d01de40285210fde01dc54780870e5f14840fc80af0e5d286e1518b508e5f0f040674077900a2a3c03b82cb0a421fbc1e08a1b0e5e1cb2402ca8f010e148440081f9015e0f044024abf877a0fb4211480589fa1404560472f89fa14040c4899901862afa1cdc2a30e5d01de03b839b10032004472439b8a421fba03bc07b010e148412283c10a42091428181f916be2bb403b42cb810e0e845478b8705962e6c03bc39b15b614840fc8141015e01dc068439b89fa140c2908501026a07e40578b5f159620141cd81e506622b825cdc2cb072b14845cd839504cd27de50184e313ed0b2e5c382cb151d2eb64a081590ed52ea629081f8970f2a3c1d0808701aa2a3c1d080870a42033c5c38b9b015e07e25cdc51f0a421d9c498824710152e1e1ba82d717360e842ad842b0a422e1a5cdc2d313d52e1e1698a251653104c13349338a3a147c29089330ed205644064a8f8a42091252cc42f14b10e561d788e485970b2c09b83ed151d0b2e1d0855b084604dc27e850105960e54547439d890a0e72576caed09fa140c280880515960fcc0f2806295db156c0998127084d2b9e202811095c30bfc031812101f92b6e27e85010236045c1cc4a8f8a3e148446587ef011e1bb252ecb9f15c2311a4abc49d087211ea4a1c53312ad20a621c84c308f519560ab8c468c330f5c62d83d0836b09b40da4617970e32f230ac2b30701077619a81dc8bd30ba464344078a72101c2bb4265824209922efc541015e0e6a2edc51f0abd16fe2968aed157116a61b2852d0ad20f9c1d18aec8a9f09e41028256897312d459744438a320f84311440d840a0962195c2390fe1077e0ef8174858b0cac16243eb86460c6c20a439f89322e6a1c5c2e907ad0e161f883d2863f212411e87ea863b14f4161845c862b02bc06942f3813e088216fc31506790a7e1b289428527081c348427f8916095628b8beb09d613a467a4253813e0f1c1c240b181620e7a0f6c50b07a631f41eb41cf97e62ae20cdc54f097211e20c8c35715cd05ae1e483ac82a309bc3114113886612bc29185490a2a0904149819b173e23c4089815109aa191c324863b0c6a2eb4221845308aa073c1c6816b0322063c13f81ed0bb506460e7811304aa188c129819084ab0e3418f840d07d6185c0f6c5e90639054629184af08660a4c5cf88f10226066c12085490a2a07bc0f6818108aa18cc31a863b0c922eb42218829063e103c0a8865507160a7c1f586150c32177c2f7827f05be094c179862282a309540a881918b7e06420cdc433095e148c54785450302297208ac3ff165103960cd819500b9020e08a807d15b500c604180e500d200c42d48026863b0c7414e82bc973710dc23d4b93896e11ea5bac43916492dae1e38b8a871f0d941c7494b885e12444a54979878e25e25b0c1ff0c71162e2c5854496b315f405c4b3f8c0a2e3a592c49d167d25e61568b9888b7116c34e47fd92f21ff2558c04f16490afe24282be8beb121455845f38be617d25a9c4a919812d462428c26969b12945b0430f89360c3a45ac54711691b5628b86d494c3145c53044298afe10a25a2c3bf15e912fe25f8b4483bb07745ec442987e210a2580c0af100a143c5ba480990121fc22d4c5a90b2125262918948852b049c14a424585120912578c81f0e72090c347481f8496207a388c7110fd52b560ff821c836b063c0da4aab87da2e8248ac099182922d62a585491169243e48a893907b6243a48ac3d907be2452542c095003106ae0d58a8484cb049c1324aa98f3a0f643d04a9787b22aa24bfc36b185125c60eb81dd08f504760eb819c81630474058466d84d619b24b2c50f0439258e28d8cd4929325fc4a44691815e08044a98b7485130a24348824b0e59257e06d83d2925b1a9439c483b8fde2006123874c8f13256c3f6471d88fe12ec0ce46a584f21cfa34ec1e702ed1a4e07c80fb01a919fe44c827910b1099e13387f08cf7036c09780fc86ff0dfc3fe45cf809e0c322b8c0af045d15be04b82208acb1a9c48482490ff90eb609b8424848b1fec3ac82450d4908fe42c8759047e1a921a1c88b04f2212a182c5cf0cfd0c06291834285ff04d465c42898492258a143c2470ead099e57888ec8477123407941f9827207e2107c437093a066423d80dd1906099c0f48571024e19ea0fcc9710ff5) (q (ReplayFast.packedGroup 6 0x1144490896e804f147c46b40258a3e0b2c40280238746235a00dc55b0856109c1a581250ee9000e29080c70489000654785210036000400681bf000607cc0f881a5016a07e40c38025018a2c1c08b80af0046038c07c8137004e285c4eb89e70292057457c85a10b65008e2ad81410696108c198801100460b6a012c52103f213f4281823508c605da000c00112b22a3a000c01b037e000c011851d09fe147c29084a3034a134412281f9030e099c05a8001001a2f34065872f015a1dd41898349005216442cb85b10bc200c4035833d09b211ec3a8872d0e961d343aa8491042a0a8c1b28934800314840fc8223048a02d40018187003606fc01181a501c600bc00080cb01f600944f089df0b4a0212012c187006627740838024806704240124001816a061c06080290b1e16442da859f0b6200cc4e4815d00020242019c223030e0524086815d138e270c1168b21139900c650a85b913a900be0718521048a099c001818703f2006c0df80230a06156c0f8869301a609a405680af0eea009c4f7802f164228cc51084dd15fa2c62017c5010fce0cb41eb402792660e5200dc00302a6156c29081f30946072400d833900d61a2c013858f0b4600bc5478031030e00d44dd86bb0066269c2158b2880672a3c09b852103f2088c54782671266103c03b89bd1342046c05f8141134603dc0194035830e01ac01385970bc216442cf8035134e032406289a113460204048403580d613443278b21137a26c40938bc706260cb4168833d136e0bc44d94033810a2692018c02f151e006c03580030d16009c2cb85e10b2216c42cf83390946008c27e85030a42069426881f9030e00c415082df062226dc01989a108c62f9c34882c5046a030416d40338a3a14840ae821500021ccc1cd8092806326142898521136600544d0815d042a01dc000814d0296024c39a83e106ca149c1d284fa805f006c03580030d16009c2ca85d30b2216642c785b50a42069401f803b16360bbc17a80e303f2061c1118031005e085412640318a4207e411184a302a6072428f8501002a288c05e84771452118c5f38a0b03a6007a017c68b034a00ec071801b00d600fc17a82ef0006009c2c885991636163c2da84a302a6072428f85210a02273c4e980bd08ee276c164846313a22f9c4e3817f02e1006e29084250a420914251800302a607240f981a5006200cc029801501b2019401f803b004e163c00d8be109c627b407389e480370bbc032802f0036147c290850109c6287c4f680ed0216039c05e89e508ee0f3451c8a3703aa0c8c2f64033819202fc01a803300a7038c01d80d880670054019403589fa140c2908bd28067156c08c8bc702820d2c4dc842300ca00fc19680ec8063128c00181530392006c0f981f1034a00c44ea89a109ba00bc032803b004e276c071858f0066270c05b89d9064600d44e0810f0bda07544e6811906be050201ac359183900ce071802f01ce27045f089cd021607542f680350646274c1e689d88063128c0018153039207cc0d28031004613f4281852103f20d243bc80ad17aa032a018c51f0a4226e401d80e301d603a44f689e5183a085403b81870e6a1cc41e483a51465000e001806b00d201fc0de803103e2128c2688053151e02d401980270b2e178419e831306322f644de4033802e0bbc05a806b003613444d982f1004e26dc2c785970bc213642f389ab006613fc23d89bf17a22cdc18d81d1137a26d419f85ed05320fa415e405380060ce4034807f037a148427f851f0a02128c0d280170622014c17a82f914462a3c05a803b01c62f7c05e405380d614842ff400380fe005c034803103e2000c02989b909ba26fc1918afb1379014e0018053006201fc34581a5038600fc01d82ef01c602ec07684dd016e04145188323145d041619082f7145103b651282f71459000e03480d90d160694032803f00d2000c06cc4e31371000e177807f037a00c429081f3034a070c05d80ed05ee289450884dd1452109423581d1004e163c2de85e301b2000c17140ed805e006c5168a1309ba28c40e88a8f016a009c01d858f01c617b40828359028102ee28f85210a0231f417d80bd01da0f4c0718b1d007602ec4ea41c3837a13fc2518bde817b0bb463e805f01da03841e9407f817a01a44d48065151e02d401385970bc2069401d80e3007e00c40f984d105f227f416489ff002a0c5c4e2833f01d2102c60e89e280d301fc2c98069038606fc4fa80330062006c0f884a309a200344e2804d002227f414d833303ba116c5988a0513e62f3c0828319039a2b4a14dc9f509fe11ec5038b370636280414d82e080ff136400881c3037e27d450384a309fe11ec2c989ff062e0ce4034803103e213444fe829905c2280403f832d17b10b8617882df08d617f42f782e080ff281c27e855b0a4215cc502856313f62f7456e807f066d158e290856306fd164e0e180bd83d627da034c1c303d601ac4fb403183e200c4034806513d21c2c4d34031806206942c980bd002e27ac4d9868b007603ac00989ce8bff109401f40bd93d227f44d480bd007603ac00a89c48b2700c40e1801113f900c627181f1034a13444b38bad0386280c05e80270b26165c2ff803105be2802018c1c3017a280c26885e10c9e00c45024bdf89b211ea018c3cd13c6041c018800d1389) (ReplayFast.packedGroup 6 0x1b222f0cbe918ed174e29d85d280370a3400d45d380ba173e142814882670efc09945c988020dfa2e2c5270a46239a07dc5170a32250207cc0fb01f116f642688e504821d32089c483022516e646d83a511990a6e293829a8b6f09bc41e8b030e7d16d642888f704821d422d9c6bb0dae090437c45b189520412182c3a5075e1db2115c3050455108e120885680ef15fc635842700ee108a2d3c013002a11322d2c3df074a08ea197c0b7065e2c922d0c7eb04e61ba22cfc3db0f8516662a3854b116d165e497896d12c20e8c4a6425f823e097c07040c598562cd4062459586d60e622c9cb8115860a422c8c94f07c20f7c382419f8aba067a2c7c30d00220c222c2c585123612543e74585892612443dc41b383661f3c24489728ad7124c248879a89b313641cf45638a760fc4635455b8c2a142c5a640c3878e030a29ec3c7159914ae1d080ce8a27122c60645038a2e122c0a8439d8a2e0e7227dc33b09ad13de1e084d283bb121c0ee44ef855200d208cc53907ea15dc57a811903a9138e2418487100d13860cb847c89bb122c246889e89a702bc267c0cf000e0c5225fc85b04821d6a25cc0f703ca051a25ac367070111de1ec86d088db1a041f0883488d71c44463445b8d961a2412486f884630aa4118445586d60ffc6368539164e0e62228cc3507a1085e306821687270e4c5938ba0805300a447c4405880a2f2a106c491041901de03e8076862f14ac18b41bf8a7a06fa215c52d101d06d624481b48337125c0cd442587862b3220cc4a917e905262be81488827125c5c944118ac22522207c53915cd102e24b84b88477149411d4407892e1c72201c485158d05be248816e8803145466543e984121a820d3c549034d051e283814687a712941a6841887630b5c1698c3e874f0f6c15183af0c2d03a604f80e887370f643d8815c872b02641e38b7086bf07ac19c84d6817710bc05d8cb512d10d2e25185da86870f04457433f87ce09e432943378a4a124c079411188060442199c0f30a8a13bc617433186c624fc07b41ad86d206b20a6c48d02990ca628c8b4e841b0f7c106408b8116162a193c339164501de194807686470efc1cb4321891e1f9218dc4410b9208d218cc48509c10c5e21984b308a90c4e200895e860709d401c83e3153206ea0ebc1d7030a060453942fb86b20f2a0f1c47f08f2078c26742f78c8a134a11ac20304d6085a119c23312a608d214cc4b1053100d624c803485eb02bc08442f187ca2d2a171c3ff16a90b861ff836b16ad0b7e324863512850b2e04d8ac2857b124c0ad86270b8a13da15ac42d09d62fec23d429d8126142c1c5429b87522a7205dc3a301750a66325856a849b0da417486188463129401a800f061d08b6362826d0dc1080613a87a083d309d4137879883bb146440e41d794ee061c525408d83ca1dfa044c08d0112022c047869481131abc044881080a301c402841518a9605420eac6610aed074e009800f020107460c780c4839b0a8c49a41c38b022e5a0dfc3c1160906f633f88868373126c620417185d22af20aec3af01e5053e24e81990391053619d84d2829712845b74149896e15d2092c0ad041628ea08dc4b516e9045e25d8674821f0ad41c3410d840e057c10d410b89da13a41f08b4e8213004c00480d0820f081c10040fb874e03ec1d983b5125503ee1d380fb12a904161a6831081f70e9c1d8893081f303e435c86b307461ada07cc0f90d6a1ab207cc3af0d5503de283850f046503b6245842f09a6304c21f40eb85ba1c62074c3bb16d1039e13a849508d9036613a849500720f8c0dc40c58906251a061c2a7071102fe253844c817b0e9405dc36505460f7c1bc40b7893a066423f409385d22b8a048c15f014e087a042c70d07c20f7449c40818952173a03fc50d0a0a08c203bc1e917b501ae18182fa80d3082410f406587520ebc465405383ae07ea01fc5b7029d00d621b844c806717842d3402f8436004c5614003800600bc3c0403191d20ebc467402f800609b43f1402990a209e444840278cfe2422012c67f00430d0c1d7884f04f2223a00fc8d70df2023c3fd401b8afa101a001c27104d61e5a000c00100362ea41118003131213f42818025004e08d44c681170eea0c4c1a484d9133e074c0148331065a264c4ca8451053a00842f58585003e053c4c581bd131d00a64cb89990ab61484211899d081e099a012c01b00022a3c0018989175213f428180c50051006e29081f9000e000c290824505b200bc061801b138600944f7402f89fa140c014c0270469000e001802788c62f9a001c129000600044c68027141a13f4281852103f208d4003801b138e00960128266804f13f428185210e120912001c129000213f428181f309461b4c0018a8f175202b43ba802704622564290826706920b344cb899308222674196814508c60b441848995133e264417884511181009e0008a8f175202b43ba81290a42266400d83491652265a001c6d3025214840038003151e006c01389d703f2099c05684130eea0d244ea402782521b4c25181f30006006c54780a909fa140c29081f904ce02b4118877504ee009403b84fd0a3e148401387890a4e0d942d4837f02220f941c886130e2d009e28e84ff09fa147c29080270b520dfc25f8111147a0c9c196833105a60c245158cab144e))))) (q (q (q (ReplayFast.packedGroup 6 0x24762be834a8567029c159475d817e1434048410f8a1e043a398c75d0be513f628d873087ef0ebc27e42bd84e20af2052c2b90149097e284825e82670fdc09944058a72101248dc5490fed1c362bf870c81f7145407d44e787b22d221cdc3af0735073e2a381ce839b12440e640e787c6039a085c4e7021505761ec815c805f081c017487182ca1d7a42fc85f07b621c2479c1c912462ac2477c7d30c5a13b45fb48eb8f3a09b444546ef8dae09d43c6420184021bba474c79f04ea1bb22f7c4310bdd239e41e826f0dad236e633888c91b323ac469841f11c117be1b28b610bdd22de3ce82750dd51ba637482750f3522be37d82750f591e9e3d382750de9229641181a318d1208e444826f0dd1097e287825f07091cbe39788d4903713ac2b7481190c60f6c43c410f814e043a372c339172104662bf83bd02311a6646584430dd902c629b82c306d602c2278c3e10dd9022e2a584e909e2152437288a501161a623ffc72d04e21c82381c7030fe91da649d87ec8ebb017400146f3912209bc378435d86ba1da41ed875c8d9f208c1ec88108847027c5fc40a582ca0292096c12d162d0d1e211875681630ffc0588ba0825b0d1c09683968d9b1bcc36783df0d991bce1f083e30ffd1b7e0478b9a8bbb0ebc1d2881a899b21e41ee86de872f2bac26685dc86b721ac1d28872825b0d6c1618aeb07ea17741de812d072d12d63fa82730de50e2625a86f084cb0abc009838881bf037c45783d50a1e0992457c0df07ad225e47383a511b1221e0af887d813601a243dc09b17011cde36e87368e87152c2a4874290db0c4c1ff81d490cb13b4294852510da2194234887a900b14944024875817a237a3f2c7e50de121763bf86ba8f4b1bcc13a87a490b7082444a483586d62e841e88b27166e0e5a417c26d111d207642783db07b2217240cc8ef07b223623c9c3cf07b220222e5c31306d6172a3afc0a10441048e0938123072d1b6e41e826d0f191b6636c83dd07c6218235ec6d707c2212a1b8c37110d20f7436d459f8b3e1d7c1ee86bc8f2320643c884850f252066244849310f9203e04f8b6a81e30c6407888f28dbb090439f46d98db20f6c36e4807878e2e6235fc6bf10ba0f8c36d46bf87c20f7c36c43618d7e0f841b046c18d822f343b448058a4e14a443a44518a0a11423f3c4a90bb5097e1f8825f18d51f9613a87a28f87036c1f881d48f3313c41bc46c187c20f64360477f84ea1c8210bc273042d0dc61f083708da3025c368856e8ef308f43f944518a160fc422886888edb001408141c597d207123b3c0470619138e27187f68eab003c009810288ef11dc36783dd10191cce28682328e2f1c5c4bd8487123d0c8e057832289830a2c2608b588e6309cc5c3472f874a238a38ec8ff090e231238cc20b112918be58f8b370c5d1c5e241848d123917ee5cf85fb0acd1afe3ae83e30d7d0d861ef86bc838b05dc0ec81c4860b01640308360845f0c1411745b999ba1fb21abcbe90d3a11ea1a2c1770d3a3062032c0650b7105061ab834500c5016e02d805f02811c3629d828d07f615da385c7a304da224204ec3c7013a2e2a2dfc36507ce0f642df8ba515ae021c0548c3a845b08b413782750f2d0c4e1b583128e13067423e47058a160f421aec3d907be1d7a02bc057112d0d261a4835d00c51b86026830a845f1d9c1d48768815b02b411742838516018a140c2810506018a204c40902420f5a0e3c1c5001e071a23bc3e108ed18be1f6862e86071254181441b891a106a25ac2730fe50dee2a38678846b054c0438234842f0d94047821706f50ece257814c81170ecc04543b7876e12d22cac3ed0b291b4e16e8b1e8da304dc00781028d9312845fa46c7813e305235cc58317e9131e0c682b4898b131426380628d6f002406545f58c4a18c42fa46b5813e2d9a359c15f05e51abe29b84c30af504f602d805f02791ab6105828516810d7e1af8c3e825f0354068812f01651aae290814a8d430f942ca461b84160a145af447587e20bb41ea4171896e05c40dc819d0a0a07840a44413896e0fc434484750c36141c29d8413177a0e12275c153188d040607083d48107013c5da8c3f1562020c08041738aae0a8c0d184eb09da1b1c0b94575812e2ed227ec3df05460e9c27584ed0d8e2f220d1c20d1979066e284850d02922acc209419188663002000c57d152a13f40008c170322068c65081e10ae906462be8a950002305c27f84fd094212dc0a4819b032e13940c885728c1320bc30441c98952013c0e442618a1a2e8a0a2c3af047501061c58b5705d2125c130847d028a0d5c020830c81df066407780b6819b25c406646698cd209841c54695866a2c32334c49b05d2024c23e84390cd11a4e5ab85e90a160ba40498be107a91a2e29c807688eb0fc4285850507a211d4344407787e201dc344c3f117851a062618c2c8cff0fc42bf8426873312742af42e587fe0e620f9c439098611ec2ae8c2c83e3013c32281f103e62ed40808b9d068a0b94040405380f6014a33ac4e909e2162a327c36506510296052864f1685198613784428c9f143c1c3464b89062a7a322c04f0952072a30ec57f10310e9e24883a68c2b16042ff460d814a25941c345ff89462fd22fec2a1155d17be2428ab48bdb06e42858b568bd7005430e45e78a2e30922f1c26d04de) (ReplayFast.packedGroup 6 0x10fc27a837c806300c445640bd874a068a035c36509cd00c605e854915e2145409c80e9025a01ac2118031106e20341df82410e961c842d986dd0d160f841028a5504f212fa018caf1027201ac09680bd006203a42a485290d5609042d9874f0e961c843bf892e80d704e405e8af1012e01ac0968af1027203c42328837076d03c605e803107da03c42118af1069a04cc1c4442395e221ec09c40f1825a03c457880bd027203a42a485290c8a04e410483ed025a03c457880bd01d214a4120821b02a616cc2da874b0e9e1dfc62c43ed827202f4578809707da01ae09b806a87db04e4578812d01e20ede05e80e90a9214a402e8644825b2bc40188139025a0ab604d8161043e14345a9412d95e204e405e8031055a04b41a6813310f60e260708aaa857f160c20c42ad95e202f40188139025a03a429482410e96206c2da84850a9215143e9865d02a62a9c330412d825a0584331412d8aea2aec29482410b6a15bc3a7874b02a60ebc3e941138a7221b2018c0bd06d600c41f68af1077e2c7c59b8ad9027204b4163868b05ba0afc15687830a92145408986710c7e090425f8b8d0ea5044e32688af0f4a044c42e42c7826e025c035c103077e2c7c1f6806b07590afe57880bd006204e436883bf0b020fb441a8b1f07da0dac59b842716222e02156caf108462542096c13911b604b2100c2410e9104b609c812d040200c405e854915e214545bc82ad12a2195c12086290b6a1d2c50d8748855b04dc5dc8b45055904b609c88db071209042da874915e20b1c09c820104821d2c05e80311436189449b86310aaa0efc58f83ed06d604b416e8785057e216c2568752871304e430a8030858f2bc409c809716fe2bc405e8031077e04e45dc813715ea0ab604b8529097e09041a385b50ade2e04352815314b908f61f2833902d508061008031017a0edc1508af11576108c156823d063e1de436583e30739080601880bd076e0a841638af11576108c28f87fd04020ab41c443a793e21fe2100c23d17621fe43698b948063201c1d38699006217bc3de8af1017a0e9c100823d01d221f415082ad073a1fca43ec3a11731080611685f304020ebc55b88b6901b14a43224699875e1a62321c8eb075e20ba018c80d027217bc05e83a70a9214a428a87bd10fa090446d8031090a10c41ce89130cae054c10d81ff0c860db43a5487d87422bc404f875d16e60a841ce85b4901b04e42f783a715e22034120882b8e96206e1d7874e901b16cc55b85b68bdf0e9c2f783af100f09043a745ef95e202f455d8698874f15242948af1074e17bc41588070f7a04e4079822d02ca21f2405c0e915e1201e2f7882b017a15242948af100ba2aec322c2410c8913ae07984eb11720f6c46645ef95e20e9c2f781388eaf333c3f8470182c215ba275c5150c4605741ef88bc874f14a43ab87bd0e021d5c05e83a715e216d429485450cba1f4c0a984eb154e2292275c3bb09d51d5e1d385290b6a151432e862710362bc21e7c02b00310e9e3ab852910121de41e783a7063d1d5e05e852915e22aec3de87570e03152428a854501e6197447987008eaf2bc405e8abb0a520e24095871b8542201a067c137019d15d609b857489d7145404f892b09d5198e252821b0a1a1c6a328c10f17450f4e25283c908c20aa41e9834d020a0b1400282da8bbb177440583a9101902fe1508b84817b15242948af1017a02fc3288663027218dc12087570b7a16cc3a5848307c20e9407985ef0efd236e15885f08a23097c288466388ca19462da8663027202f429485150ca21a66120874a8ca319440d8c4850a92189c0d88c4706ca054c34c8aa711b5194632e8545074a16f20d8c4310a92189c3288c4703fe06c248fc2c505b5198e09c80bf0c6f1b1c57845ef82c22f8a159c165056502fe05e8af1027214a412085ef101e11b403285450cba247c33186370cba181405f85bc8bdf2bc4407806508da16f42a2865b0cba152428a85b50bde1d2a05fc161017e021c5cd893891e715243118b8716d913ae21885490c4e19445a88363182102f657880bd026e04e4067c09701fa2efc1e480ce817b09043a78241126201942a4852915e2151432e86270c0a02f449a84eb0e96057424481f916fe1c82275c5490a5213ac0ae84850b6913ae1e788cf09d6088205ec529126201942a2865d0c0a09042a4874b017a24cc2de841f010e23ca499c55500ba1912479cb7f03f102f6294893100ca151432e863b0c4e2bc405e85b5188e23cc0a9856f0e6102f6294893100ca151432e80bd1266237205ec93104821d2c2ab852900ca151432e86050cb608f42a485150b6a17bc05e482f905e1e8205fcb830a1a0ac405f493988ca23543a584611306234249ac087012e08f43f6841f0fdd24ce45d820d119524c6578809917160f1c578475d82c20ab43ae48a382a6058462388508c8b1d3c3a587210e7e09b40ae41c98c8a014c0e446618d761cfc330874a913b227419d88a2923f152428a86bb0e9e247c390460d9672005c30646418c822f040ab8780817b1fbc3f580bd0fd90d7e1af8644925f12240ae46c98afa1b22483c79b04da222242dc8fb120e216c54845ff8afa17fa479c48511e5219e2438866925707fc10d49238a921afc31189218912121c3c748f38fa610c40958153054223ca48fc4891581)) (q (ReplayFast.packedGroup 6 0x540068104890f152c44c43fb890e0fea1c1c3b9070502ee47b88fd118e239447680bb11ad11fe4ae8945074625aa23ac47f08f2132c0ce41a78d1a069a21fcb370b950fee2bf85e2870b03ec21f890485f7143c2848384827b104c09e867f05f610a209ec13d19a211d2147c3fb051d18fe2a585491165069e48288f7034e23f231cc7d5073a1f3a2f1c39715d60fd402f86668b8315f45cb43858afe1f0c1c2443f91ee10fc46b4595892a123c4944575801a053a295c09f1585083645b820d0dd1141e45b83a511d113d62a5888f111222441fb888a8613247c18444f184be19fc03b821f09db141c58e838489d713ac32e408d8872130c29b8c8d03e611ec046890c899b0c1c40286fd0a2a13342a586230cba01942a244cd9126222c4468889112202ec44742af855e2e1225ec3b908a912ce44783d911151226417870b11d60fdc483448789362ba222fc45f091e124c47a445f8f52122c3d1440d840a14bc28b85590ca630342ec83e506c62eac206429d831a035c14e445389420d3c1538310834f24040d387aa887f23f446382a3184910d61ef846886e30dc45484019809a0062203ca8906ea29a214bc263052e098c08f826886e331a41b886f285fb0bf43ec848b0f9d0fc61f887aa80fb01f458343f184da2262069c13b01a50ef62a384bc87372d2c47e4383843a143c1c141738c9a1f943748173116d0e3625888fc86e305cc411436d8a2e33d21adc497080e11e218fc2eb16550c1e183848f091a122c3d94307860e1f3424a8918860f124424987b685fb123c249897685cb057c3af41e98bc607a437342df8a520572163c2c7030e060c53a42c7948605f452342ad82ae0c0a0bdc1df02f60e7a112c2250302060c52642259492062453e41dd83ba08a41128a6e83bb29b454041cd802a005c1104191883e0d9428c8535040a06420a6c2df0299052e2a083bf015e1652099c3bd0c5d044e29d8076821710cc25982fd071a114a07ec70d0a7603f41f886890f82040207ec2850ac503a629d868881c313c446540cf8a4a149c46f40a5821603ca018c527075203ca014c03100522152034ca57022500a601480e9094a029457880cf05520d340828133039a2aac006800f01c201a409c40e98062052c07e81cd0272033c0748029014a2bc428a834711b61bbc491864703ba12fc25784d50f1a07bc39c41dd877e1a2a0e6caf1019e0294163813882df0d34662414b88ca00a2067c0e9005202940188af10296033c1e986be829703a42a48031019e24940a586ef03ba0ab20a5c13911b600a2067c139014a033c57840fd8906219a014c0a5027205bc578802900621b1c16386bc80532bc401880a502de04e436386bd15e200c4052816f02721b1c2908137012e040c07e887310d60d6c29383df162a1514431814b0cb6073443f8937110200a45cf41cd88520c1c57440fd82720294578892501f906c642483e30dad05be0188851027203a4018816f1226054c1ce8515090a15243358431043607fc425848706da150c31c416f814a2bc40d8813901d200c40b782e5039a1bba0b7c0a500622bc40b782c70ddd05be218884b10920a8c0b781cd910e239a0b7c137012e15bc0818153006e1b4c0b741b18b6a073409c892501d21524018848503620ab6079884b074a21320d8c925014a00c4578851505ca212c42681b1199907360188851006213d409c892501d202942a48af10a2a0734338862b0559073607e88e710962e044268849010e0d940e640fd826e025c2b780fd02a62efc29587d285cb15d409886da855b212450d884a81d3029457886c7027102960188af1014a0ab407482e506e21e4c0b2856e85cb0acc0fc40e9814a00c4578831f01d20b9432240e9855a00c4074863f07130f6442740e9863e0ab4052803115e203a404f89250ca213343e9810f122d0c7e15680a500622bc43c9880907ba167436b42ad814a00c409c831f056619141c48af1014a04e418f82ad0062198425285490a2a213c3c684890ce20e6c07985c1054213b4292832910a6021c21a845f1702113439c8347107a054c0f781b4863f00c42a48515087e1e4418f86570c5216d462380310f1a055c39c4389871218fe018884a887f00c44278af1006204e41c4843f10960ebc42884878a92121448980f302a613b41108087065110fe425884f075e21441f688e7154e2e040a988a3010e23ba1f6c15f0add0e2609c838901490c7e31f86ee83bb12243c640a580620fb40ee881d0db2029440483db063d0776018843f0c8a00c41f686630a92077449080f30a4a00c4230885283bb00c41f6843f0cc604e42a481610be208841508087090e21a40ee8860890f17c415080310a92212442584870735198e1f6803115e204e4330c6610dde2d7447346618e0218fa322c84f075e212a21fcaf1101e04e21f6c03115e20fb440e86d91576026442f852717162e141d082a1025620421f6c03107da1912213c86501e50fb60188af1087e0fb4330842710a119863228ab711cd1916427884910a20fdc42543ed80620fb4578463f80ba1b6a2f7c841108621141fb883e87db21241f6885089eb12142438862887f00c4578884f109221443ee83f710960fb436b8273084f1c6c1ce43ed909e0fdc0d6884a876f09e4669438995e20b9604f80c2825b0dac29c82e481e3) (q (ReplayFast.packedGroup 6 0x2360d4806f0232127c2308029121e0fc405d802910de047c48088fd09aa2412037c01501f2025c33d80b30a4217040c881f300de05fc2338439011a32ac167812e83e7064429085c108ce14dc21c84c3011a13b20d4c01501f2025c09b82fb0206003c10d419190e200520bfc4cb0992018a07cc0f9029b0b9400a40f9802a053407c83ff062605fc3578bbb03e503e6322823f029a14dc2618689002a064430685210b8203e41e58307098610e40fb8489011a32ac167822506ba13320c8c461029905fe29c811507fe10fa0a6c23f002a148401485c110e2119a08fc7d9029a1f52058c3f10162240208cc60d0029043e09e88b0816310cc3d5407795e208fa00ac0150a7201dc2be83ff0aee075408f8ba080ef01dc00a836b08aa02c41c981be813f0d9c129409183de1eaa046c4c303be255c046407780ee241403b861d021e0054290809107f6236c04f88f711321d642a582e1055d027e25e80848123046403b88c70df20f8c42c88fd0a661d640b688990a96187400a853911ee10bc1c285e70a060d9c150863308ae0ee412982bb15c901de1a38029002a0b8404f8091002a046425e84f50f7a01dc12088e680ef051428a86570c5209044288849109e214c5d7833b00ed046646d810e813f0244014810f002a1ce43a9874f0e7e1aec294820507ba152c137809f0e9206443a8848b0bce144c10c80f305420d8c1d08380813f1d3c246823b04320ed404f868f02320bca0a2c48d091622fa087c10f0052241408780290f6a1d6447e86350f55043e0878905002a0b8408780910eb205140fb822d0d1a226447e88ed0f562164463854b02da07bc19d8b910a2e28240bd88f6828b123c3d5410f868e02441168015021e12f417086fd028a152c44d41458d3206a40bf82411092212c4298145109d06a628a86570c5209042da878d18e2214a087c091002a1c8425e822d021e06a210cc529105603ca0d4c48f0e721d2c16f874e82ff0d9c2908437057233ac01a811984320e0a048c119002b0bb42ff817f0c3a005203bc185172100560bf807701220054121825f0bc6226431f80fb010a240446b88f710b206a4472425f810a10e426181b91132152c46b88f711da231c4728365074611a2121c461002902460bf861d05da05fc03b824301221a32121c01505da05fc121827f12020e74150825e84ff1d742da417f80520a3c29a8065051e005429b82ed093a130c21c847b03be117416682cf08c2324429a81b90dfa0dc41a384dd124a122c13f80f30a96283c51a899b113a05fc0d1874089bb137443c884510e6218c2a5848d0061137628a85290a8a197c26e854b01e6123445f44dd89ba22a444f8657067628d2147c2ed002a0a3c014453585da005412180288a131b64120859e848714dc21c849d098611ec0ef824289e303ec31f877b0e7a1d143b7876b0ee606a62188205035113b6166845c85db005423182ed002a01dc27684f1045a1ed433387ab010a18fc480843308c223da278c07705da00542768439098611840dc822d010a13c43d585b502ae1982278c68b0d0113b60fb8537005210e4261808d08ba13b416782cd00ca0892276c029087208b434581b90dfa104c266c5bd0a4e03cc087c54b0e6d01de00a8537021e0f2403b410f821e1912219c431084f055c1b642ed85da0f56407823e85db00a400a84c30a6e10e4046824388ba0b241668b98821f14dc2618688802b00542ff8242817702ec31f877b0eee1cf43a2876f0ed61df4219820506ca14643254091821e0242157c5170bc6188c31986628487005446d8466834f0ba41c583d50a1615b40dc419182c213ba09ec2a31295027e121821d013e1a3a05dc0bb10ee14c444140bb8a6614d44ae40158322005405d84270052043c26640bb802a142405d813d0222143c17686188337027c11f413d827a02ec0148191034d02ee09e822d032200540cd80bb014f029c1574427832200540cd84668323059409e8231084e08840438190884f0ae412fc0a7170908c61588034827b097c00ac015027a08c42768427099b03ec47b87591132235c2a584cc884f08b401481710dfa019427885b5048215ac2f7854b084d13c63a8874b0e9e0fdc3a444ed88ce08c609e8015043a11941184191805218fc476885911fa239444c88d703222402118c08709da13c411887b50cce23f43d589050c6b135448044f1810e13b4042822d0b2a23b4472889911ae1464538841e89db00a41188805045a1bf4355806501e6152c33a888a8827193439484950ec504f6053821c802b087427684f1082600a431a83c9027a128400a46358d8e08fa276c67f09da01da278c4670c6a0f240b284f08c6b191424c857f17e905363ca87d10f9205343dc44d583de12b426a86470c9218ec31a81d11306211a31ec0fb005218fc46b866711ee133631e87aa8177133405d46618cc21be2355c3470d33123c246879a8c7b216447e88e511320814299842f0c7a31c2345c22f0ee21dbc1d1876a8d031dcc3b787450eca1dac1b2854b08d1199e01487588cc700a442c88fd120a260c480466191ae1eac44c88c7120a14640f7854b060505362568433029916562ca87b9091a1f62326c48f091a1c8a322c029047d187637c826f11310a3e2bf84c312ae1a0430e8197051d178e6498485198d172e1ec88ec802b) (ReplayFast.packedGroup 6 0x4ec35a837e82ff02e40ea81b700d2159409dc53b03ad02e610b81d5036e2c4c248837f0f1215fc15180d9073a061c49e84f702761c3429d817f0ae602e41fc828284330f24089421783aa01a414441f3892e2fb20eac1d5162606da0a7c5470922145432b8629029e1e743a58c7111a1078e151837c83ab07a40db81e3041612444a88401048a061c5af82770b1a13dc1f2813b03aa0c8a0f1c1e303d3027412241e3892206dc4a884010ac2151c28a8245030e1e24057813d018a06fc16184b901ee0a54191414f8a8e124428a86570c0e04f443a40738416053c59d83ab00e60cbc1f782eb0e09078629d85ce83af147c1b484510a21074624b85da836f04e45f18af081b30a8c06c41b183de0ab20d5c54d0ce902262c08088833f14b42df419b8a5a0cfa0c2c485053504fe1f0821680830104334869280e701cc389413586d21eba08fc1ef060500460088575170903a61b387ba81cf0f9419340a581ce04d2044c359157d00d6230800b048a00d41ca8088806b002c12280350562022408f83a100161e240c383af0a8202bc1338733026e113418a82d7033d00d60d582b10112066c00582b1006a11940c2811f0f1224f42a480a5000603a40db8525018903a608f800b0562119401a81850f1224f404480a5027e0dfc09b80e8827f000c61184010cba0f7c31d81b11189029649e8185041615441bf8523184604fc32e865b014a18ec49b83df112a23020dbc4eb0a8901260248a84836322243cd81d1118103a6074856308520a2c596419b809202541e7413f8cb624dc32e863b064a225438140898356027404440fd86ce0eec09f40c58ea6091c3fa40a581e610042a489028113047c0058231011211940528187030a033c0628c9912a203f40d440c5830a033c4a887cb031a03f40d48cbf096a03141d3417b850e1fe20b4c53b050a17843e540a5801608c423281850112033c4a8811f030e022e2a2865d0cb618ec49b80a50b91022600587890112002c08f823102d211941d782450336099a044c00b0462047c0b48465030a05ec64c89510362022c22d80890b7106c608f82e302d105ee105828516be09120b4c2310016254408f851502f6326445a8465030a188c2e483a10a8605a20bdc00b0f12002c08f823108ca05ec2a183a1036e06c20eac2c1050106de123893d0d761d2427e81688363002c08f823108ca05ec1d783a1036105a633e863302d209120d8c62f0fe1061638e848d0906230a0bdc20b12a206c42e485150e2e30ac32e865b126e05ec5af8277030a2bb447f8b87118905ee271817b0d4506c665f84b5074e1ff40628bb708e1036628a80d90cba151427487b081b3181406c40a58aaa32fc3fe8c990e3212d2044c3e101e6029429280888357002c14441a981e615142a4865d0fee181437a86b111b1066e2bf839707ea1014191416986fe24f40b482770bf6159c123883082d315c4580816907ca0c5c47888fa8323091c3c041878f120e9441d417b89c609240bd41858e2e120c2468cd3124d05f622681c500fd05ee241848d0d5105361b082470d9904be593823282030f6c5c8405f85d206e405b81e3066a017c08040118022053a06cc7990c45002e46d88711626002a034c0150eb6005412586a680172a9c00584ef0051002e005806901b1047624884930f1d039e24884930e45036600a822d097e151c06c85b5103e0904179884b109215ac0d8878d05460ff206cc015097e16d457882f306c208b42b587370e72151c28a85590bb211cc10c80d7155501a603485470a2a08b4014803505420474455812f0b66254412088490f1a00e424a80e70ab20b742e1866f031a03640c281b6825f00a411685230a8e14541b0892d08ca104c1a385590cf212c42ec84ab073e11840c6854f0e750476405800a80d3005425f400b843604bc0a6800b00d2005401380fb0b221614180859903d207fc28785590ca617641f2889917560962034c12f07a9002e09780690b2205341808015043614340ff8291004e16f446b83650a32002c23288d70a3216cc01382910b3207a40fb809108862a7c2ac8a770cfa176408e87ab030e05f45258a7b000a077c0d5411d83d21d1433382570932131a005c0150b3212044378595089a0d6c0bd82a100160b740c881d7023a13620c8c6c30eca039c3954069825e086c28782b900d105360978015121104be097811f002a08b40a685bd12a212fc08c83a5080105362b585b4826b1c9c24a8760825f0bcc578411f846200a208cc74b0482212a050c0a1158502460488758822b09dc5ac40bb86820c4200ac0bb00260052084c1ef14f10056589801481f30c1459e40bb95860052034c19b070d005600a8acb00d102ce25b857d06921392048c09112090236173806280df17d46234069954e00560468015068601a436480bb02ca119a00ac015011a025c33d806f00d202ec05981090a6e0b4416a8aad00960c2c18883cd0aba0752037c14d002a0234037806901760594328863c817700542b7808d8c8a01be03480150ebe003c0e6830e80d301bc07c811500d22cdc1e08c6e80d3005403783ff01f201a42ae8539012e19ec18f808d0eaa04d417f817f0af60784130847a816301240e5408d802a15bc07c406f80de00541f680f880df06a40378119011a00a448788f707e218fc43780b109e1)))) (q (q (ReplayFast.packedGroup 6 0x1e0439687d3088e2ebc220893d05420314216849b020a0f2423180cd02121fe2067c5450cba189c12387ff0e42124c61e82bd06ee06aa046c83b0a4e01c40c385450cba18143c4801b04ce0f6420f80cf011a02f62498780811b006c03881870f12099c1ec883b0a4e151432e8605083e033c5c782a10c4e004403187d3017a095449e853f087217cc001849b024a0232067c247042a084c39080c38926095205ecbaf0e061b3c12a409d836e04c2038c53d0021018e21d86408023006c0318071013a2b144a8801102a615ac01980bd0186141c035854706da10bc231814f118102f64a8801102a615ac28b80bd0a0e01ac2a38aa30e5e033c1d282a31175033e375879d1172205418140c38a421f4c12a81c30f4d02f60088153087605cc12a409d80c6027205cc4b1188a03b43128339126e0bc40b5409d907611ac05e878880e3006c0f98ac5006601942b580110dfa15140a98255041a1972031c80f003610ec0b381ad002100ce00a85c4803704341448033003610ec038802b877e02bc0df82c301ee12e4639812307e6018c01580d280e30efc23382f5177200740084033859600ca035c015112d00ce41d809d030e1e24293801b034600b6235801d809a0aac2d8401b805e0914035801d01d2006c133878906fe0f641d78523078202bc2a084f7025202e200dc3c1015e128c00d84c1081e13dc031877500e200b40e5801301a100760358463018607cc17781d500d61344111883b04ce1e24067836507b2151432e865b0cca18143078621083e045c1bf83e70b0e105c20a839107d6007403680330679045e03580c303e60d3c3c4826707b220ec1b281d5019e151432e860506f20a8461f81691932045c49e84850351045e260853b0292049c146877505ce1b82061c06b08c60f1c035811701860a9c1a78b09058a001c16d4117835a02de38f801080d702dc589806a816f057c035c2890876119c03582c307820dac2ef406b830a2c4c21d82330a7a12a423380b7009e075441d82670f12149c0358544816f14fc05b81250462075441d82670f12149c2a2865d0c0a2e3c5cd8217054206541bf840107ce161c1d382130c06045c3fb419589521f2c0ca804d017502de0ea883b0a4e151432e8605042e02da119c18500222b140d681f284631b041238476830b08c41198185002a0afa0c2c0650952054c41d82670f12149c0c2836507b2151449e865d0c0a08fc02784e6847f085c12a8041193108ce29e8231813a057c0f9c46b04ce0fdc3c4414181ba2d6a093c57d096e07cc0a48573024e0502056c28d015908be1ef88cc845b23443c388ca835703cc12a82150355085e236848b042e1fe205bc46d00ca326405b81a884370a1463b42178dee238c36f88d48403012c67141fd8096328a022c49b061a11e4571804518fd079600a86b8834f069c0dbc0e50a1606da0d3c49b034e2a8407241a781ba069a046c08d06a22b220ebc2d119d10236262808c83ab08bc12385dc81cb0ba457f408d89362f1423c80e5011906de17481b90bd2037406f869482ff152c13586228147037405185eb1709008601084bf002a04e204fc493084d0086211809f00520934014817f0a46151c04f85b3068e04642db83e1091603cc1d285bd17120dac0108bff16ad05fe04f802902fe04e42d98af108321acc02381190b7a0f8414f808702be08820bfc029013e0ba42058547045a16cc095817f04821b7435287530e9e06dc390417f813e00a409585b302fe0f74427417f8f1a124c04f8029045a0ba420585470a2e19c4315817e836f0f74249840c82ff214c3c68c710e71045e2f984ab09622dd425a404785d2126c1b58c3916162d5c090813b061a011c031811709c104ee24d84db09c2050209ac2dd0b5904ce006830e81df12a417486590a0213fc1e883d70372048425d811702821d9a05bc04d05560c3a020c2e9016e03bc285804082570d4c24d82e90b1d041e255818d1789027e08e812b027200440a98509013e057c083409f802a12fc291854715e212440798aa3151a0a84151809f023104ae095811d84022122052c11d04820292095c1390022057c0954107820e16ca095c1390c6e124409c80150022054c08c85b3097e254415185471546041e37782410efd03663ba80b280e71d44125869e802300d40088073162616d2039c035002201a62fc87f2802306dc034801116261682008c1b7162606dc0348c99041617cc2ab855500e6036429380bd196e004465f8431020e1d5c1d4812b0a8a1974332863b0c4204cc3fe87cb031a111416e82a514b62d1a099c65b126e197431d83a907ce15a438a82a504ee07f45994107817a32dc1e18134817b149c05e40d98fde09cc376407380d201cc3ab83f7196e03a4122407380d232642f981b700e604ca034c1b700d2041c09d86b512a2041c0db806902761ad45b38087002a036445d88c9053e22e206cc107036e01a406c813b8d361d22083c0690e2102e6350861e80d301a43de81b7162602e206ccaa7002a2ddc08381e515ba0a541e08c73059e0c5205cc0b900d212440bf80d91076099c29383a90e360cca06cc49100ca04ec06c895a82ff02e4034826707ee03a43c4413b8fe20fdc3f640b9836e2c4c1444069836e075405c83e300d225441e281130df501a6034845a817306dc0ea80b902fe) (q (ReplayFast.packedGroup 6 0x10c4242875911320564489831b07b6045c043846b0e3e07c202ac04100de0154105814080ab01041bf854700de020c122801119ce015455d804708d6243c09388d680ab20040088ce700820dfc03780830eb222640ac8055092211ac1a782e90101015600886870d0a099c1f3852d0a8e020c268851700ae235c08b83a306ca194c1de8c09086a08dc13d827d00da015202bc26700de020c12280990696015c1ed846b05d219ec08540578a8e030a020c08300de099c0088c9d0df20f7402b81950416004437c8c9d06fe091408d8691167609dc1ee8517100210441f3865309220104235405784ce004437c83dd193a065400886f9193a0dfc2a3806f04ce020c488805700ce12442358071008e2002038c899011a235a02bc011010601bc48886f9193a0dfc1338071092211ac023836900ad01c61ee854702b501be00887fb010601c404985d30106024c122807100221eac3ef806f127a130424b84b70e1215f429d8573065a0bfc0a4828d079a02cc0fa80fe80df00443ac806f1131024e1bf80830022260404981170a8e00443d584930fbe0db4217846311f9024e1bf824504ce01c400887ab0fbe260455d809910020f9c0c5852d0a8e124c28b8a6100360274329861105420e8413b8331070d01be32a818f0c4a01bc2ea84ab022a19b2038c0110f561f7c4c0826701061be41ee8913127a01c404981e106fd024e13386f907ba124c2a380bd003602fc03340718106099c00886f907ba1f7c4c08913127a1eac249843b02ce01c42be81d100ce261c5cb40718022020c3d584930fbe2604122859900e2019a046c203027501c60748131078e052c3ef8599087602340d98071017e00ca046c7df0876125c0468585069e114c23182a7000a0c2202bc2e900ae0e2c205850d0a0a04ba041c0110ff6053c12280110126020c078811701e2094413380110212084446b81230c3603dc30480e0824700440848211041624141bf80dd16b609a4095893c8213082c1288011120a122c0a8815914c2244c33e893d01ee127459d819906fe09dc2a3812281e3099c28f8abb0132200408480f107b62df423541098022241410886ad04ce0dfc2c1852d07ce100c1cc893c81e30044482848b0a2e1ab40b940838126053c00881a9022e339c482848b021203c4489893d093a226446b854b00660db45528087085e0a8415188fd08d620a40cb808281e30564078854b0e89042667389050b3203c44898aa5127a0a8446b82a3021211aa078cce7120a122c0a981590ed6061407881c9054611aa0d4c093035a09120c5c3db0b3a11aa0c2c5170ed61d14135817f0ab203c432385cd05420a8c3b2835f046a2ed2049c14f0022099c4828c9d0df20f740f4818b030a0dfc0498195927a06464888912830b122c64e85470309062e00889050916121c0088c9d030b2444033417384ce0dfc2c185470fce188c235864709f60ecc0f5893d093a06640e3415b80662a8c05fc087017d05460088758829f00443fd81e9002210ec17e81670fbe07dc048890513f2045c008898104ce145c4898aa3172224f4150833906762abc2354067810a007c019403f8ee20f643b5403d8c8e16ec0f7832109ae06ec033803d0b3600fc0c5414b98c617da09dc3a3027d04c629e868c824f124409340bd84e2124c05e412b831a12bc0374127854603c2046c08d154504963a583d90e9d048e15a836c824309ac3fd41178b96235a086c34d026e013c04083ad079a03fa078c5171546195c10a86290c0e03c2077c27104261f443e487c50fb61f642588bb2808f011c077410b82760202084c04f061d04162a384b114c503de44c80931201034e29884b101a503b61b281af0c9d0386109841f11c9034e1f383bc819f20946268816819b14ec10d409384160a1459d405796ae06e4049838b00ae048463f4071873a10ec31c863f00e1030e3838aa2817b151c03240b78a2e2b7a04ec15b00360236485803280e3006c3fb406582b600ca031c2e70e1100ce28b85c6802300bc008401b892615e2008c289059600440a5801b002200cc3c48267075e0f6403285f300c6030c035406580360044019878904ce0f641d7806500c601ac24982550006186c04e406b83221c82032c0110066052c0f940338cee2aec05b4011811a004400d843b00e2019401983190256117a019c011011a01c40328033158a006c28b80bd00d6141c2a3834d019a034c338862b019e0e943cf8655181e17f447040cf869a1e7432a80cf11a5034e066834d01c20e943ce80cf11a619543128627126e1804323810b11a2118c40188d4819f1e740ab849b02562abc17488d5054207bc1168c5f09562cba066c74b074a1d3205ec0150036151432e8627017a03342a2865d0c4e006c06783e10d8a2bbc6078b650de9033e2a2865d0c4e006c3ce8aef181e234c15080ce817b1d2c42e86bb0eb6151c221406580662b141038015003601942a2865d0cb6181430780bd0aa6124c3ce87a10f3e1eb420f83e706ca021c30f8391043e04a405486b6817b151432e8627003602f423680cd819a1f4c223825505421e9c067c1331585033628b815302ae2a9c3cb81510d8902f600a885d0d8203cc12a84010a96054c5538746811b01c4008801b1076061c3c48527011a033c05e801b0f12149c06785450cba189c21d816700c6) (ReplayFast.packedGroup 6 0x9140158051009a099c00684a703d2258c01b80190046015c0b48c99007e11ac246833b00be019407c830505ae326401b8963044a004421b85a701aa034402d807c802324f43a1801080cb0cec2468a35150608ec5c881810eb1017e133804d08d60cec028834502ee1a7449e8305151500fe006802b056200fa011c26703aa008c4724057805601441bf81e9001a129c0328057086e017c2354019848a00ac13380670a7601a400c82d9009a11ac19d800d05aa058c01a82c70eb10066006801916a501a6006802b094e2fa40bb81d9038d019e0f483a100a20dfc02b806708d5015e0268267091a0cec549805680cf00ac00681e900ca10dc253805e80cb0dfc208803700a2013449e84830116015e01b896304ce239464e805680a3031447e404d82f62412020cbe912a6098a01fc4a702c6013401981cb0622076c59e4019856e1ccc22480c70182006201cc459019500de11880848067129c0be40318a162b82016c06911ed00ae000806900a9006e0908ce70fd100462568a62801b000400682450022006c034401180220004006846500d10046006883b0a4e0004034824500220f240158711005a0e5409b8789030e0f7c1b2858b010e1db406a402d801a00ac1228011079201ac0bd848f005a044c1bf402d8be600dc0c3814d080100ae1228011001a00041e98068801b00441228219001a01540088245177226043d58091120a123c015891508d6258c46b83df08c20dfc2a38bb9120a00b41f286e502d500b62a386230cfa0e6a015c011001a0154252834d03f90036008800d04320912006c05508c2015423280550022091400680af077e0dfc0fb8091120a00ac01684ce801b004402a8245006211941bf85470df21eac2f981f701222414247800d06720f4c235807500720f8c4d68b90801b1eac482848f012207dc1bf84110df217cc1e9846b00720f8c1e48b23001a0f944d6838d077900c602a8011048a11941bf81f7012224141e9802d8f56123c09485470df217cc028846b00720f8c4d68673060616ac07a82150ff50046000801100d211940088245000201a400d8267007e1e241ec806b02f6123c133883b000201a4019804100ca00c4001802d0e61019600080690a96246c3f1802d886e126401680cc80830ea429385450cba181428a82470dbe05fc35d86ad0e7d00fe0088245006f00044bc8068806701ac0bd848f04ce20ec1d4800100d2160c1bf80330801006e1e0802b05ea00d2008c00111ee11940088245000223dc07e89630f5600ac235849500360f04057898104ce0244482833b025a01045c8402d88c20d5a015c2a908c212942a080af07821ccc17a844c8023000447b801b08ca004200dc267048a00ac1ec839511ad00463d5890503ee02444c08267005a258c46b801108d6006c3fd833b10020e8c01b8a1d05aa286201bc3a3091e1564327841b0b86021c10a8129037600dc081401b920a099c46b87ab091e260437c87fb1002023c1b283a306521d642798155027d004646b89630f5624142478091000223dc133822308c2006c01f87fb000223dc3d5898110020e8c35680650c7e156432785c3042a0042032c4a5086e0ba423a403f8552235c3d58905091e07dc04882670ff61be44c08801011e0d941d183290a92272c099893c80371eac482848f048a02d4133801b06fd00b63d58905091e07dc048800111ee26041338245072a0f1c01686f908d6003401c833b135a26bc5c8400d800a0144006402d878e09942ad402b8262021200dc963005a006c3c588391042093c4198817019e07bc1f385d10962034c5d983650532168c0558354803710442a3803f0ce619ac3098937003625f44a689610b2e03b41f3842b089e0e3a00dc5470ce2162401587c500362572015c54701a61f444a2847f02aa0d94327808f005500b639a803f0efa1dbc3bb802d0e6900ce28e803280af034c4824055800223da020c51d0b321a0c105843712fd00fe13880ef0f7d00f62478bf10f8d00ce39884990abd00be1f38415174e2d2a016c51b01a500ae3118559104e170c01e401b83de13e2008c899036a2402000c02f048a000410c8010801b003406a401180221fec0088001005a09145dc890509160dfc2a3801b122a235c019846b07be0a8c09380b90422084c47e8447005618b4400860b06ca078a019c3c90219006e0088001048a2ee4482848b0792151c21d816713021f7c3d581f7012229e448a88d700360dcc04a8a64803701941ba801a805b000401f80110df232741bf85470066235c1f08127005900ce00886f9193a0dfc2a380010a2e00cc4828c75084a0a84235849107c6118c5518a5902b21dda019c001048a0f2400886f9193a151c245853d08d60f8c020803312162a92020c011122100fe0088001048a0f243d584930df232741bf8547007e124c1bf8547084a02741f1846a807f235c04783e100c9000600887fb00de020c008803f00aa010448e800108d6243c673889911ae152c0934055959e05a2020c08300de00fc020893d04ce004437c83dd193a0642020c53b02920a3426084a30222036201fc06f04ce020c122801106fe151c0208055127a015c105803f0c62019c40080dd04d204d4585403f890a145c3128c4716a2056410882a10cd620b401f4067926e15a413b85e480af099c0088ce7127a))) (q (ReplayFast.packedGroup 6 0x151c009800111da029c46b8011012e15bc5d188130b26054c0ff802708c623f40bc816d085e299c00c88e507822a041ba836f032500661b283e7039d0046007800b0482004c37c801110f62262008c00f0016090447680a70076235c00a89090a8e119447b827904de0064472846311fa004402887ab118e011c48084850819006613c82050a2e14bc1b283e70ad20e8c026819a801f002c12080550ff5002e00584650016010c12580010d2e01044288bb90005002e02180190026002c000804110a21b44001400b8016006443880588017010c28a8019002a000407180570052215c0208547006a10dc00581530f1a1bbc247811f00be0acc35e800e80372a9c0348c8e80330154000802d0fc1005e24980b6802309d4036400f83de006c01e400380de00b4007800100ae148c01080130006204c2b78ba3009e0a442878017074201941d78025111e004400c867d15720f943c28179039a0b94004801d0e490066009800100422e8c0ff856f02a6189c2eb84470aaa096406b81d2802f003c027803b00ae148c008801700ba122c30b401780020084014849700460d3c0fe40118002008401482a10546017c24d804b069e0792007c001004206b4009400380de015c007806f092606940008013004200a455d860d04ce028c0018037075210043eb83db09561c4424d836900ce0184031400f8002003c02e806f004200ec24981a50026015c2a38523002203cc00c88130ade025c0fb804f0522009400b815318b2137c203401984ce057400c4011805200840d2827104da01c400186e30ed20fdc00887ea801f00840d28463001e09b401680718026204c36e86da801f01bc02b8547002600a424b80210076124c0d286d50cfa01c4409856f001e054c2a38029007609541b68025056901c603780570a8e00ec1338019018a0ebc19b406f802a00b2025c49b00960c42036c42f013d01ae035818103062902035ca3f031229aa034cadb17ad019e174840916ad01960008a8c80830004020405f8002047202ec001068d016e00085bc80b300042d940118022069a02bc001097d0156000897480a3145c09e404d839e19f421e8b3e80930cec0804045826e1d52021c00110b100d62778034808300842da403b8086088c01d8029022d00ee2368041093600ec02681a5009205c40f28045008500ee020804d034a11b40248043008212cc40c82e90936155c13c803b095617b423e83e5031a11bc579854e80870004021404d822e01341ec804f80020462026caa908da000417288088093069c02e4045808a0cac092404587b2049411c87ec80870e244254041952e08bc45e403b8a5e155c13c85670cfa175c2a7829d08e500ce2a38517036100c600085b4801b0824006402f94f6060c525400b82c2002a016c001027100ae00081f8803f000400a81f88027000403b400f801e12841a78200801f06342328013001e118c0b3802b16f61c7c0e98755033a035c06d805902862b142da80fb002a007c016864315aa00bc36e85ee805f152c12e85d5014a047408c83df0cd500b600f88850045007e07d890f0b320fc400f88a1021e229a015c46502ce148400780130206070c1f481a0804704740d18118803f152c07d890f0b0a0fc42ac85d904b6097410281bc803b29fc0c18a4e8037041c54d401189360ba407285e901be1404285841d0089003614b81db191d000600e800d00360004006829300210076230800d05960042000c00d01420004006801b82ca2c4c0064001803a003400a8001003e021c00d8054803f2b0c006401d801a14ac008401b8de223e446e88cf07c20a7a008c00100e623da006c0010022091401683c9003a04dc23084d300220914000802d003a0e5400c8037001a129c28e8ae906fe14b40b7846b07be2ee4026848d12c604dc02882b10056007c00d820b041e037413480ff03da070200fc4b1030e2a4c11e8586803b09140068001005a129c230801d015e008c158870e803b004412283c902260044122801d08d600dc0288531001a0004016837f005e013402d848d0062258c00c83df003e00ac64e8163006900ae258810501ce0ef200fc011001a0004016803108d600bc026848d00a2129c28e8129003e082c020855f08421c3c000802d0a1610dc03f83d1127a09dc075401f80320f7c4b1848d0a8e326401581050b4a156417c86f9003e1bfa018c03116c500be0008465005900ae246801907be0d944b185471932169432b8607003e0df200ec011003a0032011c5050e6500460088245015e1504006802b094e1184399870f0782118405784a708960b242ef81c5028d004600884610055004612280b500560044071800d034a0e542328267006e01440118019009a0f64024805b0066254c027846b067600bc1bf828b00ae2bdc0fd80790086294401d8a5e80af058c02b404f84ee00ac1228011072a0064011803704ce0034253804f0762067c1bf80ad051602ea019c00d0056016c0b1803280b70ac401540498056099c01b824500220e540118465009a00340eb846b00a200641ec833b005e0dfc29d82d102c6012202bc4a701610126253844d0e66031c024403f86760bda008c02b08ca004201bc83b11c900460158461002100663c488d680230914006802b094e00442a080af0d220f04399850f0bbe0b3c2d380d08023) (q (ReplayFast.packedGroup 4 0x2e04476805b004e067a002c00b04820044482801711ee122c233801f014e235c28c89090a5e004c00e800500aa0004003800901a207dc029801b00f616bc04b800d12ae1be430e890107c212bc1bd4007800a002c0ee80110482007c05388d70026000400382d31702009c00c8024802f002c120801f0022029c46b8013000a000400b81dd0046001c1698b810be2009c012c1f70122101a011c0050136034200bc013003a032416c8b8116fe005a00ec013000a00e404d802a80130014005806b0452089c004401982be2f8a004ca45031229ea002c00f0152007c008800b0482001447e816d0a662414484801915b62262002c00b04820044482801f001e029c054801100160904000890911ae14bc00288ed0b0600745c08027044208742d4850d11ca008c0048016804714840b08a95063a051446384ab007d007604d8012800b003c009809b0026003c1108045001e08840af800b04821be40078b81164e007c0008027002e2c3c0028a5280330edc10282790455005e00881f7003e002c1208001004e0244017400d8ff600340134011801e002c120801300221b1c46b887b0016090400780150022006402d8899040a2424297854708ca23dc1b286150f56055c231801711f90066044801188ca002c12088f70a2e003c00a89090a5e) (ReplayFast.packedGroup 3 0x50eb200ac0008003006200a40b2803480070004009802100061b440164005801e004c002850d01360872002c00b0482007c00689090a5e000400281df001e2b4464785990022241400981e702f20054004839f178a255c00388f7118e05141f880910df2145c02486d111d900260a98c8f004e242448280091202058452e88f6802b004c5f1800e800f0e7c5e28957000e23da006c005000205d2004c9051212009c44c87ab150e2402002c00f000a000400a8adb0521001e46380330f550016005824100aa1fec00e801f0016090400080131212029c46b80050742032416c83c90782))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21269 : (runProg 6 (evenMask 217) (s21269,get4 s21269 0) p21269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h66 h84 h94 h96 h100 h109 h110 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21269 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z5367,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),Z6378,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u109 Z2440 109),Z3696⟩,⟨⟨(R u1 Z389 1),Z5498,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1590,Z7601,Z1590,Z1590⟩,Z2772,Z3884⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5648 u32 32) u96 96) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1953,(R u121 Z2952 121),Z5006⟩,⟨⟨(R u28 Z975 28),(R Z5869 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2183 u110 110),(R u126 Z3304 126),(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5388 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6586,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2490,Z3762⟩,⟨⟨(R u66 Z483 66),(R Z5540 u124 124),(R u66 Z483 66),(R u66 Z483 66)⟩,Z1712,(R u126 Z2812 126),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u71 Z746 71),(R Z5745 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1993 7),(R u126 (R u121 Z2998 121) 126),(R (R (R Z5060 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),Z6030,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2242,Z3417,(R (R Z5240 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5421,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u28 Z1403 28),Z6753,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2582 u52 52),Z3808⟩,⟨⟨Z576,(R (R Z5603 u32 32) u96 96),Z576,Z576⟩,(R u100 Z1796 100),Z2860,(R Z4914 u84 84)⟩,⟨⟨(R Z808 u96 96),(R Z5777 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z2057 100),(R u121 Z3060 121),(R Z5104 u84 84)⟩,⟨⟨Z1108,Z6106,Z1108,Z1108⟩,(R u100 Z2277 100),Z3531,Z5276⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5457,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1487,Z7059,Z1487,Z1487⟩,(R u116 (R u100 Z2695 100) 116),Z3861⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5621 u32 32) u96 96),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1894,(R u116 Z2921 116),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z908,(R Z5814 u124 124),Z908,Z908⟩,Z2080,Z3211,(R Z5142 u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6234,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2367 62),Z3613,(R Z5325 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5372,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u121 Z1268 121),Z6405,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2452,Z3712⟩,⟨⟨Z452,(R (R Z5510 u32 32) u96 96),Z452,Z452⟩,⟨Z1595,Z7697,Z1595,Z1595⟩,(R u62 Z2781 62),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1971 u110 110),(R u121 Z2957 121),Z5016⟩,⟨⟨(R u28 Z987 28),Z5970,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z2188 u110 110),Z3335,Z5204⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z5403,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u28 Z1349 28),Z6626,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2504 u110 110),Z3778⟩,⟨⟨Z493,Z5566,Z493,Z493⟩,(R u100 Z1750 100),(R u126 Z2818 126),Z4855⟩,⟨⟨Z758,(R Z5750 u124 124),Z758,Z758⟩,(R u71 Z2013 71),(R u57 Z3022 57),(R Z5070 u84 84)⟩,⟨⟨Z1078,Z6046,Z1078,Z1078⟩,Z2248,Z3443,(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R Z5432 u32 32) u96 96),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u28 Z1410 28),Z6814,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u116 Z2590 116),Z3828⟩,⟨⟨Z585,(R (R Z5607 u32 32) u96 96),Z585,Z585⟩,(R u116 (R u100 Z1847 100) 116),Z2865,(R Z4935 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z5784 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z2062 100),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5116 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z1127 u94 94),Z6122,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u100 Z2286 100),Z3568,(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5466,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7119,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2720,Z3868⟩,⟨⟨Z657,(R (R Z5632 u32 32) u96 96),Z657,Z657⟩,(R u109 Z1905 109),(R u57 Z2938 57),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z917,Z5842,Z917,Z917⟩,(R u121 (R u109 Z2115 109) 121),(R Z3234 u64 64),(R Z5150 u84 84)⟩,⟨⟨(R u71 Z1175 71),Z6294,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2408,Z3645,(R Z5338 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5377,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u28 Z1299 28),Z6462,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2463,Z3718⟩,⟨⟨(R Z461 u2 2),(R (R Z5515 u32 32) u96 96),(R Z461 u2 2),(R Z461 u2 2)⟩,(R Z1601 u96 96),(R u62 Z2789 62),(R (R Z4786 u32 32) u96 96)⟩,⟨⟨(R u7 Z722 7),Z5732,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1976 u110 110),(R (R u121 Z2964 121) u125 125),Z5038⟩,⟨⟨Z1044,Z5998,Z1044,Z1044⟩,Z2212,Z3352,Z5216⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5409,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1389 u92 92),Z6670,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u57 Z2512 57),Z3784⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z5579 u124 124),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R u100 (R u66 Z1754 66) 100),Z2830,Z4864⟩,⟨⟨Z788,(R Z5759 u124 124),Z788,Z788⟩,(R u71 Z2021 71),(R u57 Z3032 57),(R Z5078 u84 84)⟩,⟨⟨Z1087,Z6066,Z1087,Z1087⟩,Z2255,Z3489,Z5261⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5437 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1447,Z6874,Z1447,Z1447⟩,Z2632,Z3835⟩,⟨⟨(R Z596 u92 92),(R (R Z5612 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u116 (R u100 Z1858 100) 116),Z2878,Z4945⟩,⟨⟨(R u1 Z828 1),Z5798,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u100 Z2069 100),(R u62 Z3189 62),(R (R (R Z5121 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z1145 7),Z6142,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3581,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5474,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1518 62),Z7298,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2743,Z3876⟩,⟨⟨Z675,(R (R Z5638 u32 32) u96 96),Z675,Z675⟩,Z1925,(R u57 Z2943 57),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z940,Z5857,Z940,Z940⟩,Z2141,Z3257,(R (R Z5176 u84 84) u124 124)⟩,⟨⟨Z1212,Z6338,Z1212,Z1212⟩,(R u109 Z2430 109),Z3665,(R (R Z5345 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5381,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1322,Z6515,Z1322,Z1322⟩,(R Z2478 u64 64),Z3755⟩,⟨⟨Z479,(R (R (R Z5519 u32 32) u96 96) u124 124),Z479,Z479⟩,(R u1 Z1663 1),(R u126 Z2803 126),Z4822⟩,⟨⟨(R u71 Z739 71),Z5740,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1986 7),(R u62 (R u57 Z2971 57) 62),(R Z5045 u124 124)⟩,⟨⟨Z1058,Z6014,Z1058,Z1058⟩,Z2238,Z3373,(R Z5233 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5415 u124 124),Z267,Z267⟩,⟨(R u28 Z1396 28),Z6686,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u121 Z2544 121),Z3801⟩,⟨⟨(R u28 Z549 28),(R (R Z5598 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u66 Z1758 66),Z2854,(R Z4887 u124 124)⟩,⟨⟨Z799,(R Z5772 u124 124),Z799,Z799⟩,Z2030,(R u121 Z3056 121),(R (R (R Z5089 u32 32) u84 84) u96 96)⟩,⟨⟨Z1101,Z6082,Z1101,Z1101⟩,(R u100 Z2270 100),Z3505,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1470,Z6937,Z1470,Z1470⟩,(R u116 Z2646 116),Z3854⟩,⟨⟨(R Z621 u45 45),(R (R Z5616 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,(R u116 (R u100 Z1864 100) 116),(R u116 Z2911 116),Z4955⟩,⟨⟨Z879,Z5804,Z879,Z879⟩,(R u100 Z2073 100),(R (R u62 Z3194 62) u64 64),(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124)⟩,⟨⟨(R u71 Z1161 71),Z6158,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2360 62),Z3596,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5488,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1566,Z7518,Z1566,Z1566⟩,(R Z2766 u125 125),Z3880⟩,⟨⟨Z680,(R (R Z5642 u32 32) u96 96),Z680,Z680⟩,Z1937,(R u57 Z2947 57),(R (R (R Z4989 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5861,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,Z2157,(R Z3261 u125 125),(R Z5187 u84 84)⟩,⟨⟨(R Z1231 u84 84),Z6359,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2435,Z3679,(R (R Z5349 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5368,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1242 57),Z6382,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u109 Z2441 109),Z3707⟩,⟨⟨(R u1 Z392 1),(R Z5501 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1591,Z7623,Z1591,Z1591⟩,(R u62 Z2774 62),Z3885⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5649 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1954,(R u121 Z2953 121),Z5008⟩,⟨⟨(R u28 Z978 28),(R Z5871 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z2185 u110 110),(R (R Z3315 u96 96) u124 124),Z5197⟩⟩,⟨⟨⟨Z141,Z5398,Z141,Z141⟩,⟨Z1341,Z6606,Z1341,Z1341⟩,(R Z2501 u110 110),Z3763⟩,⟨⟨(R u66 Z484 66),Z5544,(R u66 Z484 66),(R u66 Z484 66)⟩,Z1729,(R u126 Z2813 126),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),Z5747,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1997 7),(R u57 Z3019 57),(R Z5062 u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z6034,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2243,Z3422,(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨Z287,Z5424,Z287,Z287⟩,⟨(R u28 Z1404 28),Z6801,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2584 u52 52),Z3823⟩,⟨⟨Z577,(R (R Z5604 u32 32) u96 96),Z577,Z577⟩,(R u100 Z1799 100),Z2862,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R Z809 u96 96),Z5778,(R Z809 u96 96),(R Z809 u96 96)⟩,Z2058,(R u28 Z3081 28),(R Z5111 u84 84)⟩,⟨⟨Z1114,Z6110,Z1114,Z1114⟩,(R u100 Z2279 100),Z3534,Z5281⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5458,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7073,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u116 (R u100 Z2698 100) 116),Z3862⟩,⟨⟨Z652,(R (R Z5622 u32 32) u96 96),Z652,Z652⟩,(R Z1897 u45 45),(R u116 Z2923 116),Z4973⟩,⟨⟨(R u66 Z909 66),Z5839,(R u66 Z909 66),(R u66 Z909 66)⟩,Z2083,Z3231,(R Z5145 u84 84)⟩,⟨⟨(R u71 Z1171 71),Z6238,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2368 62),Z3620,(R (R Z5327 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5373,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u121 Z1274 121),Z6418,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2454,Z3713⟩,⟨⟨Z453,(R (R Z5511 u32 32) u96 96),Z453,Z453⟩,⟨Z1597,Z7845,Z1597,Z1597⟩,(R u62 Z2783 62),Z4746⟩,⟨⟨(R u7 Z713 7),Z5710,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1972 u110 110),(R u121 Z2961 121),Z5017⟩,⟨⟨(R Z993 u52 52),Z5974,(R Z993 u52 52),(R Z993 u52 52)⟩,Z2190,Z3337,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u66 Z182 66) 100),Z5404,(R u100 (R u66 Z182 66) 100),(R u100 (R u66 Z182 66) 100)⟩,⟨Z1367,Z6638,Z1367,Z1367⟩,(R Z2506 u110 110),Z3780⟩,⟨⟨Z514,Z5574,Z514,Z514⟩,(R u100 (R u66 Z1751 66) 100),Z2825,Z4859⟩,⟨⟨Z771,Z5754,Z771,Z771⟩,(R u71 Z2016 71),(R u57 Z3029 57),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z1079,Z6054,Z1079,Z1079⟩,Z2249,Z3456,(R (R (R Z5245 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z5433 u32 32) u96 96),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u28 Z1414 28),Z6830,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u116 Z2602 116),Z3829⟩,⟨⟨(R Z593 u92 92),(R (R Z5608 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u116 (R u100 Z1850 100) 116),Z2866,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u1 Z819 1),Z5785,(R u1 Z819 1),(R u1 Z819 1)⟩,Z2064,(R u62 (R u57 Z3131 57) 62),(R (R (R Z5117 u32 32) u84 84) u96 96)⟩,⟨⟨(R Z1128 u94 94),Z6127,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2291 u124 124),Z3569,Z5299⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5467,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1507 62),Z7216,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2735,Z3873⟩,⟨⟨Z663,(R (R Z5634 u32 32) u96 96),Z663,Z663⟩,(R u109 Z1911 109),(R u57 Z2939 57),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z921,(R Z5845 u124 124),Z921,Z921⟩,(R u121 (R u109 Z2121 109) 121),(R Z3235 u64 64),(R (R Z5155 u84 84) u124 124)⟩,⟨⟨Z1182,Z6318,Z1182,Z1182⟩,(R Z2423 u45 45),Z3649,(R (R Z5341 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5378,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u28 Z1300 28),Z6470,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2472,Z3722⟩,⟨⟨(R Z464 u2 2),(R (R Z5516 u32 32) u96 96),(R Z464 u2 2),(R Z464 u2 2)⟩,(R Z1602 u96 96),(R u62 Z2790 62),Z4790⟩,⟨⟨(R u7 Z725 7),Z5734,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1977,Z2965,(R Z5040 u124 124)⟩,⟨⟨Z1046,Z6002,Z1046,Z1046⟩,Z2222,Z3353,Z5218⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5410 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1390 u92 92),Z6674,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u57 Z2518 57),Z3786⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z5582 u124 124),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,Z1755,Z2836,(R Z4866 u124 124)⟩,⟨⟨Z791,Z5768,Z791,Z791⟩,(R u71 Z2022 71),(R u57 Z3033 57),(R Z5082 u84 84)⟩,⟨⟨Z1093,Z6070,Z1093,Z1093⟩,Z2258,Z3493,Z5262⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5438 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1449,Z6892,Z1449,Z1449⟩,(R Z2634 u52 52),Z3837⟩,⟨⟨(R Z597 u92 92),(R (R Z5613 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u116 (R u100 Z1860 100) 116),(R (R Z2899 u52 52) u64 64),Z4947⟩,⟨⟨Z864,Z5799,Z864,Z864⟩,Z2070,(R u62 Z3191 62),(R (R (R Z5122 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z1148 7),Z6146,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3585,Z5307⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5475,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1519 62),Z7492,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2744,Z3877⟩,⟨⟨Z677,(R (R Z5639 u32 32) u96 96),Z677,Z677⟩,Z1926,(R u57 Z2944 57),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨Z943,(R Z5858 u124 124),Z943,Z943⟩,Z2149,(R Z3258 u125 125),(R (R Z5181 u84 84) u124 124)⟩,⟨⟨Z1224,Z6350,Z1224,Z1224⟩,Z2432,Z3674,(R (R Z5346 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5383,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6518,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2480 u64 64),Z3756⟩,⟨⟨(R u66 Z480 66),(R (R Z5520 u32 32) u96 96),(R u66 Z480 66),(R u66 Z480 66)⟩,(R u1 Z1666 1),(R u126 Z2806 126),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),(R Z5741 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1987 7),(R u62 (R u57 Z2972 57) 62),Z5046⟩,⟨⟨Z1064,Z6015,Z1064,Z1064⟩,Z2239,Z3375,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5417 u124 124),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u28 Z1397 28),Z6690,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2560,Z3803⟩,⟨⟨(R u28 Z560 28),(R (R Z5599 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,Z1765,Z2855,(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨Z802,Z5773,Z802,Z802⟩,Z2044,(R u121 Z3057 121),(R Z5097 u84 84)⟩,⟨⟨Z1102,Z6086,Z1102,Z1102⟩,Z2272,Z3509,Z5271⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5442 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1471,Z6950,Z1471,Z1471⟩,Z2658,Z3858⟩,⟨⟨(R u109 Z629 109),(R (R Z5618 u32 32) u96 96),(R u109 Z629 109),(R u109 Z629 109)⟩,(R u100 Z1866 100),Z2912,Z4956⟩,⟨⟨Z882,Z5806,Z882,Z882⟩,(R u100 Z2074 100),(R u126 Z3200 126),(R (R (R Z5126 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z1163 71),Z6166,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2362 62),Z3609,(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5494,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1568,Z7579,Z1568,Z1568⟩,(R Z2767 u125 125),Z3881⟩,⟨⟨Z683,(R (R Z5644 u32 32) u96 96),Z683,Z683⟩,Z1945,(R u57 Z2948 57),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5863,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2159,(R Z3263 u125 125),(R (R Z5188 u84 84) u124 124)⟩,⟨⟨(R (R Z1233 u84 84) u96 96),Z6366,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,Z2437,Z3689,(R (R (R Z5350 u32 32) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5369,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u57 Z1248 57),Z6390,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2444,Z3708⟩,⟨⟨(R u1 Z398 1),Z5502,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1592,Z7634,Z1592,Z1592⟩,(R u62 Z2777 62),(R (R (R Z4461 u32 32) u96 96) u124 124)⟩,⟨⟨Z705,(R (R (R Z5650 u32 32) u96 96) u124 124),Z705,Z705⟩,Z1957,(R u121 Z2955 121),(R Z5010 u124 124)⟩,⟨⟨(R u28 Z981 28),Z5879,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2186,Z3326,Z5198⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z5401 u124 124),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u28 Z1346 28),Z6610,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2502 u110 110),Z3775⟩,⟨⟨Z485,Z5547,Z485,Z485⟩,(R (R Z1734 u2 2) u36 36),(R u126 Z2815 126),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5748 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2007 71),(R u57 Z3020 57),(R Z5066 u84 84)⟩,⟨⟨Z1076,Z6038,Z1076,Z1076⟩,Z2245,Z3427,(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,Z5425,Z288,Z288⟩,⟨(R u28 Z1408 28),Z6809,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2585,Z3826⟩,⟨⟨Z579,(R (R Z5605 u32 32) u96 96),Z579,Z579⟩,(R (R Z1817 u67 67) u97 97),Z2863,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R Z810 u96 96),(R Z5781 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,Z2059,(R (R Z3092 u52 52) u64 64),(R (R Z5113 u84 84) u124 124)⟩,⟨⟨(R Z1124 u94 94),Z6114,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2281,Z3564,(R Z5283 u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5459,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7084,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u116 (R u100 Z2704 100) 116),Z3863⟩,⟨⟨Z653,(R (R (R Z5623 u32 32) u96 96) u124 124),Z653,Z653⟩,(R u109 Z1899 109),Z2928,Z4975⟩,⟨⟨(R u66 Z910 66),Z5840,(R u66 Z910 66),(R u66 Z910 66)⟩,(R u57 Z2086 57),(R Z3232 u64 64),(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R u71 Z1172 71),Z6274,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2401,Z3635,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5375,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u28 Z1291 28),Z6434,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2455,Z3715⟩,⟨⟨Z456,(R (R Z5512 u32 32) u96 96),Z456,Z456⟩,Z1598,(R u62 Z2786 62),Z4747⟩,⟨⟨(R u7 Z716 7),Z5711,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1974 u110 110),(R u121 Z2962 121),(R Z5019 u124 124)⟩,⟨⟨Z1023,Z5978,Z1023,Z1023⟩,Z2194,Z3341,(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5405,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1384,Z6654,Z1384,Z1384⟩,Z2507,Z3782⟩,⟨⟨Z525,(R Z5575 u124 124),Z525,Z525⟩,(R u100 Z1752 100),Z2826,Z4861⟩,⟨⟨(R Z779 u32 32),Z5757,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u71 Z2018 71),(R u57 Z3030 57),(R (R (R Z5075 u32 32) u84 84) u96 96)⟩,⟨⟨Z1081,Z6057,Z1081,Z1081⟩,Z2252,Z3458,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z5434 u32 32) u96 96),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R (R u28 Z1415 28) u32 32),Z6835,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,Z2611,Z3830⟩,⟨⟨Z594,(R (R Z5610 u32 32) u96 96),Z594,Z594⟩,(R u116 (R u100 Z1852 100) 116),Z2874,Z4941⟩,⟨⟨(R u1 Z821 1),(R Z5786 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u100 Z2067 100),(R u62 Z3182 62),(R (R (R Z5118 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z1141 7),Z6134,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u109 Z2336 109),Z3570,Z5300⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5468,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1509 62),Z7223,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2740,Z3874⟩,⟨⟨Z664,(R (R (R Z5636 u32 32) u96 96) u124 124),Z664,Z664⟩,(R (R Z1920 u69 69) u97 97),(R u57 Z2940 57),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z926,(R Z5850 u124 124),Z926,Z926⟩,Z2138,Z3245,(R Z5158 u84 84)⟩,⟨⟨Z1189,Z6330,Z1189,Z1189⟩,(R u109 Z2428 109),Z3661,(R (R Z5342 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5379,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u28 Z1302 28),Z6474,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2475 u64 64),Z3752⟩,⟨⟨(R u66 Z477 66),(R (R Z5517 u32 32) u96 96),(R u66 Z477 66),(R u66 Z477 66)⟩,(R Z1603 u96 96),(R u62 Z2792 62),Z4794⟩,⟨⟨(R u71 Z733 71),(R Z5736 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1981 7),(R u62 (R u57 Z2966 57) 62),Z5043⟩,⟨⟨Z1051,Z6006,Z1051,Z1051⟩,Z2236,Z3355,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5412,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1391 u92 92),Z6675,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u121 Z2535 121),Z3787⟩,⟨⟨Z546,Z5583,Z546,Z546⟩,(R u66 Z1756 66),Z2852,Z4869⟩,⟨⟨Z795,Z5770,Z795,Z795⟩,(R u71 Z2023 71),(R u57 Z3034 57),(R (R Z5086 u84 84) u124 124)⟩,⟨⟨Z1098,Z6074,Z1098,Z1098⟩,Z2261,Z3498,Z5264⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5439 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1458,Z6923,Z1458,Z1458⟩,(R Z2635 u52 52),Z3839⟩,⟨⟨(R Z598 u92 92),(R (R Z5614 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u116 (R u100 Z1861 100) 116),(R (R Z2900 u52 52) u64 64),Z4948⟩,⟨⟨Z875,(R Z5800 u124 124),Z875,Z875⟩,Z2071,(R u62 Z3192 62),(R (R (R Z5123 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z1149 7),Z6150,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3589,(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5476,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1520 62),Z7496,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2757,Z3878⟩,⟨⟨Z678,(R (R Z5640 u32 32) u96 96),Z678,Z678⟩,Z1928,(R u57 Z2945 57),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z5859,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,Z2151,(R Z3259 u125 125),(R Z5184 u84 84)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),Z6354,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2433,Z3675,(R (R Z5347 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6519,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2488,Z3759⟩,⟨⟨(R u66 Z481 66),Z5532,(R u66 Z481 66),(R u66 Z481 66)⟩,(R u1 Z1672 1),(R u126 Z2807 126),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R u71 Z742 71),Z5743,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1990 7),(R u126 (R u121 Z2996 121) 126),(R Z5052 u124 124)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z6018,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2240,Z3382,(R (R Z5237 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z5418 u32 32) u96 96),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u28 Z1398 28),Z6698,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2566,Z3805⟩,⟨⟨(R u28 Z563 28),(R (R Z5601 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,(R Z1787 u36 36),Z2856,(R Z4910 u84 84)⟩,⟨⟨(R Z805 u96 96),Z5775,(R Z805 u96 96),(R Z805 u96 96)⟩,(R Z2053 u36 36),(R u121 Z3058 121),(R (R Z5100 u84 84) u124 124)⟩,⟨⟨Z1103,Z6090,Z1103,Z1103⟩,(R u100 Z2273 100),Z3517,Z5272⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5454,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1472,Z6983,Z1472,Z1472⟩,Z2665,Z3859⟩,⟨⟨(R u109 Z635 109),(R (R Z5619 u32 32) u96 96),(R u109 Z635 109),(R u109 Z635 109)⟩,Z1871,Z2914,Z4959⟩,⟨⟨(R Z885 u2 2),(R Z5809 u124 124),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u100 Z2075 100),(R u126 Z3201 126),(R Z5138 u84 84)⟩,⟨⟨(R u71 Z1165 71),Z6170,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2364 62),Z3610,(R (R Z5314 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z5495,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1569,Z7584,Z1569,Z1569⟩,(R Z2769 u125 125),Z3882⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5645 u32 32) u96 96) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1948,(R u121 Z2949 121),Z5002⟩,⟨⟨(R u28 Z972 28),(R Z5866 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2161,(R u126 Z3292 126),(R (R Z5190 u84 84) u124 124)⟩,⟨⟨(R (R Z1234 u84 84) u96 96),Z6370,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u109 Z2438 109),Z3690,(R (R Z5351 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5370,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u121 Z1265 121),Z6398,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2446,Z3710⟩,⟨⟨Z440,(R Z5508 u124 124),Z440,Z440⟩,⟨Z1594,Z7659,Z1594,Z1594⟩,(R u62 Z2780 62),(R (R (R Z4463 u32 32) u96 96) u124 124)⟩,⟨⟨(R u7 Z707 7),(R (R Z5651 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1966,(R u121 Z2956 121),Z5014⟩,⟨⟨(R u28 Z984 28),Z5899,(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2187 u110 110),Z3333,Z5202⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),Z5402,(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,⟨(R u28 Z1347 28),Z6614,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2503 u110 110),Z3776⟩,⟨⟨(R u66 Z486 66),(R Z5549 u124 124),(R u66 Z486 66),(R u66 Z486 66)⟩,(R u100 Z1749 100),(R u126 Z2816 126),(R (R Z4837 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),Z5749,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2012 71),(R u57 Z3021 57),(R Z5067 u84 84)⟩,⟨⟨Z1077,Z6042,Z1077,Z1077⟩,Z2246,Z3430,(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R Z5429 u124 124),Z289,Z289⟩,⟨(R u28 Z1409 28),Z6813,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2586 u52 52),Z3827⟩,⟨⟨Z581,(R (R (R Z5606 u32 32) u96 96) u124 124),Z581,Z581⟩,(R u100 Z1845 100),Z2864,Z4933⟩,⟨⟨(R u1 Z814 1),Z5783,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z2061 100),(R u62 (R u57 Z3125 57) 62),(R Z5114 u84 84)⟩,⟨⟨(R Z1126 u94 94),Z6118,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u100 Z2283 100),Z3566,Z5294⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5461,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7098,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R u116 (R Z2714 u84 84) 116) u124 124),Z3866⟩,⟨⟨Z654,(R (R Z5624 u32 32) u96 96),Z654,Z654⟩,Z1900,(R u57 Z2933 57),(R Z4977 u124 124)⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R Z5841 u124 124),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,(R u121 Z2112 121),(R Z3233 u64 64),(R Z5148 u84 84)⟩,⟨⟨(R u71 Z1174 71),Z6278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2407,Z3642,Z5336⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5376,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1293,Z6435,Z1293,Z1293⟩,Z2459,Z3716⟩,⟨⟨Z459,(R (R Z5514 u32 32) u96 96),Z459,Z459⟩,(R Z1600 u96 96),(R u62 Z2787 62),(R (R (R Z4755 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z720 7),(R Z5715 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1975 u110 110),(R u121 Z2963 121),Z5025⟩,⟨⟨Z1032,Z5982,Z1032,Z1032⟩,Z2210,Z3351,Z5211⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5408,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1388 u92 92),Z6662,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u57 Z2509 57),Z3783⟩,⟨⟨Z529,Z5576,Z529,Z529⟩,(R u100 (R u66 Z1753 66) 100),Z2827,Z4863⟩,⟨⟨Z785,Z5758,Z785,Z785⟩,(R u71 Z2019 71),(R u57 Z3031 57),(R Z5077 u84 84)⟩,⟨⟨Z1082,Z6059,Z1082,Z1082⟩,Z2254,Z3471,Z5258⟩⟩,⟨⟨⟨Z293,(R (R Z5436 u32 32) u96 96),Z293,Z293⟩,⟨(R (R u28 Z1417 28) u32 32),Z6848,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,Z2625,Z3833⟩,⟨⟨(R Z595 u92 92),(R (R Z5611 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u116 (R u100 Z1854 100) 116),Z2876,Z4942⟩,⟨⟨(R u1 Z823 1),Z5796,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z2068 100),(R u62 Z3183 62),(R (R (R Z5120 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z1143 7),Z6138,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u109 Z2339 109),Z3575,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5469,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1510 62),Z7261,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2741,Z3875⟩,⟨⟨Z669,(R (R Z5637 u32 32) u96 96),Z669,Z669⟩,Z1924,(R u57 Z2942 57),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨Z938,(R Z5855 u124 124),Z938,Z938⟩,Z2140,Z3247,(R (R Z5163 u84 84) u124 124)⟩,⟨⟨Z1195,Z6334,Z1195,Z1195⟩,(R u109 Z2429 109),Z3663,(R (R Z5343 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z5380 u124 124),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1313,Z6478,Z1313,Z1313⟩,(R Z2477 u64 64),Z3753⟩,⟨⟨Z478,(R (R Z5518 u32 32) u96 96),Z478,Z478⟩,(R Z1604 u96 96),(R u126 Z2800 126),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),Z5739,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1984 7),(R u62 (R u57 Z2970 57) 62),Z5044⟩,⟨⟨Z1053,Z6010,Z1053,Z1053⟩,Z2237,Z3359,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z5414,Z247,Z247⟩,⟨(R Z1392 u92 92),Z6678,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2538 121),Z3789⟩,⟨⟨Z547,(R Z5586 u124 124),Z547,Z547⟩,(R u66 Z1757 66),Z2853,(R Z4874 u124 124)⟩,⟨⟨Z797,Z5771,Z797,Z797⟩,Z2024,(R u121 Z3055 121),(R Z5088 u84 84)⟩,⟨⟨Z1100,Z6078,Z1100,Z1100⟩,Z2269,Z3501,Z5265⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5440 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1469,Z6932,Z1469,Z1469⟩,(R Z2637 u52 52),Z3840⟩,⟨⟨Z599,(R (R (R Z5615 u32 32) u96 96) u124 124),Z599,Z599⟩,(R u116 (R u100 Z1863 100) 116),(R (R Z2904 u52 52) u64 64),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z877,Z5803,Z877,Z877⟩,Z2072,(R u62 Z3193 62),(R (R (R Z5124 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z1158 71),Z6154,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3591,Z5309⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z5479 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1553,Z7513,Z1553,Z1553⟩,Z2761,Z3879⟩,⟨⟨Z679,(R (R (R Z5641 u32 32) u96 96) u124 124),Z679,Z679⟩,Z1931,(R u57 Z2946 57),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z5860 u124 124),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,Z2154,(R Z3260 u125 125),(R (R Z5185 u84 84) u124 124)⟩,⟨⟨(R (R Z1230 u84 84) u96 96),Z6358,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,Z2434,Z3677,(R (R Z5348 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1339 u94 94),Z6582,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2489,Z3760⟩,⟨⟨Z482,Z5536,Z482,Z482⟩,(R u1 Z1677 1),(R u126 Z2809 126),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u71 Z745 71),Z5744,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1992 7),(R u126 (R u121 Z2997 121) 126),Z5053⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z6026,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2241,Z3413,(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5420,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u28 Z1402 28),Z6751,(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R Z2581 u52 52),Z3806⟩,⟨⟨Z573,(R (R Z5602 u32 32) u96 96),Z573,Z573⟩,(R Z1788 u36 36),Z2859,(R Z4911 u84 84)⟩,⟨⟨(R Z807 u96 96),Z5776,(R Z807 u96 96),(R Z807 u96 96)⟩,(R Z2055 u36 36),(R u121 Z3059 121),(R (R (R Z5102 u32 32) u84 84) u96 96)⟩,⟨⟨Z1105,Z6098,Z1105,Z1105⟩,Z2275,Z3522,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5455,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1485,Z7027,Z1485,Z1485⟩,(R u116 Z2693 116),Z3860⟩,⟨⟨(R u109 Z641 109),(R (R Z5620 u32 32) u96 96),(R u109 Z641 109),(R u109 Z641 109)⟩,(R Z1893 u45 45),(R u116 Z2916 116),Z4960⟩,⟨⟨(R u66 Z907 66),(R Z5812 u124 124),(R u66 Z907 66),(R u66 Z907 66)⟩,Z2076,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z5141 u84 84)⟩,⟨⟨(R u71 Z1167 71),Z6174,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2365 62),Z3611,Z5318⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5496,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1574 u32 32),Z7597,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2770 u125 125),Z3883⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5647 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1949,(R u121 Z2951 121),Z5005⟩,⟨⟨Z973,(R Z5868 u124 124),Z973,Z973⟩,Z2162,(R u126 Z3293 126),(R Z5191 u84 84)⟩,⟨⟨Z1235,Z6374,Z1235,Z1235⟩,(R u109 Z2439 109),Z3691,Z5363⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21269 ok21269)
