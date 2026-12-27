import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s24387 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98966515908636) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 134704133701652) (lf 26941055082509) (lf 26941055082509)) (lf 44535388872717) (lf 15906726117)) (node (node (lf 80999653353768227677749252) (lf 12483166266) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1103512764549021776) (lf 1482805) (lf 1482805)) (lf 1745107) (lf 1040449)) (node (node (lf 3691241495) (lf 9150539922645040398388) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 6051207673089068548108) (lf 1564735) (lf 1564735)) (lf 8120967257) (lf 3424565)) (node (node (lf 15101075601) (lf 963886876946251860) (lf 15101075601) (lf 15101075601)) (node (lf 8412670170696942895236) (lf 7969822184643240591382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15772459235) (lf 3342703))) (node (node (node (lf 1335435) (lf 900805695837372444) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1103500666968145956) (lf 1433647) (lf 1433647)) (lf 8707854107422429315212) (lf 110621361578709332299202606)) (node (node (lf 647215) (lf 116561923440716) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 1071931485487005704) (lf 101717107957927) (lf 101717107957927)) (lf 9003002018649834406084) (lf 3227913)) (node (node (lf 5973155863) (lf 954863184077553718) (lf 5973155863) (lf 5973155863)) (node (lf 864796144299327662) (lf 738672804676943892) (lf 864796144299327662) (lf 864796144299327662)) (lf 14967087307) (lf 3227973)) (node (node (lf 15235080355) (lf 1008923972731666518) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 7305658335394219212826) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1892455) (lf 12214255627))) (node (node (node (lf 9463472261) (lf 117659287601196) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 1103492970789290026) (lf 12819226795) (lf 12819226795)) (lf 16040730831) (lf 2007219)) (node (node (lf 1140957193) (lf 14362214486) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 7010591485112017682440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 122610110881991) (lf 3227927)) (node (node (lf 12550627475) (lf 105561572900928) (lf 12550627475) (lf 12550627475)) (node (lf 6644359235) (lf 972870983906312212) (lf 6644359235) (lf 6644359235)) (lf 14832803997) (lf 3211601)) (node (node (lf 1026915284114751620) (lf 128651317084266) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039095364) (lf 8781478932684030279718) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 127008828350631) (lf 864790093830291508))) (node (node (node (lf 9740205138888510980100) (lf 12080627764) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318457409680) (lf 1103503966845255736) (lf 97318457409680) (lf 97318457409680)) (lf 101553901350691461298487312) (lf 16712130743)) (node (node (lf 1204243) (lf 15704506474) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 8781623031379431981064) (lf 136352328261814) (lf 136352328261814)) (lf 9076798002144061472918) (lf 3227943)) (node (node (lf 1302683) (lf 9150593976835685220424) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 6272631657866327261206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1008928926440472734) (lf 3391845)) (node (node (lf 8486322024707295297670) (lf 1103503963624030216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 8781532985775163473976) (lf 14027399305) (lf 14027399305)) (lf 1925227) (lf 102263910432826)))) (node (node (node (node (lf 286731) (lf 123155772080156) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 1103478675795738646) (lf 95119232770189) (lf 95119232770189)) (lf 130305886871749) (lf 15906676909)) (node (node (lf 112710479093893) (lf 125357211287616) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387139475112755220) (lf 6272523563778688778248) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14430134467) (lf 925793)) (node (node (lf 118209782145171) (lf 9150593965840568942644) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576148511) (lf 7453160222693544607756) (lf 34638576148511) (lf 34638576148511)) (lf 123709622509769) (lf 3359031)) (node (node (lf 123158188507280) (lf 9150593983432754987092) (lf 123158188507280) (lf 123158188507280)) (node (lf 47833655337027) (lf 7969849206241004863510) (lf 47833655337027) (lf 47833655337027)) (lf 8634112179769926238370) (lf 3252619))) (node (node (node (lf 1597603) (lf 9150539909450900865052) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 1103478676869480486) (lf 7449485359) (lf 7449485359)) (lf 5436465223) (lf 131407344877774)) (node (node (lf 1302673) (lf 128656551526476) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 7674521149379438624776) (lf 101717107859607) (lf 101717107859607)) (lf 1098999269854716100) (lf 3195149)) (node (node (lf 5973155849) (lf 1035927978309894198) (lf 5973155849) (lf 5973155849)) (node (lf 860289795624386718) (lf 936831191234035732) (lf 860289795624386718) (lf 860289795624386718)) (lf 122060556353690) (lf 3260743)) (node (node (lf 1351717) (lf 8634103170363527299168) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 7305739405685070168100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13208400242012121219110) (lf 15033524320))) (node (node (node (lf 13221601413) (lf 11543642156) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 1103486374122078256) (lf 16040583343) (lf 16040583343)) (lf 14966972615) (lf 1859795)) (node (node (lf 5435957257) (lf 128657893703776) (lf 5435957257) (lf 5435957257)) (node (lf 3825655861) (lf 7674674271766769500168) (lf 3825655861) (lf 3825655861)) (lf 135804250415255) (lf 3522841)) (node (node (lf 156132597514260) (lf 918844283602698312) (lf 156132597514260) (lf 156132597514260)) (node (lf 15235326147) (lf 891813885987192852) (lf 15235326147) (lf 15235326147)) (lf 53332690001951) (lf 3375445)) (node (node (lf 10846928735012479320070) (lf 134699301371912) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512069) (lf 7305793449980110340134) (lf 13490512069) (lf 13490512069)) (lf 135805189808295) (lf 837769595577647158))) (node (node (node (lf 109960357789828) (lf 116560447045686) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 1103496270666399806) (lf 3691421747) (lf 3691421747)) (lf 123709085556937) (lf 2039929)) (node (node (lf 10403111059) (lf 7822239236948668891180) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 747674506507747340) (lf 34638576050203) (lf 34638576050203)) (lf 48934106603593) (lf 3162411)) (node (node (lf 10671579287) (lf 8634112164368642523208) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 7010510428015306260502) (lf 125907840311491) (lf 125907840311491)) (lf 15101321437) (lf 3539301)) (node (node (lf 90068884478223274941366282) (lf 1103478675124649996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 7674755362948341383224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1630363545429098538) (lf 918844284475113544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470015004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 1103475378200330276) (lf 130304007577765) (lf 130304007577765)) (lf 130306155323589) (lf 62129856929895)) (node (node (lf 7527046280383705464964) (lf 112163608428616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134152566751396) (lf 7453115184498247565320) (lf 134152566751396) (lf 134152566751396)) (lf 1744981) (lf 3187075)) (node (node (lf 963870385950048390) (lf 1116991671688364084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96114251522628260181950494) (lf 6789149493632830849036) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136904298930389) (lf 3473723)) (node (node (lf 2885984291) (lf 1035944470984310868) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 7674728322658879438870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 195719848296484) (lf 3416479))) (node (node (node (lf 1409359877) (lf 1116978477548830748) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 1103492970520854566) (lf 4228243495) (lf 4228243495)) (lf 6375989323) (lf 131407076245678)) (node (node (lf 1433739) (lf 123159530176596) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 6493992579054663139336) (lf 100617327796375) (lf 100617327796375)) (lf 48934106488855) (lf 3162383)) (node (node (lf 10404098780955983101962) (lf 8265096210403906191418) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575609) (lf 792723697592205332) (lf 12953575609) (lf 12953575609)) (lf 1843421) (lf 3490121)) (node (node (lf 99517413499043) (lf 1035951068054077536) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 6789194543922755797030) (lf 40136939708425) (lf 40136939708425)) (lf 16577847527) (lf 1106032))) (node (node (node (lf 188423) (lf 105565196386356) (lf 188423) (lf 188423)) (node (lf 11216124826914795126800) (lf 1103496269726875696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1712209) (lf 2040053)) (node (node (lf 11879456909) (lf 15301738596) (lf 11879456909) (lf 11879456909)) (node (lf 8120705081) (lf 7305793433487435923464) (lf 8120705081) (lf 8120705081)) (lf 135804653068487) (lf 3277083)) (node (node (lf 120956816408716) (lf 9150539933640156676168) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235375299) (lf 972885277557686292) (lf 15235375299) (lf 15235375299)) (lf 12913288357932668928030) (lf 3539285)) (node (node (lf 88859811120685952352403462) (lf 1103478674856214536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 8781478934883053535274) (lf 14564270279) (lf 14564270279)) (lf 16711999689) (lf 1026920779927552054))) (node (node (node (lf 352267) (lf 126456051843126) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 1103503967650562116) (lf 12550840499) (lf 12550840499)) (lf 8265082710607389065360) (lf 2007277)) (node (node (lf 14161240211) (lf 1008900882047959084) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 855760899175251980) (lf 105015911276699) (lf 105015911276699)) (lf 6510288983) (lf 3309867)) (node (node (lf 14966579351) (lf 109959619412040) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 6789167513528898502678) (lf 117111478853765) (lf 117111478853765)) (lf 15101305049) (lf 3391851)) (node (node (lf 8633859947400709554314) (lf 1103512759985618956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 7674737355146901635140) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962059) (lf 117656200593419)))) (node (node (node (node (lf 1597573) (lf 9150395794262824747036) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 1103489671851704356) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 130305886822541) (lf 62129856897071)) (node (node (lf 385035) (lf 128656283091016) (lf 385035) (lf 385035)) (node (lf 34638441930775) (lf 828737101985120264) (lf 34638441930775) (lf 34638441930775)) (lf 1531270608053633044) (lf 3318163)) (node (node (lf 3825393685) (lf 8412616117599299239990) (lf 3825393685) (lf 3825393685)) (node (lf 106115691372719) (lf 7453313345080875483148) (lf 106115691372719) (lf 106115691372719)) (lf 1117015867454570708) (lf 3309887)) (node (node (lf 12013838499) (lf 116556689178708) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 7674755344256643710998) (lf 118211393167559) (lf 118211393167559)) (lf 15906676933) (lf 810733704162213916))) (node (node (node (lf 2483134469) (lf 100067101294636) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 1103512761730449446) (lf 11879702695) (lf 11879702695)) (lf 7449862223) (lf 1666396739890462770)) (node (node (lf 1695903) (lf 136353669906516) (lf 1695903) (lf 1695903)) (node (lf 135801968320663) (lf 7305658325498614562824) (lf 135801968320663) (lf 135801968320663)) (lf 103367511432038939215151126) (lf 3293455)) (node (node (lf 102815008792731) (lf 900825487046672448) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 972867685371379732) (lf 1597507) (lf 1597507)) (lf 15101305045) (lf 3260747)) (node (node (lf 125905692565637) (lf 1117015860944175200) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 7453313359374526644262) (lf 48933703852101) (lf 48933703852101)) (lf 16577781927) (lf 1106046))) (node (node (node (lf 1237127) (lf 125356405981236) (lf 1237127) (lf 1237127)) (node (lf 106114751783085) (lf 1103489673193881656) (lf 106114751783085) (lf 106114751783085)) (lf 62128917192781) (lf 7986798679)) (node (node (lf 14026940553) (lf 15435956326) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 7674737322161552801800) (lf 136902151184567) (lf 136902151184567)) (lf 9076798002144061571270) (lf 3195173)) (node (node (lf 6375596059) (lf 963880279876485192) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 6125012669280108625942) (lf 55530505183301) (lf 55530505183301)) (lf 15101321423) (lf 3318163)) (node (node (lf 819750800901554310) (lf 1103490769484300296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 7305793459875714990136) (lf 119310502109321) (lf 119310502109321)) (lf 15436906696) (lf 963872584167505978))) (node (node (node (lf 1400971) (lf 105565599039546) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 1103503967784779846) (lf 12282388643) (lf 12282388643)) (lf 1008921229187940496) (lf 69826438225983)) (node (node (lf 3556941829) (lf 7822320306140008218676) (lf 3556941829) (lf 3556941829)) (node (lf 104466155454618) (lf 936825693675880460) (lf 104466155454618) (lf 104466155454618)) (lf 6510288981) (lf 3244337)) (node (node (lf 15101075615) (lf 8412724216084984234060) (lf 15101075615) (lf 15101075615)) (node (lf 125908377182341) (lf 7010591492808599076886) (lf 125908377182341) (lf 125908377182341)) (lf 6913040483) (lf 3244399)) (node (node (lf 1417261) (lf 134701985955860) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 1071986469458690250) (lf 128652189614186))))) (node (node (node (node (node (lf 286725) (lf 109961632350236) (lf 286725) (lf 286725)) (node (lf 1351106279510458404) (lf 134704670638100) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 114912724082885) (lf 15906726093)) (node (node (lf 81000833945388945089052676) (lf 12483280954) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387139475112869924) (lf 1103512765085892696) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14295916739) (lf 991345)) (node (node (lf 5838725143) (lf 954862085505450036) (lf 5838725143) (lf 5838725143)) (node (lf 35738356244511) (lf 6272568601973985820684) (lf 35738356244511) (lf 35738356244511)) (lf 8120901705) (lf 3473717)) (node (node (lf 105563720745104) (lf 8412724220483030745172) (lf 105563720745104) (lf 105563720745104)) (node (lf 8412670172895966150788) (lf 8191183113528157863958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772475619) (lf 3482023))) (node (node (node (lf 1597579) (lf 7896161312436369653788) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 1103503965503078436) (lf 3288719403) (lf 3288719403)) (lf 8707854109071898083468) (lf 110621361574202983892762670)) (node (node (lf 81605370723245044590002182) (lf 123158993305676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 6789077433839769534472) (lf 101717107957911) (lf 101717107957911)) (lf 1098999269854716114) (lf 3293449)) (node (node (lf 3825377289) (lf 8412724203990356328502) (lf 3825377289) (lf 3825377289)) (node (lf 864796144299327646) (lf 765694402843820052) (lf 864796144299327646) (lf 864796144299327646)) (lf 14967005387) (lf 3162439)) (node (node (lf 12013887651) (lf 1035945569556414550) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 6789149506826970382372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 56631493189671) (lf 12214951990))) (node (node (node (lf 11074084997) (lf 123156845821996) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 1103503965905731626) (lf 16040452267) (lf 16040452267)) (lf 13893198023) (lf 2023651)) (node (node (lf 3288473613) (lf 14362329174) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 7231952413996934955016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122610110881943) (lf 3277079)) (node (node (lf 6862900449933387776138) (lf 1116998269160849472) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 1071950177184858132) (lf 13356277955) (lf 13356277955)) (lf 14832738461) (lf 3244369)) (node (node (lf 1026919682161262724) (lf 1117021358905032810) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101460469257547055112) (lf 7305766428382346068006) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 135805726941383) (lf 954862086377865268))) (node (node (node (lf 79174032212100) (lf 102266795671606) (lf 79174032212100) (lf 79174032212100)) (node (lf 105564995960976) (lf 1103512762938409016) (lf 105564995960976) (lf 105564995960976)) (lf 101553901350691461298454544) (lf 16577781975)) (node (node (lf 1543675923) (lf 16643981424) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261812) (lf 675616911396077580) (lf 136352328261812) (lf 136352328261812)) (lf 9076798001593970114710) (lf 3260711)) (node (node (lf 1302679) (lf 1008916276150272072) (lf 1302679) (lf 1302679)) (node (lf 117111478853827) (lf 6493992586751244533782) (lf 117111478853827) (lf 117111478853827)) (lf 1843297) (lf 3424613)) (node (node (lf 1400875) (lf 1103512759717183496) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 7674737348549831868472) (lf 14564270217) (lf 14564270217)) (lf 61030076604459) (lf 1116994971498381370)))) (node (node (node (node (lf 548875) (lf 125354795368476) (lf 548875) (lf 548875)) (node (lf 130303739125925) (lf 1103496267982045206) (lf 130303739125925) (lf 130303739125925)) (lf 112713566560397) (lf 15906480301)) (node (node (lf 112711552966797) (lf 12885819456) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 6493884492663606050824) (lf 101716973740197) (lf 101716973740197)) (lf 14430134419) (lf 925761)) (node (node (lf 118209782210711) (lf 1008905281033994292) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216705591) (lf 7674521151578461880332) (lf 69823216705591) (lf 69823216705591)) (lf 136904298930391) (lf 3277113)) (node (node (lf 123158188490896) (lf 1008922873220038740) (lf 123158188490896) (lf 123158188490896)) (node (lf 56630687899719) (lf 8781505945485701529622) (lf 56630687899719) (lf 56630687899719)) (lf 1876069) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 954848891365916700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 1103483074916057126) (lf 3154468903) (lf 3154468903)) (lf 6376005711) (lf 131407344877742)) (node (node (lf 1433745) (lf 13691125836) (lf 1433745) (lf 1433745)) (node (lf 135802102669479) (lf 7969669054559328321544) (lf 135802102669479) (lf 135802102669479)) (lf 1761367) (lf 3244301)) (node (node (lf 1261056277933637652) (lf 100064014762038) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1581121) (lf 972859988789870612) (lf 1581121) (lf 1581121)) (lf 122060556288154) (lf 3293511)) (node (node (lf 55528894341157) (lf 1026943867859796064) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 7674728330355460833316) (lf 1646665) (lf 1646665)) (lf 16040911075) (lf 15301959780))) (node (node (node (lf 13221798021) (lf 136350985551916) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 1103489672657010736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040714439) (lf 1859763)) (node (node (lf 5436219409) (lf 15033303136) (lf 5436219409) (lf 5436219409)) (node (lf 4362543159) (lf 7969822176946659196936) (lf 4362543159) (lf 4362543159)) (lf 122609976631495) (lf 3162395)) (node (node (lf 10537361549) (lf 7896161336625625464904) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 936849882931986452) (lf 13624729795) (lf 13624729795)) (lf 69825498701855) (lf 3424597)) (node (node (lf 10847144907794593103878) (lf 1103464381204840456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 7674728331454972461094) (lf 110514274869385) (lf 110514274869385)) (lf 9076870067985174806694) (lf 918834388870463542))) (node (node (node (lf 109960827576454) (lf 117659958689846) (lf 109960827576454) (lf 109960827576454)) (node (lf 3959857203) (lf 1103490773510832196) (lf 3959857203) (lf 3959857203)) (lf 114912724066449) (lf 16712130777)) (node (node (lf 12013723795) (lf 8265096202707324796972) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 765688905285664780) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66526426882133) (lf 3195179)) (node (node (lf 12819095707) (lf 1035937872975020104) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 7969741119849947774998) (lf 125908377182403) (lf 125908377182403)) (lf 123710025179345) (lf 3408231)) (node (node (lf 90068884532267569981440010) (lf 1103483073171226636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094859710474) (lf 7969930289725995352120) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1630361895557480490) (lf 963886877550231636)))) (node (node (node (node (lf 1138821) (lf 6715389547731715719196) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 1103478676735262756) (lf 130304007577741) (lf 130304007577741)) (lf 114912724033677) (lf 69826572574827)) (node (node (lf 7527046286980976582794) (lf 116561655005256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134152768102564) (lf 7674476113383164837896) (lf 134152768102564) (lf 134152768102564)) (lf 48933972254741) (lf 3195139)) (node (node (lf 963870386419851398) (lf 98964503134260) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691405495) (lf 7969759128750899150860) (lf 106115691405495) (lf 106115691405495)) (lf 136903762026697) (lf 3162431)) (node (node (lf 2886000675) (lf 1053958868554301524) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 7969876227838769135638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906676963) (lf 3383707))) (node (node (node (lf 2483101701) (lf 85770363600924) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 1103496269055787046) (lf 7449468967) (lf 7449468967)) (lf 7449731147) (lf 1076488969238724782)) (node (node (lf 1695883) (lf 125358553464916) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 6789140484234552836104) (lf 105015642742935) (lf 105015642742935)) (lf 52232641470535) (lf 3211535)) (node (node (lf 10404224882845128286218) (lf 954865383100809274) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12953575601) (lf 828752495148040212) (lf 12953575601) (lf 12953575601)) (lf 1810645) (lf 3162443)) (node (node (lf 125906229436579) (lf 1053965465624068192) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 7010591501604692099110) (lf 48933703852103) (lf 48933703852103)) (lf 16040911047) (lf 917515))) (node (node (node (lf 319495) (lf 112162266251316) (lf 319495) (lf 319495)) (node (lf 91882494649641645491191824) (lf 1103500667773452336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 62128917192783) (lf 2007269)) (node (node (lf 14026940557) (lf 136354743648356) (lf 14026940557) (lf 14026940557)) (node (lf 11511308769138242404404) (lf 7453367386077380771848) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 122609976533143) (lf 3293467)) (node (node (lf 1302559) (lf 954873080621727816) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 972886377069330452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 105785658228184424395685918) (lf 3359063)) (node (node (lf 127005338427555) (lf 1103483072902791176) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512009) (lf 8781505956480817807402) (lf 13490512009) (lf 13490512009)) (lf 16711983305) (lf 1053942377691824182))) (node (node (node (lf 614411) (lf 128655075131446) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 1103512763743715396) (lf 12148170915) (lf 12148170915)) (lf 941365585509941392) (lf 2007261)) (node (node (lf 945853788618670227) (lf 9150593961442522431532) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015911211163) (lf 882782497342128140) (lf 105015911211163) (lf 105015911211163)) (lf 5973401673) (lf 3522861)) (node (node (lf 14966841503) (lf 8265096220299510841420) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 7969759134248457289750) (lf 125908377247941) (lf 125908377247941)) (lf 15101305041) (lf 3441003)) (node (node (lf 8633913991695816810634) (lf 134700240912404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772262603) (lf 7969885260326791331908) (lf 15772262603) (lf 15772262603)) (lf 131407411962027) (lf 117657073336406)))) (node (node (node (node (lf 1204359) (lf 810733703289798684) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 1103490771363348516) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 8117504253868195217548) (lf 69826438324327)) (node (node (lf 385031) (lf 13422690376) (lf 385031) (lf 385031)) (node (lf 31339772698647) (lf 855758700151996424) (lf 31339772698647) (lf 31339772698647)) (lf 1531272257522401300) (lf 3350935)) (node (node (lf 5972877333) (lf 900819988549009462) (lf 5972877333) (lf 5972877333)) (node (lf 105015911309487) (lf 7674674273965792755724) (lf 105015911309487) (lf 105015911309487)) (lf 1117012018962530504) (lf 3350935)) (node (node (lf 15235063971) (lf 1117009264277127252) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 7969930271034297679894) (lf 127008023060679) (lf 127008023060679)) (lf 15906676901) (lf 837755301926486044))) (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 1103478677137915946) (lf 12819243183) (lf 12819243183)) (lf 14027448523) (lf 2023669)) (node (node (lf 1695919) (lf 14228111444) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 7674593206973476683784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 103367511405016791359471638) (lf 3326223)) (node (node (lf 102814874558611) (lf 1008911877164236864) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 828753594659684372) (lf 4765294659) (lf 4765294659)) (lf 15101305037) (lf 3293515)) (node (node (lf 125906229436549) (lf 123153758945376) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 7674674288259443916838) (lf 44535120437257) (lf 44535120437257)) (lf 15503777959) (lf 1032203))) (node (node (node (lf 1368199) (lf 126455917625396) (lf 1368199) (lf 1368199)) (node (lf 106114751766673) (lf 1103490772705525816) (lf 106114751766673) (lf 106114751766673)) (lf 62128917192777) (lf 7986667575)) (node (node (lf 1450129) (lf 15436071014) (lf 1450129) (lf 1450129)) (node (lf 136902151184565) (lf 7969885227341442498568) (lf 136902151184565) (lf 136902151184565)) (lf 8191327264458147414166) (lf 3309861)) (node (node (lf 4228112407) (lf 8412724213885960978504) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 6789095455934860443670) (lf 55531042054213) (lf 55531042054213)) (lf 123710025162959) (lf 3342687)) (node (node (lf 1035923583015338118) (lf 1103492968507588616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 7453367412465659838520) (lf 13490495625) (lf 13490495625)) (lf 136354878750920) (lf 1008908580441292858))) (node (node (node (lf 1663115) (lf 117660227125306) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1103512763877933126) (lf 12282388627) (lf 12282388627)) (lf 1728595) (lf 1040505)) (node (node (lf 5704687637) (lf 7896161325630509187124) (lf 5704687637) (lf 5704687637)) (node (lf 104466155389082) (lf 972854491231715340) (lf 104466155389082) (lf 104466155389082)) (lf 5973385289) (lf 3309873)) (node (node (lf 12953297041) (lf 1026932872743518284) (lf 12953297041) (lf 12953297041)) (node (lf 8412670172896167502018) (lf 7231952421693516349462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7181475939) (lf 3260783)) (node (node (lf 26941055131685) (lf 134702522892308) (lf 26941055131685) (lf 26941055131685)) (lf 44535388921925) (lf 1071986469458690218) (lf 9060728944))))) (node (node (node (node (node (lf 548869) (lf 112160655638556) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 134706147213332) (lf 97318390292645) (lf 97318390292645)) (lf 130306155323595) (lf 15906726061)) (node (node (lf 81000834017446539126980612) (lf 116561118134336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387139475112869908) (lf 630578715964833800) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 14295916691) (lf 991329)) (node (node (lf 5838921751) (lf 9150548929844295155764) (lf 5838921751) (lf 5838921751)) (node (lf 69823350956091) (lf 6493929530858903093260) (lf 69823350956091) (lf 69823350956091)) (lf 123709622509781) (lf 3506485)) (node (node (lf 123155906789520) (lf 8634085149367948017748) (lf 123155906789520) (lf 123155906789520)) (node (lf 8412670172896167501956) (lf 8781478923887937257494) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15504007363) (lf 3359091))) (node (node (node (lf 1335443) (lf 8265096193911231774748) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 1103512761596231716) (lf 3288719399) (lf 3288719399)) (lf 1695823) (lf 131407411994831)) (node (node (lf 1187979) (lf 125358016593996) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 7010438362724686807048) (lf 105015777091751) (lf 105015777091751)) (lf 1098997070630109380) (lf 3326217)) (node (node (lf 5972860937) (lf 1026920778115612726) (lf 5972860937) (lf 5972860937)) (node (lf 864796144299262110) (lf 828744798566531092) (lf 864796144299262110) (lf 864796144299262110)) (lf 14966939803) (lf 3211591)) (node (node (lf 15235113123) (lf 1035945570495938646) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 7969759141945038684196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61029808136231) (lf 12483387450))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 1103512761998884906) (lf 12819226791) (lf 12819226791)) (lf 14966972619) (lf 2023635)) (node (node (lf 5435957261) (lf 125359358771296) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 7305739390291907379208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135804250415303) (lf 3326231)) (node (node (lf 1286173) (lf 8412634141893413404744) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 855785088431357972) (lf 13624713411) (lf 13624713411)) (lf 1826911) (lf 3293521)) (node (node (lf 1026919682631049348) (lf 136347898544240) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 7969849215037097885734) (lf 114912455614661) (lf 114912455614661)) (lf 135805726941351) (lf 963869285632622644))) (node (node (node (lf 900799099506311300) (lf 105565330604086) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995944592) (lf 1103489673596534846) (lf 105564995944592) (lf 105564995944592)) (lf 114912858317001) (lf 16577781943)) (node (node (lf 1812111379) (lf 1032304) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 693631310173995020) (lf 1531963) (lf 1531963)) (lf 1777753) (lf 3309863)) (node (node (lf 1564831) (lf 1026930673720262728) (lf 1564831) (lf 1564831)) (node (lf 125907571876035) (lf 7969732112650693017622) (lf 125907571876035) (lf 125907571876035)) (lf 53332690018385) (lf 3457381)) (node (node (lf 58827831877675) (lf 134699569807372) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 7969885253729721565240) (lf 1663051) (lf 1663051)) (lf 58830516477995) (lf 102263910547514)))) (node (node (node (node (lf 286739) (lf 128653330300956) (lf 286739) (lf 286739)) (node (lf 130303739125901) (lf 1103500666028621846) (lf 130303739125901) (lf 130303739125901)) (lf 130305886871693) (lf 1067481769849749676)) (node (node (lf 6346382602072256233604) (lf 136352327729216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098979476296319140) (lf 6789032397843495747592) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1728707) (lf 794689)) (node (node (lf 819742003734659206) (lf 1035926877858742324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 7969669056758351577100) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136903762043081) (lf 3359035)) (node (node (lf 1335331) (lf 1026937270790029396) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 7305793441184017317910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 195719848542276) (lf 3187075))) (node (node (node (lf 1089541) (lf 9150548916650155622428) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 1103489671985922086) (lf 4228243499) (lf 4228243499)) (lf 7449747535) (lf 1076488969238724782)) (node (node (lf 1695889) (lf 13691240524) (lf 1695889) (lf 1695889)) (node (lf 135802102669463) (lf 8781325793804024987656) (lf 135802102669463) (lf 135802102669463)) (lf 52232775721031) (lf 3260685)) (node (node (lf 1269787) (lf 900822187572265018) (lf 1269787) (lf 1269787)) (node (lf 35738356228145) (lf 1071939182068416532) (lf 35738356228145) (lf 35738356228145)) (lf 120960373571738) (lf 3342663)) (node (node (lf 10773132750418740527108) (lf 1026943868799320160) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 6789167522324991524902) (lf 44535120453701) (lf 44535120453701)) (lf 15504007367) (lf 15436177510))) (node (node (node (lf 882795696314450053) (lf 11543756844) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1450033) (lf 1103490772168654896) (lf 1450033) (lf 1450033)) (lf 16040845519) (lf 1728691)) (node (node (lf 9731940489) (lf 136354475212896) (lf 9731940489) (lf 9731940489)) (node (lf 4362543157) (lf 8191183105831576469512) (lf 4362543157) (lf 4362543157)) (lf 122609976631447) (lf 3195163)) (node (node (lf 14832345243) (lf 8265096218100487585864) (lf 14832345243) (lf 14832345243)) (node (lf 14161600707) (lf 972878680487821332) (lf 14161600707) (lf 14161600707)) (lf 69825364418639) (lf 3473749)) (node (node (lf 10847144912192639614982) (lf 1103472077786349576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013063) (lf 7674737338654227218470) (lf 119311039013063) (lf 119311039013063)) (lf 16711999717) (lf 954863185889493046))) (node (node (node (lf 106507) (lf 123157516910646) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1103496271069052996) (lf 3959873587) (lf 3959873587)) (lf 123709085524113) (lf 16711884985)) (node (node (lf 14161207443) (lf 954857686519414828) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 792710503452540940) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 5973401685) (lf 3244331)) (node (node (lf 14966579355) (lf 1035937873914544200) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 8781397859094644441110) (lf 117111747322053) (lf 117111747322053)) (lf 15101321433) (lf 3457383)) (node (node (lf 102816082649251) (lf 1103490769752735756) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175328513094792527882) (lf 8781587028970692018232) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131407546245323) (lf 963886877818667092)))) (node (node (node (node (lf 1204357) (lf 7379508363183486566428) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 1103483074781839396) (lf 130303739076749) (lf 130303739076749)) (lf 130306155323533) (lf 62129856929871)) (node (node (lf 253969) (lf 123158724870216) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 675614712372822024) (lf 1499191) (lf 1499191)) (lf 1531272257522516036) (lf 3227907)) (node (node (lf 7896026205551422750854) (lf 1116991672091082804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691405487) (lf 7969786150348663422988) (lf 106115691405487) (lf 106115691405487)) (lf 136904298930377) (lf 3211583)) (node (node (lf 11208532131) (lf 9150639019429028773972) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 7674737329858134196246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15369789637) (lf 1105931))) (node (node (node (lf 4630585349) (lf 1116978477951549468) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 1103500667102363686) (lf 7449600047) (lf 7449600047)) (lf 6375989319) (lf 62129856716849)) (node (node (lf 1695879) (lf 128657088397396) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 6789149491433807593480) (lf 135802505322663) (lf 135802505322663)) (lf 65427317907527) (lf 3244303)) (node (node (lf 10404224882845061103626) (lf 8412724206189379584058) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526449) (lf 882795691481792532) (lf 12953526449) (lf 12953526449)) (lf 1810637) (lf 3195211)) (node (node (lf 99517413499013) (lf 9150639026026098540640) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 7231952430489609371686) (lf 44535120453641) (lf 44535120453641)) (lf 16040911015) (lf 1138800))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (node (lf 11216124835161333678096) (lf 1103512762401538096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 53331750395977) (lf 2007253)) (node (node (lf 1187977) (lf 15301853284) (lf 1187977) (lf 1187977)) (node (lf 106115288719541) (lf 7674728314962298044424) (lf 106115288719541) (lf 106115288719541)) (lf 135804653068439) (lf 3326235)) (node (node (lf 2080595991) (lf 963880278936961096) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 936859778536783892) (lf 1613893) (lf 1613893)) (lf 12913288357382309134366) (lf 3244383)) (node (node (lf 127005875298467) (lf 1103486371437723656) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 7010591507102250238000) (lf 14027399365) (lf 14027399365)) (lf 136354878750920) (lf 918836587893719098))) (node (node (node (lf 1155211) (lf 12214730806) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 1103496271203270726) (lf 12148170899) (lf 12148170899)) (lf 1008921229322190992) (lf 1941725)) (node (node (lf 3557007381) (lf 1008900882987483180) (lf 3557007381) (lf 3557007381)) (node (lf 102816351084699) (lf 891789696731086860) (lf 102816351084699) (lf 102816351084699)) (lf 8120901719) (lf 3178801)) (node (node (lf 12953313437) (lf 954875278705459276) (lf 12953313437) (lf 12953313437)) (node (lf 117111747289221) (lf 6789194535126662774806) (lf 117111747289221) (lf 117111747289221)) (lf 15101272273) (lf 3457387)) (node (node (lf 8633913990596238000266) (lf 134701180551188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246211) (lf 7969930296323065118788) (lf 15772246211) (lf 15772246211)) (lf 131407411765419) (lf 1026943869671735392)))) (node (node (node (node (lf 1335431) (lf 6863008536317934354460) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 1103492970386636836) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8707800064226900869260) (lf 110620845065368920025317422)) (node (node (lf 385055) (lf 136352864600136) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 936823494652624904) (lf 34638307581975) (lf 34638307581975)) (lf 119311307530437) (lf 3178761)) (node (node (lf 3825393673) (lf 900819989488533558) (lf 3825393673) (lf 3825393673)) (node (lf 105015911309471) (lf 7674737324360576057356) (lf 105015911309471) (lf 105015911309471)) (lf 1117015867454570696) (lf 3547567)) (node (node (lf 11476983971) (lf 1008923971792142422) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 8781623039076013375510) (lf 127008023044291) (lf 127008023044291)) (lf 15369543845) (lf 954848892238331932))) (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 1103489672254357546) (lf 16040468655) (lf 16040468655)) (lf 14027448519) (lf 2007267)) (node (node (lf 7600842271574581133446) (lf 123159664394326) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925158) (lf 6494019600652427411464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 119311441748167) (lf 3162391)) (node (node (lf 10537361555) (lf 1008911878103760960) (lf 10537361555) (lf 10537361555)) (node (lf 5033730115) (lf 792726996127137812) (lf 5033730115) (lf 5033730115)) (lf 15101304989) (lf 3342667)) (node (node (lf 810742502000967812) (lf 1117015861346893920) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166948361) (lf 7969822193439333613606) (lf 48933166948361) (lf 48933166948361)) (lf 131407143526599) (lf 1138814))) (node (node (node (lf 1630343) (lf 12080513076) (lf 1630343) (lf 1630343)) (node (lf 864788446912544912) (lf 1103496270263746616) (lf 864788446912544912) (lf 864788446912544912)) (lf 101553310987325458780586000) (lf 16712130791)) (node (node (lf 1712273) (lf 15704391786) (lf 1712273) (lf 1712273)) (node (lf 105565532897460) (lf 7674755336560062316552) (lf 105565532897460) (lf 105565532897460)) (lf 9076798002144061571222) (lf 3162407)) (node (node (lf 6375596055) (lf 8634085142770878251080) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 7453178242589612261398) (lf 55531042086981) (lf 55531042086981)) (lf 14967038159) (lf 3514795)) (node (node (lf 1035927981061849222) (lf 1103496267042521096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335817) (lf 7674728341350577111096) (lf 14564335817) (lf 14564335817)) (lf 16644882632) (lf 1035930178205564986))) (node (node (node (lf 1155085) (lf 123157785346106) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 1103496271471706186) (lf 12550824099) (lf 12550824099)) (lf 5839167571) (lf 1040497)) (node (node (lf 46732801187861) (lf 8265096207105371308084) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816283967642) (lf 999876089398591500) (lf 102816283967642) (lf 102816283967642)) (lf 8120901717) (lf 3375413)) (node (node (lf 15100780689) (lf 8265105231896812109908) (lf 15100780689) (lf 15100780689)) (node (lf 7822338331541218279556) (lf 7305739397988488773654) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7181492323) (lf 3285391)) (node (node (lf 26941055131661) (lf 134703328296980) (lf 26941055131661) (lf 26941055131661)) (lf 44535388921869) (lf 1062978719843958954) (lf 9329164400))))) (node (node (node (node (node (lf 155659) (lf 116558702215196) (lf 155659) (lf 155659)) (node (lf 130304007577771) (lf 1103472078725873686) (lf 130304007577771) (lf 130304007577771)) (lf 114912724082829) (lf 15906676941)) (node (node (lf 112710479126669) (lf 117660629778496) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387137825643986964) (lf 6051162634893771505672) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1761491) (lf 991297)) (node (node (lf 84023517546408279781031942) (lf 1008905280094470196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 7231799293808627335180) (lf 69823350956087) (lf 69823350956087)) (lf 136903762043093) (lf 3522869)) (node (node (lf 123158188507292) (lf 1008922872280514644) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630279) (lf 7231979443291280621590) (lf 1630279) (lf 1630279)) (lf 15504007331) (lf 3391859))) (node (node (node (lf 1597587) (lf 954848890426392604) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 1103475378334548006) (lf 4228259887) (lf 4228259887)) (lf 5436465227) (lf 131407411994799)) (node (node (lf 1187975) (lf 126457528238156) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 7231799291609604079624) (lf 105015777091735) (lf 105015777091735)) (lf 1098999269653364932) (lf 3178765)) (node (node (lf 5973155861) (lf 1035927977370370102) (lf 5973155861) (lf 5973155861)) (node (lf 864796144030826654) (lf 855766396733407252) (lf 864796144030826654) (lf 864796144030826654)) (lf 122060556353738) (lf 3227975)) (node (node (lf 8338730055520019054755) (lf 117656200806486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 7969786163542802956324) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13208400242012121219142) (lf 13422911560))) (node (node (node (lf 11074117765) (lf 128654404042796) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 1103483075587145776) (lf 16040452263) (lf 16040452263)) (lf 16040714443) (lf 2023603)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (node (lf 1515577) (lf 7453313342881852227592) (lf 1515577) (lf 1515577)) (lf 119311441649815) (lf 3408153)) (node (node (lf 15944730714125) (lf 918844282663174216) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 882806686598234132) (lf 14161584323) (lf 14161584323)) (lf 69825498701911) (lf 3342673)) (node (node (lf 1368103) (lf 1103458883646619656) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 8781505954281794551846) (lf 119310502125765) (lf 119310502125765)) (lf 131407143297191) (lf 1116991672963498036))) (node (node (node (lf 900799099506311300) (lf 112162400469046) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 1103490773108179006) (lf 1466419) (lf 1466419)) (lf 123709085573321) (lf 16577650871)) (node (node (lf 1812127763) (lf 16644030584) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 738667307118788620) (lf 34638576115755) (lf 34638576115755)) (lf 53332287348821) (lf 3326247)) (node (node (lf 1826975) (lf 1026930674659786824) (lf 1826975) (lf 1826975)) (node (lf 117111747289283) (lf 6789149499130388987926) (lf 117111747289283) (lf 117111747289283)) (lf 6510338129) (lf 3506533)) (node (node (lf 90067113590792198824411146) (lf 1103472078054785036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 8781541992974418231352) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1630363545429098570) (lf 1116998270033264704)))) (node (node (node (node (lf 548899) (lf 10469900316) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 1103473179177041956) (lf 97318390243469) (lf 97318390243469)) (lf 121510062301381) (lf 1957999)) (node (node (lf 7526974222789667537028) (lf 12885934144) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152768102578) (lf 7231754255613330292744) (lf 134152768102578) (lf 134152768102578)) (lf 1728659) (lf 3162371)) (node (node (lf 963857191810515078) (lf 1035926878798266420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 96114251527134608588390430) (lf 7969732107153134878732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123709622493385) (lf 3391803)) (node (node (lf 2617548835) (lf 1035944470044786772) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 7453367393773962166294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 195719848542244) (lf 3219847))) (node (node (node (lf 872488965) (lf 1035913684658733084) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 1103490771497566246) (lf 7449468971) (lf 7449468971)) (lf 5302214727) (lf 131407344681134)) (node (node (lf 1302667) (lf 117661971955796) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 6272631650169745866760) (lf 105015642841255) (lf 105015642841255)) (lf 52232775720983) (lf 3326221)) (node (node (lf 85231410240267290920763402) (lf 7896125300132025040954) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 765702099425329172) (lf 106115691389105) (lf 106115691389105)) (lf 122059885199514) (lf 3408201)) (node (node (lf 10773348923200854310916) (lf 1035951067114553440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 8781415882289246978086) (lf 48933166964805) (lf 48933166964805)) (lf 15504007335) (lf 15704612970))) (node (node (node (lf 73735) (lf 100067638165556) (lf 73735) (lf 73735)) (node (lf 11215908654132681342992) (lf 1103492971191943216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8781650092566125297862) (lf 1108019663920054450)) (node (node (lf 1187981) (lf 15033417824) (lf 1187981) (lf 1187981)) (node (lf 8120639541) (lf 8781478916191355863048) (lf 8120639541) (lf 8120639541)) (lf 118211661586583) (lf 3244315)) (node (node (lf 14832345229) (lf 954873079682203720) (lf 14832345229) (lf 14832345229)) (node (lf 15235342531) (lf 1071957873766367252) (lf 15235342531) (lf 15235342531)) (lf 12913153249393488019486) (lf 3490133)) (node (node (lf 10847144912193109417990) (lf 1103473177297993736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027399367) (lf 7969786166841337839658) (lf 14027399367) (lf 14027399367)) (lf 15504023753) (lf 963870385144250422))) (node (node (node (lf 221195) (lf 125356540198966) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 1103500669115629636) (lf 12282405043) (lf 12282405043)) (lf 1008921229322191048) (lf 1121531563521802424)) (node (node (lf 12013756563) (lf 8412724198492798189612) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 828739301008375820) (lf 105015911276715) (lf 105015911276715)) (lf 66526963769431) (lf 3260715)) (node (node (lf 12819095703) (lf 1053952272424058952) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 6494019608349008805910) (lf 125908377215173) (lf 125908377215173)) (lf 15101321425) (lf 3359083)) (node (node (lf 6862972516324592599178) (lf 1103496267310956556) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 7674728344649111994430) (lf 13893214411) (lf 13893214411)) (lf 130307900137643) (lf 1053959969877868630)))) (node (node (node (node (lf 1335429) (lf 810733702350274588) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 1103486373316771876) (lf 792728653582860428) (lf 792728653582860428)) (lf 121509793800333) (lf 69826572574823)) (node (node (lf 647185) (lf 125357748158536) (lf 647185) (lf 647185)) (node (lf 34638441930791) (lf 738665108095533064) (lf 34638441930791) (lf 34638441930791)) (lf 1531272257522515988) (lf 3252619)) (node (node (lf 1543675913) (lf 7822257256844736544822) (lf 1543675913) (lf 1543675913)) (node (lf 106115691405471) (lf 7231952416195958210572) (lf 106115691405471) (lf 106115691405471)) (lf 1008925627905638600) (lf 3277119)) (node (node (lf 11476967587) (lf 1117009263874408532) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 7969885235038023893014) (lf 113812943986883) (lf 113812943986883)) (lf 15369789605) (lf 10470121500))) (node (node (node (lf 1409392645) (lf 98967589650476) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 1103503965637296166) (lf 11879702699) (lf 11879702699)) (lf 7449731143) (lf 811091)) (node (node (lf 1433759) (lf 14227996756) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 7231871349203642138632) (lf 135802505322647) (lf 135802505322647)) (lf 52232641372183) (lf 3260687)) (node (node (lf 87421711769747) (lf 1026922977138868282) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624272048) (lf 936838887815544852) (lf 106115624272048) (lf 106115624272048)) (lf 1810589) (lf 3244363)) (node (node (lf 125906229502117) (lf 1053965466563592288) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 7305739406784581795878) (lf 48933166964745) (lf 48933166964745)) (lf 16577781959) (lf 16644137080))) (node (node (node (lf 1122439) (lf 123157382692916) (lf 1122439) (lf 1122439)) (node (lf 11216124835161333661712) (lf 1103486374658949176) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 62127843418185) (lf 2007221)) (node (node (lf 11879456905) (lf 128658296356966) (lf 11879456905) (lf 11879456905)) (node (lf 136901614297269) (lf 7969876220142187741192) (lf 136901614297269) (lf 136901614297269)) (lf 135804116066455) (lf 3490077)) (node (node (lf 4228112411) (lf 9150548940839411433544) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 972891874627551252) (lf 46734412161093) (lf 46734412161093)) (lf 15101321431) (lf 3277151)) (node (node (lf 127005875364007) (lf 1103489669972656136) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270277) (lf 8781505964177399201848) (lf 14564270277) (lf 14564270277)) (lf 16644882660) (lf 954865384912748602))) (node (node (node (lf 1269899) (lf 12214845494) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 1103500669249847366) (lf 12550856883) (lf 12550856883)) (lf 1008921229322158224) (lf 16376496348)) (node (node (lf 5704491029) (lf 94566456623148) (lf 5704491029) (lf 5704491029)) (node (lf 104466155454634) (lf 909804095509004300) (lf 104466155454634) (lf 104466155454634)) (lf 66526963769429) (lf 3211569)) (node (node (lf 15100797085) (lf 963882477960216652) (lf 15100797085) (lf 15100797085)) (node (lf 125907840311429) (lf 7969786155846221561878) (lf 125907840311429) (lf 125907840311429)) (lf 1013431976714764496) (lf 3162479)) (node (node (lf 8633913991695749628042) (lf 134701314785300) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 7969930297422576746566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 129207851638955) (lf 125353654616164)))) (node (node (node (node (lf 1204363) (lf 7822320292945868685340) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 1103496268921569316) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8707854109071898132620) (lf 110621361578709332567638062)) (node (node (lf 647199) (lf 13422805064) (lf 647199) (lf 647199)) (node (lf 93696104730989123407855638) (lf 972852292208459784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 121510599237829) (lf 3211529)) (node (node (lf 5972877321) (lf 8486457137089800208438) (lf 5972877321) (lf 5972877321)) (node (lf 7084410014100092207262) (lf 693636807732150292) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1117015867454554312) (lf 3195205)) (node (node (lf 12013854883) (lf 9150593984532266614870) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 6789149501329412243482) (lf 127008023109831) (lf 127008023109831)) (lf 9003074083391570215076) (lf 12080734260))) (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 1103490771766001706) (lf 11745452199) (lf 11745452199)) (lf 14966989007) (lf 2007251)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 7969759126551875895304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 119311441748119) (lf 3211543)) (node (node (lf 12550643867) (lf 1116998268758130752) (lf 12550643867) (lf 12550643867)) (node (lf 5033746499) (lf 936842186350477332) (lf 5033746499) (lf 5033746499)) (lf 14832804045) (lf 3178833)) (node (node (lf 1026919682631049378) (lf 125352782200932) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 8191183122324250886182) (lf 48933703852041) (lf 48933703852041)) (lf 131407143526567) (lf 819754097556504628))) (node (node (node (lf 4899020805) (lf 136351522422836) (lf 4899020805) (lf 4899020805)) (node (lf 105564995961004) (lf 1103500668310323256) (lf 105564995961004) (lf 105564995961004)) (lf 101553901283135817486237712) (lf 16712130775)) (node (node (lf 14027202705) (lf 136355146301546) (lf 14027202705) (lf 14027202705)) (node (lf 136351858475188) (lf 7969930263337716285448) (lf 136351858475188) (lf 136351858475188)) (lf 9076770979996205891734) (lf 3211559)) (node (node (lf 6375858207) (lf 1008916275210747976) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 7969687076654419230742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 14967038111) (lf 3375461)) (node (node (lf 1035927981531652230) (lf 1103500665089097736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311039013001) (lf 7969876246530466807864) (lf 119311039013001) (lf 119311039013001)) (lf 16644866248) (lf 1053944576715079738))) (node (node (node (lf 42334217805837) (lf 128655343566906) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 1103512764146368586) (lf 12550824083) (lf 12550824083)) (lf 14430150867) (lf 1040481)) (node (node (lf 1237015) (lf 954862084565925940) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 1071933684510261260) (lf 855786745484361882) (lf 855786745484361882)) (lf 6510288969) (lf 3391797)) (node (node (lf 15101075613) (lf 9150548947436481200212) (lf 15101075613) (lf 15101075613)) (node (lf 8412634141899923931268) (lf 7674674279463350894614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15504023779) (lf 3309935)) (node (node (lf 24741897609229) (lf 134703462531092) (lf 24741897609229) (lf 24741897609229)) (lf 42336231399437) (lf 1071985919098699946) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p24387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23e03a808e811b01d4046409380ea024a088c0590221043e02c810e8b3f194c2cf44a98caa12a2252c6550949128632a84a0894f1954253406780ae019a147c657051d0a4e32b8292851b195c146466f8ca219ba0a1c07702850e9602e83a4874f01741d343a180ba0e8260dc6571835305e1a58c1698230364608418b808a062a64fc24919311bde02c8c9e8dd71bdc3754c4780b2058c6234d278ae219da692c1670ada0612691c56d030d0ea602e83a89a43158468fc4870a591c663ac87188e7b1c6c39e4d1d8d4e1b2e3c686ca9a0f01b4061820100720202031c05b01aa018c00b82471a0d346e02d8d069a33058c05e4c95992a07aa358c0570086019a051c0a30c6a1ac43c686f504a9345e05c80b70c5d1ade35b80a298c7010402b8c62984f010c6134d1581be10f405e4d1381be344621f80bc988f311c0864d0f80b2311c0874d0d847a098a685c3b51a1318d422f4d078b6a076a682c32b0311340e30888e49a0315b426f4cff8e461a7234dc04f00e61a6c66b4cfd8d9a1c92612c04f1849332e02d83cf199533ee1fc84728f0f1e1c3b54cc5867e331263acc750145314e1158c5299f3037c67a4cf78e4a1cd63c7873499eb01e411b80bc99e7013c05186b10f1a1a7403080030f2133c606d81848aab19e42aa4cef91b2237430d88e499db016c11c80bc99d70eec22e4ce182ae01bc6704ce9815a339e05d826099cb11343174ce381b602f2670c0e719bf0a7463b4cdd852a0ca266dc02f0109309612a8c2518a5335e213804f067e335a66cc04f19af0ed41c746b58d6a028a66ac73f08bd334e223862e98b7316c0514cd1849218ba667c0cf01793336121862e8d6b1ad43508060999716ec1d34cc98aea11da35dc6bb0145331e05b8260998b178c1f64697809e1a5a62ac6b101451e4662a81ca8f0f1e443c3863899870c144314cc18aea0f3423b4cbf8d421be263acc75039d32f633c830e8e2f1df438b4cbb815202dc1314cb983f20972633c0110146319c34946f18eb21bc265bc05902e2130c08747218f121c82417c19704351cb638d872c841320bc05141bd808e08240cb81bc8d671acc0514c6985d2028c634812e98e306546384cb58d421aaa0f3c2e903cd312602d8c48996701c40f3470f8f221c3a658c335057d32be19a82bc995b08e4655c0db04c532a63a3871b0d5d329e11c8262991301d4068820f191132960218c128d331a643a34ca38472076264fc1630219312611c8c489387327c4e146b98d72028a46fc67b11bd3286135828485db09ac1764c9f8d06270264ec26d19370c2c1764c99888202f264bcc9706511b9606686e498af01640b78c56992f02e43174c47802a311a64ac0a318ce1baa374c78d0dd101a602180689927015c06c83e100d532460c985a503a11b863c486e08d431e243504c7780a2028c63b81068e1b1e4c3864c8f81ba15d40c44c8d81720ca2645c6eb0dee0942354c78f0d51313e627825098bb18e462e875e9913011c0464c7f80e2014c0c98c7f03d21b7c643c78f0dd531d663a86e098e7014c63f482f8d621e3435346e580ea010404646dd8c2620ba34dc72d0d33028c34d86ba8d231b7437286910d321a743958c728e4f1ad4051469781461ac435a86910d2e1a743938c7398e60182642c0a3071e1ad4641c7890e4d320637287590e5531fe0c981ca98fb0cfc25b83949823010c608425384a6028a63dc081049e1aa437bc78f0ded31e603d843b01791b063c486c098ef1b0463ac7890d69094e35c82530df71a6437d4c73800a0e3a35ec78d0d7931c6122805b054a0762368c77d0da131be0b280bc908b186c4224c6198c21b72636c78d0db91b363c786cc8e471e343914c6b814631a63668c678f1e1aca632c3330649316e62d86b898c7033403146c38d861df43714c618f1a1a7262fc165064931763c98784838b01e40e24c5b8392316634c86e48ee31e443b84c57854e043262ac6e501461a6435c41c5848207ca0dfc1bf002e0712629c193039131461278c4f81461bd43c686b0989b02ac1944c4b80b60914624c19503b1311e06a8062864719ec34188f686430c8c05b8320987730ec3864c458caa141c3374c43833e068432746ff8f221bfa620c65704de0a3a61fc6610ca20b643374c3d8ca211fc28384a28e131e4c3844c3b8f261bf23a5c78b0e9530e63a487538f261d4a61bc0f5050930d617c82fb04fa07c2380c78b0e01162601280270b1130ce12081ee88f308fc0f8446f88de02b423c4c3189d230be23e8494985b0054013837c98570be417e8079032e09040f84c2989a6132c0794c2780ae035c031406980ae0f8c0344c258dba1e3437a47138f1a1c4a611c0ad01720612032c05701aa0192610c7290efa1b0a60fc3a3183b16b42db864e983709c41464c19816602d401541998332066c3274c1780ba110c1d04c15889a02f2609c0d507b3015c031418b81aa015c1ec8064830f062c05481869823015c1f08066981f182c33b4c0d8ade302e21f84769813177c2ec865d0cdd301e02b83db00cd301606d833504c5138611e863089b7138432284da8ae715cc33b456982ce06142b48676878b10f402e83c506860e8a601c4890916193431f828d180306ec0d9802a97ff150c33b4bfd833a07ba3b0c7910ec12fee233846d01792fe624184850055) (q (ReplayFast.packedGroup 6 0x8dc102819703dd1a1e34389430cfa1a0449f4943938a1a2c4a146878d0619ec34389409c5b01647164dd7890e375a719c5051bb938be70e80bd00ee0bf2713c3fd07f62bca170c2e102ca062432f850b064219bc7138e2f064205940c1813f05f938c657d811f15c538be0b28df69c5b017426d4e2b81ba033c57c4dc188520ed46e083929c530cc414a83211c4f09c416e4e25805e0ff40414e23877e0eec5c94e218d4e02022e3c5c703c1387e65a80809c3b01e412080bc81c7038c0738ae48d271a4c34f4e1b809600aa70cc5851c2f1994327462f815a02ac31746eb8446093c3758cb29c2b088c0c881fb03d1384e31a82549c2305a407481149c1f1304706c449074d37d62218df49c1705ac1798241063d38261798c329c0f198416b866e84cb084c068809084bf0994055825e97a707943098bd29c0b0c4c13b82f685332ef414c8b6a9c0715e42c74e0188fa139c24b4dff8a7219da6fec539094137ee24385289bf30db42544df784820c9a23ac5111bdd034e06984749beb0d2c1d14df38b1a0e163b1877286f70dec00c838486fb0124205834506f90a0e38382829be3192c2cf4def8a6612042514ded84e20bf26f5c481094d37a613882909bcf04fc0a84de586e6129a6f1c66709c5378633382be9bbf0dbc2544ddd88fe128a61dcc3b1941376e2c085f89bb314dc6ebc13f0a51375612083249ba71b643a04dd18902149a6e7c19703e13736029872b1906316439380090395372e03984330eb9333e03a8cce9b9314d4296478786860f1c1d045a98f0e16a26e3c049011d0c4617483109b8b1aa43924dc3871e370667f80609b7f059c06e8d109843014425b87811842041a6dec6570ca6070a6ddc5830bf136e6020808e9b6f03a437b4db58aba121c2934db38c1610826d8c0d7180f01146034daf8b3a0dfc1c183d70a66128a6d6c4870a62155c2934dab837e0704139828e9b530d0c2698d529b4f031401d8401010935563008d549b4b010c1f18066991707ec0c88c8a9b47035c6c54c5b80de014c118815718b536860b1833303110f7e1ef806a9b3f037c1304d9d806601826cdc5bd0b86193a6ccc07502a1365e2a086769b2b0d3c1a6864e9b271cb41c64c6980e208b46344c9580e208b41748c949b2331840e54d8f868e0df26c6c43d0745362e1f0806a9b130f341d3425d8476036c199825c9b0f31840e44d8584de0a326c1c0df04c5360622483a89aff0f241d14d7d803e04326bdc05902de02f26bcc171021935de00a83d89a6708ac0c9807100a61c9c35c86e10de234ca6bac23d04c1346602c8d189ae702dc0c14d71842219da6b4c33301b635a26b7c0db08e535b61748157025d35ae19982629ad308ec131419b842217f4325819b0b020a3c0e14d67847605cc6894c1582e630526b2c5830bf9358e19d838c9ac312ac0874d5f8c0a08726aec71b0dcd327e0b78059193d356e0878027074135661a383809aaf113469e4c15849230526aac5810bf9354e22483a08e171c2c3714d518b2e193a6a7c4010105353633682e09a9710f41d04d498516070a6a2c75d0d761a743968d449a8f06640e04d4580c2350e002838c9a83194433b4d3f896e041a66ac75d19a934f612486309a771d5c30f4d398986044a69bc343075134d60c98c6d0dd234ce0e481eb052a34c6172831e9a5f1a840304d2d86760e3a645c223191607a268ac60311b9342e1a1838099d71bc40f44ce181ba06121a4c14f0ced0d1e1a483470c9d336e02382150832024266cc1590eb9331610a86769923030c01c8201184931fe1e986b098fb166c33b4c7b8586043a63ac3d1074d0b0e33382bc85770aec32382c298ab32041c74c2580da31ea3c8c0530f21307e0298c748f27017460f478f8196342a34dc42f0d351e361128c248d23015434841e780e2079a3c5c0c919d51e260398cc48aab10e42aa4785846233823c1c05519211e062188c7c8eff017468a477d885233623bbc06d19b51dd61158c7e80c3013c030412f80de04ba0e4c05303910216036808483d301c40f4413180de04c209ac06f02690e4602a8390871f01541c7408180da02021f4c07307d10e3602a838c872b01541ca439380aa0e4a099c06f0265073602981cc83a3014c0e841cb80a6072a0e7c053039d041e028810687cf01cc1f343eb80e60faa041c06d010507ae03881ea87db01cc1f647638f161d8a008c78900211d763c68c548d1f1e3434747338f1a1dda38ec78d0e651c1e38e87068de71c7437946c98e3a1b223a7c75d0e9d1cc63ae87308daf1d7436b476f8f061dd23b6c7830ed91d963c187648c731e4c31c475b8f261dba38dc71b0f011d6638d875a8e8f1c6c3a347578eb21dfa36dc7590db51c7e3be87568e171df438546938f1e1a4a36cc78f0e3d1a563c786d88c731e1431c40118d2a0042349c69300211a3e34780109a570ba40ab822d0619314e0298c52999710f46654ca380b6328a694c5411879311632f8c4488f301e423c4c3380f230ca606c0dd1819024603a80908523195c14841d980b607621fbc07b07ed078602d81e083bb016c0ee41db80b6076a0efc05b03bd07de03c81f683df01e40f741f180f207c20f9c07903e52ff603c8bfc83eb01e40fa44a38caa128a1d1c05d0745043602c810c82270164089411580b20452035c05700d5) (ReplayFast.packedGroup 6 0xb02170c33105c13b5613882f89da70cec1c84e6b888e090c2fa862c96d33a3c7354a9583262da24b7c539094525b60938a9492d325a44b6861112dd25a630b861312d13b4617e820518552b3e1ae835b1121010602083e1159d3b3e0c78231039136e60668db89d9b1674765c19703813b2624085289d8f161c0154ec5867a0fec1f34ec385fa0ca2760c5b317ad11e60ce84789ce303547384ebf8b6a077a405c0e918ad18ae3ff880b03562002314c629017618aa6e9c6430c7a19246218c678472076a54fc6950dbd1b6654f811d16550d7e1dc840100760314214833b18ce38b43928c830db21d0c1af84f908b9319e1dc84010076031427684f106be374c22e40e780de039c0aa8c669d7b13b427884f513113aee06b8e709b2316946c84eb9831e39b275bcc5903953ad665986f11ca93ace14a8e0a9d63194c33b4baf8a22177a01ec03d175d3abe33184e28d33080404244618d321182756c3ab0bbd3aae0c781c89ce715d47394ea98f3211da753cea7158a0ef45ec4ea7876e0ebc5614ea5866a360a751c1930f213a860d582890f7e1642639c22b18e53a7e60782609d3b08046274add8dc2072a549cadd07fe2a4a74dc6530c0e2ffa74cc5df0bba15fc2cf4e978e6a1b7a6eec53f1bb93a561d88bdc9bcb11fc29f8de49d270cc40c44e919d162b12747c00f0006370a746c5790b193a2e1da83bb17b13a2629a8e6096f70eec08b8b7a96fb2df408b8b489d0f39fc5b34e858d3a1c8c1c64e839b8a020a740c74708ba1a2422f4e7f822e2cea141c2831c051ee665f82508f631ee433e87b09cfb074436181069cf714dc33b4ca181f63284382874f1cdd39e67338ca09cef37c41464e75836e0a4a739c0b5014e11da700c0fb1c0139c61f1806a9cdb08943c84e6b8d22072a719c1691a3b131c0874baf818a05640a38d4f1a3a2eba716c33b075e0e326f9c18f1b2308cc0e54d65871e02840e54c3988ba34bc3a14be78e421cda5ebc44b07452f562c185fe978f02e40568188978b08fc1038260978702b40558632975f03940a381309743310c0ec4b8b82aa039c0834b7580a2057435c4b6d819e052c0464b69845607425acc15b020d2c8e29a83ef1b692b3e06680668e131c2430e47f3859a217a284c5090aee38b45fd4351888e17c41a883f68fdf043c16247e580b2043c00f80bc8fc7016c0ed802101791f86333864e8fa70d6c3e2c57b0b191f0e24385271bea138a3dec1651c391ed633384d88f57184c2bd8df30bcd1ea613a82908f4715ec3af875b0bcd022e305808b04351e6e03d80791ac90a663cd829f0ff202cc05880af0f861ed43d187ad0f521f1419486330f7a0a64185861717ae0a6c5c547a9853e1f0c33787a30f5a30dc3da80b30162029403d80750046004c03c87a90f56355430487d90ba618b43d7821d0f3e019c1d187a70c22167416487d28f53162c2ec85150d121ea23e9cbe1159e0ec45f34299816602c4316829f0f361f0c3da802103b21fe4057802300f2197c1d483290cd61f843e982990c222eba3f0cb69178e2f0c5e2861109621fba14cc07706160ba414c87f316b212c45d047dd975a2ee42f18bc08fb715ec2c7828385061da23ecc07500f218240db821c8f371f8434187e30f361a243ed47d79b2201823e4cb7517620a745ea479b8f920a7c03d807702fe1fb43cd87d90fba14443eb847d187215142b8852a8fbb0a7c3f687d916461f243fc80b3016202bc337865d0f8a1f7431983290fca1f7c30d810517162e1414b8b6c96f7048c5bd47c5816602c403d80790c8619743e24d7d81ee39ba61bc29f016202bc052832917a7098419b4b0b8a1a3972583cbd316160fec5834bd387fa0ffc5c84b2381621ff601081d88fdb142c72e47cf86162f4a3e6c74f09291f1631885fe853f0a7c3e1c7b70d0619ec3fe47bf8eca1c0a3d2c269186d1e7613482848f3314e471947978c421c263ab86b8853f0a7c0bf87a90d121ed237ec07b00ee14cc6be429f814a02bc0c2847505b60b1c24b829f0f921efc3e6826b050a1c143a780af014a01ec03b81850a6236b429687cf08f639b224bc49701ee03d43e144978f3203ec3ce429f892e0b6c16387f9015e029403d807900ee1f5c3e1826d050a1bf438481851b5a1fb432d81050f8a0a7a24bc797092e1e9258fc3cf07451f1659182e9163d125e00982db016202941ec82c70ff202bc03d80771cd6397c295852d0a8a11ec194826d18721f143f9828506161c145938a9b0e9e047c24b4e6b815e02947354e6f88fa39b627684969cd714c40c24c398cb6041427680f7097230e424b4e69850a399e38387509afb120429647f9815e35f22d5c5ab0c9d1dbe6de821c8e231dbc38847d38fa60c2c3fc4e658af6163a731c0b1014a0982730c6570ced107e23b841e9cbf01ec03b8d1e9cbb197c3374e5b847e06740ed4e598472394a449c0490121069645988a106b2224a0d1c1a3034a193a72bc64f034a0bf272ac07104461ae2729c19503b53946217833f072a33dc1f64e4f8ada15826bfc3431afd3936219833f0b4a0e52725c3f71c9314d46fd4e4780e610c43ae4e458462057c3934e43831e06b2720c5650aa538fe0b582f3028538f606d8c6e8813102433b4e3b866a097a71cc0db02ce02f271bcbdf07762faa71ac44b074d250e21e8472927f))) (q (ReplayFast.packedGroup 6 0x69c29e860d1a81157e2a084a28abb198c327847f8b0a3b1a23ccf3f00550bee09f82f8810f021c17d437386ce129a18bc04b06fe0c5601481c0810f04fc2438dd70a6e0be479e852d0abe157418d801d00520fdc0438e2e85f704fc6eb855f1bed069e0d38f19034e270217bcca908b90a161118eb483c7032c31a8229189d069e0d383731e0a069c1b9867f0d1226fa0d3c1a70a8230f431c81a79ea626dc0d3857b0a861a347a3865f0ca204fc6eb84871cbe2c8c0bd86ff1e3a241c2af8d2104ce03ec3d883e5017a0c5417d81e3046e17ac19b8773058e0a120d3cf53136e11fc346813f05ee30d40bd86450c92193479782f918560bf479e831703c611e40d383ef1dca112422685cb135e395c3b9874b120e3c744858e6f0cfa267223fc47f1ea218e423f47fb8356213231ccf5309020bda23fc47f0c711bf60bd80bc8b1f0d741ad894688ff1a347a386890cfe04fc29b8f531bae397c591817b0abe348448389130ff623dc1f2857b017a06ac2c783150ee611fa31cc68d1e6a1bf431c492b84d20b2479646398d1219fc4838913134e266449582690af6196c23e86390e9238027aac2d7051d3d4e32883730a6e183433b49b18d6e1c7c2a7490b93162684737890a935f26bc4d889ba9ea319441b985410cee18342a18c3c9e931cc43b34e578af617a237fce571e790bde09f8dc91bb20fbc17b85608d8f06ac3ed446b8dfe1b1a232c46508d53d167868590986b09c416d8f4886e73a6c1b946fd9e8e1a32295c0ad0ac10dce09f85370a560bdc1b986fd1bee193429684451e890dce2958f1b027e14dc1b984870aba3d1429643738a6e04fc17b83730ac202cc05d8445186a14b419886450cde174c28b4f4f89fe25427a6c0ed02213d2e244864e9e9330ac1464f4784e20b6c1474f4587ee00647a246fd827e14dc13b86fc9bef0bf46fb82f89e5b03ec79649b18c2226c26f3c44507ed14ae09f85371bce14aa7a2c151019e024270bc6530afe385a7a1c3690b3d258627c84fb12c10bde05782f6883f11142b041ed80ea01ec05280b3083d069e00e81a703da02f2797c07700423cf278bcb811596045c5a64eed821e0aea774c57d0c2217a237ec6fd02ca0be26ccc2f905f601e413e427f80ee01e417d427d84fa09fc01549c580ee366237ec151019e0622250c2dd0cdd11fe2f581e305f50dce2a084810dfa3ba409f852d088a0bdc2b0837308fe27142408541027e14b4774844506e61bf417b856108fe12821b9c3730fdf0d141fb44a18cfa19fc78b447f88fe141c25042f7816e05cc61a41398cc209dc17b82f908f204e409d87ee9bcf14dc7768f2f1bcd3d060d588429e7f19942c3864e83ab192432281d49e7b0bf417c824103e107560ea85ca9e7714cc2408f398096129a3e9c1ab11651f361ad87d30f9a1d9a41ec1ab10791f160258380892b0d743e2874d09290236067808c9e6f04342714e699cd2126a79ac2771c0a0c4c33082d908f20af2799c66105b20af2798c35d0b19380e38187651c053cbe29a83ef027e3bb4294864d05f209040f88087003a1ef2043c08702a13cb67348e6e9e571d44364812a9ddf198c1cd84d88f8b1d943e24eed8a6e3bba6f3ceed1bcd3ca613b831305f130be1ae8c2e9e4f19742e54f258cc6172a791c0b9064d3c8629f8375094d3c7e78f867d0cf6265a78fc9990d06266a78ecf1d0cfa19fc4c34f1d93321a244c54f1b93823c664e2867d1e2f19ec4dc49c5938226ec34189bc938319fc3448685138926de4db89138cfe1a244e049079226241c33e890a922719fc34489129e2b03640334f138032070a235c46b01793c4629d8d409e1f1264786c74f0ecd3c2e06e847692d7184c30d896a935f184c30d89ae9e13184c30d898e9e0700ac13f8e378916193a1c2c57b070a1f4a4a0c0cb19a924f671b8aca870b0e142f5493b8c2226422d3c38b0b4d1a3649d868b0d1a3c0a49dc93d0cfe19f449d493d92821a2449e4c3186b630c24e1c5cb0ba20e82380c4690a2a15da0dcc3770372167a142c7010509237e46f89c29e0f058405e4f05935a19f44d54f0393761a0449d49b7936e19f44d94f01833a08fc0fb4eff879e172c2eb4efd832e070a77dc67b131530e60648c389b5f012c6d74c6982ae31a264ac157192930960618c248edf19c43b74e4581aa01aa709c0cb1c2539060298e449b8310ac7204da181923702610c15d18410c4611683108f1f10b43c7469b81921a6a3c6c0c70f191a6606d8da0807300e434c4ef982b204d23f9c2d10fe5390e0198e429a9f03146a7494381be250a71ec23b1c79393e0b38e4e83cf08b40f34789885e1e222aac15f0aa91e0e11787828f0301543c04ee58a6e3b92774c5331dd13b760cf8edc9d8b109c7624ebf84723afa77bc23d18093bce0b1810e9c6703a471945c7848e171a6ebc5371bad1dde06087769bb718046ed4dd38b5e374a5fec23f17f93bb67768ef301213bd61fb8481068a129a779c017003207c405d83f69de316945b44ee5827e14aa3d9cee50f653bbe09f85290c9a0bf2776c0ab015a07c401483f69dd7112426087869dd304fc7644ee7832a0762772c67d0f753b8e13b82bc9cdf03ec73747638cea1284322866e8b1f1d8c2c74ee18472077a76fc025002a070a76ec2a103b93b6e0ca81dc9db3031c5b44ed78c9a) (q (ReplayFast.packedGroup 6 0x156e06480c714a107360c781cc892f3d044624493841e06fa0bec17d0caa20fa0bec6530caa1f4a093c4e5092613f43f58501024a049c24b86710aee318c65280d500d62064412817d1046156c2848183017618ac700821e8c57194c32a86570c5620b607a885482fb03540358c630ca2195c0bf817d05c627ac1f083d3105329741af8a5a904b1954458481981aa01ac414882c8aef124c27e8501024a049c32886550cae274c171857702fe3bea2bbc4e5092613f428185010ce618ec32a86570c7e208c40c84d9104a03d447e857711f120963398655104a15dc40f48198cae195440c855711f9206632a80f50cf620aa249c125024e194432a88190926242445c482d87b232940228a189053318c65289e707c20f4c50f835f1435124e328865502fa124c45c4819903220a20bec6510cae05fc1718a5913a605f46034577879e15da3f5c6551f2e1faa2c6cc5d0b191426339850901792066328865709fa03ec07b88189047195432b882d09fa208c07a88fa9f4b194478d49818cfa260275bc72b031e089475b4fa38466089452a4fa1831e3e7e11281ca9f3b102c1c14e83818a3ad41fe8e82905b194432b882c920b065c203482d920a194432a897f01fa20b2484c6510cae13e407d89088ab718ec31f816702c61372284c55b0a1120a632886550cae240407a88289f3720a407d8818892f19cc32a8657092d3e66086802503c13e5e31d863f00b2017426f4f9581fa202224bc9c5092d028e06580a29e4b3c941cd85de9f2718142c185fa9b2f19546cb42af8b963e34157864e9f23091462581d9033e0a327c7c4c1182d3e361228ba09f170c041754f8984e60a326ecc44d1bb13e1e22684451b753e1632a85330ced3e0e33a821a97cf0cf41f48be706c13e06185826d05d53dfe2268cd09efb15042534f79852e3de27bdc079048632627bcc231039d3bc621b8ef09eef03040304f75848607da7b9c43d074d3dc600c80669edf2bcc5748af5086e063c19d83af1c313db60b883f70aae009c08a48d3875e0cec0c984371c31217e469885f0356212a3fec7fd01793dae0ef81db0556310a7b4c02306fd20ce33d868310653d9e0d181ee9ecb067468d4f63834630ca65fccbf049d2f165e286769ec30cfc217838e9ebf02a405c84728fdf10ec3f74f5b802a3d6a7aec17102252c7621684371639028e11480a28dd706440fd86ea9eb7009c1bf43df80e2088c0fd8c5081b303641ef4f59833a08fc0ec416981d205a27abc44306960ea27aacf17037d3d4e0058f51801e1e427a7c3451bcd397e3008e5e9e9710e431143f387e6372279fc16f02253cd607e879c8f73031c3dc80609e5f109c22f4f198c9a191c26e4bcf8cae2f3a717c6031a811c2e1378f5485a70a5c717870b05a515362a686b69e2f0b546204b0f85aa3612203c04b161d034e20380d29db3089476c4f0582c2050a684c0cb1a1131960b28c648d6b013c35a4ee58b7635fa76ac4351c593b2621484b11c59344606c805702e63442763c079047e02f275ac42f067e0e3269fc15d1a7d33362fa8ccc9cbf16042fd4e578a663b22726c0c700c138de21b818f1c31384e2fa83f68d271a4c03047018a761c0269ac2291c250c460ab83108373182c0dc4039818600e24a1c3cf12852e9e2988ba6827b14dc09e419b840a066a20ec22b1a69106e20e8675083538be14b8ece990316947268c81039d38662d28c551b21380612d8259017937de13a828e9933037464c4dd9847a38e26ebc6d91e2d36d610f821d04b207da63dc5fb17fa172a3f3c6450c8e03ca3e3c7e7059a1f1a0b6c53702d917162e2864e82db1dcc2968db502da02f24abc37912ad2a9e2448352911b199c7a547f3911a1fcc55349b7837626da5e7c26f1c31080e0f28202974f155c6fd4ba586d6120c2534b158cc638da589c07700f20bf2587c07b18f51f863f08bcf162a07fc5d347e18fc207ec1008b128fc32c3c0fe8ba48c7309e43f0413d827a18e23f0c4870fc1353e022806482d305a4087403b8076353a61ac67b18693486138828e99873ca41988ed505bd1b6636c812302322aaa63dc345005530d61678860985709040fb4b8d8bc607a215ec2c1057a05bc0874aa7859e214220fc41f0a5918ce1248632826f04dc0b180f2938331ec15d49b792c20a3a4d7c66504f2193a432c34312c10c1e1838cc310c92676160898981da193a4b0c27304ea00aa4abc36b0f5109e613c8956899313244acc4bf0c9d255e13d802a90f310fc2384307860e0c2c43c4955848e076a4a6c4fd0a0225324a8c9611e9e26223d4c7a9052209cc01547b58f6a199c32682bc928f0b34430488d8fe62232489c661121709ec15e48f782ce15823b9c5370a4d1d2e07584de8dff19b45ee4639891e14a22f5c63909f617aa31cc98109e6254a2f5c4ed12b116162c284fb09da255a2f3c9550b4f19f44ac458592fe13cc4a8457b97222a9c1da8b8c8ab3137c6bc84d8894319a42ef43ef888a15da18ec0ab01520c9a18dc343074905de2bd85e6803b00740bb81a702fe069c13b82710c8e19346ec856d0941021e30885a6803b00740d3817f010d00760d3801d0b0a05fc343401d803a05de343813982fe069a00ec1a702fe05dc09c831b063a3cbc0d3813f1e7a05f400e80bd07de15647724177834e04fc0bb8df68b0b) (ReplayFast.packedGroup 6 0x55402886350196250427f8460971707443618b8a928318d44a04fcb95fe02ac216843708722be457a8afd0736155c6054fc980ce2a127e3cae31f8b0acc578498981d626227e1c1910456072a630cc6100c13f066ab8afe9f7f04345714fbd895612dc62a4ec982ba05647644fbb95c604745774fb989a62bf27dbc3cf15f13ed60b985f511f53ece2f081f69f63168431840d780ae035c05e4faf876a0edc57c856b15f53eb6038822d0e4d3eae63081ce99f308941158aed19f22baa7d4ce2b1c3710a4213842d15ea2bdc57f85b31ead0d1e1a38e1a9f3b04a47ce4fa7865a056c57782a915c53e7665b8afa9f3305c40874f658442088c112822915d62ba47b28afe9df7063c11280cb089a111c57e8af700e610a402a85671f3a1cac6418c590e4e07240ae8159052a3b265718db715c938462b3805515da032c01980610d3a1c8c6368ec915d208940c78cd503922bfc14a844d088e2bf457b8e471d6a05740ac84ab15c638445724ec98ace2bb4065803300c21a943a386a30df61a7439184251d9216847b78aff089a111c57e8af700e63ad425584b715c63e640b482b315ca2bc40ab8efa9edf2bb406582290c6a396c12881fb15d53b2621280cb19ae2bdc2238aff0c6a102620484629b8303547158a850ace00cc79e4d0f81b635aa62ac11515c52ac621a8c5515f906b60318ae9044a035402a8e71180e2bec579833b02422bbc6528c1300d62b9c01683e1031e2be421480cb1d92039c392872b15ca321c34a8c5903920a5414e8af1035a0cc47058aea80c70bb40318afe85db183c5588ae31a1e0bb45764d8b85ca0ca2687cdb11ce22bec6138ae71a1e08e4602812115dd343e1c38f6e85db03541ec80d5180e2bcc7cb843700ae00640218ae705da2ba4738806b15f60eac1f08e2d15f21c9464186350196321c3a1845f08c60fe44da856515fa059c2228de71d8e178470a8aea85db0bb42d2872b18b237ca558c0d51562362c57c4ab195fe03546038af30676343c0b18f97086e27942b3838d0e521cac38f8c591f4e2bb475d8c271826311c57d8ae700260a543338ab1017632ac1998af1046a3aac57482b11ba6193c2668afd02be19e46e04ab180ae33b467a8ae915622baa7d3caff086e3e5c06a8c0715e60cec2b3838d19061d0c22881631ce218d40658d0915f6118c4da85630aca061457e85250a4205427ceceb51f2f12ac7cb8ae31a1f058c6874f978956035425884b715f62bf40c583e30ada349428b85411bd53d0600a80649e7b03240304045808a304a2b3c3b507660eb45428afb03162bca2a4c1fb04a110261da84370efa335c1c9856715ee15242048afc9d4701c47514f2f9c162b92608cd5d18222be26aeccd5194a2a12688c5a5086e320c370838f1a03003c6c84cd5819608cc645c3b51de11fbe20187ee98ab10bc2148af715f201ec6884c3388062bca58ec22500a61e4435c8c4f031a064c3ab81f915d618747048c330bc20bbc79e47d782be055c57e852515c91de600080090fad1cce1e58066881310a420487790e66320c39f838f1a120ce4007833b07f22c74579440982a608a431a84290c3a1784204838f19061d0c68483f91bce14940138ae502ae05545788ae305660432204c9e506720cec6f38af30a6a102258ec2290c6a10a46f385250a4617845728daf02ae05545738af115c62c7457485a50c3a35740e54b1d8c6a032c1598c8b1eb22baa2b3c33f15ee0cec579800500160ce41148635019610a402a86bb0d7233543a3871b0de20fe423185670c3a16842d28ae9163a2bf42918daf15ce385472d8aea963b032c31a84630452159457d818b0d6a2a122b3c3f9067e2bdc19c85e11bce159c57e45f3849217cc319431d82a61bdc074811315ca055c5788331063a0b82558cab1075636c457983d307c22bd458e85a5067631543c18295188d30ee11a842d07420e8c25584d3098e168457e8afb0cf2057c3108dc10e3e1dea176c5a5067610dc1ca41ad832207ec0d68cb318760bb25b1cd0109c516ae2d885aa960b173c3048e9895bf0f24760495192a22b5c1da8bf492a30eb41d88ade929b2544281894c89a3131425e864e8997132c2688c4296032c040ff81fb16092c0658081fd16c52d5626b864e936b26d45aa83ff15f126d620083fb15ed26564da84f913293bee11386b49bf3275c62e89da9bdb194c32b8195038533f6328865719f9377e328865705c61fcc4f54cfd85c61fcc52c4c5d8092194c32a8c5c984b0fec61285e319531d0439a83e898bb0d147ce4c2587f63cba5eac6510cae0b8c3f989fa904b049c277c65109de209427588cc89df194432a84e709de22e2598cca908bd2c4e72d8e5904392af6328865705c61fcc4e9481b81f603dc40d45f38c9617cc761485181de050a41ec851107a2222558c0d700d52abe2a089c4951714e473047c18a72143c6ef42d1859e0b443e04021802600840e14a898a1e25ba543c1ff03fa2cc23cdc6050f35279e3058bfe921301ec03c8bd491fb00bc61247eb8fd623f454381fb151523f60fe81ff156123ee2b088b18a6214b2411c07900ee37b240cc78119fa3be23f5ca89155e080455e47d38a2637e23b7c07900f63552047c0d1011d124e329865709251ac606a86b08c57194c32885de8aef19040108079002601d4589876f186d)))) (q (q (ReplayFast.packedGroup 6 0x2ba4118822515e22bb40088e3c813727942d54099891e3ed2008cae9044a2bb41188af1044231941198aff088e2bdc2258af5067e113457e801b19f22be41158aeb044a2bb41188af10142026c04c80e1004e005400f82e504fa0bcc5728ef90d9e1b5439e83ed1d8a17845798ed115ce063c00880331b622a1267cc23315fe077c2208cf89b17362c77c45f1888e17c47254c4382be0c741538af09363159421587590a9e202e0ae815902be2b8c5728af10252202c57744d783be043a265c04f00ba1594272842b1f96077c4f2875d0e7e38ec718807b0696110c4d884ab0752132c08985ad002a123c4d744cb809e15947e581df136212bc0d0c10f15c5067e7ea89e509962bf40cf81a109a22bec0ce8029002e36b41d183d3150a121c62184d71c6132a6216845115ee26d471d85e3067a32a26d6caff15d602b4221839915ee17fc2f18fc90aca0efc6d6895c9fab00a41d48f57074a2bdc2248afd084a0eac1e883d307922bec5428af31c4e159401a8c389fa70f3c6a54fcf885a08d43934e4195e2057c57e80db1f9d316e029819300e23f2c14b8c5b18a62b943708e411f5a2bf40ad8ae301d23e727e7caf102b62b8c0ab8ae501d2077c19a810f0aae06226cfc2371b3d18862d0862081af01ec22280d715fe2bd421483ab1f96077c02b80db150a33b457485a504662da2602c33515dd035e22281df047a035c5428c05035a3eea71dcfcb08a22bdc4da842708b9234e3078ae90b42015c542812915de301471d823703f23e4c575877511a6178c57987ef15ed3bde77b815f1ad22bc277bc3b51f9610dc02a822f00e21d7434e8fcf1fa616945748e591ded3f4e038822f086e3f2c1da86969f9f3f2c1da85a10d2d3e5e11c8261088a325457b8cd70e4a1cd47cb8fcd8f122baa7cbc44515ee335c39686a5076a3f2c1028ef79b3a2b9a697caeb031a2e361178b8c992b3f2c0ef85a100ae2a141da8c9515d208e472c8e5b0fc6076c1308ae715d61134222818d03f200cc57f8af7045e178c0f48d2f0dd9325602b8a850b4210a47e5805503be169457f844d047a18b46ab85e115e231d467a80bd15d601dc0c98c9515c931d602c8ae3023a1c6e77b8aee8c43169472d8ae883bf077c542862107563f320efc6211f2e2be463a8af501720eec5798d7f0b66077c57f46219f2e2be4310842b02ce2bf2310cf9715f23f2c310871b15d2054c02b816102ca2a145728af100de08c46794fcb819238b2310c5a118ea2bd43108a8507a631d457a80b901523dc41d146218b4231d457a815301723f2c31083a31bea0d0c57b8af300e600d435a4fcb8e362ba41188fca8c433f3c3104fd19afe2bca7e7cc7507a22bd263acfcf18e9358e1d68d629f9f3e5c57c84290e362ba402b816102ce05945428ae515fa2bc406484b70f093e5e7cb8a8507c23f36054806a9f9705945784f97817202a46b586209b3f08146cf4ebf834607da752c0c71c5b015c542471b80ae1c6a6afc5bb03b51c6e38d8aff03be2a1238dc71b032a0674575819f02c2059457282ff15e20ba46af883b95d62b9c576821703f620ea63ac16315c51c6e05b8d1a83bf077c310c1631c61077e75f804f016e058c0b0816702ca2b8c5728afd15e204740ef8aef15d238b475282350cf201bc0a980b90d761e1438d84ab096e188457a85a118e93afe21c8eab15fa05c47184eab886e10e4216843315ea2bf457c8af7079a3e3a0efc11d15de03fc7188051016e077c752c0c701922bb47528af883bf0594578823502ce2bf433c843902c22b940378153016e1adc35d87170e3638b431085a103be396c14a831115d538b605c80a9016e3014576863515f235ae1ee8cc89abf02e405480b70b6a35d43168e5b1abd311e0058aeb072a168472d4c139eb201c45754ab1840a09823dac29503b10bb606486b482df112c1d4411582de04520d6c0db1a31018e213833d07d1015e06a8fcb15ea0bb45588aff00c62bb477b823d1aea2bbc738826315f606b402b8c4702422b8a02bc0570576058c6098013002a37643da810e835b16d475f8b13187e18242eb40639ce22bec031843508522bf457c83e11819018e06a8c0715e6018c5748f651f2e38b40d6872b15c631647554ab185da2bfc1248ab11f2e3f3457480d51ce2301c57d8af31c5a1cac62c8d6b15da08940d68ae31d57311c14a8eaa9ad709246b54fcd9826005c12281db0b7616d457a82ed15fd3f2e1e98e449d573aac6528ae69cfb16840718af9047e2bac11c8aed048e2bfc0288221017602ac72a8fad0eae320c61d86230bc62bdc2dd8af507260e541d5833b186611ca61dc0bb016e19e457e856f0ac1038e11f8aeb00e208e4576824715fe014411080cb085a18d435d86b30e361b3430e86210bc619e457b8afd0a4a2b94071870985d204d21cdcaff0c6a10b406585a1044202ec255839b18762b8c028815b03a22ba411f8aeb1caa1d5c30e86210bc619e457b8afd09821c220e8c15b00a20a746f3872718ee1b8400681d09bcf001c0048e7c98770e7461d4b8b80e2064c7364709873a3f2c57f84ab0b4201c411080ab09a6155c2928ae315ca01440aa8b8b15da3f3443c8de715f2178431a80cb0e113f362d0852515ca2e2c5768afb00e2088405583f91f9a302c57c4b8b844208e411d8ae915e2064c14e8b8a9f9b) (q (ReplayFast.packedGroup 6 0xea408481dc85f303840748ae5012e1554574824515e208fc57582e901423a9403780110be22a14027843705f21ada2f8c097015635da2aacea50142025c05d80e915ca01bc013855515fa10e42f88a850dde2bd438f85a107a60e8a38fc6ef15ea3a940558eb918fe2b9a377cea50b4a3ae46088ae68be3028402980e915ca01bc008872719061ae462c81df0be22bd42d28d91183e003c14a83950956044a2f8c0a101d22b940378011012e02ec07680eb004e27942e283ab0f25171667986b50b4200d47e84555804e1554216843715f21bbc57a45559d4a38b4050805301d22b9403780110e4e025c05d802703be155457a85a51a22307c1db82951a722bea2aac4d307520e842d08551875633ca050c097017602ac0748ae501da03ac00880270036007c04a815902ae2bf45788c1500ae38f41228aff150a2bb457480a115ea3bc466a83ab07623ebc57c8af310f2100c6e440a193ca028204bc0e915ca03b4075802713ca15442f88af5012e056457e80a189a630741d44097803e006c0ef8551017a38ac2aa8aff035a2bb431a842d017e025c57880a115d203a4572806f0b8a2c72377c4d31fa517162f88af50b8a2bdc2a880e915ca01bc0758011004e16847ab83a3098e30a41d58d7f079e0f4c57d8afd15e62be42658a848be3155457f801f0036077c2a880bd01422ba400880bf00ae38ac2b38ef1150917162aa8aff0866007c00d81df0aa202f405f809715e20284574805301d22b9403780eb002203842f88af50b8a0424614832915fa0b940ac8c6b1df117162f88af50aaa2bfc21983e5003e006c0ef8551017a02fc04b8af101422ba40748ae501da00440708027075216842e288fb15f917c62aa8aff01422ba42d2801f0036077c2a880bd017e02845748011085e015c715856716d22a122e2c05300de056460f86b7052a1b446c5455581d603b42a889e50b5618c22a8c0e901da154457a8449088614ba2a8c5f115f2028457485550aa22bac212809715e2014c0748ae500de004407081df0b8a2bfc2268afd02b21adc35c86d118b23be462982e519b917160c9842501d22b9400880151b2216943738ea30e5a05642e28afd067e111457b45f18aaa15445758425015a025c57880a115d203a45728011003e10f464f843f15ea2bfc57e85a502b23a8a2aac0e901da3f2c57c843f087614ba2a8c42501422ba40748ae5002215440ac8afd089a112421f805715fe2bd457c8a850b4a159c5b44551884a0284574805301d22b940378011002a1adc35c87270d761b4462c8c830e7a154457f8555088610ec57a8af90b4a34042e2c425015a0e3c3be85c48aab03a4572806f002210940508ae900a61adc36886bb0e7a154457f8727190602b40708015004a2bdc2aa81f705ca3be457e8449087e2bd457c85a5067e335c1c785c5950a0eac033455595ee1094037801100a61aec39e85e11bb61094013801507da0fac19f833d07f22bd457983c906fd154621280e1004a112c226844715ea2bf457b8ef9067e346a04bc0a115d2014c0748ae500de03ac00880e1004a0c040ab809708ca155436885c5084a112c22684470d762bd457e8af70e7a3be419f82e90aa20fb22e2c09701da03ac4f285ab0c62025a0b7c16f0be22d522e0c4d302dd155604b846501d22b940ab80a115d2014c03780ed01d6004401389e50d6e170457e85550852109c57a8af709a6366c7ab4555804e03ac076809701d22b940ab806f00220284574805308ca1adc21286e3060200942aa8af5085e2bdc31885a118e62bac2fa82b88aab27942aa45c193ca10ac21a8af50aab366c7db8bd688cb006c00f81df017e3f2c05e844115f1025e0748ae502ae0c040508ae901d60044070801b003e00940ef8aff08ca02fc7e580bd15f210f421f843b15ea2bf457b85a50cf2025c3bd87391e961e242a8c5e105722baa04bcfcb15f210fc57e80970da21c7c0988551028a158c611446595fe03a4572815701422ba4029806f002211942df86b70e4e1c7c64185c10956155457a85a51ea20e522aac4ab09a6155457e45c181d22b94037801102ae028457480530b7e1aec39e86b90eae316401385c115fa17142d28af51eae0e947e98af707922be47628af28b8b19e418080a115d203ac0748011004a077c7a585e105722bac54a8295022517062df80271b022bd47ae80a115d216940748ae500de00440ab8295183d16fe07580e9087210dc2198afd15ea2bdc6148f5688cb077c23286630cca044a232c5a115fe03a457281570602028457480ed01d6004401289e50c9e160c15c8aeb03260ba42df81eb0bc62bdc75180eb01d2009c00d801f03be109421c842d086e0fdc57e8af915ea11946148d4a8b7f038437782f98da204d215cc2f903ed02860748ae500de03b4075801113ca16fc14a82b905660aa43278af115de055c2e08af500aa33e4050858315fe1714780843715d60ba46d686b90e3234ac195832d19562bb26d6cf0115d6006c00f81df017e3f2c05e8af908762bdc2f1887e8b8316fc07580ed13ca0ae432780250b82076a2e4c5c10b92193a68dc3ed05ca3eca67cc02503b516fe01281d880230044110802503b200442df8aff046a2bc415982a515c62bbc632c11d1c59171613d80e905660be22dfc0110442009468d40a18b7e1712008c01b003e) (ReplayFast.packedGroup 6 0x2bd400d801f03be094c576812f15e23a940718aff00a62b8c0aa806f03ce2bd400880e118ee12dc17ccd5715f904be04d8ea501c62bfc0298ae302aa01bc0f38af500a2004401282f90d66171c097873515d60b940fb85e10bea2bdc19f83ec85f3079c57a801b003e077c129c425085238ac05e409b81c62bfc0508ae900a62b8c0aa801101c209241218af115d60ba404d813481c70284574805315c605540f38af50022169421b80e305f22bb47528253053a1adc57842f981c6079c57a80a115d2014c571815501c208dc11d8aeb15e20ba414e82f90f05038e0f38af501422ba42d2805315c6038400d801f03be038c2a880bf1f963a9406b80bd15f22bb414e829b087e10ec5788aef15fa2bdc1978d31103115460f38af5086e028457485a500a62b8c0aa806f00a2004435c86bb18b21cb41298d91001e04141ca430d99ae2bda129c1e715ea10dc0298ae302aa004403780a115d2169460f40e383ce2bd421b80a115d216940298ae302aa01bc0088295183e035e0f38af500a62b8c070801b003e077c05f8fcb017a2be421f843b15fa308457b40a1804a035c0508ea518ce2bb2050c0d701c60094129823f048a2bac57880a10b8d094e06b8cf881c7079c57a801b003e077c21b842915fe2be41238c9881af009406b824503b20a94577805318ca2b8a06bc053025a1f9c01280d71f963a9457c8aed194608e46c1827b1961035e2d08af10b5e16d42a881e715ea2bfc21b8053025a1f9c571815500de014400880e1004e005400d801f004a077c4f286b90d7631dc38c872d095612dc2588afd15f6038c1298aed1a26328c75d8af904f626bc15f8a8517f219b466b851b01ae2bda129c05315c6168457885b515fe154402881e715ea10dc0aa801100de1ae438c80e118ee12ac07184b115f612dc57e8757004a171c575812f05ca07bc78081f90c0a17847c3862303ce2bd421b805315c6055403780510022077c18282530c6a15842b58af8825f079c57a805315c601bc0aa80e1002231dc2588afb096e2bf402886b90e321acc366830d0b8604ba2e3c1e715ea014c571806f02aa03840088c7709622bec25b8afd00a21ae438c86b30d9a35b469585c3828a0cac69140e382aa08fc0718aeb15f230ec188455183ce2bd457f843700a62b8c0aa806f00a20044070829502122bb47528f590d662bac3668708886310f457c41e78862014c571810100a62b8c21885f115d20a6c577829d15e2171c0f385a1052a00440ef86b70aa22bb42dec32f064d15460298ae308620a6c577829d15e20cc40f386c30b7a170c22580111d4a171c2d085c9150a3a8c575805315c610c414e8af10d6e0a5401380150036007c01281df13ca0c7c7058f0315ca0e8403785508d87004475285c703ce16847518aeb00a62b8c218829d15e21adc14a8aff0d9e2c74361806f06563cba367c1e70b6e16b457f8431052a009c00a801b003e00940ef89e50c6a2be47e98f0306511b0e7528b1d04aa002456e86f88d6f08ec1208aed15d63a9475145f18b76079a2e4c3d31e81171e716842503ce10c414a805315c6009c00a801b003e00940ef89e51c6204747558aef15fe171c2e185bd15d20a745788249066202f418f8f031f51155621685b315fd0bfe5788e1d15d50b860298ae30036007c0ef8d6701be2bc4676829d15d1079e01382e10746079c1e98a8483cf009c17081e707450b86218829500a62b8c0138025017602b40f08ae9053a0a6c5788aef05fe0b841d2443180a62b8c00880e1004e10c42128449088610f457e8af715f205740398fcb18ee12ac2578afb0aaa0f441d245558862112457e805315c610940ae843d15f23f2c008844315ee01cc02886b918b216842dd81cf15d110c600a84310aaa2be42e48f15150917262aa8af9086217247158cc88b93014c7184555804e10c41d085c915fa015c2aa8a848b933f2c0138431074616841d0848b0956014c571801101c227940ae842b18ee01bc6f38ae515d203bc2e441e780a6079a2dfc5bf00c1170672685bf800607222aac05309ab1304718443180a60bfe02b8a8503cf0f44718416f8d862a52084c239004a1ed2050c29503b9026e36786e10326025e14e81c880a70044070802713ca03a407580ed15ca01bc04b80a102122bfc11e82490486091c5768af115d62ba475282e900a6026c0f38af50b822bf40b78af71df210c463541e7812e042457f824715d215541218aeb18a60a540ef8113012e042457f824715d2090c57581930022005411e8aed00a603a4572824915e20ba475280eb05fe028403780ed01c200944f2883b026a1b4c36886f10d6e079c21a81f915fa070426a8d508aab025c0848aff01d22b941248af104862bac17480a101c20be617c86de8137042457f80ed01d6026a084c0a1012e03a4572806f01da03ac00889e502122bb411d823704722bc45758ae90aaa1b7c2df85a1152a0a5c57785f1183a2bd22f8cae900a6077c21b86b31f962be419a88d3191e2bea2dfc5550dbe025c0848aed04722ba411b8aeb032616fc6c88af48b7f025c0848aed04722ba402980a101d22b9403780110aaa16fc3598fcb15f202ec0138b1e8aab03a4572809702122bb411d8af1046e2bac17480a101c20be636681348213025c05d80ed01d6009c01289e50aaa2ba417c8af50b92))) (q (q (ReplayFast.packedGroup 6 0x11046b541e780ae2a1406e84410016077c4f284e503ce0184718802d006a00cc37b810f15e62b9c15682a307aa16747548d5883cf0ef41db8af315ea16cc6bf41e18016077c6368c7318a6168414a86f715c60a745788249066218b42f0841c83b3015c54280dd0882077c03c82431ef6346471883dd1ce503c657780f107c20f74542813b82522bea097c1df00b616d47638e530c5a2bac57385e11c2903c62288e2b01e22bbc57d810980ae04a4542410786862b7a078c4411991038e12385b50fc5035e22089e501be08f406b84730132037c74f40d79b462a141ee8afb02521c6a04cc4730a7611da029c2950566360c578832b1979006e00581df1ac1004638e8fcd067e10cc3918621071d002e0f38af501322b940058435085e05bc57e400b8036007c0ef800b15fa041c0848aff089a02f471581e715ea03c45748567003e006c0848aff00162bf46ec8aed00ae2a1476c85a100a62b8c008805101c6041c06b812f1a8a056c6ab8af08213041c0058afd02122bb4071805315c603c457480d70022079c57a85a503a2343c578410983ce2bd40788ae900162bf4083801b003e015c6df8a8519aa2be2083c0e301e22ba40058afd01322b940298ae3002203842928af700e6041c0848aff04922bc40ad8cde8213041c04c8ae500162bf42928af701c603c457481e715ea014c57180110b4a07447288af10bc6090457541078176038c0058afd00a62b8c07080951f963a9457c8aed05c208f411b810715fe2bac35f87350211038e0788ae900162bf40f38af501c63f2c75280d715f22bb405d82e1047a08dc57f8aeb0b4a2a5474b810881c7079c57a805315c612c457d84ab01e22ba40058afd0036007c09d815b15e2015c2b680e3150a2bfc0ec8dbf15f233545768e3906662f1a0ecc0bb1c9d04ee0ec80f115d204ec14a825315e2079c57a800b15fa07840788ae901322b940298ae300a200440128ea30f222bac0c782f31c12382c573893f03f20cac6288aec83c316842d28fc08277002c57e813b03c22bfc097844d1f6207da129c1e715ea014c57184b115f603c4574805100220a7409d81e115fe04bc39386a10dc207dc1c58ecf0b7e09f457341f7802203c460f8ae883c303c457481e715ea00442d28c1f03b3002c57e8099039e2b9209dc00b15fa0264572813b039f01cc0b7c52515ed04ee0788ae900a62b8c02880110e4e1b8409d8aff0486314c575413b83ce2bd400885a5039d03c60058afd00a62b8c028801101e208fc1228239048e2bac5788aed15fe01c40ad8ea50d761cf4084c09915ca079c57a85250f122bda078c09915ca03c401380150036007c01289e503b2076c2d789ae81c7113472740d78036007c0ef80bf1f9602f421f8af8801700940718ae9021209143da80e315d20424122805315c605740f38af5096e026457280f101de0044070802513ca34fc362872d01ae31dc038807300162bac57b839505e6168478081e10bee0ad432740d7804a035a084c0e315d20094578810902763a94576823901af035c2d081da82772bc409d81e715ea03840298ae3021234fc362872d0d82038c574815d096e026457280ef00a200440128c771f5a002c5758395047e168409781e115fe378433c87f08277079c57a80e100a62b8c0848d3f0d8a1cb436080e315d2057425b8051002204ec63b8fad188d04ee04c8ae501e227947528aed04723dac2d080d68213038c574810915da3a9414a805315c605740f38af5096e151404c8ae501e200940ee81d91d5e39f2071c05315c6038c14e81f715e1038e0718aed03ce2bd409d8aff0b4a05bc0298ae302ba12dc00880e101ae379c63b41f781c62bb40f38af502762bfc2d2816f00a62b8c0ef8295053616f4577416f83ce2bd40298ae301c208dc11d8aeb15e20a740b78d3e8277038c576805315c605740f38af5096e0264572801101c2077c11e8465025e31dc14a829d15e20ccc06d831f0276060a097c09915ca0094038807315d604bc57b40e381c638b20a0c5f51ee9026e2d2809a81c73a940298ae302ba079c57a84b701322b9400880250136169457f80e300e201cc5758af7048604be2fa814103ed038e0298ae30022057408e8aef03ce2bd425b80e118ee38c414a829d15e20cc46a6409b9b9a3d4c1ca4099803e038c576809b0036077c7528253017a079c57a8099014310a47154099825e2bc40718aed0136077c752805315c6055403780510022038435986cd01320a5419482e50269026603780a115d2014c571815501c62bb475280990b42004460f427d80d22a12097c0e315da0284574805315c60a7409740e381c62bfc00d801f03be08f42328ce304a7038c57f805315c6055403781e715ea01440088425088e113422086bb15ee2bf457c872d04a502660718aff00a62b8c0aa806f03ce2bd4028801115da3a9419786bb0e5a0264223844d08822bdc57e8af904a70cfc25b8567071902660298ae313ca077c09687e701c62bfc576809b04a60a540508ae9053a2bc404c8afd1d4a0554008806f00a20cbc35986cd01c2077c6c54099803e006c05e8027002a00945e185f3065209f4781809905f90cbe0298ae301422ba4129829d15e20a5404d80e315fe04b40f38af5004e005400d801f03be109421780bd15ee2f0c2fa832904fa3b0a129c09b03ce) (ReplayFast.packedGroup 6 0x97e57a80b501ae2bfc21b801b01ce0cfc071838f0e4a321c131825f046e07e4575819317190e6621b8e191c6e064c5738d9f15d5038e02b8a8507560edc23b857515f502d600d8af501ce077c57c80b515ee038c575807919ea33b4574839900b22b8c02b8a8508421a6c11882528843056c12940e395ea039c02b8a8515f202d457b8cd70e5631640718c7315d10c7618e8aee81c72bd40738057150a2be405a8af719ae1c9439a801b03be038c3c48afe878b329c57440b5816a2be2186c295053a315205ac01b03be01ec6768ae915ea015c54280b515fe08f463a80bc816b08cc1e24053846e2ac200dcaf50176014c13180e700362ba419580bb016a02cc0ef833506662bbc5788231052e3de437186e70e2e1cb41868aff078a2be46898afd0cf2057c18743c580ae2a147e58c8a861b015c54280d7088e0c3457c401b99ce19d458985b515fe339c0fc80e700362be41e282528037109405d80b50166077c689843b15fa006c57b43c5846a039c2128057150a3f2c1da8f9715fa19e40af87bb0d2d06be4f2867680a7039c57a8057150a27940298af9035e35d42238af719ae1cb435283a9006635c457341af884a2bd402b8a8501ce014c57c8fcb076a1a4474789e515fe364457481af15ee111457e8ef7178a2baa0d7c42515ea039c02b8a8500a62be41da8fcb1d1e1a4457f8d9115d20f947cb844e80a7039c21280bb016a02cc02b8a8503be035c689843b15fe098457e8af700a600d40198af315ce0f542ce82111a82177a029c1f900362ba40298ae71b3e2bac2f1877480a737cc54f81ae80370cfc6c18057150a006c1ca87250e52321c38b83c500a62b8c08e8c04878b328c7ac8d2e80a7170c02982b3046a2bc200dc4b7003506be19f81f91be6063c71b86df035e0eac643858b0bbe2e346a0820715d5006e00d8ae287530ed479e425386662bc20eccd1d15c5039e2188ae90b42039c6868aff0b4a2bd40ec8df504a62be44a183c5087a097c04c8db284a7039c1298399846e098a129c0e71a1a2bfc2188ae90b4a2bd42d081d91bea2bdc02b8a8515d608145798d7f0176098a102c5e308a210cc01a83bb136a2f9c2c585d883b30eac2188ae901ce343457f823303be01741e783d107922be457981d919ea08145758afd00e20e5a102c1df00ba33d45758057150a168410282531ead081657c81df1952158c0c441d98892110c57e8af700e60e5a073c43115d216840738d7504c22bfc05d823b046e16945758af51afe2bcc0ec85d9074637d46aa833915ee081457c89430132181c21042058866015c5428fcb077625a461241d995d62bc402b8a85079e2be42168c5b1809039e2188ae90b42015c542804f03be09642f28af91f9613840ec8af500ba0f245798035040a2bac038822b03260e5c57e8449017a01dc011807b15ca0ea457b84d3084e0cf40738ae2872f0f2457983d115f60eac02b8a851016132a102c3c900ba015c00581df040a33d4026839707323f5460c41d989c20eac2188ae904b2179457c8fcb03f2168402b8a850016077c2d28429192a2bfc57e85c915d639ac1028af715ce00cc030869d0e46076475a45c995fa3f2c02b8a85009e01c4115819306662bc40af86290d72178467544e188622ba412c85e515f207e42d08057150a17642c585c915ea16941da8aff0be22b9c10284e10c52111c6aa45f1831e00cc79e81af0db61a8a2e4c5a10bb2077c6fa85c9089217c42258afe8be32bf43078ddb06662bc433c8d0311c1172602e85c9017917962d081df01ae2bfc2d28af5087a1dfc1e785c980460e8a218c5a10472396472d8ee108622be46c18261043a18242ec85d707ba30fa218c5a11cb62bac0ef85c915fe08e43f1843115ea015c5428ef7192a2bf22e4cd75162618143144431847216f421841cd839a16fe0198c608b533ee457144d78016135a25acc831ac20e32259c429075a34b2173caf515d212cc57382e715fe335471644b3844a01547e58425015a002c0ef8d5d15fe111c2268af715fa01cc19f856709661ae43ae872718b21a74641838d1f7a12b414a8afb0b7e369454244b38016077c0ae8ae300ae006c5428eb50e561cb462c86a505c216fa173c24d0176077c77d8e1115090a1657f844715ee113457e8567067e01cc0c680551f96109400581df038e06540ce8ae715d6088c0fd85c70d721c9c14286f1190638541c6838f0bca3ef425a84b3096e16a457182e71f89171e76485c382ba057c7e345bd8b7a112c0cfc19f1abd16f606d81df0fc515560ef84490aaa08e406d87e28aab15542248aed0b7a094c1d445bd8aaa2bec1df8fcb00520ce41a1834b15e62bdc2138e5b12aa2bac57f8635184915561e88e0e8aa3394c5734465806602fc030441d81b62bb2197c4e5001638c40948c5715dd0bf6112800b03be1a8437085c11c620b8614a810c856b0d0c75284630c6a2b7c57f42ad844a3a9402785a10ef215543ae427d8d4a13947ab84ab13622bf4129c4d31c61079e57d82291d4a0edc0f38ef115d1079e76d82a91c6107861db83bd15ea0f14579412f8b02167a078c03304523a94778806115d21a7402d86e903be08a470a8ef115d63b1c57440d781ae2bb409780f083b312ac25b81a0825f07dc57d80dd1d4a11040ec81e715d61a7437481e115d2091c09741f781ba)) (q (ReplayFast.packedGroup 6 0xcfc57e8cb70c660bf42f0873707d905be0ae82f881c70044574819300e210a402b8a85076a006c1128ea5009e002c0ef87271a8a1b8425581c9020a068202dc01115d2064c038842900ae2a141da801b044a3a94027800b03be016c3938d450dc212ac18681c880b710a402b8a85076a006c0088ae9044a002c0ef815b15c6014c0e486e718da1a747268005021e12ac6c9405382b62b8c0088ae9052a0a5c18e40118036014c110824715fe004457c80e315ea016c2d081d880b7015c542801b1d4a014c110824715fe08fc575824515e2004457c80e315ea0ed40788ae700b601c40eb8edb15e600d402b8a85076a10b4752816e81c7016c0088af900a608fc575824715fe02ec02b8a851dca16ec5798df5040a2bda02dc053048e2bfc00d801115f208fc5758071048a2bc411080b11d4a015c54283ab01e22b9c02d80e315e9016e1d5842d1d4a015c54281d90b423b6c02d816f87521ad43518fa70df634d202dcedb032a016c02b8a85001600b401a802b15e60d941eb81c303ce3102071c057150a16ec1cb855515f90046029801b01c60eac11f8aeb00e20914578824715fe08847528057150a0f3c1ea8af515e610dc01a80610d6a1a740af815700222bf40b78ae4833f0f3c57a40f180e2013c01981fb0322018434e86a30dd21bec70a8cb3016a093c18186150eb9038e029823f15d6091c57f801b00ae2a144f280e315ea16ec6658d8d1bea0d3c57b85ff0bc603c476d888d1dba0ac47dd40f195d609340ed40e380a608fc5758071048a2bc41238aff0442006c7528057150a013c21b81d301c62bdc3f783450806178472f837f0fae012c35c8ae70de23852071c053047e2bac1238aff0bc6074c0cf80bb0036015c54281d715ce038c07841d7832a012c2ce8edb0bb61c2c0e141d380a6091c57f801b1d4a015c5428af3006a0ec40e98af700221a7403041d380ae2a1457983b1006a014c1238aff086e08fc5758071048a2bc4110801b1d4a015c54287d70d69067e029824715fe10dc11f824515e2088405d80b100b6006c7528057150a16842dc85af03ae074c0cf8af704c62bcc01a833b0762370a0cfcaff086e2bac038824d00ae2a141f285e30bfe21cc44c83b115e6067c0edcae7042e07ec423419f9d4a015c542804f00162794025859d068e067c0e181c104e22bbc0fc887f065a0c24628419f809616746a4834680a7016c0ef805315f231e457b81db033e2bd20edc05315f2016c0ef843d017a008c2dd83cf1b19067e0298af900b6006c02b8a8503be067c57e843f1d8e02f457580d715fe178c0ed83ab01e22b9c72989090f5d076e21f8057150a11dc7d787a6833f014c57c801b00ae2a1400581df03b60eac1db80d715f62bfc0cf8229067e10bc0398ea500ae2a14027800b03be1c9c35c8c830e3208bc3c0839515c63ef415482b3052a2bbc578832d197908be1148ea500e6015c542804f0d761cf46e586f503be08ae1148575191e0cac12a861108de0fe41f441db885e01cc0298af900363a9402b8a8501ae2bfc11485c70d2e1ad42d080330aa1067e2e1815d1f7d014e00d805315ea067c2d085b515fe08a40ecc63503b23a9402b8a85075200b4002803500661df45798ae70e5616740ca86fb038207e412841d98c6a10a402b8a85076a3a9434e86a50e461d1c204419f80a62bd400d824d00ae2a140ef8e5315ce00cc1d486a30df63dbc0ed82850fc502d6111854880a716ec0cf85bb03be112c3f1401b95da006c05a8af900a62ba411c85bb0b7906be57880e7853a3efa029c0b515f23f2c576801b00ba039c0ef81af15de076467a8053084a1124221844b15ce2bf457b8aff031e01cc6f9823318b208ec3c841d9835e2bbc05a8af91f962bb400d805d01ce015c542804f03be2bac038822b18e61b8462c81d9045e02f421284490d722bf411dcc4316ea2b8a117caeb00f61eb41178af683b32bac0388fcb00ae2a14027823d04762bfc5788e411f9d06be05a8af915da006c02e80e700ae2a140ef81af15ce014c5758c730dbe321c0ec825315ee01ec05e823d04762bfc578842d18b5094e0d78ae700a62bac57680e718e61b7c64381d9016a2be400d805d00ae2a140ef83e5084e316c578823b017a1eb4117c5ad0b6617fc57f85e30f5d07660c980b515f22bb400d8057150a02ec21284430896316c57b8aff15e22e341998cb880a7014c57641af816a2be4576801b00ba039c0ef81af0d3a31b47e18df315d62bfc2258cf4835f015c54280330016077c79e83bf023a076457d40b595da077c00d843d035e02d457441af847216ec3f140b5803610f41e789e504be035c57f81df00ba33d4575822f0132250c1fc80e70326098411d81af15e210142088af715e610cc2f1833d07d21cdc39d86e10de21d5c54a81eb0616188a00dc0e713ca2bd400d80b501ae2bfc1298ae9073211cc04c825f078a09841fc843700ae2a1411b8aeb035e10142088af715e6178c1d883e919ee0e3a1e2c33f06762bdc1318af287330f54579833b07560e6212fc4730132303a129c25f016a035c57f801b03be016c11c87e30ffa33b467a89091c0a01dc03d8aeb15ca2bdc2f187df05d2094a12fc3c5016a006c57a8057150a097c57b826315e60ec457a801b016a097c57b826315e60cec06b839915fd098e1ea840308e5) (ReplayFast.packedGroup 6 0x374008400f95da014c574822509ae12ac02c869d0e4631b400d805b03a6072c007839080b7135c25580590d3a1c8c00d8aed00a62ba41128c6d0016077c57c8429071a003c17081c88037016434e805315d2135c2558057150a0ed41db8af915f6074c261801b15f9016600581df021a015c5428aed00a62ba426b84ab002202fc05380a50016279414a866700b22bf426684c315f60edc232806115ce00d40718199068e2bca02cc22500ae2a1400884351c56159c1d485c1000a364c373405395da135c2558011017e015c542804f0016077c08682b305522bc4577822700a62bd402c869d1f3a2bf421a85c31c56159c6a28001075101660298af515da077c005810d0562135c33384ab13ca01642d085af0036193c2668afc80b31c4c02b8a8503be002c08682a915de0acc578832d044e0a5400880bf0156013c7298ae702122bec65b8afd086a170c1ef8e47061e2bac57b86791cd62bfa029c057150a077c005810d05522bbc26b84c70275006e21a87230022015c5428393076a38aa008c00b03be014c57a80590022112457e815d15c6035c087401180b2016c57c805315ea01740088ae90036015c54281df026a2b8c0ad815502ba2bc45728afd1c3a01dc60a8aeb15fe18d40808e310f1a15b4682413581ae135a073c3430741035e02c805315ea015c54280d715c6057426a8afc81af035c578805315ea015c54284c7065e2bea06bc05900a62bd40ad815f0b51016602d8af900b2014c57a805d00360044574822500ae2a14752800b03be064c57580d715e600d41dd809f0d6a1a74039800918da2bdc0e48443052a38740d740d783262bac03c805b15f201640298af500ba006c0088ae9044a015c5428ea5009e077c1a180d70e4e01cc57b84431c3a02f4578824301ce16841cd87790756305a073c05315ea01cc57b84431afd035e0c98aeb00f2016c57c805315ea017400d81df01ae039c1d18e1d017a0e8457882430735039e06b86e100b62be402c805315ea006c0088ae91d4a112c2218aff15ee18d40398135074a16840738b1d15e104d602b8a85009e006c752805900222ba4112805315ea110c57b80730d661b342248afd1c8e1bd402d8af908962bfc31a8255065602ec0c98aeb03be12ac0cf8af1064e375414a82e505e60724572800d0269067e00d801115d208947528057150a013c02c805315ea110c57b80730d761d642248afd1c8e1bd402d8af908962bfc31a8255065619e42a98563178d064e02d8af900b2014c57a801b00222ba41128057150a3a9402781df00e2064c7518e550e4e168437887570d42027c579834301ae37d45eb83a315ee2bfc05d85e30c6a028c0f5861f06560c146998af081af015c542801b00222ba402d8af90d42027c579805315ea0eac1e382fc813f00d41dd8f3c80b7035c0298af5087a01740088ae903be027c0d0819f1c3a2bac02d87370dc20404629405b813e014c57a843d03ae16841d1833900b62bdc57f81df00ba06840cf8e1d15d6178c02c8cfb07d1075e02d8af715fe014c57a843d03be017404f81a1033e387457585e300222ba402c8c730dbe1cd423983f907d5068602d8af700e6014c57a843d00b2017400d801115d2089475281df03423a8c07382fe8343006c0088ae9044a3a9402d8af700e6015c542804f00b21aec39e8aff1b961bd40298af5087a171404f81df0b420e8c0f0833904562bea073c0590036004457482251d4a002c0ef8c1f052a039a0cfcaf102be303457e409f80a6067a02dc05315ea016c0298af50b420f3c04f8af100a62bd460b805900363a940088ae9044a12ac0e88ae3098e2bec267834b087a27943c980e380ae2a1400581df025204341518aee813f014c57a834b087a016402e8057150a006c0088ae91d4a077c70e8aeb079e3f4c6fa85a104c631cc5c58af318da00d434e8e4d077a2bec2638f8f15c6057457e405b879e37d202cc057150a0164718842500a62bd402d8afd0856330457c405b9d562bfc0298af51dd61304579805b15f20f3404dc5b31c69016e02b8a85006a027c0298af500360044574842707763cf457b869d055a3d5a02cc05315ea002c0ef810f09a62bf4215843901c62be2029c00b03be014c04f805a80a7002c0ef81a1052a3efc04d81a100a62bc402b8a8500360044574822500b22be40e98ea516d2077c0ae829b15fa2bbc7d78e9282030a5400581df02023efa0d0c09b00b22be402b8a8500363a940088ae9044a074c06b8aff16d20ec4579810319022bdc21d82628207002c0ef84ab0206068204dc00b03be016e02d8d610135074e2d280e28137026c217843515ee074c57e409b80b22be400d801115d20894752809b01c5074e02c8af9087e015c54281d307560ec47d78c3308e1074e02c8af900360044574822500ae2a147528ef101c5016e02c8af900b6038e06b8afe80b7015c542801b00222ba4571805915f208947528ef1086e026c1d583b7096e2bec57e856b181501661c3801b00222ba41128057150a3a940ef8cd505ce0ed42148aff16d2168402d8aeb00f2090c05e805915c6038c3ca816f809e1c9c35a8d450dc2000c08281c881c7056c0b78af080b700445748057150a006c11284291d4a0ed45b485a119aa2bfc1c382e70016016c578824901c605bc5718d7b00ee01ec5728af702b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4111872681bf037c23b428383560a0a1a7c1d70b950cf60098f688673206c41580f512050cbe3138dba865b025c12282a28393031c0e4415582ae05545c443279f360c7e07b80f512010c764dc84f9132d0c3e18788888463222c166885c845b08c41168bac84a7126c7338252861f0b3442c430d8c8e19043268ebe855b057c1564289845e0a22184c42d1a1100762c5801c860b0fec03142878a720a1a084c53b02110c0e2148d6285ff182c74442fd8a7e0dca17cc53f0fa50bae0178f7681a710ec06942e7888e3332172c4ad1da90b862998dd085bb3bfc2ef416d890e05b213dc27b1339078e21681e285a319744e142c585a21f1a131c2630b090aee1a1834d094d083e0678dc6800f083c00342b580920d14205837e8563030c74e42ad846a32f2155c2430bea373a151c6451dad0a860af86790f2d017e02f8951076e0ecc1d78ad480bf017c15083bd07722b62150cbf1077e2b4202fc05f17e50a767488be2845715e41158f0d1e610a264f381a6850f144425142858a22043c076896e80bf017c5fb427d89023cec6a342638a0613d427e894a83b307645808b0284bf036c0c44255820a04d2129c26b050d09467018288848f16642ec423b851a191c337422f8c062ffa097c601025d08ae2738c2e8417163c4a7835912e9081633d88e483d71a0c0f3c67d11cd07863348f1a83bf0f74237405d80ba21920edcad507fa2b4a0e8cb07171d06960e881a51149076603e8b0116c208045b741d79b2a0e820e9c0ab1ae506960d281d106ae225a0e8cacf0349024e0678092839f14d421141c985d21baa0e3c3a908523a120d7c04702a106860f28ee8833f10f426d419d8bd21c4417541938c0a35020b7c26f179e11e209dc275022104d607a82c9025611ac3ce411b8cea255c6f88290821318ec60741038dfe2fd2080c60b043d038e07180f701f6205a071c82701ea23fa053cebd014e13f4280897c81af20c407a8910814f3af44cf8ebd09f225fa050c0a116522dfc0918aa88143028454e811d1695028608c8117159100366eb800d01422c940928aa28143047c08d8a98812f191432682be80bf25441dd8ada80b7160c2c085d480b319443308c3f1e660afc19b8dd312b205a202bc06d044607f4627405381fa39e424d401b8c12167a008c1e51f01003e0b98560801b1b64090812912d9002e215815f0eb900261248c6e800f0344023809117fe3222002c42b018a0ff409886d50da21cf435683e7000a020a001c6290c62111c2fe40018002004406d8f6515d90006000801b08562bf40018af5001e015c54284d51c35000e05080108003000c5748001001e2b8c00880ab00ae2a140ef811d15de0a946388331063e37a416e4003801e2b8c0018ae7031e001c34e8c6d03920a6c5778001002202fc02b8a85009e04043ae83310011001e0018ae7031e015c54280330002003c5718011017e02b44f280611c6204741d58aef1c56036c04f83a915da2bcc57a80070f0e0d0c6bf84ab097a16843c98e6d1c52379a001c011014e015c542800b1c56003434e809f15e6000c37386e118b21cb4029807100e62bac4828af680a7015c5428011001e2b8c715809f15e638c405f804f0e4e2dd40818afd1dd62bd41da8d430751000e008800f15c6015c5428e2b001a1a7404f8af30096000c000811d15de0cc471881c9052a3532001c057150a027c5798011014e0294005818d000600ac1d4834315e900360008057150a003c571811d15de0cc400880bf009e002c4f28c6d00121d7408081550392314c572818d15d638fc704814d041619da004c07100de00245758ae51d660722003c011001e2b8c715815d15fa015c54283bb077e2bcc7758afa8003004420e8011017e015c542804f001e2b8c578815b000e1c9c37086c10eba1a74056805315e60004574829d183e170404b801b0b42017c00683a916b22bd42558d36800300040078ae315e2056c02b8a85009e004405f80070eba1a740298af301563b9c02c8ae680a7004402b8a85013e38aa003c001001e2b8c578800715d20a743d0400798260006578800115d2014c02d8af3001601c4575819d00e62bdc00880a7080e2b9c0378ae5000e0a540078ae3015a015c5428e3100b21a7435e8b5909561e1c57a8d3f0a4a2bf202cc011015a016202dc05300e22bac0088e2b01ae1c8c0ce80110156396c6af805a81af015c542869d013d014e0078ae302b6004405f8057150a013c3ae869d0036014c04f8af280b72bd42d084b280a7003c571815b00ae2a140278011017e1d7434e80ad014e029400589e5023a2bbc15082ab00a62b9c02ccdc11dca2bd2029c195068d000614a800f15c62bc40ad8011017e02b402b8a851c6238ac06d8aed00a60164579878715ea0ed40b780010012361c7264059806a027c1dd86b50d3a002463681c880a7015c5428011001e2b8c71881c705762bc40ad80bf0016077c25586670f0a07441628ae50b42193413b826f028605ec29b805309821f0c28682e280a7015c54280111c56003c57180bf15ea378c1da81cf02dd003e00880db09ae003c57a84c715f6015c5428053077e006e00d8af880a7135c0078af509a62bf42638afb00ae2a14576805315d2004405f82fd0e86006c57c842b0aca117423182b51c4e18d45798af715fe027c2d9827c8037) (q (ReplayFast.packedGroup 6 0x160423e81051546163c117867d129212544b3458f809e0b6c3378f170ac6195c147864d04ea06040bc85710aea15b43428f051a822dfc5c18b7116b6183421580c902b201c41fc845d0e7e1d741108223065209845d087c88b0319f44a94501810e04ac16d8f170dde18a44b48b85060204142d343018cfa2472043c2db1a42021a0d0c5711cc1021e16d80870cba184433740878256068416d8f170dde18a42ec86bd1cea34840fa818109c2021c435858106020cdc13080bb1ade230c309830b17da115c49740878b1e0414043881d10261b74280458f8b1e1b745c241a185b63c5c37781a10cba19bc14782710c211b264348105115d1846147864d04ea15c42b68f050a5106862ec86111cea34844c0810503411846314876b12762e122c7cd7d01ee3caa2c0c87b04da22fc2c08840810f35f43a6876d010e21c20d0c91f122e23a4043858f034116062be86110b0104ae460880f1e2e22dc6be80f70ea21b24095406980d20a4a3b5c6291e122e12095c12b020a21d23b4c76905b6238c16d868911991da678d85170e211d2e4b589708dbb184436e473d8d121caa39dc67d12c51ce674583ad15851cae33f89708e4f19fc4df47258176323238fcf7f055d1c6e56583b117c911ae23584768e330d6c7a28c308e2b0b6c388471398463c2a388c66f0c8e0a3a10ec07900ea08720dcc1b70c160a440dc864b1e8506e60db87d90522176c32581b889a72e9426983790bb51b7e21986df0362135a385c6071d311026204828e8e13069c49846ff820a210237ec39d0a3e156237ac51f0d851b8e2668aaf06d61792246c293091a1332186c30d0431137607b80fb10290bee17d8932826f044408980eb026d102632686e2803b150c00e40cb81961022241caaf09b911c616487a485df0bbc23842fd89060bf202cc2d900b11a4e027869280af030c02b416f8cae05ba078c22301e10e5e114839684fb195413e41c7876a071a002c15900091bce2228f6c846708cc77840878cb2021a2f2c5e505251bbe6fb8110869f19141a746e98cc6192c37485e28dd72e245b28b7716d62aac113818f0dd6390a1a9c64b0c8e19341a98cd30b951bae54f81ca8113022402642b180da0ac2008c011124110fe058843e8dd30e742e546c5804e0e7436246e39e42178a36fc3710db7167c54446d99a2e339479b46bd83661afa008c993133223b4008893289bb13747be81bb0d791b563a5864e8da733fc7b046cf901a211c03f88a88d9b05ac14746c589121562361c64d04ea1562360c5e3051d0a8621c82a08d7f09cc14840fd81fa39a235ec1b30b3d1ae61ab897a8c1f0dac307450183ca2f4227ec4fd0a02261a102c6830409139e30484e68c1f15fc1bc860e857f043c15f46b7805200640e046ad9eaa2c3a34bc26f05aa0afa153c2a7058114ae054852a8c1f19542cf860e854f09bc153828e8c4f0864348821a857b09ec15e455d891215722abc165189a06121d9c557076508be29d822e8c4b189431380bc8d23011c0e14685834607d231ccd950f2518ce7ad843084ab13c412a40f381e63c84015462d894e134c2428483036a06c401543ff82c6044a0e8c1d103b604741ff862d07fa0fec58b462d97b6100458c41db83b62a4c1fd840115210ffe58d8be907fe2f72311c89b0d062272310c28b09190d3e324864d069d10c63d8843088871ec4221441d8f62107223fc7b108fd15763d8855c82371ec408d416f8f6205ba30fc7b118f10d1e3d88346880f1ec420340098f620022284c7b10a1118563d886fc8c1f1ec44d745fd8f623dea2fcc7b10ff917de3d88e008be71ec46ec416d8f6205b22f4c7b10c7117963d889b68bc71ec44b045db8f621ea213cc7b104f117563d88d988b931ec43de45c78f6238e22e2c7b11c79170e3d88cce8b831ec46df45bd8f6230022d4c7b1180502f63d880bc8b4b1ec45fd402b8f6200aa2cfc7b117f1163e3b8876a845f182c730401d981e08bc00e4585982e172a2c0c1e50339154e2a989648ad7182c6a045678b0631ea2aac5431c5d154e344895a84073994101876888a7114c1764551854a3d622a4c989021d14362c186050bfe2ff479341db83b62a3a281c45b014113e61d88bca810f15f404344e7836e087a270c6070a763982269c4d305211376148864d1ef9135e26b829089b7145461f44d78c9a25ba26ac5331bd501ce039806f16b9134e32684a685f709c417d44cd9efa132e326828e892f1974337448d809636aa23cc5f90bfa090c7b3447184820c32235c0bb065111962a084a8889f0ff43bb444b892e215a221c0771e0d028e21680a284071bcc101443f815e208c1924393886e0e4a182c5e3060910ce2878539095110c65fc84a688430cec210442f8c222382210c055086e3212188c15706220ba438a86cd02651076327848f091a00aa0e8cb0703a22c242008b98881310b431a8462880b105c6e34119880a2b0408c8a9a880b045c08e8b4482472c9c5bc81231549100e03082eb006200021f6c4471c250c0e1818dc51b4d0fae0378cd882d705ac1788850879b0ed476c43c5815202e423b43bd8ff621821d9c48709b90ebe421868510950e6e59e8b430c6a2cfa1ccc8350cfa20c21cbc42d12810e565438000871b266c27c89bc86e70e341b980a0871b32941494373851e09d462086f686cb) (ReplayFast.packedGroup 6 0x177a0b3c16708aa116c45541679196115c4514017852209cc13a8de905b60b540068017129a09f405b8c230dee3c640b385c309ce07bc191427d929a0dec37b81a515ae2d4408b8b92802f0a44326829f05b6128c08d85de801b00340bf800d002e0b6c1688517099a1274335827d05c2150416d828f1cc213342c08aaf00ba192c37182930cae12342ec819304221c7c19b42d18e2a005a034cb9b1c462aaa00bc00d02fe3c6a006c069001a0b6c00b81b30bbd005e034800d0052005c24a400d80d2003416882db06f2177a168c06905b6003414f85df05a23a6433a84d285a301a414f82db001a177c0dd84090b3e1474252427d8b0201ec1a286c080d301a41494129982e38d46ed40699e2e01a400681290b3a177c2ec849705a2127c0c94129801a01a413e85df0c022a2c28e812884fb01a40068f1704fa0b442ec86011f090b460478583092e173469085110d6e308c1688557066e0b9e06d8d7484fb003403486051f0901a6034829284c7195c13e8f8d066d07ae0f58ab482df167418b4069801a01a40b78263009614e478b828f0532178c1b38e6106d6183214cc823186d098e006816f0a720c620b7c16f052508be025837e82df05bc0dc800c841f208c14c41b98b363e120b7c5d902de06e42ce820e837305bc094800c82df01a4006851d0cba17340b7822f066d05be38d806980d20a4a043c56b0bbd01a603481b70bb101a60db800d00d22ebc1074069836e083c03482630372182c00681b5036e3d6c0d8833d0b3e05bc047837f0686021c28e83011e4d06e600686571bfe06e2131c069036e00341318675066e0594173832f0ec6177a197cbaf00190c6626584a685cf0614052862c84c7003432b8dff00d206e60d881b8841f125c2ef41b9866e02dc61181650b86086c6908c2a8253132c2524069801a08447c2405b80b62ef408f8b6680b704a408e8b6a801b003403486b10632353c16d812f0bbd003620e82630a36003458780690cae0a042ef85dd00b6180409785a1065e0a4c6f48331066a0a44326864704ea04440dc84790ace0df42da82e7082d06e60dc820f09cd107600682db0525101679382af19460cda120c20503cd07ae5db83b51775003600680690cae07ac2ce859b04820b6c2ee851b065e330c0b084050b6d0cbe60b85b31bb50906690800c83d700347a385de801b01a40f585df0bba016c0d981b70b3a166c28d800d0516398412081ef015602ec1978099182e16da120c1bb03661dbc32b8e5f0b621072006c00d03d7110c034865705b60cdc0b281eb187e19bc321865d0e4a0ca46048d3d0482166c2fd41eb8cae07ac2cd861083d7110c16d833700d2176428b85710302064c0f5444380d20cd406d893f0886177c2ec865d0e5612843374443836e110a250c33301b6195c28b866b0ae21a5c33b8193189218046ba85d90b063c9c60b85fe888735d472f44178fc21bac37f8838880b15cc67041cf9846110c0e783f70a5d0ebe463867f11b50c8e3f083ae83c316740f041ff97462c440ff8bac852f0a6c14b81a5170d0c5627c858e861b02ec056872517a501a603488df0e2a146c16d82930a2e195c186859b1a4d0c3628d82db061a19ac78b808f0a2e0a3c2ec864b04e6070400c8315066e06041308d7501760b4218ac2710c96193428d86570d5a1612186c30d0a360b6c28b8657066e15c46b8430d8a360b6c36641e1862a0e02047cc4918960cda034ce4500d1006e00d8609011e19da034c74b1bd201a4334873909420784270874b0bba15fc35e830d03ea19a4131851b066a024c3f08322861b006c304820f1b69023e6da8049082e10140478d8f01560c323a5c0690942166c0f085311cc116de02f862283af16dc0eb41e183c201a205bc0ab016d1ce60348669001b146c395800c816f02dc0c2472b98821bba090c43d01bd01a603482c705261ac4090471b81b61b7666381848243048403482c70a363c5c377800c824301a41638319024201a416382928b1f163c55d46ad8492325a2c2cf8d0db907ae356828f0c9609c40f5412180d20b1c090865d0b0a0cdc33786cd8a2e15b42b8828f0d9a193429446dd8e4a0b422c2c069058e048432e866f0a2e161406d85711aea0844730458599120b1c32e866f0a2e173406d85750ae239841088261051e183411c864b0c42161420d42a7854e19f434489628c5f1e8c732458f956e0eb455c41eb989636ac61b80190e4a0024168412180d20b1c32b85d90b3a06dc2cd81eb01b635d413080b7017606141d38d271c0e1bbc2b9812083d70b1c6908657066e07ac79f86110c52155c3928573074e048602f858f024204a408e8b9c82432b840908aac8c23349c28b44f989f20eec1da8bc889f313e45e645a7913619f444f458f92d21d2a2bdc11d0af60eec1d88b948b03012c14945018aae0cda14fc2d510460a7a204c5390b3639821bcc36b06f2167424a429d853a1ce474a8ac886cf0d9c204449585aa176c6f4829e83cf079c47143198d620a4a180c62f1a2e0612153c72b12bd09f66248292845f0b6c356855704fa306a0f5c2db161e09bc33083191ca60a9a043c64b051d01a603484e50e2a098a034c76900d207ac043412b8e362f7a043c76911c601a6043812b0b4e0b6c6908f170256021c18082db1e2e1bbc09580870a02173432e866f00d2))) (q (ReplayFast.packedGroup 6 0x464091402381763c8a00bc0ab015a18c2008c99909ee26ea006c41f0a5100267228f17004605fc00b80111cea0044011800900f201d40068f831389003600b800d0bbe008c008865713ce11bc694837b00121fe402380a5015e02cc05885f91cba13941958281066600ac0d4819b009a0e1c08187d10fea1fdc22d805c809b029405780b3016217e403d807506f60a7418a857b052e076c3e5404780f601d40e887e880570dec27281b88013008c00685df1a52004432b89e706f6005c32f801b0052009c00c84890bb211fc1ce8405154e111c0ba817b001217dc19b401b852606d436040118046004400d80170526166c29b8d4080370a6401180170022179400685a90dc6177401386630df9004600b828f011e09cc138864b0c8e099c326804d0532008c00b800d0cae177c2ec8e5d066e13940ba817b00363e44235872500121ba42028581070e0a4c0d4804701320a9c01580df0d1204842c8875f0ece1c34398874f078200441e1412186b622da015c8c510fa00ac20d83e5024205941ad859103761d7c3b3875b0e620f0431a8177119105964c281ed131504864c389b311e207941c240998352155429b81af025a06cc04c812103c22512090c20f0d12082a081c165020500ae01581038b223d240b340df8a06073a047c023001a34a478d404d802e0a3c0db8c490046005c006864d0c960484047804d0c4639742608772809b040c06f862104e60704023841b1892192c09083870352005c00685df1cba1394263819b02ce1cbc3b08591009a1a240e7408f836e312432582710206037c310812107ca0e1c35b893f04ce06a41268023002e00342ef8ec11cba139426084c70a6e35046fd8333025a023c0fa8555034a224444a820f1232259422c805c841f16443af870d0d12246c4b88c9d125907d62a9873d12ba257c4b181ed8c2618ba0f0c96508b20282047c1b30c06023c0dd81cf03c2116c1b941cf8e4e26aa0ddc5910ebe1d9c38687310e9e0f041e1801108b606ec46483850f5621f40f288f4802300445bd849a811f073c047850303c3248c49a89a911de1f3c4d6408f8e4e023a0e7c35b0376140c4c982fb040623b20ddc70911d6080c4c241b38336059c39787610e1e16440d98689137e249464e89368367248c49a8c9b1359059e0b383c0833705940cd86890d7226320cdc98306ae25e20b2c20b0a0600aa090c0230bbe1764793817b1ae9040e01180170919026639d895e811f26ac1ad898680bb2f2c5c8829b0205013620d81d112f100ae1ac835b12e5008e78b8023002e00343f681b700ba06dc0118017001a1fb414c802b066e06040bc801b1a420a3c32686470c962d8c047872500120134392808f0d6e0e8c0c087ed0e4a0024792402b8532005c147864b0c8e19340db8023001a31243f680db02f2098400d823d16c600ac026c1bb0dd21772015cf250365008e78b8017001a013462280991cea008c2c081e10525008e00b804d0132003473a8023041e16a401586070cbe195c73b85970242193a04cc5d90047005c147802b009a005c0b28023036a06da011c00d0cbe193413181650c161734622819b00460e0404c419b84e209d4326865f0bc61ba41ce819b1846334436c8259066d066e14983f1033614020b2c28f024309c438d8500813301d404c81ec809b3c5c026409980f602940598099083501362ee802b009a04840fa8017001a0e74149828f04ea09f2090c07900ea208c61b8f8302c901360fa81cf0056005c090821105260a3c6448275009a106c1a5827d8b7a177a108c01300ea01ec4118c3708361f6468540df99d2037a0fac5dd039e005c147800d0cc61bd20b2c82302ca30da0e7c02b001a37942ef41658c1607b2015cf17002e003432b802b0cbe39740b284bd098206dc0e785d91bea165c3278d2104ea3c1429741cf801a397426084bd188a11bc32b85cd03420e742d9837b04e202dc2ab8337191224fc38d80db1f2608440e741b98cd211bc0d2816717de040c5d582d3179505960158017036e06e419b80b702ca348419441b9811e003432f8c451cba195c0dc8e7504b2096c10881b506f6176424381f50ad2138a0fac4871b6e1fe4261828f0a5e178c1fa83528373003432f86571cc606e42ec81bb0b52165c2cd859d0c9e350413a85e3154e148437b84e28373023c32f828f0c960b9c2e541b7802e0a4a0d9cce90d6e0e8a015c5dd002e0a3c14981b304ea09cc3268647002e003428f85590bbe0e7473a81bb053200aa0d9c017052606e42ef405d836e177a026c58100b9006e6fb810c802f0cd400b827d003614dc2cc8e608037005c0bf827d053e0b6c0068657009a0a2c00d404d84fa005c24182db0a3e0a7c16a800d0cae04bc6f482910bba1934323827504e62c1436186850b760e7c1ce8ec100560134198824b02ea170a00bc335002d06862d684d0802f005c145829f05b6003432b827d003706ec0d985970bba2c542ae802a802f09f400b829f05b60b54006865705c2141435f85dd0cc615fc1488de90c9a09d40d0801b03ea0cc40c081790dee2d8c2d985bb073e0b420d0c60103410b8600b82db05aa00342ee8663052209d437b83b2833f30340cf847285a3092c05e4017853e0b6c00b827d0e160da41bb85da8237009c1c0401785b60a7c00b851f04fa046c269427d85b6) (q (ReplayFast.packedGroup 6 0x10ac02b8c3901d3036c5d880d500da015406e8bbb085602fc05680a9014a28ac1fc840101a20d445da8bad068a088c1fb85e103321bb464386f10d421acc5ba807502b22d9c0258b9f01d207d20ccc1fd04460d140f48e15031a2e8c203848f1b5d03461fc840107da0d145da40cd97820a84036805501ba2eec2158057017e02a4515822901961d0c3a0873f0d421aa43ae800b07d6035403a815d17662e7c55a81a116ce00bc5dc80e904d610040868169176a0adc2438199080d01d655a80751745005e06e8bbb177e06b41268bb906960af458880cd01a22ad45d882290446005c5e08bad0e860fb4350840b054d0af614d82a100ae005c3a182a38d420baa126c0dd177610ac15187410e6a0a8406e8bbb04522f04762824c854f027c5da42a380ae03745dd80bf08ba0ff41fd8b11176a03445d88229054d06b602881b2802f015c06e8bbb01962f042d9801680a303745dd8bbf0856015c05f80ad00da06b45b3805102ba1d7435d873f0eb211742008bb50a9e12ac25782978f0e2ef20d6c0dd17762efc21580bf015a02ac05280d5035a2ad45d8804f052e0fac1518b9e854f041c5e042a3956a05a4263829d977a0a660928b3a852f015c06e8bbb017e1cfc22e80cb08022f04126c1071769068655a802f01ba2eec215805707fa30e202bc0dd1776015c5de83bf0535015e14b80dd015a015c2d980d50499015e14b80ad14560a6414e8bb51afe1e1c2d081a1098e2d9c02b82a181b62ec202bc0570367033c588405781ba2eec5e0863504522efc0ae8051085a02fc0368b7503661d5c5d9861d0bc20bbc02b8bac853b03745dd83bb0537035455a429981ba2eec14b83ab015a3bac2608bb507420eec00c806515690a5e1d580dd177607ac5db83ad1a9e2ed2135c085010607f40a28e3f1759093655a8bbb03d60eec6bf8bb4840709ac0d58e6503ca080c3ed875f049a0b1c3868f8b066d0a4e2e88008852320b4403427984f20b0a145c5430c123ac213bc2df142909c600482db161509be0008861059221da057c0af102a03dc47c40af89ba03d440f405d875602bc18d83a51ee6009c0888068808f011c13b805c84bf194c2eb425d8a7230f20cec30b03390046008838c83eb043c2f4810c83e710040f6c3ad0d561c84641833b09660d842d081ec834f069c0f941e780960dbc76541e18cfa230a0e8cb41157e045c5b941cf860e0716447868b11c904ae65d825e8237005408d40b190da041445e40af874e0e940568f7081333a9c09540978c8a07d202fc8330731004e5db8435177d00061388099038a02c42e78001038a004c05280af04e20264058826f058e19940e7857f0ca6385c4118097099206246c284cf07b216742cd857300be1e9a058c26f000202cc05880af014a007c16387e3087e27020e2c099000209c416285cd03890266000827103c2173404c81d083c33c5c0e2c00103a2071416387ed03b507463cf82cf0f6d071600081c5016602bc05280b10fc60b1c3f282a300ee01ec45841c5858e000405980af014a02c43f187e500f601dc15185610a5d04860bf80a68003074400081c502420c3c2e987f2838b076c00084db186a079a000c001048204842e682528003177416381db0cc219bc2ec80010c12194c693416782ce0c9a08ec5350ad5025e1968096800330d40f081e703b605fc14581db04e20b1c3f681790302097461f85710aea05e410782c70fda194c63e8059012630fc73885cd0cc2194c1638eb10c02164c19b81c50a920774314829100020e54367884d108a0472145c1db051609c2148c39b19de2d0a145c6071e2109c6090825391a2082e33e88d483db162c2eb41d999e20cda090c12103b2079a090c2c70cc2076c3378515024200240f6819391ca1a0444541218242076c16386610cde145429885110fda064c11885a704a619f4461820b11c1094e460820b11b9048609081da84630a5c45b41ed8cfa1a2c44741e1846219f41384121858e198433785110a2a1fb4090817f03c1048616386610cde144428a87ed0242078611882930cfa1a2c49c81e105210486330866f0a2a144427287ed00b207b4145885d116e220409080e304a507b633e83bd03d90a5e33e88ba85272154166888484e3251c44741db84e2076a148c719110d0a2e42481ab10b90a06344867f11c909ce33f867d1195097612e827284fb19f4408427780020e541008b3c84e70cdc1088ce919d909c6344867d119d0476596811d1541099e48380fb1e39016613b831300b23ca2131c67f101108464898eec801b05a4006420f8a2230fa0fac6490c9a0af20b2c16902ca07d2105c47d09d21f320fac53309020032044c375011107b644f88bb0e32230a0f0c58b1079077619c867d01c50486090889a83b706ec47241d9986a07461638c40839f09bc00f80af087e0afa04bc325012d00a60148f1283830db421941bb8cfe232a0dcc35d093106de134858c836b13ac45d41038cf61a0c08140f385fa03ca0d9c235054106be2868dba833710a41e640f1818e03c2003c493000d05de302879b1f0e17da0b8c51914bd059e34180e282cb05c472b41238cfa2182008c683002104660048686820713d44d340df98c6309c10d40998b9e0022047c1dd1db63e2203ac033075101761ca8b2e809b0d747878f30808f076408b87ea8057) (ReplayFast.packedGroup 6 0x9c28d851d0a7215b45df800502b22ee401c8bc100c60adc5d980510cf208dc15c88210bde365a031c90b066605440c1402782c6043c0138015022619ac108827b0d321654142838080af058c087801500e100de59d800b176a04941eb8bbc8047004c59d8b1102d22e7c0a38163021e03840058bb500460f1c1e580631779008e6d48c17177e00145dc401382c6002c5da80030026043400a8b3b0046131c5de81250e662ad2011cb1102c6004c59d80371b6e2e7c0a3801b021a007c0408015095603142288003176e01540118bb91d060eac03381ea8047058c59d80371b6e2e7c0a3810d01c2009c00a802500462ecc0ab8c69175a08dc2ea80568047058c086801f0666008c2e24063824a2ad201cc23d088e3462009cb1100162ed400d8039028a2cec01b84ab018a01b42288003180e2ad40278125177a131c25f84c3176e07ac5df80131d062ee403d834500c635a45d9827902be08b4025875d03fe3882031c14516222cec01b8667145608dc0d1806300ee0ccc1798c5e80ef2ecc771815f00ad018e11b814516222cec01b8b9f02a2056429e869917663b8c02b40399676058c0018cf103061fb43cc8f1702cd006e0058bb50006301c55a829d0006002c5da8c0708a228ac03b8b6702c6006c1d581eb068602fc26383a50226025c60e401b80c60514588800300162ed46038ab5005e2ec400d8ba31a0e32d479e401b80c6002c5da8039177201ec1a2804b07ae16746d5837f00363bf4045403980c60514588800300162ed46038ab5005e2ec406283fd084e389401c86ab0c6a320c5e083d70b3a041c2ec8bb70b42335a03bc00300162ed460380ca80c7000c0058bb5180e2ad45d8845100c618d45e0810703d601dc74383d70006058c0c2818300122cec0578505050a044c77985df0bba009400f860e80ef000c603809a80c7000c0058bb5180e2ad403183d70539018e001800b176a301c55a829d000634945df842b00162ed46038ab5009e2ec458880c500da114403181eb020e2f0411480770ac601fc0f182b108c207e45d183f902dd01fe0ac815d173e38cc5b34077830a061c0a9832b0145018e01780c51e7a200c35186a50df61d1c22f84630ac601fc0c3832b04ad00ee27e831c8073031459880828017000c00583ab077601ac55a400b962210041aa8451019a00e40058d6900c5002e0408ab5009e10046b4803b03f2369c35787470f16158c095800b19e200f60b18e86801709640fc8da70d4e2ecc0408a2b02ea17dc005822d046a081c5e086770be6053459d8bbf007a2e7a005cbb3018a01b4001875d0016056c0ab8bbf16ce2e7c222816d02d100ee6b48bb301022ad402780c500da000c03b814500761a9c38e80d480ef35a45d98081156a013c20080c500da000c03b87410e7e1cd406ac261044208dc11e875d00162eb45e08157177e0c145cf8525177101de3c585630db9018e5d9807700f201ec13f8b9f175a106c17487d48073033455a8bb11622035420086ab0e6e1d0c3bb8039061207e40fe8ba317822eb40cb82ab048607c45dc85e100c503561518ab4819b2c44001806b07c60f4c5de835f176d0206216842b178217cc5df407180060f62028cbad045a014202bc06d03de05040fc8bc1010208d4104405185d201bc09983110da2153200bccb51b4d000e0288003173e033c58881471675000e0d9800300a2051407780a902860bd45d6807102d62ecc1168017177e057c14d80dd1776005c5df842b00ae00bc176405181ba2eec00b8bbf000601442b280e9177a2edc05f8b6701aa032a05fc0eb098e3bca028c0d5019e2c4400b8bbf017e027402881a1176e03345dc40bf817e03745dd8057002e2efc21580cf1622035455a81d703162ed4001854f095606645b380eb1de5075e15187548333005c5df80ad095612dc2578297176d062e20082f70075005e00b80030c96191c0548a2b01aa2ad42a48e8681a32d9c0c580cb9cfe2ad200bc0d5002e026e5de82991569005e06a8ab509863a1a001c0d5156a0a7406a80cf1622026c5db8ab5000603745dd842900ae02fc1758e810d49000e04d8bb7019e2c4406e8bbb07f20ff42008bb9176a0d1400186a1045e01d2001c017019e2c4406e8bbb08022ed405280ad0156171c5d880570e86000c22c819880070fe40678b1101ba2eec2008bb5002e0ff45dc8f4f0a46015c0558a2b01962f041a880d10b5617b4001419987ae226a04dc017015a28ac26083d103ae383200bc0dd177602b45158bbf002e15945de80e9176e0f440cc809b074e0d3c60e419987a2131425e863881d302a405580ad01ba2eec5df85c31622035455a802f01b62ec402b8199177207a422c80e9178208a40fa87b8845f16741eb822e83eb2eec2008bb5176207e410081fd17462eb40258ecc83d306645dc80a9015602b406e8bbb0b862c4403680d5156a013c06d8bb10856015c0f481f9040207f45d18bad0556373c5e085e1045218d41cb878f0a9634ec3a241e9815202ac05685c31622035455a80570eee0a8c355419981ba2eec06d8bb1015202ac05685c31622035455a842b067e0ff40cc844f035b1a9c38e83e6833303745dd83fd00ae02ac0fc820103fa2e8c5d68dcf0bc20fa41518736802f2efc00b8bb7019e2c4406a80cd03422ee2066c0d5156a00bc06680dd1776)))) (q (q (ReplayFast.packedGroup 6 0x6fc59a80390cfa01fc46d4045803a30fc32f8651008a01246db848716460fcc7248d7f1af216240414049808a197c02483c90bb1012624384de808b002c32f804505b6007461f8ddd03ba19442e886c5001a046c3e280570ab219240244057803a30fc00582db0cbe37742e886c50f8a00340ee80450ca216b4024c0750f8a0cd40248080803b00740ed825d0461007602b801d001630fc00680fb00e209f41638f350e061c143b2874f011a082a00ec0fb187e174c2d3800d003a19f4456401d89f6124422b835716ae2d447af8c2d021a0072046cf310c6e06e2045c17f03b501de005800d05b6048a03aca97167201d403b40879e223c72024c37b07020124080408389161b52040c67d006d01de08f8125164101d637b80eb1629002e388800b00aa2182036c10500cf0e2c279805d16a5002e005800c809b2cd459c83b9166d002e33e806d00ee174c033807511aa3974461800b06aa194403f82c9020a3a840bf884d119e279c278804d02ca2e0203fc81111aa11c43df8e8c80ef01d4005806d00ce125c72e831b00ee01fc04089a107160b242798be4810339740338075001601dc03f845b059213fc5f5846f0102103c6a0407f8bce258c278807e81031044237407780ee01d4033807f85922d3203bc00b0ca2302472e85990bd614e46a04075987e21da005cc3f001601c633e887680df00e4128404d918622b411588ba801701b4033866f1cba002c2e982c903b619146fe82690cfa230c45d88d508fa15e40268283115a0424426400b859219446048e5d092e01b400580670d6201ba005c5a701323dcc71a8129127a002c5f083b917d901be097800b0c522d3a036c06d092e0eba036c66f0c8a0a1c24b806f131e01bc03684971cba30fc4d1892b124d01be03684971cba30fc33e89a5125224ac4c8406d8e22125c487867d1219019e033866f0c8e0a3c0368145052219bc322828703b501b6036806f00ce19bc3228807050e098a037c0670cde19140bf855f1e3901b6033866f0c8a20442af88ba80cf019c07d817f0cde191c14780f71001019e3378647051e03ec483406383f2183202dc4fb1e39015e45680558cfa0032028c5d30b4d0036472800d0375007606e819e801b064c0bf8041001a21d4000820f05b2016478b88b70fda220442e8ca111810036407801d00a22174006800905b6007c45b4051918211c4382874f1afa11d445b401d901e1e64028827101c621743ce87050dae05240968ba6801b0a54138800905b60a4c46086ef11b2023c27681050cb62394006847d0e9a1d243b28753097212ec2a28547119614543808b6b0ba622ac2d18f3111a100364728271118213b414988d9001219446be880f1cf6015461788ab05fe007468a8849001a220202ac5d311a1014616582c9111609c442e4041840a238a005ccef001610ba01ec0c11c3e100a01cc84f107206ac4374037877a2352017c9c9104a277a013cf4d026d008e28786de803f132c544401b83a632aa005c00b19dd00362be861b0019004e1e4831a801b0794136819c8017185c30988d6800b06ac41f4003801a2ad414e800517760f740018005177615d400583c50309002e0028bbb0aea002c588800d156a00bc0608003028a006c23b846f0176109421e843b08820fe42a18bb71772020c19f86a70e3a0fa42f087dd034e0a2c043400d800601ac00283e11775002e0028bbb001a1054005814f145619da006c00d000a2eec2378b3b00262ad40928bbd003700141ee8bba802700140208bba801b2cec0028bbb0aea2ef4092800c801700145dd800318c62ad400981850aea0a72002c005001600366318ab48017002c0068003007a06142b8829c801700340058bb70852001422880031456006c2b180370306008c00f8ab503d602540138003001a00dc0c1801f012a02741958a2b000a008c0058bb703f219dc6628213176232fc03a4037800a004e6318012803f006c2b1800d00162edc214800508a228ac0bc8023156a07ac064801f004f024c0468b3b07f20054024811708ba2ed45b38743067612d200fca2b000a00340118ab501920cac0058bb708520154662867717460834109801e804736e460786e4803700146318003001a0614009c16301962d9a006c00b176e10a402a80050006052c0a78b3b173e004c55a8117024a2d9c5de8163003606240138023176a0cec0a7800d02c600c401b84ab038d00de09e810e801b058c006402782c605645df800d996e130c076800c80470cac55a80c9145619dc024800319b610645d1889304ca083400fcbb107be2eb200dc0051676004c55a8125177a03240a58b9f029e002c5db842900aa000c515856d177e19dc0ac801b176a012466d841904ca024403a8bb1041a1a841b28bac803700140a58b9f1676004c55a8125177a15b45df81590ac6045c5b381630062002c22881eb01ca01bc5db833b019210a403086b518721a4c352822107f63a3c3a385c31772118c22386191781004e6318004801700146318b3b156a045c0928b67177a058c26383d102d228ac0898097182e356c224852e800b00140058bb50006004c02d8c071569004e0058bb501a2001600d800b176a2c440628451000628ac0b180130226043c0b48b3b052a009400f80e101d62e7c0a38023176e015402b8ab503d6049401b85e7177a) (q (ReplayFast.packedGroup 6 0x29c14a8a1108d217d4379403b800e3934509403782be10d401d82e4805f00dc31583d513ae025402b89d9000e274403883ab0b4200bc4e78fa10dce1cb41728ed301022782017c9d913aa18ec31f85b513c600bc4f084d90cf212b4461402f8ade00ba01bc62b0756015c04a85a1000e00cc01f8a4d14ce031c11380610d3a31b47d08a2f0b6a29ec0788037147e29e403c823f0b8100fe31583d50066025402b862b00e20eac2d0800700e629945258227018e018434e872318da00fc5388fa1145a16d45398393010315bc277403f82be00fa039c07300eb001c09289f880e70cec01983ab0b42194432a80c7001a018434e8723072219f40da88e680e30eac2d0800713be294c53b83d50066031c537806106761a743918c6d071e10dc54185b5146a01be0c78d6480af194c32883cf0bbd00fe1db8435010900de0af8439010900a601b89d7007e2732010c0290c560f3c02b862b07ba008407f811700e10086328865300ea175c2d086570c560eac01089fd13e600d416f800713f20a54154804913ed0086328865300ea175c32b8edf037e008431583dd000e19cc31e863b0ce218fc16f80810552172c0b18073021e086c777856f00de034c0a58d1e8103049450640578c56194c32b89d907ba3b7c4ef80571396272409384ab095a3e644f040578962049c4e440298096001c32986550ce2195c0df80291b7a0e0c209805680eb194c328801113a6177c1ee8074809308947d58e4c800f001c3154037806a00cc50c401b806e217a003c6730ca2195433886570022001c00d83350121001e003808101b600441d586510cae0b8c55e8d0d14c6012452f83d107ba296c52e80c9046632b400140498022012203aca5f009319cc33881250091001e00880070ca2195419a80748103004400386510caa36c475d83d307c2318c04083350242297a040c0110ca2195c1718cfd1bbe20a452f407582fe04840b84007800e004632b8054800f025c31d86410132001c0088cae80771cb404040118666025a003c099012e190404d80950b76026425586530ca219c432b82a914b6004450a80071bda06fc4f5804b03f2177c03a8a5907ba0c0c52e40118ca619440d485df01320acc04b82a901b602542dd8a5b0b6a298c52b810b04720a5419585a10956194432a867107560e4c1308729043a1c5c28482ad14c20814261817714be00ec00886131329026e19a83331bc1026604c862b012e096c12c85770ca2026c05c85091e35026e04b85770ca2195c2fb82df02ea19cc32886550ce2195c04840998ca6194432b81bf040a217c13b40978ca21a1a04ac65104bd024e42f89f48123059c024408f81860804127408d842e011e023883710721ffc4208255108500de33d8036810f1ecc21040858f661ad2041c7b30d1d02063d986ba80eb01d452f400f889a003a026c04d188101fe22688f680ef14440054075824e27ea039c1630bf901c650189c9023e27ca037c0b70b8101b631a800c80d328044fc86351409015602a826e80cf03141fe81ad0109017661e805b8f323c6a02bc82f043d01460bf82e2809b0b5c08c404993f619da022c1f31b4d00e60ca8690804f0f246a9400b9bde002c16d802703ba01142558c3f00720124427810507fe2caa024c045187e002c16d84ab004e00e40248e6f0ea21c1c0ee82c70f3a01c40064049900e1b24434813510a900e602284ed0461009e022802709da08c40058045004e13cc2d384f105b630fc2a085d30ba2016c251846508f60d540bf88c510da241c4638579036d009e02284ab187e00e42e680490ba6009c72285a71b2e003402681050d1205fc436404d955601745cb83b10b322e4a024c0390b9a0124005804505b630fc02b804d109e216c42a81050ba612ac2d3835700ba0e2c5f98b97185a0442026c04d117605fc139404d801630fc02280390b9a12ac16380fb1e5a09a4438804d00ce0142026c17f0099016e32c865b10e1015e01c85cd0092002c02284ab05b630fc4298867114e228407d806d00a101360228c3f00ad00e600582db0092011461f832b06620cd40bd817f007201142558c3f001605fc195865106620cd41ff804d03f205145c48b77044e016c5b28ca5155601a447e8b0c80d308541a4405b844e05146488b0d18c6052c1a4820d15562d7c0e481d0807312ac1ff8145037e015c5b28b8916ee089c6488b0d18c6053c0a5889301222aac01c8b5f09522e4c01680c701ca05540d283ab00c21a74365813080af12ac026c28101610126005804509560b6c61f8651065615542a180271d36279c6a0800d06620cd40bf813900920414427886f10e6218c1018838809306fc0a28b6517122ddc225822719222c34631814b082a10642068aab00722d7c0348b9b00e600c40aa8452807306fc5958b39020a00e2022c00d03c2007603b808b008a007429a86071a810116022800b05b600746ee81dd023a002c16d82c7187e0034129804900de21c2024c2690cfa236c141884c808b01242e8800d0b4e01141ad820a808b002c2e885a7008a0b6c00e8c3f1bba0774328804d0c16021a026c86904d222cc16381bf107e1b1c0d588b5009a160c64980748093011400582db003a37740ee82c716a201242e885a709f6016c459853b1d4215ac41f4049987e002c16d801d1bba0774022800d023a) (ReplayFast.packedGroup 6 0x13e1d685a680970ec42d34049876a169a022c3bb0b4d010e22d85a68083109c033403f887a3622013c343004d00f622a85a68077081406b4039840a245201bc205106900d679c81c2806714540054025804a18ca018c5af0b720082000c001068d00be00082ae805b00047b14029800219da010c0010c9d006e17c81c11e35005e00082888023129c0ea8430800f115c2d3400386b6169a000c0010ca619c432b8003008606fc6de819701bd000e315800107c6004400381270956081400186510caa195c19380a70ca2195c0284007840a000400386530ca219c432b8a2110be318c10f40118ce2001c008821f040a194c328865701250046631800080070044315800314ba00041e983e307b6296c52f8a5906be318c4f5400380020f8431540018002008400386530ca202542d080170006274451d8a290ab631cc636869d1d5a001c030803113f1000e3288017012a16840008021000e194c3388657005206fc0fc8627031a006c2ad8003146608947cf86e118da1be434e824f06563ab40164003800e156c32b86710ca606fc313818d03f2194402085a10072000c195802f00c200c44fb8069033616cc4ff402f8d3a1a8c63686fb1f3e093c1118a26800700e432886570ce2001c32981bf0c4e06342d087f3005a1a746368f9f05c6000a016c06100622f5200dc657002e19c40038653005206fc313818d0436194402080950b42000401089dd139e18d47cf89e30dce177c2d9872d075600d200bc657003606f401081971b7a012c0168653037e07e404a80010ca2010400b802f13ba271c4eb86351b4e10044f181ed0b662762017c6710ce6108c32986510caa195c01789ef14da28040d283ab007a081418f402f8b4218d40178a2d14e6066c2d98a6a805f168404f869d0d3e1c8c35484b31b4e27c42d989ec802f001c52889d113d2292c00b809e8037001c0148a13000228a40c789d1006600842ad8a510ca2010404a85a10ca619542ef801b075607e46ce81cd0be21a7434f872318da1a540e58e431f461a0c13485b3117229346d084b30efa196c23e83410b1900a63288001008202542d08021000e194c3388029005e27744e786351f42278c37385df003616cc39683ab043e00d64ec8f61096637e2017c0950ca2000402080290b42008400386530ce2156c0178a330c6a28e42ef801b0b660eac10f8a2f1b3a1a743918cd7096628c462e8a2c805f02543288041005200cc2d08fa118da1a7401c8e4c805316840008021139a283c50f819b0c6a286c2d98a24803702542d086530ca2177c1d580290002001c32b80410036284c341885e8037168431a801b139a283c512819b0b66286a014c0010042001c4ee8a3314a2287c2ad85bf1f41000632986510bae000401080350b7600e40178001004200dc01440398ca6194475640378b6a169c32886530cae1a1c19581bf0b420f5c01b800d0c6a2894541803310be00e453d84eb1b4100e632a865702fa215201bca8114ea287c11480331c9a1a7435187230df63d840478a7d18ba27ba014c6510ca6195c2dd802f037e00042d080210b6a177c01483ab006e29d2014c0290b42194c32885df075601b453d803b14e500be0008021005e00d64ee85b500da278a017c001004200bc53a85b500da29ea017c5b50002168401086530ca2177c1d5802f006e00e45398035007712cc39686a51c9900e60368000806f001c2ad86510cae2a045368229010e015452e82df054a0aa4534815b141500be0038671005e087c62e8037143e29f401986d31c9900de0368a2514fe00cc7268cff19ad00062d08021000e19c452889d10b7616d40648a4d14aa0ed401c803b13d200fc10c8f590002291c2a882a91492282411a815b010e1a6c01b8a4a807f001c01085bb149a294401c8a130037194c3288657003500ee0038a510072284c32986510ce2195c03e821f003500e600386530ca2195c0178ded007206fc525802d13d207e4022403798ba293a017c04b1bd9008631583dd004218ac2338fa4804318ac01086530ca200bc51083cf00e2175a017c03b0c560eac0178021007e015c1ea8029009201cc02780070ce208643918c6d00ea01bc32880c71c9a3e8401b86a3145a289c37d8ed305ca07ec05a84ab146e1a242b7810311e501d65078c73142101be5268a2914960cec0374049804218ac017803b007e015c1ea8029009201ce06e85c880930124027c69d0756393403a4049848a0f541d58723009e012451e8a3f1da60b9419d8f610956290c1c78a4102e610dc03d85a5001e2912027c3ab143628647b082e5143a288c03d85c080931c8c02783ab000e06440248a4d14960cec7698083095612c40708a0905660452024c3ab0ca2031c11181fb00c21a8c37d824f06561a1a01fc5a1012900ee3288653007616842eb403b8c560f3c4ec83d513ae00844e689df000e274401786530c7a18ec328803b139e0b741248eb707563b4c7b082e509de276c4f0846d02e6187a01dc021139a00bc00386530ca219c432b801113a6154410c801a806f001c5268fa1145d00be01786530ca20f742ef402f812a168401080070ca2195402b862b075600bc50989cd1436285c51080c7009e0f54113802914320cec01b8a2300761a743918c6d1ec23b4c1c78a1d095612c421b8a07144a16d4507804918e6))) (q (q (ReplayFast.packedGroup 5 0x9612080170016139400180530cfa220a011c24100421744045801700161394004800f00b219f440888bb10ee000c134805501f9008612085cd04150006004800f0002099a00fc0010116005c0078f951e390076120800b0aea022c389401b8a76006a00bc0170019006e2b58240802f00240914015953201245a440118a16076a004c24105b60022007c2410016144c26a800f093e091c014400983b6348400a80110012073a008c011001309040198008802300540088d210641004600880158482381c28a804c8023090400887ed051e04ec652802a8023090400885150475004602680091836073c12080091c8a013460d83210fda0a3413a81110055003e2e685d10526002c03b866d0072003c0ef853f0ad606fc0ef853f0e2607dc7858d970112005c059843d08220044186400f8a6637ac007800b00ee127c24e8015030a34940b08528802b002c24e85d1003a00540138c1700ad005600e800b093e17442e68077052601543368039093a00540a88169003615ac0df80a10042007c55940218896010c006401b803a002c24f85d10b9a01dc149866d007212746cb801502a205a4050816900aa17342e8890700362a645518ac5151a03e401084b700a22b34292807f027e2b1c0d780630081008645e803d008625da00dc04916f9005615a814b0a59003e00580770cda003c05680a90156029400d81d8801f02b42e882930072002c336805500ee0074295800f0046305c1d0834d00ad003e00e8015001601641ff80770cba17442e682930072127c24e800f05e20bcc0108587006a036c0bd80cf0119005600e85d10cba0a4c03b8055001619b42e68039006e127424f80a9014a00bc00a80251dbe15ac016803b0096003c0778cf116da00c4160804680970074005849d093e01dc0b4852b0a5100ee05680ab014a006a017c0ad003a015401b80a901560294087800f0036050a007c0ad003a039c24e849f014a395c296800f005e192c2c1858701e63bd201bc0ad003a008c1d085330575008e01b8022807339c40054037806e2b0c0248bd8806f013c0228ac480472f74564804b17c5007602e805b0a72141c00e868c803705d430a40018046006c01980011e3d008e00d803302fe03dc02f401f80922ea200dc001001205fc0ee400182fe00dc03b85390012006c219850f0f822a2400f84d70c8a1934242829f000206c4730818102f2008c30686250bad008e0bc83350662060429c803900120a7c00d843306e20d8c28787c115121b6c01185db0c9206540f38e61049618342d280bd07de17fa01cc17f006f01dc01d867d007203d401b40578a66149a028c3890b4d) (ReplayFast.packedGroup 2 0x3640358065168e2d2c0568019009e0e8c5a44005801a0904005801103c1000e00686890482022c00b80230ba2007400f8021001201545a58007000a000c0128ea10ffe202400d8804800b09042e8801d003e002400780551696001c01088a1000a006c78e40058482002402a800f0b9a005c0df80051665)) (q (ReplayFast.packedGroup 1 0x19f40e28241001619b40008241000a12ac00480550006002c0088007003a2a645a5800f00290046120803303b5003e009803f168e01145a540079a9e) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24387 : (runProg 6 (evenMask 217) (s24387,get4 s24387 0) p24387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h94 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24387 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4905 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R Z6150 u74 74),Z1088,Z1088⟩,Z1937,(R u126 Z2803 126)⟩,⟨⟨Z268,(R (R (R Z5112 u20 20) u84 84) u120 120),Z268,Z268⟩,⟨Z1288,Z6686,Z1288,Z1288⟩,(R u121 (R u109 Z2115 109) 121),(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u12 Z499 12),Z5380,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1553,Z6903,Z1553,Z1553⟩,(R u12 Z2261 12),Z3566⟩,⟨⟨(R u80 Z804 80),(R Z5760 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1762,Z7253,Z1762,Z1762⟩,(R u121 Z2538 121),Z3825⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5001 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z6386,Z1129,Z1129⟩,Z1975,Z2850⟩,⟨⟨(R u7 Z316 7),(R (R Z5138 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,(R Z6747 u74 74),Z1369,Z1369⟩,Z2183,Z3353⟩,⟨⟨(R u12 Z556 12),(R Z5470 u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1601 u127 127),(R Z7039 u74 74),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u109 Z2323 109),Z3635⟩,⟨⟨(R u65 Z853 65),(R Z5801 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,Z7325,Z1813,Z1813⟩,Z2613,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5064 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z6470,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2013 71),(R u121 Z2953 121)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z6839,Z1391,Z1391⟩,Z2220,Z3425⟩,⟨⟨(R u109 Z644 109),(R (R Z5651 u120 120) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1675 1),(R Z7114 u74 74),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 Z2393 126),Z3690⟩,⟨⟨(R Z913 u84 84),(R (R Z5870 u120 120) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u52 52),Z7596,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2655,Z4264⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5087 u20 20) u84 84) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6558,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2054,(R u121 Z3048 121)⟩,⟨⟨Z387,(R (R (R Z5189 u20 20) u84 84) u127 127),Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),Z6880,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2240,Z3501⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5691,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1735,Z7203,Z1735,Z1735⟩,(R Z2452 u127 127),Z3776⟩,⟨⟨Z969,Z6018,Z969,Z969⟩,⟨(R u116 Z1863 116),Z7747,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2719,(R Z4412 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4914 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,Z6190,Z1108,Z1108⟩,Z1956,(R u126 Z2816 126)⟩,⟨⟨Z291,(R (R Z5121 u20 20) u84 84),Z291,Z291⟩,⟨(R (R Z1314 u30 30) u58 58),Z6719,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u121 Z2123 121),(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z535,Z5401,Z535,Z535⟩,⟨Z1565,Z6911,Z1565,Z1565⟩,Z2273,Z3572⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5772,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1767,Z7261,Z1767,Z1767⟩,Z2556,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5019,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z6406,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1984 7),(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u71 Z320 71),(R (R Z5144 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,Z6759,Z1375,Z1375⟩,(R Z2188 u74 74),Z3373⟩,⟨⟨(R u12 Z566 12),(R Z5502 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1605 u127 127),(R Z7048 u74 74),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R u109 Z2344 109) u125 125),Z3647⟩,⟨⟨Z864,Z5839,Z864,Z864⟩,⟨Z1817,Z7524,Z1817,Z1817⟩,(R Z2635 u52 52),(R (R Z4164 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z6498,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2021 71),(R u121 Z2961 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z5174 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u12 Z1397 12),Z6843,(R u12 Z1397 12),(R u12 Z1397 12)⟩,Z2225,Z3439⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5662 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z7130 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2408,Z3707⟩,⟨⟨(R Z938 u20 20),(R Z5958 u74 74),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 Z1847 116),Z7605,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2659,Z4316⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5092 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),Z6582,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2067,Z3071⟩,⟨⟨(R u65 Z424 65),Z5212,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z6888 u74 74),Z1461,Z1461⟩,Z2244,Z3517⟩,⟨⟨(R u71 Z742 71),Z5698,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z7218,Z1744,Z1744⟩,(R u80 Z2484 80),Z3783⟩,⟨⟨Z1046,Z6058,Z1046,Z1046⟩,⟨Z1894,Z7754,Z1894,Z1894⟩,(R (R Z2741 u54 54) u61 61),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1115,Z6354,Z1115,Z1115⟩,Z1962,Z2826⟩,⟨⟨Z296,(R (R Z5127 u20 20) u84 84),Z296,Z296⟩,⟨(R (R Z1339 u74 74) u94 94),Z6725,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,Z2136,Z3318⟩,⟨⟨(R Z543 u76 76),(R Z5415 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1579,Z6961,Z1579,Z1579⟩,Z2280,Z3594⟩,⟨⟨(R u1 Z817 1),(R Z5782 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,Z7267,Z1789,Z1789⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5054 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z6426,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1992 7),(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z325 71),(R (R Z5150 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,Z6795,Z1381,Z1381⟩,Z2198,Z3382⟩,⟨⟨(R Z621 u45 45),Z5544,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u80 Z1638 80),(R Z7084 u74 74),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u126 (R u109 Z2377 109) 126),Z3658⟩,⟨⟨Z895,(R Z5846 u127 127),Z895,Z895⟩,⟨Z1822,Z7578,Z1822,Z1822⟩,(R u116 Z2644 116),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5075 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1205 u20 20),Z6514,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2030,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u12 Z1413 12),Z6856,(R u12 Z1413 12),(R u12 Z1413 12)⟩,Z2232,Z3446⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5670,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1704 65),(R Z7148 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2425 u45 45),Z3715⟩,⟨⟨Z943,Z5986,Z943,Z943⟩,⟨(R u116 Z1852 116),Z7651,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2700 116),Z4348⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5097 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),Z6618,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2078,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z431 65),(R Z5295 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R Z6892 u74 74),Z1485,Z1485⟩,(R u12 Z2249 12),Z3524⟩,⟨⟨(R u71 Z749 71),(R (R Z5706 u120 120) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z7228,Z1753,Z1753⟩,(R u80 Z2493 80),Z3803⟩,⟨⟨Z1072,Z6098,Z1072,Z1072⟩,⟨Z1903,Z7798,Z1903,Z1903⟩,Z2757,(R Z4619 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4950,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),Z6370,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z1969,Z2832⟩,⟨⟨(R u7 Z309 7),(R (R Z5134 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1347,(R Z6738 u74 74),Z1347,Z1347⟩,(R (R Z2161 u46 46) u58 58),Z3326⟩,⟨⟨(R u12 Z549 12),Z5448,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1584,Z6995,Z1584,Z1584⟩,(R Z2291 u76 76),Z3611⟩,⟨⟨(R u65 Z845 65),(R (R Z5787 u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,Z7278,Z1796,Z1796⟩,(R u116 Z2598 116),Z4060⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5058 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),Z6446,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1997 7),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z331 71),(R (R Z5155 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1387,Z6811,Z1387,Z1387⟩,Z2212,Z3388⟩,⟨⟨Z628,(R Z5597 u127 127),Z628,Z628⟩,⟨Z1659,(R Z7091 u74 74),Z1659,Z1659⟩,(R u126 Z2386 126),Z3666⟩,⟨⟨Z909,(R Z5850 u120 120),Z909,Z909⟩,⟨Z1829,Z7591,Z1829,Z1829⟩,(R u116 Z2648 116),(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5082 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1210,Z6538,Z1210,Z1210⟩,Z2044,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1427,Z6864,Z1427,Z1427⟩,Z2236,Z3489⟩,⟨⟨(R u7 Z720 7),(R Z5679 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z7175,Z1724,Z1724⟩,(R u109 Z2429 109),Z3756⟩,⟨⟨(R Z964 u84 84),Z6002,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,Z7741,Z1859,Z1859⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),Z4388⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5102 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),Z6642,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2082 u120 120),Z3231⟩,⟨⟨(R u12 Z454 12),Z5353,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6896 u74 74),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u12 Z2255 12),Z3547⟩,⟨⟨(R u80 Z794 80),Z5732,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1758,Z7248,Z1758,Z1758⟩,(R u57 Z2509 57),Z3821⟩,⟨⟨Z1076,(R Z6126 u74 74),Z1076,Z1076⟩,Z1924,(R Z2766 u125 125),(R Z4720 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4909 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6154 u74 74),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1951,(R u126 Z2806 126)⟩,⟨⟨Z269,(R (R (R Z5114 u20 20) u84 84) u127 127),Z269,Z269⟩,⟨(R (R Z1310 u30 30) u58 58),Z6698,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u121 Z2117 121),(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u12 Z500 12),(R Z5381 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1556,Z6905,Z1556,Z1556⟩,(R u12 Z2262 12),Z3568⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5768,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1763,Z7254,Z1763,Z1763⟩,(R u121 Z2544 121),Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5012,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z6390,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1976,Z2851⟩,⟨⟨(R u7 Z317 7),(R (R Z5141 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,Z6754,Z1370,Z1370⟩,(R Z2185 u74 74),Z3357⟩,⟨⟨(R u12 Z560 12),Z5488,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R Z1602 u127 127),(R Z7041 u74 74),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u109 Z2332 109),Z3642⟩,⟨⟨(R u65 Z854 65),(R Z5808 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z7491,Z1814,Z1814⟩,Z2629,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5066 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),Z6482,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2016 71),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,Z6840,Z1392,Z1392⟩,Z2222,Z3427⟩,⟨⟨Z646,(R Z5652 u127 127),Z646,Z646⟩,⟨(R u65 Z1689 65),(R Z7117 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2394 126),Z3691⟩,⟨⟨(R Z914 u84 84),(R Z5871 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1842 u52 52),Z7598,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2656,Z4276⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5088 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6566,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2055,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z6884 u74 74),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,Z2241,Z3503⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5692 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1740,Z7204,Z1740,Z1740⟩,Z2454,Z3778⟩,⟨⟨Z1023,Z6026,Z1023,Z1023⟩,⟨(R u116 Z1864 116),Z7749,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2735,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4915 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1109,Z6214,Z1109,Z1109⟩,Z1957,(R u126 Z2818 126)⟩,⟨⟨Z293,(R (R (R Z5124 u20 20) u84 84) u120 120),Z293,Z293⟩,⟨Z1316,Z6720,Z1316,Z1316⟩,(R u121 Z2125 121),(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z538,(R Z5402 u127 127),Z538,Z538⟩,⟨Z1566,Z6912,Z1566,Z1566⟩,Z2274,Z3585⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5773 u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1773,Z7264,Z1773,Z1773⟩,Z2560,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5020 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),Z6410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1986 7),(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1376,Z6760,Z1376,Z1376⟩,Z2189,Z3375⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R (R Z5507 u120 120) u127 127),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨Z1606,(R Z7049 u74 74),Z1606,Z1606⟩,(R (R u109 Z2345 109) u125 125),Z3649⟩,⟨⟨Z882,(R Z5840 u120 120),Z882,Z882⟩,⟨Z1818,Z7541,Z1818,Z1818⟩,(R u116 Z2640 116),(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5071 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,Z6502,Z1177,Z1177⟩,(R u71 Z2022 71),(R u121 Z2962 121)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u12 Z1400 12),Z6844,(R u12 Z1400 12),(R u12 Z1400 12)⟩,Z2226,Z3441⟩,⟨⟨(R u80 Z680 80),Z5663,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1698 65),(R Z7132 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2411,Z3710⟩,⟨⟨(R Z940 u20 20),Z5962,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,Z7607,Z1848,Z1848⟩,Z2665,Z4328⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5093 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1242 57),Z6602,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2069,(R u116 Z3105 116)⟩,⟨⟨(R u65 Z427 65),Z5270,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6889 u74 74),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2245,Z3519⟩,⟨⟨(R u71 Z745 71),(R Z5699 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z7223,Z1746,Z1746⟩,Z2485,Z3786⟩,⟨⟨Z1049,Z6062,Z1049,Z1049⟩,⟨(R Z1895 u45 45),Z7759,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R (R Z2744 u54 54) u61 61),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4922,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1118,Z6358,Z1118,Z1118⟩,Z1963,Z2827⟩,⟨⟨Z297,(R (R Z5128 u20 20) u84 84),Z297,Z297⟩,⟨(R (R Z1340 u74 74) u94 94),Z6726,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,Z2151,Z3319⟩,⟨⟨(R Z544 u76 76),(R (R Z5416 u120 120) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1580,Z6978,Z1580,Z1580⟩,Z2282,Z3606⟩,⟨⟨(R u1 Z823 1),(R Z5783 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z7268,Z1790,Z1790⟩,(R u116 Z2587 116),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5055 u120 120) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z6430,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1993 7),(R Z2877 u127 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z5151 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,Z6796,Z1384,Z1384⟩,Z2200,Z3384⟩,⟨⟨(R Z623 u45 45),(R Z5548 u120 120),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u80 Z1640 80),(R Z7085 u74 74),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u126 (R u109 Z2380 109) 126),Z3661⟩,⟨⟨Z899,(R Z5847 u120 120),Z899,Z899⟩,⟨Z1823,Z7588,Z1823,Z1823⟩,(R u116 Z2645 116),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5077 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1206,Z6518,Z1206,Z1206⟩,Z2038,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z5181 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1416 u20 20),Z6857,(R Z1416 u20 20),(R Z1416 u20 20)⟩,Z2233,Z3447⟩,⟨⟨Z705,(R Z5671 u127 127),Z705,Z705⟩,⟨Z1706,(R Z7154 u74 74),Z1706,Z1706⟩,Z2426,Z3716⟩,⟨⟨Z956,Z5990,Z956,Z956⟩,⟨(R u116 Z1854 116),Z7659,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 Z2706 116),Z4356⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5098 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),Z6626,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2079 u120 120),(R u126 Z3205 126)⟩,⟨⟨(R Z436 u74 74),Z5296,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1487,(R Z6893 u74 74),Z1487,Z1487⟩,(R u12 Z2251 12),Z3534⟩,⟨⟨(R u71 Z751 71),Z5710,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z7234,Z1755,Z1755⟩,(R u80 Z2495 80),Z3805⟩,⟨⟨Z1073,(R Z6102 u74 74),Z1073,Z1073⟩,⟨(R u109 Z1905 109),Z7799,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2758,(R Z4620 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4951 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),Z6374,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z1972,Z2836⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1349,(R Z6739 u74 74),Z1349,Z1349⟩,(R (R Z2162 u46 46) u58 58),Z3328⟩,⟨⟨(R u12 Z550 12),(R Z5451 u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1590,Z6996,Z1590,Z1590⟩,(R Z2292 u76 76),Z3613⟩,⟨⟨(R u65 Z847 65),(R Z5788 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,Z7283,Z1799,Z1799⟩,(R u116 Z2599 116),Z4068⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5059 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),Z6450,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u71 Z2007 71),(R u121 Z2949 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,Z6813,Z1388,Z1388⟩,Z2213,Z3390⟩,⟨⟨Z631,(R Z5635 u120 120),Z631,Z631⟩,⟨(R u1 Z1663 1),(R Z7097 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2388 126),Z3668⟩,⟨⟨Z910,(R (R Z5851 u120 120) u127 127),Z910,Z910⟩,⟨Z1831,Z7592,Z1831,Z1831⟩,(R u116 Z2649 116),(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5083 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1222,Z6542,Z1222,Z1222⟩,Z2047,(R u57 Z3034 57)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1433,Z6865,Z1433,Z1433⟩,Z2237,Z3495⟩,⟨⟨(R u7 Z722 7),Z5687,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z7178,Z1726,Z1726⟩,Z2432,Z3757⟩,⟨⟨(R Z966 u84 84),Z6006,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1860 116),Z7742,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 (R Z2716 u84 84) 116),Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5106 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z6650,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2083,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u12 Z456 12),Z5373,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6897 u74 74),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u12 Z2257 12),Z3550⟩,⟨⟨(R u80 Z798 80),(R Z5740 u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1759,Z7249,Z1759,Z1759⟩,(R u57 Z2512 57),Z3822⟩,⟨⟨Z1077,(R Z6130 u74 74),Z1077,Z1077⟩,Z1925,(R Z2767 u125 125),(R (R Z4726 u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4910 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R Z6166 u74 74),Z1103,Z1103⟩,Z1953,(R u126 Z2807 126)⟩,⟨⟨Z270,(R (R Z5117 u20 20) u84 84),Z270,Z270⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6713 u74 74),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2119 121),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u12 Z503 12),Z5388,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1557,Z6906,Z1557,Z1557⟩,Z2269,Z3569⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5770,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1764,Z7256,Z1764,Z1764⟩,(R u121 Z2547 121),Z3833⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5014,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z6398,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1977,Z2863⟩,⟨⟨(R u71 Z318 71),(R (R Z5142 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,Z6755,Z1372,Z1372⟩,(R Z2186 u74 74),Z3359⟩,⟨⟨(R u12 Z561 12),(R Z5496 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1603 u127 127),(R Z7043 u74 74),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u109 Z2336 109),Z3644⟩,⟨⟨(R u65 Z856 65),(R Z5810 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,Z7508,Z1815,Z1815⟩,Z2632,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5068 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z6490,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2018 71),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z5172 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,Z6841,Z1393,Z1393⟩,Z2223,Z3430⟩,⟨⟨Z652,Z5657,Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z7128 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2401,Z3694⟩,⟨⟨(R Z916 u84 84),(R (R Z5872 u120 120) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1845,Z7601,Z1845,Z1845⟩,Z2657,Z4280⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5089 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6570,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2057,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5191 u20 20) u84 84) u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z6885 u74 74),Z1447,Z1447⟩,Z2242,Z3505⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5695 u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1741,Z7211,Z1741,Z1741⟩,Z2459,Z3780⟩,⟨⟨Z1032,(R Z6030 u74 74),Z1032,Z1032⟩,⟨Z1871,Z7750,Z1871,Z1871⟩,Z2738,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4917 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1112,Z6218,Z1112,Z1112⟩,Z1960,(R Z2821 u120 120)⟩,⟨⟨Z294,(R (R Z5125 u20 20) u84 84),Z294,Z294⟩,⟨(R Z1336 u94 94),Z6721,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 (R u109 Z2126 109) 121),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R Z540 u76 76),(R Z5409 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1574,Z6913,Z1574,Z1574⟩,Z2276,Z3589⟩,⟨⟨Z811,(R Z5776 u120 120),Z811,Z811⟩,⟨Z1787,Z7265,Z1787,Z1787⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3866⟩⟩,⟨⟨⟨Z35,Z5027,Z35,Z35⟩,⟨(R u7 Z1143 7),Z6418,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u7 Z1987 7),(R Z2874 u120 120)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1377,Z6763,Z1377,Z1377⟩,Z2194,Z3376⟩,⟨⟨Z599,(R Z5529 u120 120),Z599,Z599⟩,⟨Z1611,(R Z7052 u74 74),Z1611,Z1611⟩,(R (R u109 Z2346 109) u125 125),Z3651⟩,⟨⟨(R Z885 u20 20),(R Z5842 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1819,Z7568,Z1819,Z1819⟩,(R u116 Z2642 116),(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1182,Z6506,Z1182,Z1182⟩,(R u71 Z2023 71),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5176 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u12 Z1406 12),Z6845,(R u12 Z1406 12),(R u12 Z1406 12)⟩,Z2228,Z3443⟩,⟨⟨(R u80 Z682 80),Z5665,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1700 65),(R Z7133 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2418,Z3712⟩,⟨⟨(R Z941 u20 20),Z5974,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1849,Z7613,Z1849,Z1849⟩,(R u116 Z2694 116),Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5095 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z6610,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2074,(R u116 Z3117 116)⟩,⟨⟨(R u65 Z428 65),(R Z5274 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6890 u74 74),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u12 Z2246 12),Z3521⟩,⟨⟨(R u71 Z746 71),(R Z5701 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,Z7226,Z1749,Z1749⟩,(R u80 Z2487 80),Z3789⟩,⟨⟨Z1060,Z6074,Z1060,Z1060⟩,⟨(R Z1897 u45 45),Z7762,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2748,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4940,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1121,Z6362,Z1121,Z1121⟩,Z1966,Z2828⟩,⟨⟨(R u7 Z304 7),(R (R Z5131 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R Z6731 u74 74),Z1341,Z1341⟩,(R (R Z2157 u46 46) u58 58),Z3321⟩,⟨⟨Z545,(R Z5417 u127 127),Z545,Z545⟩,⟨Z1581,Z6988,Z1581,Z1581⟩,Z2285,Z3608⟩,⟨⟨(R u65 Z840 65),Z5784,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z7273,Z1791,Z1791⟩,(R u116 Z2589 116),(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5056 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),Z6434,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1995 7),Z2888⟩,⟨⟨(R u71 Z329 71),(R (R Z5153 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,Z6808,Z1385,Z1385⟩,Z2206,Z3385⟩,⟨⟨(R Z625 u45 45),Z5566,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u80 Z1649 80),(R Z7087 u74 74),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u126 (R u109 Z2382 109) 126),Z3663⟩,⟨⟨Z907,Z5848,Z907,Z907⟩,⟨Z1825,Z7589,Z1825,Z1825⟩,(R u116 Z2646 116),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5078 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1207 u20 20),Z6530,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2041,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1421,Z6858,Z1421,Z1421⟩,Z2234,Z3449⟩,⟨⟨(R u7 Z716 7),(R Z5677 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z7158 u74 74),Z1712,Z1712⟩,(R Z2427 u45 45),Z3753⟩,⟨⟨Z958,Z5994,Z958,Z958⟩,⟨(R u116 Z1856 116),Z7688,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R (R u116 Z2713 116) u120 120),Z4380⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),Z6634,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2080 u120 120),(R u126 Z3207 126)⟩,⟨⟨(R u12 Z452 12),(R Z5297 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1490,(R Z6894 u74 74),Z1490,Z1490⟩,(R u12 Z2252 12),Z3545⟩,⟨⟨(R u80 Z787 80),(R Z5714 u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1756,Z7238,Z1756,Z1756⟩,(R u80 Z2498 80),Z3806⟩,⟨⟨Z1074,(R Z6114 u74 74),Z1074,Z1074⟩,⟨(R u109 Z1914 109),Z7808,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2761,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4952,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u94 94),Z6378,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z1973,Z2848⟩,⟨⟨(R u7 Z314 7),(R (R Z5136 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z6743 u74 74),Z1358,Z1358⟩,Z2164,Z3351⟩,⟨⟨(R u12 Z554 12),(R Z5453 u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1591,Z7017,Z1591,Z1591⟩,(R Z2293 u76 76),Z3620⟩,⟨⟨(R u65 Z849 65),(R Z5799 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z7289,Z1805,Z1805⟩,(R u116 Z2602 116),Z4084⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5060 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),Z6462,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2010 71),(R u121 Z2951 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z5158 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1389,Z6818,Z1389,Z1389⟩,Z2217,Z3422⟩,⟨⟨(R u109 Z632 109),(R Z5637 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1666 1),(R Z7107 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2390 126),Z3670⟩,⟨⟨(R Z911 u84 84),(R Z5852 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1833,Z7593,Z1833,Z1833⟩,Z2651,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5085 u20 20) u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1229 u84 84),Z6550,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2052,(R u121 Z3046 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z5187 u20 20) u84 84) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6869,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2238,Z3498⟩,⟨⟨(R u7 Z723 7),Z5689,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z7182,Z1729,Z1729⟩,(R u109 Z2438 109),Z3763⟩,⟨⟨(R Z967 u84 84),Z6010,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1861 116),Z7743,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z4404⟩⟩,⟨⟨⟨Z247,(R (R Z5108 u20 20) u84 84),Z247,Z247⟩,⟨(R u121 Z1279 121),Z6654,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2086 57),(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z459,Z5375,Z459,Z459⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6898 u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u12 Z2258 12),Z3563⟩,⟨⟨(R u80 Z799 80),Z5754,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1760,Z7250,Z1760,Z1760⟩,(R u57 Z2518 57),Z3823⟩,⟨⟨Z1079,(R Z6138 u74 74),Z1079,Z1079⟩,Z1928,(R Z2770 u125 125),(R (R Z4728 u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4911 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,Z6178,Z1106,Z1106⟩,Z1954,(R u126 Z2815 126)⟩,⟨⟨Z288,(R (R Z5118 u20 20) u84 84),Z288,Z288⟩,⟨(R (R Z1313 u30 30) u58 58),Z6717,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 (R u109 Z2121 109) 121),(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z519,(R Z5400 u120 120),Z519,Z519⟩,⟨Z1560,Z6909,Z1560,Z1560⟩,Z2271,Z3570⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5771 u120 120),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1765,Z7257,Z1765,Z1765⟩,(R u121 Z2548 121),Z3835⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5018 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z6402,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u7 Z1981 7),Z2864⟩,⟨⟨(R u71 Z319 71),(R (R Z5143 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,Z6756,Z1373,Z1373⟩,(R Z2187 u74 74),Z3372⟩,⟨⟨(R u12 Z562 12),(R Z5500 u120 120),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R Z1604 u127 127),(R Z7044 u74 74),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R u109 Z2342 109) u125 125),Z3645⟩,⟨⟨Z859,(R (R Z5815 u120 120) u127 127),Z859,Z859⟩,⟨Z1816,Z7518,Z1816,Z1816⟩,(R Z2634 u52 52),(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5069 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),Z6494,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2019 71),(R u121 Z2957 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5173 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1394,Z6842,Z1394,Z1394⟩,Z2224,Z3433⟩,⟨⟨Z657,(R Z5660 u120 120),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z7129 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2407,Z3696⟩,⟨⟨Z917,Z5954,Z917,Z917⟩,⟨Z1846,Z7604,Z1846,Z1846⟩,Z2658,Z4308⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5091 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,Z6574,Z1235,Z1235⟩,Z2061,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,(R Z6887 u74 74),Z1458,Z1458⟩,Z2243,Z3506⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5697 u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1743,Z7217,Z1743,Z1743⟩,(R u64 Z2462 64),Z3782⟩,⟨⟨Z1044,Z6046,Z1044,Z1044⟩,⟨(R Z1893 u45 45),Z7753,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R Z2740 u54 54) u61 61),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z6350,Z1114,Z1114⟩,Z1961,Z2825⟩,⟨⟨Z295,(R (R (R Z5126 u20 20) u84 84) u127 127),Z295,Z295⟩,⟨(R (R Z1337 u74 74) u94 94),Z6723,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R u121 (R u109 Z2128 109) 121),Z3317⟩,⟨⟨(R Z541 u76 76),(R Z5411 u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1578,Z6955,Z1578,Z1578⟩,Z2279,Z3591⟩,⟨⟨(R u1 Z814 1),(R Z5780 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z7266,Z1788,Z1788⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5050 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z6422,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u7 Z1990 7),(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z324 71),(R (R Z5148 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,Z6794,Z1378,Z1378⟩,Z2196,Z3380⟩,⟨⟨Z620,Z5533,Z620,Z620⟩,⟨Z1637,(R Z7083 u74 74),Z1637,Z1637⟩,(R (R u109 Z2347 109) u125 125),Z3653⟩,⟨⟨(R Z887 u20 20),(R Z5844 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,Z7577,Z1820,Z1820⟩,(R u116 Z2643 116),(R (R Z4176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5073 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1203 u20 20),Z6510,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2024,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u12 Z1410 12),Z6847,(R u12 Z1410 12),(R u12 Z1410 12)⟩,Z2230,Z3445⟩,⟨⟨(R u80 Z693 80),(R Z5669 u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1701 65),(R Z7136 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2423 u45 45),Z3713⟩,⟨⟨(R Z942 u20 20),Z5978,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 Z1850 116),Z7639,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2695 116),Z4336⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5096 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),Z6614,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2077 u120 120),(R Z3120 u128 128)⟩,⟨⟨(R u65 Z430 65),Z5292,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z6891 u74 74),Z1484,Z1484⟩,Z2248,Z3522⟩,⟨⟨(R u71 Z748 71),(R Z5704 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z7227,Z1752,Z1752⟩,(R u80 Z2489 80),Z3801⟩,⟨⟨Z1070,Z6082,Z1070,Z1070⟩,⟨(R u109 Z1899 109),Z7771,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2755,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4949 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),Z6366,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z1968,Z2830⟩,⟨⟨(R u7 Z306 7),(R (R Z5132 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1346,(R Z6734 u74 74),Z1346,Z1346⟩,(R (R Z2159 u46 46) u58 58),Z3322⟩,⟨⟨(R u12 Z548 12),Z5421,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1582,Z6993,Z1582,Z1582⟩,(R Z2290 u76 76),Z3610⟩,⟨⟨(R u65 Z843 65),(R Z5786 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,Z7274,Z1792,Z1792⟩,(R u116 Z2590 116),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5057 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),Z6438,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1996 7),(R u57 Z2945 57)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,Z6810,Z1386,Z1386⟩,Z2207,Z3386⟩,⟨⟨Z626,(R Z5574 u120 120),Z626,Z626⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7090 u74 74),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u126 (R u109 Z2384 109) 126),Z3665⟩,⟨⟨Z908,(R Z5849 u127 127),Z908,Z908⟩,⟨Z1827,Z7590,Z1827,Z1827⟩,(R u116 Z2647 116),(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5081 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1208 u20 20),Z6534,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2042,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z5183 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1424,Z6859,Z1424,Z1424⟩,Z2235,Z3456⟩,⟨⟨(R u7 Z719 7),Z5678,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z7163 u74 74),Z1723,Z1723⟩,(R u109 Z2428 109),Z3754⟩,⟨⟨Z961,Z5998,Z961,Z961⟩,⟨(R u116 Z1858 116),Z7740,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z4384⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),Z6638,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2081 u120 120),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u12 Z453 12),(R (R Z5311 u120 120) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6895 u74 74),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2254,Z3546⟩,⟨⟨(R u80 Z788 80),(R Z5722 u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1757,Z7244,Z1757,Z1757⟩,(R Z2501 u128 128),Z3818⟩,⟨⟨Z1075,(R Z6118 u74 74),Z1075,Z1075⟩,⟨Z1920,Z7823,Z1920,Z1920⟩,Z2764,(R Z4684 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4992,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u94 94),Z6382,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z1974,Z2849⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1364,(R Z6744 u74 74),Z1364,Z1364⟩,Z2173,Z3352⟩,⟨⟨(R u12 Z555 12),Z5468,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1600,(R Z7037 u74 74),Z1600,Z1600⟩,(R Z2294 u76 76),Z3633⟩,⟨⟨(R u65 Z851 65),Z5800,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z7322,Z1808,Z1808⟩,Z2611,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5063 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),Z6466,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2012 71),(R u121 Z2952 121)⟩,⟨⟨Z334,(R (R Z5160 u20 20) u84 84),Z334,Z334⟩,⟨Z1390,Z6825,Z1390,Z1390⟩,Z2219,Z3424⟩,⟨⟨(R u109 Z635 109),(R Z5650 u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1672 1),(R Z7113 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2391 126),Z3689⟩,⟨⟨(R Z912 u84 84),(R (R Z5861 u120 120) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1836,Z7594,Z1836,Z1836⟩,Z2652,Z4256⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5086 u20 20) u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6554,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2053,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5188 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6874,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2239,Z3500⟩,⟨⟨(R u7 Z725 7),(R Z5690 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,Z7184,Z1734,Z1734⟩,(R u109 Z2440 109),Z3775⟩,⟨⟨(R Z968 u84 84),Z6014,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1862,Z7744,Z1862,Z1862⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),Z4408⟩⟩,⟨⟨⟨Z267,(R (R Z5111 u20 20) u84 84),Z267,Z267⟩,⟨(R u121 Z1280 121),Z6670,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2112 121),(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z493,(R Z5379 u120 120),Z493,Z493⟩,⟨(R Z1499 u125 125),(R Z6900 u74 74),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u12 Z2260 12),Z3564⟩,⟨⟨(R u80 Z800 80),Z5759,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1761,Z7252,Z1761,Z1761⟩,(R u121 Z2535 121),Z3824⟩,⟨⟨Z1082,(R Z6142 u74 74),Z1082,Z1082⟩,Z1931,(R Z2771 u125 125),(R (R Z4904 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24387 ok24387)
