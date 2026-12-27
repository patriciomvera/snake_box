import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s35855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 8781695128555888640080) (lf 57349)) (node (lf 10625756967207516225552) (lf 7822230220953321111580) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 8855491103254022799424) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 7305658332095684329492) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 1116978478555529244) (lf 1663115) (lf 1663115)) (node (lf 7046832137) (lf 8855274919476792344620) (lf 7046832137) (lf 7046832137)) (node (lf 182524299550732) (lf 9150666042126304673878) (lf 182524299550732) (lf 182524299550732)) (node (lf 1941677) (lf 765696602806763546) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 100062001020939) (lf 14161191059) (lf 14161191059)) (node (lf 3288702993) (lf 918833286473154612) (lf 3288702993) (lf 3288702993)) (node (lf 14698569875) (lf 747672308692598792) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 7305676355290286866468) (lf 1941725) (lf 1941725))) (node (node (lf 102814874558611) (lf 112159514951756) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 7896071256936496496698) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350219) (lf 7010483400919983849484) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162411) (lf 1044928579018031146) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 864776895194464284) (lf 15235063971) (lf 15235063971)) (node (lf 1745029) (lf 1117010363385823304) (lf 1745029) (lf 1745029)) (node (lf 131407143526567) (lf 8560226080294565445652) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980976582794) (lf 94567328907308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082649251) (lf 9150503889449974857772) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 9150666053121420951658) (lf 6376005711) (lf 6376005711)) (node (lf 16040943847) (lf 972862187813404698) (lf 16040943847) (lf 16040943847))) (node (node (lf 99516339626131) (lf 981886982677020730) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 1080962874132398132) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 972852292208689160) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 972867685371543588) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635340) (lf 1117009265149542484) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107381) (lf 9150539925943575281722) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 7453250294686092181516) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 909831583300042800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 9150503880653881835548) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 9150548943038434689100) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145191) (lf 765694403246637078) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695883) (lf 918833285130780683) (lf 1695883) (lf 1695883)) (node (lf 1351106279510409228) (lf 9150638997438796218412) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 7674512142180183867400) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488242360368) (lf 87964688711712) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159251) (lf 954868683179196480) (lf 12282159251) (lf 12282159251)) (node (lf 103366241058964) (lf 9150449851752004452406) (lf 103366241058964) (lf 103366241058964)) (node (lf 118211661586583) (lf 8191327221019652587528) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 8560054953404329705510) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 1117012562409111563) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732417495893935505438) (lf 963875879145504832) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1004422578034032798) (lf 1044912086343680012) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211591) (lf 909831583300042808) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 774704907143184412) (lf 1237127) (lf 1237127)) (node (lf 2617548809) (lf 1116978477548699676) (lf 2617548809) (lf 2617548809)) (node (lf 129206509478091) (lf 1053958868151566420) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962027) (lf 8560262110191096102934) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 1116991671687872523) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 7527136372163099492404) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 720650710391455752) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1859763) (lf 7969885240535582031904) (lf 1859763) (lf 1859763))) (node (node (lf 14563942537) (lf 1116998269764829248) (lf 14563942537) (lf 14563942537)) (node (lf 104465887019158) (lf 8486466144289054965814) (lf 104465887019158) (lf 104465887019158)) (node (lf 66526426865737) (lf 8191029985643268849676) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 1071947978161717286) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 1117019160485757030) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 9150539929242110165056) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772475619) (lf 7305604288900155785236) (lf 15772475619) (lf 15772475619)) (node (lf 3244369) (lf 1044957166320730168) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 7822239228152575868956) (lf 12953329823) (lf 12953329823)) (node (lf 1859779) (lf 981896874993221704) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 765693303735009300) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 810742500255236140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10920940896786848186376) (lf 864785692898099244) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14832738507) (lf 8855473103149164445786) (lf 14832738507) (lf 14832738507)) (node (lf 61030076833871) (lf 7674611231267590848538) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013756563) (lf 1080963975456096310) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 8486457135990288580660) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 7674593206973476683784) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16040845503) (lf 8560054952304818077732) (lf 16040845503) (lf 16040845503))) (node (node (lf 120409073868947) (lf 1117004865827602443) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559963) (lf 9150449853951027707962) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 738667308461096972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 999892582073303082) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3441003) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 8486367050803601473564) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 126450683084872) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071984270166999206) (lf 6272586621870053474326) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 253963) (lf 1116987274648551468) (lf 253963) (lf 253963)) (node (lf 8633913991695816810634) (lf 963864884700430380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 6051162634893771505672) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 7969903251635556663322) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147990677) (lf 1035930178205564986) (lf 12147990677) (lf 12147990677)) (node (lf 31339638464533) (lf 8855491096656953032756) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 891787497708126216) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 7969885242734605287460) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638235) (lf 117654187327499) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 981886979791339578) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 76969572433932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 1044943972181000240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 6912598055) (lf 8634031075386093895708) (lf 6912598055) (lf 6912598055)) (node (lf 57730333810761) (lf 1053954470105055308) (lf 57730333810761) (lf 57730333810761)) (node (lf 136355549880550) (lf 909809593067372566) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1433759) (lf 963869282075574283) (lf 1433759) (lf 1433759)) (node (lf 103915460059277) (lf 7822239241346715402292) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843418185) (lf 6124994647185017716744) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990184) (lf 972865486348222496) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615985488019) (lf 963875879145439243) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 1053942375476953142) (lf 31339772698647) (lf 31339772698647)) (node (lf 972895731106496662) (lf 6124985642184786214924) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244303) (lf 936839987327270950) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615890572) (lf 126453166162016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691405471) (lf 1080969471201968192) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 8560199054298754662412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408201) (lf 972886377069330488) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899086345) (lf 819740903416971292) (lf 4899086345) (lf 4899086345)) (node (lf 7046832167) (lf 9150638988642703196188) (lf 7046832167) (lf 7046832167)) (node (lf 129207314800843) (lf 9150621005030519259220) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458690218) (lf 720660606532976666) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805715085) (lf 837769595577647158) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 864790090944610356) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 8560262115688654241824) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757323341960) (lf 117656804573256) (lf 118757323341960) (lf 118757323341960)) (node (lf 35737953558581) (lf 8855419040162426601526) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043093) (lf 6272586616372495335436) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375389) (lf 7674737338654227218470) (lf 3375389) (lf 3375389))) (node (node (lf 12819095707) (lf 1117021359509012586) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 8855401031261475225664) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 6051252713483388846100) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 7969903275824812474438) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 12953329809) (lf 8855256896282189807644) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 116554675683400) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118569510) (lf 1044916484390125588) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 95118293082253) (lf 864785695783780396) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432077) (lf 1053968763756265568) (lf 14027432077) (lf 14027432077)) (node (lf 132507192090855) (lf 84666153828378) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 29139004465171) (lf 864793387331960843) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 963869282746941492) (lf 3959873587) (lf 3959873587)) (node (lf 14832804051) (lf 8781397851398063046664) (lf 14832804051) (lf 14832804051)) (node (lf 15973728446) (lf 936838887815643172) (lf 15973728446) (lf 15973728446))) (node (node (lf 8043618171440365453450) (lf 981901273039798283) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 102261024423994) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 7969732107153134878732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506477) (lf 8560262121186212380714) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 3557072931) (lf 954848888547246108) (lf 3557072931) (lf 3557072931)) (node (lf 127008023044291) (lf 1053968763756265544) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 6272631657866327261206) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81605370723245044590002182) (lf 819754091852234763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8855419034664868462636) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 630578718380752904) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 738678303040503840) (lf 1974385) (lf 1974385))) (node (node (lf 14295670933) (lf 1116994971229945914) (lf 14295670933) (lf 14295670933)) (node (lf 1387139475112755220) (lf 837769592691966006) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110882003) (lf 1044909887320424456) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178761) (lf 8560262117887677497380) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 1117010364392734806) (lf 121506572230805) (lf 121506572230805)) (node (lf 12684992669) (lf 1053944574500405306) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393488019486) (lf 972854491231944716) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3506491) (lf 1071967769371164720) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 8855401011470265925660) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532535098593321030) (lf 9150621000632472748108) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1630363545429098538) (lf 891795194289520662) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187857) (lf 98965375418420) (lf 1187857) (lf 1187857)) (node (lf 846771849111306380) (lf 8855256909476329340980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553310987325458780586000) (lf 7674521149379438624776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 891800691847659552) (lf 974947) (lf 974947))) (node (node (lf 10134659209) (lf 105562176749632) (lf 10134659209) (lf 10134659209)) (node (lf 93696104730989123407855638) (lf 8855355989767643299894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 7010429357724455305228) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 1071947978161651750) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 131948912312331) (lf 4228128799) (lf 4228128799)) (node (lf 12953575599) (lf 8855355995265201438784) (lf 12953575599) (lf 12953575599)) (node (lf 6510223393) (lf 8560262104693537964044) (lf 6510223393) (lf 6510223393)) (node (lf 3342667) (lf 936859778536783928) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 85770967253020) (lf 1138699) (lf 1138699)) (node (lf 3825606693) (lf 8855247897879028072492) (lf 3825606693) (lf 3825606693)) (node (lf 8634058124478226456714) (lf 8855419057754612645974) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175177963) (lf 7453223280784909303834) (lf 16175177963) (lf 16175177963))) (node (node (lf 14027071633) (lf 100064618414134) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 9150449850652492824628) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 7305649318299359805448) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 747687701855387684) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029859676187) (lf 6443040779) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524816023607) (lf 1080963973644025910) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221012) (lf 7453178237092054122508) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490077) (lf 7969930279830390702118) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 1117024657037197323) (lf 14966841503) (lf 14966841503)) (node (lf 4362543137) (lf 9150566950839874437184) (lf 4362543137) (lf 4362543137)) (node (lf 15906660517) (lf 7010483405318030360596) (lf 15906660517) (lf 15906660517)) (node (lf 3490133) (lf 8191327255104513048646) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 6644129827) (lf 7822257242551085383708) (lf 6644129827) (lf 6644129827)) (node (lf 1745091) (lf 117654187327560) (lf 1745091) (lf 1745091)) (node (lf 131407277777095) (lf 1044916484390191124) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552966797) (lf 954857688331354156) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 1053936877918814252) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898132620) (lf 1117021358502264928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 855768595756941338) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981046450943836164) (lf 918836583665713163) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170899) (lf 8855419039062914973748) (lf 12148170899) (lf 12148170899)) (node (lf 14832803989) (lf 74770549178376) (lf 14832803989) (lf 14832803989)) (node (lf 991297) (lf 855774093315080228) (lf 991297) (lf 991297))) (node (node (lf 18143888236557) (lf 1080980467862077524) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844155546) (lf 9150503897146556252218) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853205) (lf 7453232280287582666764) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 118753161838640) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 1080949679992668188) (lf 11611185315) (lf 11611185315)) (node (lf 1035945575865442438) (lf 1117021358502264904) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047274569) (lf 747680005273993238) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433745) (lf 864790088797028363) (lf 1433745) (lf 1433745)) (node (lf 11068262641749675245580) (lf 1080958476085887020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 6124985639985762959368) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 7453232291282698944544) (lf 7584210993) (lf 7584210993))) (node (node (lf 47832447049751) (lf 105562176553024) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366241173668) (lf 864791190456238134) (lf 103366241173668) (lf 103366241173668)) (node (lf 122610110881943) (lf 7969885227341442498568) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 7453250308979743342630) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 119856096346202) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356211759) (lf 9150620990736868098106) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070927) (lf 909804095509299212) (lf 14967070927) (lf 14967070927)) (node (lf 3277119) (lf 1044953867785797680) (lf 3277119) (lf 3277119)))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 9150566931048665137180) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979639883) (lf 9150548947436481200212) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407546245323) (lf 1044917583901818902) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5435957261) (lf 1053941275965161483) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 8486340042399976734772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595533) (lf 693629113164054536) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 999887084515164192) (lf 811059) (lf 811059))) (node (node (lf 14563860617) (lf 1053947875249963072) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841239) (lf 8486457137089800208438) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 5682272791614206427148) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 936839987327336486) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 136348770959456) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 954868680561950784) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 6125012668180596998164) (lf 1892579) (lf 1892579)) (node (lf 3457357) (lf 1044949469739221048) (lf 3457357) (lf 3457357)))) (node (node (node (lf 614411) (lf 85771235885084) (lf 614411) (lf 614411)) (node (lf 7046897701) (lf 9150404810258172526636) (lf 7046897701) (lf 7046897701)) (node (lf 44535388921869) (lf 1080981565830070358) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974509) (lf 7969741122048971030554) (lf 1974509) (lf 1974509))) (node (node (lf 1812127763) (lf 954863185889493046) (lf 1812127763) (lf 1812127763)) (node (lf 3288719405) (lf 98962489540660) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 8560027915313891016712) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543862660726840) (lf 7674593222366639472676) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85232590831888008332066826) (lf 131948912115723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 8855491097756464660534) (lf 8120639541) (lf 8120639541)) (node (lf 1558297154224275482) (lf 6051252709085342334988) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 93462246850602) (lf 3244321) (lf 3244321))) (node (node (lf 10625612834976808796176) (lf 7822194192156302082076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115624304800) (lf 1116998268757999680) (lf 106115624304800) (lf 106115624304800)) (node (lf 1908901) (lf 738671705970737172) (lf 1908901) (lf 1908901)) (node (lf 3424599) (lf 8191327260602071187536) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 8560289168072744091736) (lf 90117)) (node (lf 10625756967207516209168) (lf 810733701276532764) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1630403) (lf 9150639008433912496192) (lf 1630403) (lf 1630403)) (node (lf 61029942616103) (lf 7453232284685629177876) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 1116978477548142603) (lf 1155085) (lf 1155085)) (node (lf 7046897673) (lf 9150422824656682041388) (lf 7046897673) (lf 7046897673)) (node (lf 14027432139) (lf 1035947767908532314) (lf 14027432139) (lf 14027432139)) (node (lf 15906480301) (lf 7010528444612839030810) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 100064887046198) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 9150503893848021368884) (lf 7583703085) (lf 7583703085)) (node (lf 8043744303020015894674) (lf 7010510420318724866056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941693) (lf 7453250307880231714852) (lf 1941693) (lf 1941693))) (node (node (lf 120407060603027) (lf 1053954470104891403) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 8043645209526441345082) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 7305631306099873546252) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195179) (lf 855777391849963562) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 7822284264148849655836) (lf 11476983971) (lf 11476983971)) (node (lf 116561924341892) (lf 119853210615880) (lf 116561924341892) (lf 116561924341892)) (node (lf 127008828350631) (lf 8191327227616722354196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980775231620) (lf 1035922481624170540) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167022243) (lf 954857685445673004) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 999883785980280858) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108525670547) (lf 102261024309255) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 1116991671688233012) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 999873890375565320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 1044925280483213348) (lf 3260675) (lf 3260675))) (node (node (lf 1279038238836817932) (lf 981902372551442443) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107373) (lf 963872581281824826) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 7969759128750899150860) (lf 14832738461) (lf 14832738461)) (node (lf 3408183) (lf 972881979022753840) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 7896161312436369653788) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 8855419052257054507084) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016103) (lf 8191120063133374562326) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302663) (lf 954862086109429812) (lf 1302663) (lf 1302663)) (node (lf 103915460059301) (lf 9150666019036560490540) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 8559955857719852957704) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 891800691847594016) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642899) (lf 954868679756480523) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 954863182198407222) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 8560262102494514708488) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 91263223595046) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 1117012563684425818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732412989545260630046) (lf 105559559307328) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018385) (lf 7453376395475658784780) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 972881979022753848) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 810733698323546123) (lf 1368199) (lf 1368199)) (node (lf 7046750245) (lf 8634112140179386712092) (lf 7046750245) (lf 7046750245)) (node (lf 120410282221763) (lf 1080980466318442580) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411765419) (lf 6051252716781923729434) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 1116991672963498036) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 7822284277342989189172) (lf 7449485359) (lf 7449485359)) (node (lf 1080978823360118928) (lf 720650710928326664) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1728691) (lf 8560181050895361425440) (lf 1728691) (lf 1728691))) (node (node (lf 87970997764232) (lf 1116998268757737483) (lf 87970997764232) (lf 87970997764232)) (node (lf 100617260679318) (lf 8855401025763917086774) (lf 100617260679318) (lf 100617260679318)) (node (lf 66526963769417) (lf 8559964867118130970636) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 7305766428382346068006) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 963875879816708160) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 7674539170375017906196) (lf 15504007363) (lf 15504007363)) (node (lf 3260753) (lf 1071984262045827128) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 548871) (lf 548871)) (node (lf 10805813393) (lf 819740900531290140) (lf 10805813393) (lf 10805813393)) (node (lf 13624729795) (lf 112156629106760) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 765693304271880212) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017446539126980612) (lf 819749699509993516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 8486367059599694495788) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 9150621008329054142554) (lf 13758980237) (lf 13758980237)) (node (lf 61030076833839) (lf 7969759136447480545306) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8634031088580233429044) (lf 3691421747) (lf 3691421747)) (node (lf 186922681647124) (lf 7969741112153366380552) (lf 186922681647124) (lf 186922681647124)) (node (lf 1949918) (lf 90163711967268) (lf 1949918) (lf 1949918))) (node (node (lf 6862900449933387776138) (lf 1117004867103031372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399583387) (lf 918836583665827898) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 7305649320498383061004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 1044928579018096682) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 8633941003393546321948) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 128649974775880) (lf 56630687899719) (lf 56630687899719)) (node (lf 1044962122311188646) (lf 8191048005539336503318) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 385035) (lf 1116987273641295883) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 8855401020266358947884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 6124949611188743929864) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 7969930273233320935450) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 1053944576715079738) (lf 14295474325) (lf 14295474325)) (node (lf 1387139475112869924) (lf 9150639001836842729524) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215151174) (lf 909801896486043656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 7674755351953225105444) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 117657073090646) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953559197) (lf 8855419042361449857082) (lf 12953559197) (lf 12953559197)) (node (lf 52232909938767) (lf 891789696731316236) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391803) (lf 936859778536783920) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 6912663591) (lf 9150539909450900865052) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852041) (lf 1080976068271931468) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 936831191234248726) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 981883680853491723) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 7896026217641687826484) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 675614714117668872) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990160) (lf 1044923081459892256) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 118209782145171) (lf 981890280943468608) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 1080963973643829302) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917878962077846) (lf 6272559594774731063308) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3260687) (lf 972868784883105830) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 128649974775819) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 1116998268757803072) (lf 12953575611) (lf 12953575611)) (node (lf 6510338081) (lf 8781559983183671934988) (lf 6510338081) (lf 6510338081)) (node (lf 3457353) (lf 999907975236206648) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205138888510980100) (lf 837755296490422283) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3825524745) (lf 9150666010240467468316) (lf 3825524745) (lf 3825524745)) (node (lf 129207314768067) (lf 9150639019429028773972) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458493610) (lf 7010483408616565243930) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 864791193073483830) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 8486367063997741006900) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 6272631650169745866760) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 8560289137286418513952) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757994446984) (lf 119852807815179) (lf 118757994446984) (lf 118757994446984)) (node (lf 3825655861) (lf 9150566945342316298294) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 693631312187310092) (lf 14564384981) (lf 14564384981)) (node (lf 3391773) (lf 7969885243834116915238) (lf 3391773) (lf 3391773))) (node (node (lf 14966579355) (lf 1117021359777448042) (lf 14966579355) (lf 14966579355)) (node (lf 4362592289) (lf 9150548936441364922432) (lf 4362592289) (lf 4362592289)) (node (lf 1908963) (lf 6125039689778361270292) (lf 1908963) (lf 1908963)) (node (lf 3391829) (lf 7969930297422576746566) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 864779649745649808) (lf 9150404801462079504412) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235375299) (lf 1053958868151468104) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563297027211302) (lf 891794094777892884) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112710479126669) (lf 94562832187403) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 954857684640268332) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301325) (lf 1080990361923141728) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194347) (lf 909811792090628122) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004465157) (lf 864793392365174842) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 8855401024664405458996) (lf 12282405043) (lf 12282405043)) (node (lf 14295916693) (lf 765686706665242632) (lf 14295916693) (lf 14295916693)) (node (lf 15973728446) (lf 972867685371478052) (lf 15973728446) (lf 15973728446))) (node (node (lf 8043618172539877081226) (lf 981901276328181844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1080966172667084858) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 8560027917512914272268) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522861) (lf 108856349229104) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 3557138469) (lf 963856087936204828) (lf 3557138469) (lf 3557138469)) (node (lf 963883583311200390) (lf 1080990361923141704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161895) (lf 738672805482364950) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187979) (lf 819754097556504628) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 8559919828922833928200) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913489) (lf 747685502295261216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 1116994970222805003) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996995749) (lf 8855274924974350483510) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 1071931485487300616) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 8781695104366632828964) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 1117010363385823243) (lf 103914386186381) (lf 103914386186381)) (node (lf 7084401006900703232156) (lf 1080966172667281466) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610245099727) (lf 1044912086343614476) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522875) (lf 972891874627551280) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 819750800901554310) (lf 9150548916650155622428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532535098593320968) (lf 9150666036628746534988) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1630363545428901930) (lf 909809593067438102) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1140957193) (lf 1035926879402246196) (lf 1140957193) (lf 1140957193)) (node (lf 1062952877763674276) (lf 9150404814656219037748) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 101553901283135817486237712) (lf 5903651732698609958920) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 909815090625576992) (lf 974931) (lf 974931))) (node (node (lf 14563860629) (lf 105559559241739) (lf 14563860629) (lf 14563860629)) (node (lf 93696104703966975552176150) (lf 9150503894947532996662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 7305577262904345001996) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 855775192826708006) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 131950724382816) (lf 6375612447) (lf 6375612447)) (node (lf 12953575583) (lf 9150503900445091135552) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738332016672) (lf 5682272796012252938260) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375437) (lf 972888576092618808) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106507) (lf 954848892238331932) (lf 106507) (lf 106507)) (node (lf 3288637449) (lf 9150395803058917769260) (lf 3288637449) (lf 3288637449)) (node (lf 8634058123378647646346) (lf 9150566962934502342742) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941739) (lf 6272640667264605274138) (lf 1941739) (lf 1941739))) (node (node (lf 936836693155217544) (lf 918834388602028086) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819226791) (lf 918833285130944564) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 7453223270889304653832) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7010510435711887654948) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 9328918600) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639543) (lf 1116992771199860790) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 7674539165976971395084) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 8560226090190170095654) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 1117024658312331376) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 1035933474257371200) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859749) (lf 7305631310497920057364) (lf 1859749) (lf 1859749)) (node (lf 3539285) (lf 8560262136579375169606) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 837755299040804892) (lf 11208532131) (lf 11208532131)) (node (lf 1745101) (lf 1035945568885194824) (lf 1745101) (lf 1745101)) (node (lf 131407277777063) (lf 7674737328758622568468) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 6346382602072256233604) (lf 963864887586111532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 1080958476085690412) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 1117024657037197408) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 891797393312776218) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312403) (lf 954865381221548043) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 9150566944242804670516) (lf 12550856883) (lf 12550856883)) (node (lf 990910679573217428) (lf 891787497708060680) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 925793) (lf 891802890870915108) (lf 925793) (lf 925793))) (node (node (lf 15944730714125) (lf 1080980466318344203) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 7896161328929044070458) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853197) (lf 8191102043237306908684) (lf 14832853197) (lf 14832853197)) (node (lf 3473717) (lf 122052099375152) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 1116978477548503068) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489704943750) (lf 1117024657037197384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098345) (lf 7305658333195195957270) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695889) (lf 864790093830291508) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458404) (lf 1116987273641721900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 666607514862911496) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7674593220167616217120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256632915856606773254) (lf 105557948629003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103366241173652) (lf 8486367065097252634678) (lf 103366241173652) (lf 103366241173652)) (node (lf 119311441649815) (lf 8560181037701221892104) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 7674611237864660615206) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1080983764853276683) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576148527) (lf 9150639005135377612858) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070879) (lf 936825693676175372) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 1071975465952673840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 102263909990407) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 1035913683048071196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8855419056655101018196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 7305766419586253045782) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 2214731785) (lf 1080962875676033076) (lf 2214731785) (lf 2214731785)) (node (lf 1062952877763625100) (lf 8855274923874838855732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132505178579089) (lf 7453178234893030866952) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 1044923081459957792) (lf 679987) (lf 679987))) (node (node (lf 10805747849) (lf 1080969472745799744) (lf 10805747849) (lf 10805747849)) (node (lf 100617327796375) (lf 8855392018564662329398) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 6051207673089068548108) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 972868784883171366) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 1053968765970890854) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 8486457142587358347328) (lf 12819325087) (lf 12819325087)) (node (lf 1925347) (lf 6272586620770541846548) (lf 1925347) (lf 1925347)) (node (lf 3490125) (lf 999917870841004088) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155211) (lf 1053928083772227612) (lf 1155211) (lf 1155211)) (node (lf 7046733833) (lf 7084387488397454164012) (lf 7046733833) (lf 7046733833)) (node (lf 182524299550794) (lf 1117010363385905238) (lf 182524299550794) (lf 182524299550794)) (node (lf 16175177933) (lf 8191102050933888303130) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 963870384875814966) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 1035926877187407924) (lf 4362477615) (lf 4362477615)) (node (lf 14430134467) (lf 8781388844198808289288) (lf 14430134467) (lf 14430134467)) (node (lf 2040040) (lf 7969741127546529169444) (lf 2040040) (lf 2040040))) (node (node (lf 87421711769747) (lf 131950724382792) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 9150639002936354357302) (lf 8120705081) (lf 8120705081)) (node (lf 1558297154224209946) (lf 6125039685380314759180) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 891806189405732906) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652048) (lf 774704904257503260) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953567392) (lf 8634112159970596012096) (lf 12953567392) (lf 12953567392)) (node (lf 1941669) (lf 738671706507608084) (lf 1941669) (lf 1941669)) (node (lf 3473751) (lf 8560262142076933308496) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 8781695132953935151192) (lf 155653)) (node (lf 10805829789) (lf 9150395794262824747036) (lf 10805829789) (lf 10805829789)) (node (lf 1663171) (lf 9150666030031676768320) (lf 1663171) (lf 1663171)) (node (lf 57731273252903) (lf 7674593213570546450452) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 1116978478823964700) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940896786848202788) (lf 7527136367765052981292) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 121510062301387) (lf 1080983764853325914) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 7305676349792728727578) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 7896161325630509187124) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 7674611236765148987428) (lf 1810621) (lf 1810621))) (node (node (lf 120409073885339) (lf 1080976068271767563) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414162721943142426) (lf 864793389479493690) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733439179) (lf 7969714092754625363980) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244331) (lf 909820588183715882) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 7896071240443822080028) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 1080983764853276744) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143297191) (lf 8560262109091584475156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139275) (lf 1053936880133685292) (lf 139275) (lf 139275)) (node (lf 6862972516324592599178) (lf 8855392013067104190508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 5682227753418909384712) (lf 5302214727) (lf 5302214727)) (node (lf 131407411994799) (lf 1044919782925074458) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136283283) (lf 102261024309259) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 8855473082258443518004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 47834326425623) (lf 1044909887320358920) (lf 47834326425623) (lf 47834326425623)) (node (lf 3285391) (lf 1071946878650089508) (lf 3285391) (lf 3285391))) (node (node (lf 1279039888305586188) (lf 981902375839809622) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107357) (lf 8855401027962940342330) (lf 12685107357) (lf 12685107357)) (node (lf 995415378645057692) (lf 8560054939110678544396) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3424567) (lf 1044939574134423600) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 954848889352650780) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 9150566957436944203852) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803303) (lf 82467130572822) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433735) (lf 954862082686615563) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 7084369478396991160372) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 5682272789415183171592) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856721) (lf 909815090625511456) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282224791) (lf 954868683447631936) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930791) (lf 963870381587365942) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917878962176198) (lf 8781695088973470040072) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162383) (lf 891803990382477350) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615939724) (lf 126452897726560) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405495) (lf 1035933474257174592) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018337) (lf 7969885229540465754124) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 1044939574134423608) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 819740903148535836) (lf 1630343) (lf 1630343)) (node (lf 3825606695) (lf 8855473069064303984668) (lf 3825606695) (lf 3825606695)) (node (lf 129206375243971) (lf 1117009263874277460) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 6125039693076896153626) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 837769595309211702) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 7896071253637961613364) (lf 3154468903) (lf 3154468903)) (node (lf 131955422773392) (lf 7453205256490795139080) (lf 131955422773392) (lf 131955422773392)) (node (lf 15168323762) (lf 8560199065293870940192) (lf 15168323762) (lf 15168323762))) (node (node (lf 972865490509791368) (lf 1116998270033264704) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104465886920854) (lf 9150548930943806783542) (lf 104465886920854) (lf 104465886920854)) (node (lf 12691792317210438565960) (lf 6051225687487578062860) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293467) (lf 7453340380972290916390) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 35738356228145) (lf 8486466149786613104704) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504007331) (lf 7969687075554907602964) (lf 15504007331) (lf 15504007331)) (node (lf 3293521) (lf 7969903271426765963326) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 8486322014807327686684) (lf 12953329821) (lf 12953329821)) (node (lf 14161600707) (lf 1117004865827602504) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 891794094777827348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017453136398098442) (lf 837764092583575563) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831877675) (lf 8633941012189639344172) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 9150639022727563657306) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503521126143666798638) (lf 8191120065332397817882) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7748434236364146507923) (lf 1116992771199516683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 8855392017465150701620) (lf 3959857203) (lf 3959857203)) (node (lf 186922882998292) (lf 8191102041038283653128) (lf 186922882998292) (lf 186922882998292)) (node (lf 1949886) (lf 891802890870849572) (lf 1949886) (lf 1949886))) (node (node (lf 8043492070650799079562) (lf 963886874261880843) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 954865381221662778) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 7453223273088327909388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 7969885246033140170794) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3506539) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 8855301932278463594524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 131948912312392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 8560009908611962896406) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647179) (lf 1116987274916986924) (lf 647179) (lf 647179)) (node (lf 8633913991695749628042) (lf 9150548925446248644652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 6272523563778688778248) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 8560226083593100328986) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925125) (lf 1080966172666970123) (lf 12147925125) (lf 12147925125)) (node (lf 1387139475112869908) (lf 9150666023434607001652) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511432038939215151126) (lf 936823494652919816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 7969930278730879074340) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 1053959969877868630) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058221) (lf 9150566947541339553850) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 909804095509233676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 972888576092618800) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 56628540203047) (lf 963856088607408156) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 1117004865827766348) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 999881586956959766) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 98965106982964) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 8043600170231632674868) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 675614714654539784) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124957392) (lf 1071944679626768416) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7896026205551422750854) (lf 981890277923356683) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 1116992771199664182) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917328870719638) (lf 666609713886167052) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293455) (lf 999890383049981990) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 128652189450336) (lf 2214846491) (lf 2214846491)) (node (lf 106115691372703) (lf 7822338327135587500096) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 8191291194421656813580) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 1044943972181000248) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907717) (lf 864776894657298443) (lf 9731907717) (lf 9731907717)) (node (lf 7046897703) (lf 810742495758942252) (lf 7046897703) (lf 7046897703)) (node (lf 8043708269824413548682) (lf 9150666041026793046100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1062978719843958954) (lf 7305631313796454940698) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715081) (lf 864791188308672523) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8633941016587685855284) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 738665108900970504) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 6272640672762163413028) (lf 7986798679) (lf 7986798679))) (node (node (lf 118757994430600) (lf 6443040775) (lf 118757994430600) (lf 118757994430600)) (node (lf 66524279136309) (lf 1035927976699232310) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 7010456379322219577356) (lf 16711885015) (lf 16711885015)) (node (lf 3440925) (lf 8560181054193896308774) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 1117024657037197319) (lf 12819095703) (lf 12819095703)) (node (lf 35737953509409) (lf 981890278326222912) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638225061) (lf 6272613642368306118676) (lf 15638225061) (lf 15638225061)) (node (lf 3424597) (lf 8560226107782356140102) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 7084387479601361141788) (lf 2885984291) (lf 2885984291)) (node (lf 14295867587) (lf 1080980466318344264) (lf 14295867587) (lf 14295867587)) (node (lf 131407277777123) (lf 909808493555810324) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 963864884029227052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 1117019159478976608) (lf 14832738445) (lf 14832738445)) (node (lf 132507192090831) (lf 972862187813339162) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801187861) (lf 102263641669690) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 9150548929844295155764) (lf 12550840499) (lf 12550840499)) (node (lf 14832836821) (lf 765686707202113544) (lf 14832836821) (lf 14832836821)) (node (lf 991345) (lf 1044925280483147812) (lf 991345) (lf 991345))) (node (node (lf 1286173) (lf 116557293027412) (lf 1286173) (lf 1286173)) (node (lf 855787295844221098) (lf 1116994970222919738) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 990912328639266970) (lf 747674507178983436) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375413) (lf 111055640920112) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557072901) (lf 85768350007324) (lf 3557072901) (lf 3557072901)) (node (lf 1035941177349128326) (lf 1117019159478976584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 738672806019235862) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187975) (lf 837768490630152203) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1035922479141093420) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 5682263782215928414216) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913457) (lf 747685502832132128) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957683957892) (lf 1116994971498381370) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996995733) (lf 9150422830154240180278) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 7453340364479616499720) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 765703199339659302) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 1117010364661170262) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 1116994970223116346) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 855760899175546892) (lf 14967070935) (lf 14967070935)) (node (lf 3211583) (lf 1044949469739221040) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 981870487116922908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 963886874932985940) (lf 1663051) (lf 1663051)) (node (lf 1630361895557480490) (lf 936831191234314262) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 1035926879670681652) (lf 2214731789) (lf 2214731789)) (node (lf 1062944631225090188) (lf 837768491569725492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 6125012661583527231496) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974899) (lf 936836688792453152) (lf 974899) (lf 974899))) (node (node (lf 10805764233) (lf 105562445185088) (lf 10805764233) (lf 10805764233)) (node (lf 93696104730988573316399126) (lf 7896161326730020814902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 7969660049559096819724) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 891803990382542886) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 136348502524000) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 7896161332227578953792) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 5903651739295679725588) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 1044946171204288568) (lf 3391821) (lf 3391821)))) (node (node (node (lf 221195) (lf 963856091493089308) (lf 221195) (lf 221195)) (node (lf 7046832165) (lf 819749696624312364) (lf 7046832165) (lf 7046832165)) (node (lf 8634058124478159274122) (lf 1035945568885276758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 747682204297248794) (lf 15906726093) (lf 15906726093))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 954862082686779444) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 7674584199774221926408) (lf 14295916739) (lf 14295916739)) (node (lf 8121147481) (lf 7305658340891777351716) (lf 8121147481) (lf 8121147481))) (node (node (lf 50031738707987) (lf 126452897726536) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362543157) (lf 8855473083357955145782) (lf 4362543157) (lf 4362543157)) (node (lf 52232909840411) (lf 7969687071156861091852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 8781587019075087368230) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777233) (lf 6715389547731715719196) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953567420) (lf 1053947873035288640) (lf 12953567420) (lf 12953567420)) (node (lf 1941737) (lf 7969714097152671875092) (lf 1941737) (lf 1941737)) (node (lf 3359063) (lf 8560226109981379395658) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 8855274910680699322396) (lf 11476967587) (lf 11476967587)) (node (lf 14295867525) (lf 1053959967663112264) (lf 14295867525) (lf 14295867525)) (node (lf 128108608413863) (lf 7969885233938512265236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7526974222789667537028) (lf 981879286095626284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204227498147) (lf 1116987273641525292) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 9150639029324633423974) (lf 5436465227) (lf 5436465227)) (node (lf 16175194319) (lf 909811792090693658) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147925139) (lf 963872580610506763) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 1035926877187604532) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 909801896485978120) (lf 1761367) (lf 1761367)) (node (lf 925761) (lf 909817289648832548) (lf 925761) (lf 925761))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 954865382027067450) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853149) (lf 8560036924712169029644) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 127550328602672) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 918820092333621276) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852103) (lf 954875277631717452) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 7453232285785140805654) (lf 7584161865) (lf 7584161865))) (node (node (lf 1302667) (lf 98965106786356) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458380) (lf 8855473077860397006892) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972615) (lf 666607515399782408) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 8560036935707285307424) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777031044682629126) (lf 918839882200645643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517749035156) (lf 8633941017687197483062) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631495) (lf 7969930263337716285448) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 7969759143044550311974) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 1080983766665396314) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576148511) (lf 9150666026733141884986) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967038159) (lf 972854491232010252) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 1071984262045827120) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 9060286475) (lf 581639) (lf 581639)) (node (lf 3288653861) (lf 1053928081825988636) (lf 3288653861) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 9150566961834990714964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900137643) (lf 8560145016600784257046) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473609) (lf 1080962874132037643) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 9150422829054728552500) (lf 3288719403) (lf 3288719403)) (node (lf 131955422773452) (lf 7969687068957837836296) (lf 131955422773452) (lf 131955422773452)) (node (lf 1666396739890462770) (lf 7969849211738563002400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563942549) (lf 1080969471201902603) (lf 14563942549) (lf 14563942549)) (node (lf 105015642742935) (lf 9150539923744552026166) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 6272568601973985820684) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 999890383050047526) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 1080990363466727526) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 8634031095177303195712) (lf 12819292335) (lf 12819292335)) (node (lf 1859779) (lf 693635710233821204) (lf 1859779) (lf 1859779)) (node (lf 3178833) (lf 1044953867785797688) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1269899) (lf 1053928084040663068) (lf 1269899) (lf 1269899)) (node (lf 3825606665) (lf 837764093523214380) (lf 3825606665) (lf 3825606665)) (node (lf 1495239061920104460) (lf 9150621006130030886998) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177901) (lf 8560036932408750424090) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 981884780365135883) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 1080962874132201524) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 6272640657369000624136) (lf 14430134419) (lf 14430134419)) (node (lf 2040024) (lf 8560036937906308562980) (lf 2040024) (lf 2040024))) (node (node (lf 102815008792731) (lf 136348502523976) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 6272613637970259607564) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326241) (lf 909820588183650346) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207516225564) (lf 8855211860285916020764) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953551008) (lf 8855473088855513284672) (lf 12953551008) (lf 12953551008)) (node (lf 129757943185572) (lf 747678905225494548) (lf 129757943185572) (lf 129757943185572)) (node (lf 3490135) (lf 8781623070961850581072) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 7084369465202851627036) (lf 106113677910173) (lf 106113677910173)) (node (lf 1728707) (lf 954875276826345544) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 8560036929110215540756) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 80999653353768227677749252) (lf 810742494416699403) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940896786177097736) (lf 7896071249239915102252) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 114912724082829) (lf 1117012562409160794) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856929895) (lf 7453250302382673575962) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 1080963975187660854) (lf 14161207443) (lf 14161207443)) (node (lf 7583834161) (lf 954862083492184116) (lf 7583834161) (lf 7583834161)) (node (lf 186922882998354) (lf 7453232278088559411208) (lf 186922882998354) (lf 186922882998354)) (node (lf 15839494332) (lf 7969759141945038684196) (lf 15839494332) (lf 15839494332))) (node (node (lf 120407194820755) (lf 1117004866834595916) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559979) (lf 8855301948771138011194) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 8560009903114404757516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 972870983906426922) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 864776896805077020) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 1117012562409111624) (lf 56629748359235) (lf 56629748359235)) (node (lf 1071984270166999238) (lf 5903651740395191353366) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 253969) (lf 1080958476085461003) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 9150539918246993887276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 5903588682303826657288) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 7969885237237047148570) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312389) (lf 102263910301754) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1071931485487235080) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 117656804655190) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 9150548933142830039098) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 8781415867995595816972) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 972886377069330480) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122437) (lf 3375481) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 8486457122796149047324) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1035940071327137868) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712081641) (lf 891795194289455126) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695879) (lf 963869285364187188) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 819754093060210740) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 5903633718300100444168) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919587536) (lf 936836688792387616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429905047) (lf 963875882433953856) (lf 14429905047) (lf 14429905047)) (node (lf 34638441930775) (lf 100062001168438) (lf 34638441930775) (lf 34638441930775)) (node (lf 999917878962176150) (lf 6051198665889813790732) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3211535) (lf 909818389160394790) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 126450683084811) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405487) (lf 1053947873035092032) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338129) (lf 7969903243938975268876) (lf 6510338129) (lf 6510338129)) (node (lf 3342663) (lf 936857579513495608) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 819740897712504843) (lf 1122313) (lf 1122313)) (node (lf 3288653833) (lf 9150620974244193681436) (lf 3288653833) (lf 3288653833)) (node (lf 129207314784459) (lf 8855473099850629562452) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690250) (lf 6272613645666841002010) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 837769590141796363) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 8043645206227906461748) (lf 4228243499) (lf 4228243499)) (node (lf 131955422757008) (lf 8560009900915381501960) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147495) (lf 8560226086891635212320) (lf 8121147495) (lf 8121147495))) (node (node (lf 118757994446996) (lf 116557292929096) (lf 118757994446996) (lf 118757994446996)) (node (lf 855784546461073558) (lf 981884780768084022) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691900407449987498056) (lf 6125012663782550487052) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326235) (lf 8560145025396877279270) (lf 3326235) (lf 3326235))) (node (node (lf 10671579287) (lf 1080992560946429963) (lf 10671579287) (lf 10671579287)) (node (lf 35738356228129) (lf 8634040102376557953088) (lf 35738356228129) (lf 35738356228129)) (node (lf 15772442819) (lf 8559982885914686996500) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 8560262132181328658494) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 106113677893777) (lf 8633895967397272535068) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 963886874261880904) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 936830091722620948) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 95117487743109) (lf 837764098019508268) (lf 95117487743109) (lf 95117487743109)) (node (lf 90067113590792198824411146) (lf 8855301941074556616748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832771277) (lf 9150666044325327929434) (lf 14832771277) (lf 14832771277)) (node (lf 13503521126143398363182) (lf 8781415875692177211418) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 1116992772475125814) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 9150539922645040398388) (lf 3557187603) (lf 3557187603)) (node (lf 14564368595) (lf 8560036922513145774088) (lf 14564368595) (lf 14564368595)) (node (lf 1818814) (lf 909817289648767012) (lf 1818814) (lf 1818814))) (node (node (lf 8043618172539944263818) (lf 963886877818667092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 963872580610621498) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 7674584201973245181964) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457325) (lf 7969903260431649685546) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3539307) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 9150449837458353291292) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 136347495694408) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 6125057705276382412822) (lf 1908841) (lf 1908841))) (node (node (lf 385055) (lf 819754097288069172) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 981879283209945132) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 630578717843881992) (lf 14027448523) (lf 14027448523)) (node (lf 8855513644349823500462) (lf 8560262112390119358490) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408773) (lf 1080966174479351866) (lf 14295408773) (lf 14295408773)) (node (lf 1387137825643986964) (lf 837769591081353270) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511405016791359471638) (lf 972852292208754696) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 8191327236412815376420) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 1080981567373705302) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058205) (lf 1035930175722487866) (lf 12685058205) (lf 12685058205)) (node (lf 12913153249393756454942) (lf 936825693676109836) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 999910174259494960) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360931) (lf 8634040082585348653084) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745161) (lf 8855473095452583051340) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098570) (lf 1044917583901753366) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 98962489376779) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 819754094670823476) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 7453160220494521352200) (lf 53331750363153) (lf 53331750363153)) (node (lf 132506990739664) (lf 855771894291824672) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10805764245) (lf 981890281211904064) (lf 10805764245) (lf 10805764245)) (node (lf 93696104730989123407855654) (lf 918834385984782390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 666609714423037964) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 1044926379994775590) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 131950455947360) (lf 2214846487) (lf 2214846487)) (node (lf 12953575607) (lf 918839883542921280) (lf 12953575607) (lf 12953575607)) (node (lf 6510288929) (lf 8560226075896518934540) (lf 6510288929) (lf 6510288929)) (node (lf 3195211) (lf 1071965570347876408) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79174032212100) (lf 864776899690758172) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046750217) (lf 810742497369554988) (lf 7046750217) (lf 7046750217)) (node (lf 8634004080183119200394) (lf 981902372954128470) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 7969714100451206758426) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 864791193341919286) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 8855301945472603127860) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 738665109437841416) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 747687701318516772) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 9060483144) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 1053942375477149750) (lf 4362543159) (lf 4362543159)) (node (lf 16711885013) (lf 7305604284502109274124) (lf 16711885013) (lf 16711885013)) (node (lf 3473693) (lf 7674755353052736733222) (lf 3473693) (lf 3473693))) (node (node (lf 14966579351) (lf 1117024658043895920) (lf 14966579351) (lf 14966579351)) (node (lf 4362543153) (lf 8855419045659984740416) (lf 4362543153) (lf 4362543153)) (node (lf 1941731) (lf 720657307998093332) (lf 1941731) (lf 1941731)) (node (lf 3473749) (lf 8781587036667273412678) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 837755297430192156) (lf 2886000675) (lf 2886000675)) (node (lf 1679555) (lf 1117009263874179144) (lf 1679555) (lf 1679555)) (node (lf 128108608643271) (lf 972858889278521364) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293049477) (lf 954857684640038923) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 94564443029548) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480269) (lf 1080992560946430048) (lf 15906480269) (lf 15906480269)) (node (lf 132507192090799) (lf 1044919782925008922) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182836931262867980292) (lf 102259413696523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 981883681256456244) (lf 12148170915) (lf 12148170915)) (node (lf 14564368533) (lf 7453250292487068925960) (lf 14564368533) (lf 14564368533)) (node (lf 991329) (lf 1071946878650023972) (lf 991329) (lf 991329))) (node (node (lf 18143888236565) (lf 116557561462868) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221082) (lf 918836585008037946) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999919527894007962) (lf 747674507715854348) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391797) (lf 114354578456624) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 1035913683047874588) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 1080992560946430024) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032807) (lf 7010501420816051503126) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302673) (lf 864790093561856052) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 1053936877919010860) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 5903624711100845686792) (lf 13893198023) (lf 13893198023)) (node (lf 7584211025) (lf 7305658338692754096160) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237015) (lf 105557948628999) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 7896071254737473241142) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 7674737322161552801800) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326217) (lf 765703199876530214) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 119853210615819) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244535) (lf 8855473085556978401338) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099679) (lf 891789696731381772) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244351) (lf 999917870841004080) (lf 3244351) (lf 3244351)))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 8855419025868775440412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 8855401042256591503444) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 972859988790149142) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473613) (lf 1053941277911760948) (lf 3288473613) (lf 3288473613)) (node (lf 1062952877763674252) (lf 837768493180338228) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 101553901350691461298454544) (lf 693629112627183624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 972865486348288032) (lf 811091) (lf 811091))) (node (node (lf 14563942551) (lf 1035933476740448320) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841255) (lf 954863183003811894) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 8559955859918876213260) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 909818389160460326) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 136347495694347) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 8043735284817523802176) (lf 12819325111) (lf 12819325111)) (node (lf 7181492323) (lf 6051225691885624573972) (lf 7181492323) (lf 7181492323)) (node (lf 3440973) (lf 972891874627551288) (lf 3440973) (lf 3440973)))) (node (node (node (lf 352267) (lf 85768349646859) (lf 352267) (lf 352267)) (node (lf 3825508361) (lf 8855256905078282829868) (lf 3825508361) (lf 3825508361)) (node (lf 1679437) (lf 1053959967663194198) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 7453232287984164061210) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812111379) (lf 954863182198259723) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 963869282075738164) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 7969732104954111623176) (lf 14295916691) (lf 14295916691)) (node (lf 8120901689) (lf 7453232293481722200100) (lf 8120901689) (lf 8120901689))) (node (node (lf 85231410240267290920763402) (lf 131950455947336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023605) (lf 9150620988537844842550) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224275530) (lf 8781343810401557757964) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 8560262118987189125158) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293661) (lf 774704902646890524) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624304800) (lf 1080969471202164800) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906709669) (lf 6272631656766815633428) (lf 15906709669) (lf 15906709669)) (node (lf 3408215) (lf 8560262138778398425162) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 9150422815860589019164) (lf 12013838499) (lf 12013838499)) (node (lf 1679493) (lf 1080981565829988424) (lf 1679493) (lf 1679493)) (node (lf 131407143526599) (lf 7969930269934786052116) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046280383705464964) (lf 94564442800139) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167038635) (lf 918828888426643500) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 9150666050922397696102) (lf 5436465223) (lf 5436465223)) (node (lf 16175194287) (lf 936833390257569818) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 981886979388424203) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1053941275965521972) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 936823494652854280) (lf 48934106587207) (lf 48934106587207)) (node (lf 794689) (lf 936838887815708708) (lf 794689) (lf 794689))) (node (node (lf 1279039888305635348) (lf 1117009263874179083) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559227) (lf 8855392020763685584954) (lf 12953559227) (lf 12953559227)) (node (lf 14832804045) (lf 765688906225369100) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 130849266139184) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 8855355975473992138780) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874311) (lf 963882476886474828) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032777) (lf 8560036930209727168534) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433739) (lf 98960878764043) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 9150620983040286703660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 7305577260705321746440) (lf 16040714439) (lf 16040714439)) (node (lf 7583965233) (lf 765699900804775968) (lf 7583965233) (lf 7583965233))) (node (node (lf 10256777044238822162438) (lf 918839886428602432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 846776247694688404) (lf 8855301946572114755638) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609976631447) (lf 8560226073697495678984) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 8191120071929467584550) (lf 3260685) (lf 3260685))) (node (node (lf 6936696433977169445004) (lf 1117012563415990362) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96111964126363120197550110) (lf 954868679756546112) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967038111) (lf 999876089398886412) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 891817184522125368) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 774704900767711243) (lf 1122439) (lf 1122439)) (node (lf 3825524773) (lf 1080949679992864796) (lf 3825524773) (lf 3825524773)) (node (lf 120410416455883) (lf 1035944469373648980) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962059) (lf 8560226081394077073430) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 1116991672695062580) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 864790089333997620) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199888) (lf 6125039683181291503624) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859795) (lf 8560145022098342395936) (lf 1859795) (lf 1859795))) (node (node (lf 14563844233) (lf 1080969473014235200) (lf 14563844233) (lf 14563844233)) (node (lf 104465887019174) (lf 963870382258569270) (lf 104465887019174) (lf 104465887019174)) (node (lf 66526963769429) (lf 675616913140924428) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 1044926379994841126) (lf 3162395) (lf 3162395))) (node (node (lf 6375858207) (lf 1080990361923141643) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 8855392024062220468288) (lf 12819292319) (lf 12819292319)) (node (lf 1859747) (lf 7010456383720266088468) (lf 1859747) (lf 1859747)) (node (lf 3211601) (lf 1071975465952673848) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1400971) (lf 1080949679992307723) (lf 1400971) (lf 1400971)) (node (lf 7046897713) (lf 837764095133827116) (lf 7046897713) (lf 7046897713)) (node (lf 182524098199564) (lf 9150639020528540401750) (lf 182524098199564) (lf 182524098199564)) (node (lf 1941709) (lf 765696602269892634) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 100064618610742) (lf 12013707411) (lf 12013707411)) (node (lf 4362477613) (lf 1116991671688036404) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 747672308155727880) (lf 14698569923) (lf 14698569923)) (node (lf 16712007896) (lf 765702100364902436) (lf 16712007896) (lf 16712007896))) (node (node (lf 120407194837147) (lf 136348770959432) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 7822284280641524072506) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350227) (lf 720652909951582220) (lf 122610379350227) (lf 122610379350227)) (node (lf 3457321) (lf 972870983906361386) (lf 3457321) (lf 3457321))) (node (node (lf 87046201075363972919820304) (lf 9150359765465805717532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 747678905762365460) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 8560289163674697580624) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p35855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc42a87870ec244aa3abc2e106fe03841f481d700ee0a4c3c188550eee05440fc81971c050f0e1e187570eb33d947d082651f811d5e3ac8e931e8e3df4724807506fe0bac10b87568eb334d4729875919b51ede88781f88eb31d643db4f85810e00140bb4759999e085c03b82e106fe1d5e14a8785108a1d5c3ac4e5385c23ce473b8e3d1b3201dc0eb837f01f20acc149878910261d940bb819903363ae40ad8e029a6b010468bc0e72081336e1328f84999f099474e47b784ca394a3acc1d700b60d3488a43c39a6a0f0c7a38f391a0e39dc71e913d03ae015c1bf807705c244543ac8757106621143c387b705260bfc1df43c3999e336c175807503ae0f0c68b8f7c8877019421d43c386fe085c14a878310aa1ed41e14d1784ce345a66dccdb04ce3a4a3b1c295221a1d8a667c34d1c92099c667514584ca45128a3c70507e934d67b28fa104ce34d28a2c26b1a39450e7ca914184ce34aa89fc3e507ce3b1289ed13d1c7a0d1c7ab513d869a0d1472947d18f761f423afc8530ebd04ee07a813aa2771c74100513981fa00d2814c14102191d2e03f902880df010403740b18e9602c289bc025003a01ba89ac4b3019d43be877808aa2671aec26951318f7e1cc2897c60b225b20fc40e50dfa21e08023e7c8550f9d11c604084708f87015c89647498162437c09e474581621d143a48853108a1cc43e1912d80d600242164475810211d2510c3e9144144ae14a801102ed44a601b808aa24f015c09e5125828a0d8281fc5c9207d448e39987e0a1ab1d14058483f90ae20fc36e43bf86fe0efa3dcc8330f71433e05890cf04011c8600a80b121aa1c82890c8130f11435e03f90d6a23f0334272511d843a0b5a85cd0b921f943be87780b0a237087412247478e8e02c281fc0b109ae40fc3a2511980ae034c043806b222f1ccc39e511581f204ea147c37f051d444e27785a90af1444603b828e8f2f215c3cb47ab90ae1eaa887d0e10ef144364198786a2171f9c3dd8742a2131e2440987408e4f1c9c3f351078f361dfe41d877ea20b15340ab8544a207053c1fb472b8e561fc2401c85710051d363a680b08fd7215c3f55101861a0cb287fc30d070543f6186832aa19b03a486650fb896a033a87cc0e70f8d43de0b990f3861a43ca3c0c8530f0143d63bc8733908a1cca879c32b214e0e0a3d4c8590f511e5e3cb832a8e77215439d50f190aa1e0a877c74510a61ce23e3c07b0082026a3a7c7c70e4f02c4393874ea1db1d2405850eb908a1f0a392c0590e4943a60229040a1cf03e439250e580b204ea871c081095e033a392c725016143864228756a1bf1d5c42287488e4b1c943a550cd80f606dc866475590a61d5286ec8330ec5436e10683fc8e4b1c943ac813aa1b3075409d50d7843a0ab23dfc8530f7d435642a8746a1a71dd40fd50cfa19e1dd20c7c07d031d1d460fc81170eee21543a850d180fe4342829c08120a5209e42b8826a1a30bbc154419380fa040c0c950cf90a61d12866c0490135432e03182f30436094a41cc06305e6086c12a47298e5220e2864c01f00660912863c0472071431603e8192a1871a6438647a7828e0c741b0472d8e5a1e9a853d0a70f5143062b486fca17f089411386e4a0fb0eac2d1907c8e571cac42750bd828e0d8a85dc173033d42e642490b790ae1e5a85ac0f1042542ce376842b0a5542c6189833aa15f415c01a50ad874a04a485547a190b21e82855c315067542a6278856b0b4204ac28d50a790b21e52852c315214704c419d50a189da142284fc59b0e0d4276185909b84960d3a420c8410db9426626d86caa12f1db43f6c84b0fd9200640088590ed1425608486e48e5f1cbc4008576a12715e4848c383211f202440c87b0a11b1fa4845c859100142260b98384a10f15e436e880510962102842c52b21071fa43fac8590fe942061cb839906420a9a3ccc84b0f3141fe11582f1054d41f61078093038941ee1d58706a0f30bbc15244e785da0a9a26ec4dd0176139a83bc55320eb13ac2835073803600c42115071843e08741cd506f872e0e6c836c07f043a0bbc153506b843a0b0c152506987960e5a81ec40b207934f604084b7081611d269cd0691a7a10fc69c5069a0c234fc2218d36a0cf0e8c1cd5065816e02ec2a485c0a0c70ea43835061889210f469d505f90661d6282ec4350c2f185c372505b87420c5419c50598182031c01a5057843e0884372505580ca12dc2195053897211d2828c1010a05413e36f8546a09b07942e0504b955a0e8c5d35049893a13522d8c4a109aa16c43ee880d90a62032823ca9107462e22822c4b309c9410e0648212a083017c037503f90a61f7211bc11d046e00d281ec081096e11b281bc081080a40da81dc065080610d281cc05f01de01ba81bc483095e11b281ac4b1086540ce27d84fd0dc60ce4818c243047600d2817c6830b4640b61d88706a057168c383465b8cb640a617882a8a04f088c152502588ae194a811c6e303ce07a41b0502188ae15f280fc10b0319407680e8c630aaa31e280ec5590abe315a27ac4f509ee00d280dc311076e0e0280cc22305da096a80bc5a9202b13bc2bb50138aae131c8035011a02215642ad8bc2a0232f042b18be2a01f40345a2856316bd40362ac855b168d402e5f58bf90aae2f2a804c4c9099a3132803c42b08a1) (ReplayFast.packedGroup 6 0x176c333518d8b36119c2c7518b8b3a461a8c4c1470ad6151a8c3c1850b2146162ef8034a307177c2ee8034a30313cc2c7517f87461c1a4efc69f019d271e4ef89c6a2fb04540d1517b87121c1a8bcc7a90ed145de14f8668a2eb176c2fe5173853e0e524f1c30d0709277e38b89e30e36277c8b8c6470df545be178916d843a0a9a8b5c07500e607dc0d051698cfa418a8b3c4ed0af9459603d80e9019d458e1929161803609128afc5a320fa0eac067807b038945762cd8594a2b7100c219512da25a18320fcc1f90eae021a8acc04d01391f0639d87c0a2af07940789134827700f402c80d522aa04ec3aa8738a2ab067404351538bc2199a898d13100d5372e6e586091b854546020809ca29f13e42c7514d83ce040c0c5514b8b12394a8a4c34721c9450e043875703f545060848315031544fe0239040a27b053429c816ca14b100c2a190a485bf19cc16f512b8316063c085858e8f6b17a43da51298c3e1b92893c5a10e0d4466207840d0dc944561d78338a21f0efc211510d896210d2877c82b100a15da86cc69d0e1543562768576a1a70c4c19c5055894220627d8c71b13e53ebe33a866c9f5b1a9c3854f7d8eaa434a724c6711c071a4c3354dad819a137a66dc1f107c1333e1d8867d05b10f261e480ce8f8f19ec81547878b9a1342262c695019d01be33d870680b701bc7a38f9500b6451214ac0fb02990706029842280b701bc7a38f7d05ca3e5474981c1052a3b1412f8f0f008a1f1c7d5904101ce36b40cc878701c6073403a805b103243b43ba90e103f613142e68e4902b23eb23c3c4a109463ebc3848fb08eaf1cec3bb429580de3d1c7ca80ed04be43a4787406f852a01bc66d47418fb211ea262c34920a9126e1ac86e485bf176c3364117810e045c3a9873c80df0a546678295042e0b7c3ab82b3052244843a087870ef6035c03b805b00de07340cc81fb0e9a380c0fc808d09360fb423b84c51a563f4407784de8eaf0a543ab82651b711d5e14a8d350ead42ae2018537214b12f4219507f8bda1b92701c03701a6380a79cc30d07010a5673b82951e7141e62e681fa802b417c00a50618962137a362c6c50e0d417620184229c2b20648694ce5897a40ea037c29504ca01bc7698265042e33940ad914299cb0b746dc8e150566035c0cd803d1c0501be133806f1a6a3392037c0e904ca01bc8a14eb98b3e1c1a68bc4bf20752166391879485ab0f8417b870a85a30b5438182d084430914110866c837306e404d429590b23ae468b82948ffb1ff436e472f8e5e1e5268bcf5704e23bdc0228f5707da03840e682dd1a2e36640cc81f90eee1cec87882b3010e001c1484e3d81f2073439e87390e7e43843af877b21ca05dc0fc834306fa0f8c1f04e03810e4424148485990b2366415980d7052a056c701819b01ee00f4043873d0ea643847ab81551c7a41541b58116a01706e40dd8706877f102420386e4859f0b3c1df4d3983b2206242ccd350529215e3d0879490a703c426f484b89da141a422c07321dd210e032905c846f04b411b428f80ee0a3a420c073223120f63178d3890774044805413b839e04ea037c05f00dd20d60e79126906701cc894483188964182035c05700d505de03a8176811701cc045429180ee0a420bcc07502f1021e039808688bb01e422e442d80ba10b209ec059027904fe02c813e88b701e422d408980e60222046c073011920ae4258840903f212c40f47f990961fe23d2c84b0f491f5642b87d48f1b215c3c6476b90ae1daa3a9c8450ea5206642990d48f9b214c41847bd90a61f323d9c7bd0f651e7e3de879e8f271ef43c947738f7a1dca404c81910111ff640c87fc8fe320643f847db90321f6a3b8c8190ee1209641d882a904320ec41047d990761f623e5c83b0f951c8e42c872290372164412481590b2206a3ddc7bb10291f9e3dd87e69027204c41a4811906620423ffc8330ffd1dee419877a8dbb210c36e4723907a1b7200ac723002941ae177869307960ab282ac0f900b2436281ac3a12155409e1d090a4a03f01fc83f44e780fe139a80cc07f20f13f0603f906a9f43019481a4f8581e24112236c08108d9028e03d80a2813f01ec04f425380c6094a237c08108dd11ce040847284b7018c12d425780c6095a12ac06304a909660318258855b01fc15642a580fe0a92153c07f054d0aa603f82a89ecb01fc81342ab80fe0aaa32dc07f0cb510d60328434829b01840a6409d80f6027204dc07b0135028603d80a09ca701f480f418d80fa06320c5c07d0315064603e8190886f019421b443980ca10e2219c0650865215620590548f8f03bc874475980c640621dfc2cd0e0d07063ac81c1077e3d1c8a28f948f6b179c01a478f8cea1c1a3c4c2bf0f071e6c3b1c83b0f1d0efe0e083bf0eaf45148a043c387520b4a1dfc1c1052b341c13e8f56852719fc38341c1878607047498f471efa0bac03a821706fe0a543c188550f6a075c0aa8f95068a44fc1df41c187860a4c3ab8cda837f070438281be8ec31a0c169475782aa333c10b82e10ec21d5c07b826502a238523b0c26502a23b4c0cb8e148eaf01dc0eb837f0ec605da149c2e11e7239dc03b81d706fe055475c80e10eae3664159819905261e2440987410eca3e123abc3e901c20dfc0eb82e101ce1d5c15787c7032a07e403b877b0eee)) (q (ReplayFast.packedGroup 6 0x35cc1108e1702e60ed437e870d13b248547d848b393e6276406080b300f601f44c584e311654856342890f062201ec03f90c30d2627944f585d71fca22b41d492118cfa0b5a7f2c28d070a19447c1c8250f5d39ae7d889d89c2f216c4424e03805202f46b6814c9ae7216c4e148b3899602146b9417182e222cc1da91471c05376e03d807f00fa35a4733819d1bb5380e90688b30e2e3e0a6f8c8250ca122ce11088b32445377e1258f409aa30a341b98e80916748340b888b3005202f40a68d6d0e0235446daccdd1b09354603d87010e0a01fc16b9221026e0c443758d510f460d441fe815711de01fc03e922702e61c5c37b89cd1b030a347454d6d810201f43a74d518f560e0438b88a1051a273266ec08100fe380a47cc717139923be38b88a0916723bc1109211017a02fc1f08221241a00a40a6808100fa22cc3a788f8928b01ec03e8d5119b922ce3758311026e05cc1c187ad0f4a1fb41a88371242a01ec03e8d6d017a02cc10989551cd606746ef8153026248b44a24171817a00a40a68171116602fc1f089c98a721c3a459c2212446483401480bd02e2054c6c0814d02ae15ac29c88b3076a1c2c4e48d858e2e1c544e949c982e61a4c34c922106221bac1c187ad0e2e265c4e689c909da175c41548b382e648cc1fb83a706e60de44594d81805202f40a68fe5244d05c605e8029029a3f940b892269aa335446f8819b1b0123e638c894e90d31eac3d14171817a00a40a68171233e088490688f91b0a02f4059821310d1361690d921f242133766c28e6a91f302f4014814d02e2467c110920d00f601f46da8155244605cc91788f91c2e337405f802b00fa09ac1298e78a45f00a405e814d233e488c38b8997243e15844b9521f80f601f41b98e169b6b02f4014814d02e2467c110920d1b6a21a643488f902e6487a6dac0bd005205348cf81371b69487e03d807d243e37926dad22f076a0fdc1d39231246a21cc1b98db4a46b05cc1b9923380f601f47348d6b033a3772918c07d10f2265c4688173022a0db46ee522f8dd60c4438b887902e60e0c3d687a506e60d42916c07b00fa13b42af8509243f39bc0ce8d7482e302f4110920d026e02fc087814f02e20ed41f0922d0262487a916c029003204d4915c3a707f948a63f88508a44f1c5c4dc417182e2053c1fd522589ca1262911c71710f105c605e8029029a053c110817111df1c64477417182e2484638c886e82e33f940b891178e2e25527f2c08100fa13e42ca4db58abe36d2754c03700d6445c4194221a41a00a405e814d242208847f28ea9044202f49068137017e01ec03e83b507c208340df810f0252487e90f92218e2e240a90fd21f0e2e234290fc6eb06220db4196885706a13aa6754921d8756486610683f69fcb01ec03e87010e0607140a781c69d530204854807f00fa48741d7812906761c1c37085a30b3a19b438c9219127e253c4ac84571f1e3f941bf8ea891f323e42af8902a43b48546da90a924371c6490cc9450abe255290ad21511de0ddc459521586e20db445d4f8392aa0edc4814db580fe01f47508f8706fe3f0a110c0bd2422483405f92150e060ec41d583af07c2020403d801900fe1bf44878965115a238c1db83691f0636d414682b513d6088478c5215a422483490a820d0dfa485e4b2871f13b1485601480bd24220534854807b00fa06fc0e2810f0252167437e89c3121e2684471836b242713b4880879d0fe2142a908c07b00fa054c0ab81bea41f1c141fe520d817a00a40a6885b1d333a6449a4ecf8d261b2a74cc717124d36166ef819d1ad935460cb81991aa124860cd8d8490b715b437e474f89f216d42cb43b9817a02cc109417180f60dc474c83b9076e05c449043b99b6a0664767417186e23a640b8885b0a3a020403d80710772249c0fb8d7f1da6066c2ba8def1db205440a9854319c63b5c76880d30ac61004252874f08593a6603e8e691d3207dc1db89269c2f385c750819b1b79482e176822304a94826026809ea40f1b4436b852aa40b051c901c4f119cb151c6728548a40308a411586e48e9b01dc16e874ca3ff086c12a51fda3620ec404e51fb81f21d228fcc46f08ea47de2cd91bca3eb0a048f38f5ea3e707a41c8818aa3e3078c06751ef83ca033a8f6c4bf087147ae10e82a4a3cf479c692826b1e9d47a66e0803d1c31479e13f826504fa343a8f2c4f9230d478e3f68828a26344c421651e18cde19d423651df897e1c2a207c537081e1c2c30f8434a3bb15d422d51098566021c88491108f9b1f3434651db80fe0bbc06751d98cea19a28ebc109071e16d486251d5821243123a4c0590e91474e0298034a3a3178c37251cf87521a0c148c09505ad085616e821505620a4289bc0cd017644dc12a51cd83ce040c0a651cb897a10e28dbc4b7236d472618983af0675471e0f4839105de0f828e2c3912031470e1e2831b0729470627585510a1146fe094833aa37b13e42c851bb81fa062a8dcc6710e0d46de2058434a36b08cc15f51b38cf21b3a8d8c0eb013d46be2028422a2eb191c8ba51ad8b3213cc28d51ab862a0e6a8d4c23f067d469e0a3854ca34b1fb428651a38fda141a8d0c6df0bfa014c2038422a33f13c428d519d874e1c1a8cdc313067946661d3833aa32f429c8805195828e0d828c9c29f20cd46463f687aca31f) (q (ReplayFast.packedGroup 6 0x490e32384e4a483018c920827d04ee3bba920c06300be33fc1388ce8a47b09ac68d52398df648e491e523f92de1c7c49c47fd8dda1ff4859523d80c6017c91f8d0899a3334491e523f8bf209dc77c523d80c6017c91dcd0904fa3d22668c06100be0d241358cd0a473017c132826b1a3d35ce06380b51ae548de0318061079e0d923e1c7350f8a11043e152358dbe1b8c116523387460e5a918d059086948be25f84348cdf1784337522d9d96099c75e51c389164426202846c8ecb02dc2da814c851f16248624177a17e094a008c37f05660a3c0bb800500224422147c76521ba448439f828f000e021a8d1c3a52055442616e9108a2bf076c07a9148a25b13ec848c4130dc915060838541029906be0d791baa10f1b9483ec4bb0cbe104c2374f9b904a201a4e9c81b0f291b4637386e90dd61b4c36887170e2a1c647cd882d1012274c4e78c9316e231e45fb8e29079e169c2da85bf0b7a1c3464286ad0d4215e42bb80cf192e05bc22b8c4b20fa297c0b98bb306360e7c1cb4f9b93a6273c6498b7118f22fdc71483cf0b6a16fc2de870d190a1a1435686a1019e325c327865108ae0a2c62591cf15720a345d98f89873e470a7a8c06304aa00ac0674f4d862205cc8434f3f8af23bce40081a09cf70e7c3834e4d8d321c2a721c4f10dc938ae0a38db499af1b4c36a8cd69c530f3c3874db589f2163c8db854c9ab3078c8ed49cd8dae14224c0c5fd00a646ba497c5db053219a2092c319024a0cfa285c6870bae193a0d2c1a5212e142a47cc04d014523be79b8f570c9a3d82474c07b00fe1a0411f82d8916715bc37e488f8042486c497871b124d0086010888f1d3122767c58dc105663e72447c02111d2227437d86470c8624a444780c1017e020403f892f0606092c7a382df1e6a24ac35788998c9a3d42439c3471de50d462f086a10cdd0086010808100f601fc43988ad13b222641aa89c30836262c1a889eb051a115c6d08085110a0eac2d08d590e0d0d4601088731132106c1aa89c3115a01ec03e88b306a22212459c17319ba22ca44cc02110e627647d8802110e623e44ec88ef13422604456808100fe25fc2ae82df13d6226428349ad876a430a44cc28d06221fbc3f488250f5222641c089a5876a1c3244cc685051a22624c0c08100fa13a4276915d1385226e1d38338913319442eb869913c921ce4c9889b10e62274477817113020d54860889910e92606439898110b621d24c0c89b10e6227447781711302216c44cc0c1017a01f44d285c1113124262cd89cc91370204016801900fa169c44d83551212164a44dc87311de05c44c9889b10b6020403f82df1359226e6da8e2910b6226a714c89d00fe01f4146885b10ea05cc7398e81069238a26dac85b13493586125912c9aa3103c2a649bd8d5e1c2a4dcc08100fa16742c9487390e6264e1d590da90e71bf42b7887290f310043904873913a147406080bd1aa21704477817100fa21e44398997132616a444cc1731d4638ac1a48e7a90f305c44778d5111321bec44e86fd0a9e147406080bd0b820c442758d61137a21e44dc81730e1e0ed41c191a30f5926f62d486470e3626f26cdc0c1016635ce36184e49ac305c403d807f1ac2366c6b98f3f05663d326cdc07f1c860acc7264d7380fe0d247c482b31f3535866df8d610692366a44ec0bf0056094a44cc51d018202f42e0831100fa22844308899113a05cc27685a91d4615e47158347212135461aa898193021bec47c89cd818202cc040807b0cfe191c912498186aa00b400c89098b36108a47cc02d0032108a477c021121e240c38d91711211008638b890311de1c5c47c802110f20d544c08d8519ba27324c0c9b902e6260247cc8ef0e2e0084014801900fe23e443c89971b0a33744e6828d0cf21c1c1d3813511a204541b68e0a99bb19c466e48f991de1c5c010870110f223e42cd89b902e626046da89cc930301fc03e8d5091f30dcc43c8981010a020403d807f1b3e0a3416f88f88043030405f80bd004201ec00c802b00fa0eac10681c5037e457c380859d0252260446882451ae548a6040807f05bd489e36e87f10a0d488e3f886dca44319e43834351875616841a8521f8b4612626eecdef1bba06646a74d4ba4521e724a2c6850e1908866a5894506fe088290dc3a9242301ec03f92109bdb0c2c1964ddb9bd206646a3422180f601f411089449a9701fc6ed8d4b0332066c6f64d4b9bb601ec03f8d4b032e35f26b9c08100fe1c5c6c289b919ba08cc6b989cca41b115c3274e2788ae15da1aac08100fa16641aa4e03a10614226e9c2331ae70a3422b8f029ab31c6c33c89f299af14244e4c32d0f4b1e7c3f9435589e616521a8c20d03890886701834d1ba6389c0ce8d5882e302f4906822102e22724014814d1ada216c442890f13860c440b983830f6220241a886d30dde15e44f285a70e161a647354351a41a05c405e8029029a35cc42d890f062204dc4e48221110a35b44e1817307061eb43d2835506a20dac05e8029029a216c47183a700fa099413583fd02aa335a90ac5790b4e1c3a6b9c171005202f46b9814c9c2f191c37f46158c2a1b926b9c85b242d27260b8920d005202f40a689c910b635ca701c07b00fa39946ec819d1acd35ce48783b712c927261da8029017a05344e4920d017a00a40a681711c06) (ReplayFast.packedGroup 6 0x1adc38d867313951ae60c292888d6f221c35b80790d72142c4e386812552236235cc88700f201cc41687db08fa132435b868111251ade03c807300ee1adc329882f105a1e4c3ed86bf05791ade03980770d6e1ae415e46b780f201cc3c887db0d6e11f2443c07500f201cc03b86730d0219e433f8983130a225448c86530caa1a1436c870d0d720af43c587a9070a1c74443893c923301cc03b882f0f260c0c15e48d98e2a22aa460c31b06bd221e1e58918906f20dc33c88dd0d020c0c44346bf8d7e11f241bc8370cf2237241bc8370ce6236241bd2ad105e1e4c41b92af138d20de9568827106e01cc03b86870c661b0415e88870d06230426488bea55f1c5495488e0a55b1c5447080790a164aae4e392a98c861bea953c3cb0e194a961e7870ca5470e841ca47458e8a000c0079130a54300bc1ce8395217e0e9427c818ca53f0e5c1ce83a3203d06e607481b8a53b086c12b529b88da0b7a94cc6e10c554a5e2ed86730bf947868f08668a52b1b8c1b15293862a0e841cb4295852a05b2948c0eb01414a3e25d82f10cc61aba946c4f90b6a1512841c5b52379380e02781349aeb13ac6ba85551c0539be7ea8fe30c9a3e2a6bac55509d614ba490cd75124239ba69fc5d90c4d349631d8633186920f6692883c9063349469f88311a8534968418d24851f042c147528b8896173426b47b781f2066406a87b6a2a3039c8a8528989e61642943c6e5077e179401a4fa188063e82933c619245d139e11184e6a4af042c2c690c4a293499c13392568f6f073c1f387b722914a1633a85e708ca199a941c29f05a54a062d181c8a4df067493741a7834e027293fc7eb20ed44862c5818c9f830e1c7e05111839e03843a4474da22244843a641f9833a03540fc527d918e10ac469527b8a061b926bac19d032e35d293cc6e306cd49de2fc8f1ea4eb01840b4527183ba149c09e4f6d84ce3db2937c2b7010d49b601380170b36145421152698b36126292bc2611e19495612e8d1aa4a7067406a80888e4f0adc04544d58e4e135280dc28d2035329e1d2818c91e7329c4794cbf8fe61e7c1984ca7994e017c9298d310bf232fc677525380be018c68082691a31493e36886f8a48f1b8c2a6523f88563daa91ccfb904ce3dda8fdc2671f3143b62208fd6a13f112c7e35083888a11042238ffa9cdb073c1004e018d421c326c1cd0d13a93496692844b089a3fca692cfeb089e3fb2686c715139d1f1637c8723108d1cae39586f8801b1f14875905f21da003409e4d038bb217f266ac6df0a9133266928d0e997f018c02f92531a0132de1338f12996b1a0c8314ca7888e329c2fc92512489329e0318ca59ebe099c7ce48f380ca018c4794ca3994639b40cd8d82994706740cb8d6e93bb190492449af88ce199a4ccc40108b525a60ea91fa91b71c5c38f89608137026c65b8ca3033232d204dc09b194e066c669409b833a065c6524055a4721bec04d805500ca018c46d88f3a48e3d5246dc06300be110468085f924a921c693788fe80ab026c02a923910e22544266917112b521c6438809b0df648e41ba88db11fe1334323890691b7026c91c924d119a13348b888da90e3026c37d805524720dbc4a884cd0c8e256a294c4eb24ae42ca04dd23f00ab1bf42b786fb00aa1bf404d923702ba48e492788f10a5217e4922452986d648ac45e409b8c8e190c02a810f0dfa48e42b6809b132a13344cc409b8dfa153c91c809b099a14a242ec4eb2165181e1d483fc8a53269c4e284eb1c0642ca09cc6a10c59015602a86fd0a9e48e429486430c8e15b409c84cd0136266209cc06500c6017c4d389c50856384c700826b197d026e4e789dd135e13ac85990832381015604d805504d604e4294c96f0c8e49b209cd239088217e4934405581360154938923880ab017c0308163041a1bf42b680392472037c032806300aa38e47aa8f5d093e110442e896700d625a443892370e6613ac294811511e222f409c83a7067640d487683090dc224541dd8f53069e1c243d1862d1ec220fc303897481371bf491c80c300c2017c47989670ada058c1068871022a22f492683a706760d048a0924f018e030c05a806300be005c6868cd50b82066c655809d0136166c16748f38dfa48e4031806100be15b40b1820d11e649c468048f3a472018c030805f246e23cc9278cc891e717d491c80c70186018c02f923711e617049278d0c91e7018c02f8027002e23cc1a483471a06108c1f9909e91e7219447a88ff022a131c45788f324e7166c8ce5271a46e493a937c4cd120d49b638d89768f831f04044526b8d021c1a927c6430c8e493c93184cd120e092c4ee526980ca018c02f8d0524cf3bd41398f449e9313947a4485990b20caa927c643249d499612e82611a413b860fb8ee0a4c723fc12589c49a4b0974692526187421c1a815c3af2055337e66f826919c13ace13782811d65497e1e5925d873e0fe292dc59d0e0d32ee7088cbb04de37f292cc7a52201495e8418506a4ab33bc929c25d1a314916031805f1a0249147a1525184ce0984785524f91e2092c4ba524d80c601841898362a4971c7c4a3524980ca018c921c5d90c5548e606380b52472490c8b884e500be34b41338f96a48f019402f8d2904ce3e4a921c6fb018e02d403192431eb149161398ef0a4731bec06380b52472)))) (q (q (ReplayFast.packedGroup 6 0xa461d1808105220b0c98b932f264e4cb486c846f004e033c16b80eb266b191c367532d819627c2993d32d264e0b0c22a870f262a4b6c1da92f9266a4cee99193398e2e1c6451353359c9a045499a933316822ffc18586ef04960dac99bc34f10ae37b2999c1150e3e32545b985d706d24ccc6f65335822a1c5c38c8b3917e64b042eb93338f362094998c64f0d0a1c2a997c0b9019a11bc16b801f01394cb696d92b6a6572c3c994c717160d4c5e14883a3262d4c9e96d92fca64b1e641b58deca5fb4bf4959c71725654c8e530871f145d4c865e9871f18994c7e5fd846ea63b176432085fc97f712bc5fd531b8a0206242c85319895e11ba95fc115257d4c5e38787070e160e342c29086a62b0f5c38749cd8fe22732979c4c708f54b1620584b708dd0b0e2ce917e85230b0c96292f30e1e0e8c04083d907b6436414853138aaa2932148c291019d4c461d483f8919f218c467916b117145e68be9179127940b68169166a61f425c8e0530d823e40a289cc0810a36101489c530b806211d2975c5630ab631da96ac97d12160da4479522d92c223ac916893885870b0c96a92eaa613423c1c25307a6024c1638d93038e2a3192980cc630e2e31b295bd205256d4bfe97f871d0e321c7c64d52ffa5fe1c5c38a8bf6a5ff301438d8bf8a123104484852fd98061c7c64c52f9a5f24bee38b871915d14be6591871f15e14bde595871915d94bce01392f2a5eb13ec01a4205840a033a979c0c708e94bc62ec862ca5d312ec17892e8a5df3e6c2be52ed845608742fe52eb8e1e1c2c17784bb25d30ab40198474a5cf157c2b08c2aa5cb157c2b08c2ca5c70d84081c1e702060632970c849216e1fac19692df8db6142296ec0f109c94b6e1e5870ea3c7478c284512da25a11d265fccbf0a114b661ba836b167d4b5638584bb08ea104420992d4981f15642b18c0ea53f4a7c2a98b10a5af00d4191883d89fa1b92418c83d106142362769167211a141a96ac6e5071a1c3a969c3db0e1d40b6400917c97f712ec36542c38586166c8164295852a05aa5bfc9e3214e43f2161c2c3258a166c22a906305161c3c38583b50d0a221c5bf8bfaa5a31c7c62f4b7f8ca620bc3d98f39173a1c7c5bf4bfb95c61c7c5834b818856182a443cc610e3e2f72161c88705862fea50ac82b10521952161d2c5058611542cd91bd0b2213a4831828b0e1e1c2c1da86850ca620a441787ed0f663ce45c08a150e3e286c08a85090aa62e4250acb85142a4b3e08a91c097032e0438f8ba2858711542cd91bd0b2213a436f92c50586418c56ccad90e3a1c7c5904ad995d2195e38d8aee85870a2c72687070e1e1c2c16183b50d0a17f432386570a0e2b648fe8b1095b341dc2a88af88caf1fbc3f488250f52195c36c85d707022b625fdc887258a166c2c891bd17f54b36219862ca58f031401a4bfba58e140436f8bfaa593153c37e4bfb8b36418c22f84630e0e1c3c38582c305de0ab400e813517f62fd65fa871f0e3a325a5facbf50e3630025fdc699087617f4323857125922fec965c71f0e323262964cbe70e3e31da5fdca2b17f620ec5e3811508563872963c59b20c62bb438f8b1ea58b166c8bf52c386d237b2960c36d1bd94afe3cf8deca57b29ac08a8c6ca57720ac41452b980a60b6a95bcc650e322f6295ac71917854ace38c8bf4a56315742af8c38a55f32fc28652ad83ee067a902c71f0e2e2f82443c88724a24812951d04102c54a7e2ae855115ed4a2e2b88166a5070bc4364526f84460bb415652538e361c7c5775251817202dc156802f0315481622f9204a48b03f409a52418aba157c2a88c20a45b0db4479520581021c3c17791f303d2008c06751fd8aba157c57f401185c200428fac06723e9450e06a9142a27b07bc89e4d758dd235d28f2c0df25154726070926e8f87037c3e14eb39d6648b28dfc56b2409463e0f891d6a30f1b8494f51758cee4a0a393c03f0e4d45569209244a29709ac92850b5807a4552420c0371081272e2ce89ca8d73166435c50a383d64482834c03d24a524be33b892ea03f0e9c8514fc1875e46fa7b2c0eb23f937362ce91e49adf079485a4cf38cf245d2419c0d31065279e1cf9068930b0c5495148e98ce6463a147c1eb051d229e1778fc0912b0eb4474483782524722416c1eb22951f6e330901e8edf0bb47b246b78ce61adc41b807500f201cc03b87db13ce1dbc6d08d710cf21a04453882d0f5e24f4496888787221c3a3b7c9e7106e1adc3ed888708ee1c043408679114e20b43b787af127a24b4679887f112a261468ec40508e533ce03a8073034227c425789d10b9617446e649f1880a11ba44ac07500e6139c4f880cd097612dc15382a9006608ac23981851129224e4498d6e93e311c423780330822461c15549e7906e1adc381868113ce03a433c88a713a220b43d7893d0e3e24b44ae83cb07f1279e340888708ee48224e5c1850b2526163818701130706144bcc5910dc60e6a49ec07500ee278a3edc6b70fb619e44f347db8d6e19e43ed491989820bc406748d991b233cc1338f0e91b309741308d1c912b35dc6b78d671127182431689c68fb71f6c443482d80e601dc3b191b48fb701e403b86bf13e21f6c3e9881b0ca6195434285d50bae271c32186ff2156189a3edc07900e611f44e884c712f11afe38b89d08d6f) (ReplayFast.packedGroup 6 0x212c84687ef0fe61fc40b787d90f3e213c9d6847f065a0cac37c8083021e08bc31781c70e0217f29e7c71525fa30ac64b83cb2186212c64887f10c6a213c37c53cb89da4e945b78b39240b115c28387e921164d9a3e2cc4b1892302c5e78b4f0ac20f2c18586eb06da430c62386350bae1f12840c6b9074a4c1c91093cb0e2e48144d083cb035742040d583f8a79b115c415880526cd4f2e35c83a518ca1c6490c8bd8a79313b422b93c78aba4eee26393baa78b131c22b93bb8a0e11ec5edc7d90fdd0d2e1d2934b17b64ccc0be93bb06964bfa9e1c4ed0af14f060a38366a77f115c84653bd803a00cc21153bb87ae0c6c98a870d0d3a1f6c2e093b98a7e1b929dbc5d90dc937362da8dcc958b0dcc1bd8ac4a76b2ba41b88ace96b31bac3738b58a7670c0c15d53b196e615745a653af86161bac1a753ad8dc2177c5e353aba7562f628fecc8709da319257acaf515fe2c8c2ae8b0e95eb4eb48fe856315e94eb657c8561160d4eae2b18bbea74b2d5c2b08b46a7470de49c0c36b2701489603d8081016603049125363a6c64dfa920c8f31179303e9d29241181e4e8a9d4cffb1dd2172480153a7a71a0e52150c025045a0a8406753a5a7524e9c9d253a998aa31942ad8c10a74f15542b08c18a74b30bc2a98c7aa3f73d6c8fd8d2ea74731642ab8c16a7431c5c46f539f8996133457953938cf24c744ee905727254e762ac8af6a6bf0f2c96d870d0982170405e935ea72f12e44b3538f8e2e1c6c596538b8e2a2c829b3d39d0aed49262eb86870ca11ae62d0924909e61ae40c285b926de1652924c4210832106c1d285a124424e5c38385f50bde1bfc9b386e50a2e15a49b6832327164e3c82c9393209a4924385539d8b4e4b6a9cdc07d00fe0e62924c0c524921aba9ccc4c120994e5e1d285a124424bfc9cac3a524330f2c90c5393874a4e3401a8181178d4e4605d85c0a71f0e949c581c9038648240c080b500694e36190832300694e2e03e807b038d4e262ef822ca70f0e6403f9080a70b0ed43875383803a027a9c0c37516814dfe5b9836917f14d7e0f5935ea6fb13bc5af537b8e3a2ce2840c3cb21020e649bcc2f10e192f6e18d83d717b60d9a9bbc5c109821c329bac0cd0b814dce1ca93718fb61b929b7c41b13e14db619085df0dc9439e02c90e6984b132c2638c24a6d7190c37f5369841e0fe2527c12b149d4d9e28786fea6cb08cc195536386da0ddc59c536184a212fe3158629097e10ca9afc0c903e242029aec67f23454d5682b8244a6970c6c1eb8396a66b0a2c999c31b07ae0e52996c52b25ef1fe440252d18cfa45fa95dc2ff1d81478e2ac8563183945ee1ba8c02a137321c6a5c71f17e12f9e2f286e497b7139c1ca4a298dbe28a25e3c39b072e0bbc1534b558cf6167c73d4b3d8636390a514c2510c590a461488a28966f1b841ca4291966e0a4259dc71f14c12cde2cc867909e616448bd870e961719e49964b0986361b92582c67d0d952b2618d839c85230a44514c6791451298e31786fa949f08340e44a2b85160b62514c40517f611d2507c02f054d272625d86c692cf12ec38548878e321c5c544429185221c0433d870f21b21c2c237907d082216441c786e48c272724286434b86363e241e284e706bd0a46148934108be166c96d870b0d0a1a7c1a58a0f25a61c1c9ad8887262a393422a8a2912ce2f6c5df8bd50bae1bbc30949679c9a4c54514808106d2259c06784db14564b4422a85d70c9e20a43cc8233268528ae38c9335154d28a622a8b5916aa2d0c2eb86ed0c2710ac3278829103e184a507c34b2682166c3858685262a393422a8b0b16122b242eb86ef0c9e20a440f870715ea4d6c582887b8856184e31c860a86974d042cd870b0d3e4d2c96d93151c9a4c6c22f846301021c1c9ad834b0c2628a4527887b1456298c50786f106160da438c8a690c8e1c3c8c283b5045e4d0c3ca87a1213528a6383935b262a04548b88a29167a2f1c5f391e3180528a608a871916f630e463f92c311af154c2758d4a8c27235c97b86470e1e0f6c06784db0d9d0d2e2cd870726b61c2c342934b25b64c5472684550696184c59b8a2514524aec5034b378e0e4d6c3858685262a393408a9171166e2cec5e28be517fe478e2a984eb1a964b0259dc30b022a175c377864f10521e6441592c109d62faa59bcb4116762cdc2eb84eb0aaa478a309c59b0e0e4d6c385868526964c5472684550c264ccc323870f0dfe0e242a7859109d21c7c2838a0b14b64d543f453338e32299c5098a532577175c377830b09d64aea309d3151c9a11548b893328697166c383935b0e161a1496d93151c9a11549ae8aeb158a2b9456f85d70dde13ac21585530c9e20a43fc881f105614bc1a58612a6bb166c3838e4d0e161a1496d84550e3e4be4323870f0dfe0e242a7859109d2141c3f788250c9e175c58e535ba1064d661c4870ea5774aec32751e3a3c6193a9abc79526ab175c9a9c30b0dde1c8a999c71926654d46125842b1e8946162fe841f2309259e4798966a69f0c2c195534d8ada1bfa9a5c3a50e0d4b7e3cc87ed25be0cba9a4c4f9268f051c2a3534586d60caa9a1c30b06d20caa9a0c405263d4cfe02580a2a67b0c2c1b6832a930716741d28982a65f13ac284532d8c8e1b1a993c08508fd4c5e1cf831b078a0e5a161c04b0139)) (q (ReplayFast.packedGroup 6 0x516e2af945aa8ff092c62f547d81ea04f29bed37d16cd51ee17782aca8ab5154539546f882211b29d2c06103da041c97a814c96874e942b18b42a75b51bc41e93aca8f30dd45935477828e42f4a3ac36128e70bcc12a5471897a10d291cd2391a8551be18986e4a8db11ac47454678b3a519aa35c14302c9519e280818328ce51a64278594a8cf1674a0d859108de060c82c417f82fe1642091d43702460e940c0810d02ae070a5a1cb43168e157c5a65465a88a1b926efc6391bbd518e40d8650a853100ca245403a852500aa30cb1522f70dd45f54b2ba2f62caaa2fc37b06f22b92571c37906f62b8aa2ec2330509516e2b18b8ca8b308cc87e545786c6041c372545595ba0a345955453887e11346945451a27a058aa27c5fd0dc20ce2090c1210069513654b855f1525512e2ed866d223617f2a24c317063200d2a22c31d2889511e54e8abb0aba2a9a29ac5350dc950ee27c941aa85350eca145445863e00d2a21c4b309bd50fea1f86ce9997346c2938ccaa8830bd412a543f89be12d4364437f9f223f9c1bf8eaea82f3d6c79082611a5d0496092833f062e00d2a0ad417282950f6283884b09d631baa1dc27304ba3402652cca51a6150e627e831f0dc950de2d084f5006a048c28d5347828e4d1c2a584fb086950d60a28164a3cf479c5f0543382be06faa18c14706c950be0948340a85b1b8c1af542ba34e15c29d8d3b116b94eae8038bcb17c215745fc5007a75615842af8bc29f8715845c74ec98992401a1f3cfc31f320fa476b43e587ca0f9c76454299e86452c68c5427864a1b923a2c05d0e89479e1ba8b0e8507479c141827f04da33faa12c0ff02021b92a11c6770e0d508659386331659507e321862aa83b0c7c1af4205841608129c0d3811e8609bc68c541b8b3a163aa0cc30d06162cc2a0bc37506f22fe2a0acb2306f62ba2a09c5010b21502e1ba8c04a70309a41408d00958b2b149c049798762176c33b829f0cd2502c0c2859d12f21c241cc540b8bb619dc14f86690cda12ec9ae846d004e02041d89241281530262668c25181150461258f58a7034e04569836f15e1503e37992fe958b0de4562540b8d52033c1ed940a879306d438343c7878e0f22a06c24b050d502e0be8398a8130ec4920c09105ad2f565df855b17a90dc6457924106e222daa03ceff1e4a193478e5405880610daa01ccef1de2099c785540188ae31029ffc8f312f94ff61eb90c2a7f70f5c38653f98e321c545474b818d0e2e0296ad2d511bd4fde1ec93f58d3e1c3296ad2d512c14fce4798938a7e30f649bc8394a7df168428d53ed8bae19429f5c6db26c94fa638b8b2a9f37193c7cd857aa7cf2f9c01a53e586ea2fc29f1c4fb23a14f8688584d0a7bf1c6c64753dd8d321b229edc71f15211d3616e874c90b30c2c1b68858a7b319ec8d15343a6861e5236ec6f106161b725edcbdb09014f5e2b786fea7ab02c440885aca7a74ddc38753d186161bc441553cf8bae1bbc34393cb849618329afc70d25931304387445f8b72117c2c9508189721702600c4bb212211d25eecf9b0c9d2f3601985028d73115c23d41ab8d7242b40d54ad98e322f3a35cc3a517ba1ae45e68ad917b21c748b88c6295b30e945ee917115b12fde264847a95b32f34856908126be4d749e58c0117ea115c2768ad9074a2fdc9648506a79b16f43854bf78fde1fcc3b187d90f3e11ec2648bf6a797312c38e8bcea6bf2fb438e8c84a1030e942ce87070bea1bea600cbc30e3a30b25e6d0ad03560e945e68bdda11a06149af4bd785ea05da5e6cc01215a06ac38f871b26ba1ae45ef8bcd17ba42043238bd70dfe2efc26393cb0ada2f529e5c457202e1d063a08806980342b40d5917118014f1e0298244a44f1bb4902c4eb244d300690290ad03564d741d28c0126bf216c9af4c018e3e1c6c6008bd127962fba902c71f0e364d7435c83a5030a1674840908d21062f445f484eb17924f1c22a85950dc648129e5d3c9179114b6378852ca78b04a419f53bb8196137a9d6c4fb20614e4e2e08710a70f1a144d25385897211c29a2c4fb0dc94d0e8458578a6630c2c99853358aa2157442d8c1ea66308cc9a2531d84660bfc78852198b4e4e12810c457204215ec36b85a7266148169de8bc697ef2fdc55c823305fe4d0c15d933516e106ae1d281ab030a420497f908d87964e1a840c59d074a4882427c4b908dd0d2e33c931c838f169c38541aba6ba1ae40d58af526564be41a587171606071c57f434b96022c5c58f84ed2409071e58d8b2b09da4f120d5c34b26ba0e9484081c70e2e1c6c427909b1386323c1e581ab2441213e38f8717074a213c84693930aba48645e55393861613b438d871f0e2e4dfc22b93bb179630ec1e590c3186a1bbc2eb93cca6ff4e5497e508d89da2dec5a693b12789213e38b93952641071e840935d06961ae40e389d916e631348fe8c871932115c9ca92ff109e19e43778c950bb24232427cb730616326455d8c4d13b21ae497f937f0cf2213c2ea85d7192a423698e86990c82014c31391a108064e4a427c72310561e543e98829065611fc15a8654838f1c6438a81c718462d9c6428aaf17da158418586eb06da0f2c8618c830c6a1f1637c8849216e4d920e3c7150e321ae41d284ed0f8a4f2c18586eb06da071c2b092191785071e9e78457074a) (q (ReplayFast.packedGroup 6 0x37ae17882ac932b1bbc1258994896312c421c427984f237cc6f58f9d04ba3d7a6f9cdf304ea098c7a14df39e1609a477842799be609fc13c826d1ddd37ce6f5825f04e23d3a6f5cf151dfa09947914dd9a9861c3a6a9cdeb1aa535266ec8d489bcb0f3c1fd4d559aaa37940cc8df49bd737cc0cc8de09bb337640cc8deaaa3f35fc0cb8d6aaa3b01149aa47578eae080aa8dc2671b39546685f8254aa2f03e409e5515888a3d2a0e2c3ab0389544e90082a4aa2307a41c8912a8f8b156c374863f06f21f12a87c4b9221154362b9818caa17480480c550985c2433aa83c77b0401541601b806a9b07360c1005503895e27c2a80c311070553fe0f5818aa9fb014ca7dc419006953e61ae83faa1cb01dc03a8d68a1bf00cc0188325077d3efe0e790df21c938be71a83451c5d3d8e7b18f55069a3efa7b1c349068e3d8aa7bc36f06d62ba283cc0e320f153d6505824b14b553ce2ec86430bf90bb611182ed04a512de25b840b08751e1e21e8786a9e3101442748718ce621c2936c67d078500561a9926d00b20052a77c7030d9d53b6233915ca9d70bd412c54e9822a37b2a73c599210553960a3816aa9c704c41a054e18ad21bfaa4fc25104894e86a248035023a0cea944c3a1067d178e2f184310c5549f6189949f28ed440e18983a721620f3c881836088271b7c2c885950826213a936c34f06a6076c09e524b8e1645ce2da9135897211b2899c6e30a8d2fee1458f388d2b2fec34a86669a6f1c1428d49d584120f361e683fa938b0e9c869494b89fa15224a0c0531b4524162da943a91f7423c2bc48f581ca44ca46dc1ad0319234e85f8256919b187481d48c781de017c0f8913491871294200842c917b03dc0e6817884570aa4152822b0ccd22be1f9870690e3176c33448658d261b22394c6930cd11b062cc928886e31b041b881c711b61c5c91b89d48d830dc445e86c106d623ea360c1c706e201542d386fd0ade1bec3858d73115e22f446186850c5e019402f837506d623ac43287ef0e522334323890510e2241c21586c104fa34da461c36b11e122f691b81c706e2015437e856f0df6169c385924b00c601841b186e300aa169c0e385a906ea49b44a548af86d623d491b837512810dc61b888c311664e821b8c50522e6018402f8023002e22bc37d83710ae22712457c8bd118e45cc45786f10c5e4e8402a85a70e161a1483b88cd0fde234c93e882129bf092c30853a1a742071a9d8c7eb0f9149b606380c524da4ec42c788cd0c8e119c3575173838e48dc8b9527fa4fe4402a0fcded24ff1e948e052638e3e071a8b9c71f116d0936126860ca1eb198c237507b82e6444a432c06100be4704087811502c608344324d83a1ea01aa686c5a120f527561b5890a939f1c5c0e349c582d605a41068134934f13e42da854c8e470c3439141c7934e27548b881c6934f5384a6f499586220edc1a7496f8d2623a24a8c67d0d9123fe1d19172838f071c6c188cd8bb20194031941e838f071c34289cf138a18cc68689d500aa169ca6f88cd0dfa254471488ff24c61bbc42d856f134e25bc4ca842b0c2249fc40e54e186f60dcc4a8923711fd071e68689d5038e01528bbc67722ed23361ba836f119a493447f54df91e625baa6ec625288151f61d690b0a39300f48e447c3893e1f0aa17c3af285d117e2cd845ea5d3198c9745175874645d2393c0d70e4d42d606a90b4a5db1a0497652a186424a82006c059001944c60e7947c906b1f0c220905f106a004c002913092d301d44b454db808a42baa6cc70b05ee1c3aa6bc6ad0e19535669a82d0a9a710ac7e454d18d32190436454cf822a4402a66c3ad0e0d532e0288422a993053418c833aa1f703c487d54c78e1a0bc49f88399021206324efc69d13bd53161fa94c387a60f4406754c1896a1c2a973d2e71826158c63054bf81220b6aa5ec04d00a206faa5dc6690ede18b2a5ccf991e4209747ad54b780fa02042ca414b829652d62a494710a8d3f6e7ed85271f9152cea22883ca95305041b153b58dc60d8208dd38d006a046c0c084fd2951027e073809e9f4705840e44edd9b4616521f2c3e51f460fb476e401181ae004296ad363276948b62fe85dd08450dc696a837106ee48b2963c0bf258d4ec600b80270845048e9c6812296872d0c9d846918d220b5aa58c4f528c952be27984f72189048e2d084f5024600d2976c5df047217f234dd2ed05591a46348869b055952b61d887c6a957078c0df54a982860432a53cf311a8609847bb54a5960e212c58b4adf86f60de456f54a386ea2c0a570c37915c152869f28b1aa93f086c85e4ae786f22b9a8e8c31323a1527634b86caa9070a3415d4bc58c6e2f125eacbd50aaa15845e0531d851a51644e9c9d30ca146be3cf88510df108d611a90fc9eff131c98e4f0f80fa01fc1cd4f039b1a3c3c1598f029e0f3de477f82b71b3d36c602891ae9b470204a41439783e20e5a6c8cd911efe36c415a8f129b23364415882b71b4536466c882b31e0d526e27c86e4a933101423a5497a8561512a4ac98111d1524e1468380a77702dc9dd544b8bb617f4029944aa92318dc614548f843a0aaa9e3c21f278d523605c948b819a522626f86caa90f07a48625485851a2dfa8b0c02f22c15006639940118fd520e2028034a90310145fd846ca8b7516c5c885611739) (ReplayFast.packedGroup 6 0x1642919c2ad24660a9a81fd23309ce0e72330c6610dc92f9e0e9903e94530c745148be6aa130fa4a844d4f8a3a15cc2d6400d801a10b26a6cd4f04fe3532ae0c1ed03de1c3aadfd201055956ee0f5870eaa87161c8f09542ab7307b40a6556b80c60d6c37283bf020e13d42815561a23210d2a8dc3e9040140fe250903eaa07187489b8434a90707441708818a3a70efc8e94d479a9a353c13885f91a8d518e05d9040a7b703b489f538181ca1af426b52c98972550a918c4832a0548362c58d3c8fcb204c3f251238a3a04f288bd19721fd424e1c383b1203142361d880910391419e06789df21b212cc3654f0f89e255aa759d3db15753aa638f8aba8b6317242d84ddda59237726afc5330dc932b61d18cac9ab7356c15a82b11abd356e6ad82b31c650f9e5f08a2f022a2bc20bfc59d02fd0f961f283e69b2b16e43854d55893e173421e84d699cf007c21a472581ea1c9266fc07728c533260698ea89987012409a4cbb80a204d206fc0df0896135c891806a997305141b34cb382b20d8a3a4c749001a32be009842c995b419c0f48394995732b46598caf04d232aa659c26f05023652656cdb32a3632ca652c283270232925eeceb319be339a4edc0eb0926510a4abccbb12ae330c1338e06935704240c54957a46209a465c42639992098cadd89571992098cadd8cec84c7332413a827b04c633fa4abc26919d124a633886970d9123560b99092914712242c0950e912318bc5ee8891211a228c38c8d5512ad228e44886790c5e486c65680212206224490d862f0cf232b4846922917ba006403f802b048a0d2c45189db11aa24a41198379135532b600c802b19d632b4787508d8c6e2f727d8c5d72419398e0fb90ba9aab1a64ab048598dd621624d5c28d1dfd25ee1cf908c91232f74448863b12f5224631f8bdc90df21bc448498f931e15542af89aa931f263c2ac899692b301f4040859b0b2601ec7c2867f24d1253e27585550a1124fe040807f00fa0e641ce87050dc61652489c719222d21be4378959129e24fc489892b851a020403d807f00fa02146d08d6908ae05cc4954921924235520e2c07b00fa16840e248a397ba18dc1a588a2999f01ec03f8cce9aa709141a54bdd9aa6398a2bbc45717ba15da6a9cd5313b218bcadc89d92ac23ec26a9c0c1005a354c219862f2699518e1738724a46309bc1408dfc9bf30ad41598df89e1f0e7c7874e639aa600b400c802b005248c2337c08100fe19ba313c6e10c4d37a6a41828d28c61e2a6edc0850901375e6ed8dd69af335e4731819b1bd156f606080bd06aa15a42e055bb84de0a0413d8eee90f3129443c55b98d323ec23c1d4590f06520aadbc67f2449354e31786fb1aa556d603f807d0636419a6a9cd5313ca18e44bf4d7b833635ea6a9c62f1aa61bec7354d538c5e1a6469f4cad848a1b842fe4ca39946354a654ccad2b6a32a41588caeab6b0acc15a8cecab6702fc05e802107c1344603f807d15930f5c5644cfd99fa193468855b1ab1a56be03f807d2b5b0e7c1cc51ab86ea2592675c07f00fa0e848d54cad995a33ac15b8d12aa7f1784a9f55ab89f2165a8c2c67f230956a63818eceab4f00cc0188324ab4b19f438353d189de115c9e888290c9d568e2d095a187564882acfc03109fe4574a7f858eab3b176c018829f064645dc16f906709760624236559b87261b92187c5b50e15044618781110659566638b8be2ab2f1c5c38a8b70ab2b1c5c59c55939a6a058aac8c71f16e5563e38d8b2288c31184333558da4360082ac5cb13099a2bdaac4c717159d45ee1bc917aab0f0dcc58a558586f20dcc5675583ab0631ea09fc0f5027d560e38f8bea8f2f1e5c3d148238e5a208aac0c0db00d555fe69a82d689c3121c07584af09c155f604a82daaaf712448ac47c181b2230c23c87c097ab1c645ea55798b7a4362abbca61022a3192abac719275555ce38d8c2eaae31c7c64a556f96e655b638f8b40a5df1c7c63d50259a6a05b27cdd4b70b811b5e7cd8457204a1b5c9774f9b88ae3e6aab5d22f0a9955a6186828d0709559e2f08668aacb167c3c753cb8dde4f2aab1c6472ac319e4364555fa9d61b22aaecf5f1cb20d347e25107a20e5172aadc1e525b555661e5839f07e9555e1c9882d26e5555618586ef04960dac9b2860d102b20543ca55538bc21a84334555183e21702aa7c8550c5955361d89126aa9718b4aa283570dc9552617990cb04a6416c112889b07c1551e29b8854aa8b0bcc0bb55438822161c23a5541a84a00d2a9fc6a10c4d3c9e67a84451e4d54f602480a2aa771a8495255398d0217f2a59d4b30069534633c94d0aa6f1a8438549cb88ce272aa9ac5bf0e1d54ce26084b922a50e5e0f583969e9f1a843144efda88a4a1a67cc4f928dd0d3e1258311069d2e063188b80892f402c24b86812411332677e8cc919f13bf677e826704c23c5277ecefd04e63d3a663c1d5039a331aa98c5c903fd54be02b80dd05ba02c2986c4f306360624986552d93aa0f3c38683fb0422277aa95c4f12a53051c2a455278b321c1aa92c7010e0a0b5a04fc041013d012e02591b0a31313c48c45085a0ea13ac8424e2789de389aa91c14702d1547e33b829f07320e543708109214619b2964d2c92a3e066c734552181fa04042c852c9833a547a6fac19d032e359a6f9d2c90d5d))))) (q (q (q (ReplayFast.packedGroup 6 0x5a8e5f986e70de65a8ca0a96a5a35e4402b51c54f275613c48cf811f03225a849b18549184a054474d844519b15a86201966d08694ad638b83a925695a7e1d183a90e2e5a7638c8b84ad371bccb4cc3ad07524be2b4bc6a122a55a5607690e8ad271c34a2093c0908b036442256918bb61b92b47c5d727955a361d483b1075a5a3499c86f3022a4be27a6c5d71e995a361d48705021e1bccae792b6ad1712ec2364e31aaf638c2b44c1e305a95a1e03d82d0ad0b00c400f8134ad0751c466a568182e613b447dc8fb2a014a569da82f3252959fe8398cba908b11e424e8844a4b34964850567d87460ec46a8567b81aa022ab3cc3b72a0159de370961e9aa313e438285b5061e420c8de82eb0b1e12ec8a68d50943b2e7c50e811515b50bae27c85b5210645342a342e785d60b9c79b56758f4a0cba8dec4f90b6a420c38786e503d226aa6dacdb50a7245348de567389f216d418794e721ca45342a68db50d424b12b38c693061d59be37195beacdb16f48ef566b8e2e1c5463c5669820a56e2314c6e10dc648049378deb0c5158f67208594abef1c6c62947c98faa1f223a0c5a9098e1d02afac11f025e00d2ae4c0f12c79567e07195c89aab038c6aa446388c6567aa8fc3a32a3d4da61d59368932b0dbc4ca552f80ee54baa91c56d2a4523d625188f48d2b19c434a5467805e519a8fac3ab297d00460eb80109333099c8fa44a5894a2662ae5c05f2bed54ae34195caaa0b0d74afa4f4f8bc23d3a069c0d32a094d8e2b5952a917b065c45e47298ce21ca28c0c67d2cd143962cc9180836f06dc9b141e780e643920c9c1e7032555ee075957aa98f0f64a6354db80be536a150c3210541515e18f9456a54319f416d422384464a82a33c01b28cd4de61e89378a93b19c4a4e566987520b6a9d7c36d275d4b4e2dd92d2accf21547d08498accb03a48ac41a781d2069a840c58b210142be02790aeaa2f0754a8b566384120feab30c58b20a5597e178866322d959762d7880d0ee9596e1798258acb304c4ae756578b6a166494692c52301537e33e954ca7d318e4a6f4b298dc64b6c2c489e6963f2c7c9f4871b1651595610783fc869f1bbc1a752078856481a9f4cb1f22e24fa2b29c699254959462dc90d8ac9f0f3c1fa564d8ec60b02b25c3b12b4959269058394ac8f094411654df8de210aca6f5645891a213ab21d34b06360f5c97156418ac2212ab1fc68322fd58f625a82f6ac770ea41fa5639822a143276ec6e306360c740c58edc965704540cf4aed96560de41bd8aecac6f16ec38556358b6e033ab19c5b7019e16ec6ec45b78b723eb20bfc5b702fd58c62f085e5055958be08283249c630b6c16883a31bd5356e7188d5b1ab958b68b08e02ac57569c88c562990421a1430653cf8c664f3ab13c2a3045958961e58e00ac47191cb0e5621861a0cbab0fc36106c60bcca8c561d8cf217f2b0dc2f304b5586638d8a96ac2f05cca805615813e058a9d6c3132759584e85f9440a34719d48d153498b6a4d22aebc70d0cd20ed4aeb5611862220fab07c5b50b3638aab06c4f9231952be42d8be09f5716840e481bf074a52ba7b7cffb1fae09b47b84f2b9f563cac12e8f6e869b3bc478c834d1c6920d624f8834ac17073c0fd5609a98654d44ef56078c3653aab02c6ab0e15481e37692070c1d50a603294289c83062c0c881eb0b1d38c60418d5b1c620adc720560381060acc7835601a23210caaffc2f319b557f60178033230a4ef2afdc0e9014157e634992a4abef03b46ac42d585aa1c3aafac1ed05e60f828eec4af08d9129e25391dc90f301e443c55f383c6084c05c83e0a4930a3492452f582024bd2411c34f10464f2a7c1c6511f060e029f3c67720c5474618991d127cd57c61d4867d2a4d57be07e818ca6c703a496ac0490139049638281249887140427f9030984b4b549b14c0998123094621558bab162c42af6c66d05b212ec8e15363a6c62c8a4d7c675135d57ae2338e48a7bb19149ee55e98bd23b12362c4930d89579e1c8828eabcb07c486155e384864a22679c05319e55786349870c8d2f19f436744c58d2e1312aefc3ad28920cfaaeec3a70681576e1d389c5009e42c2aecc313025a0cf277ec4f1233e54ac097811f08623bf2aebc28b0701575618990bca3530eb48d451ef874e0fd2784d4990931329e65383949b4b020425c91ee9b273c246d98d9305623692ae9c70307e942060f59080aba307ac86251e1a3c211d2713c28d1e0d1d0622b87411c4d35360318d4cab9f15ac8cf55cd822a496428641258832108428c8124ab97166ca6654ab8d0a21c25fdc7a917f53b3633b829f0cd93b162338fae9d7f3b14766864d1d7d449e1d29126a3e31b841af4de98d0e175c6f44f818942077c40c42f785ee47c246dc0fd11b51f461d583f88aeb128406c84790aea05e43b390dd0fa21cfc22d800901113c267848f81056a3c52784c2b705663c228f9c1e92955121e24391b1003e4c6282ac0e320a947161d390b0a11b0e448f991c5218a16748465289862a4a2289bc0b904a5353610d91d299cf410489b8ce69a8f351c6a655c9893e073c21e85232b92003c3a455c9887a57226a7c8551a9e40f2ae4c1cf0a460032ae3c1d12a35499e2019266a4eb1b0c25a84e49aaf017c93a4d4d9a9a355aae2c6631bd5570e23a846f0b36) (ReplayFast.packedGroup 6 0x47c85f80351b4601fc03d88910cde0b446c98889114a22b4445836d1cdd0fb61ad919f0e02340a1adc4230cfe340a045c0470116410209dc7152ae5022e201804700be02cc05d9445086a10cc12886232965003e02f80450436410489b80b3017202ec8ff800f0c46100ca2294b30865003e0229041017247fc007861b0276022c13fd695245504ee37d869925fd022e0229041001e02e48ff861b0df6017c022821b226e410405980b923fe003c31080ef027617ec12296951a6a022c13f910f06360d5c34883fb06b62f2438a8bca86b71c6438e8c3a84ff017c022821b226e410405980b923fe003c310813b06b65a5420b944504fd022e022821b048a5a54303805f008a086c89b9041016602e48ff800f0c4204ec1ad969501160c6c1df827fa9665504945413b883252c2045c21b1a6a011482080ef017247fc00782450c3617ec348805f226e02cc310835b055e34fc1a196950f6e022c13f8dcf1cbe04ec773427f855e0d0c1f68daf04fe395409d8dba87db3b1c13f8ed4811701142fd8245055e0d0c82080d12d2a34d41f6808b087e1d2413f8ed0811738b476d8ee31b0e03d401e875701161cf4870927122be3bac3848ede8eaf11dc23c89811dc90fb6b4a810f02ce011412282af068634d41f68757087e396409d8dc08eaf394409d8db687db011412282af0686410406880b32d2a34d402f83ed087e09fc3a4c7491c8d0fb61a183ed099a131c2b894b3288a105c5e8871918a50fb61f680f50276380c6d943ed9c9e358c1f6819d0eae42d23dbc21b008a410405c91ff001e186c02f9137016618841ad8d3f1bc2379c706857100be011410d9137208202cc05c91ff001e188430d835b1a7e5a5469a81671bc655047308ee91fba37441df87b706ae3f9a706c045208203bcb4a928b02be3ecc7eb827f1ff5379e10d8d35008a410405c91ff001e091430d85fb00be44dc05986211c1a52ca6f0c21b008a410407780b923fe003c30d9137016618846f38de09c1b0fac16b953f2cdd378602f83bf23a61b94aa0810b1bc1379e69a8045208203bc12285fb016e02cc02f94452a7e37ac16b83b113565a146f04691a69a1a426f1c43f1f4e09fc7e44de19bc2379c21f8de29a7f017c022821b226e4104059854f017247fc00786210c365a541ad96c31a7e0efcaa081669a7f153ca2286ff0832303a1adc35b028e1404ab547499f4e3b0c6d5815f1c19003e0229041017247fc2fc8d3e801b1d24007800c9ae301cc03c8d709d4701d48734dbf8b0e12e4a3747e59db236fc0cc8ea28d1f5ad43f284a305c61aec34756c584365aea66fc0f519bd5b0e2a48cd50dc652cab60c2ff060e2b0a885c49d08f21344885808aad7f01dc03980791b4152ce9a294b2ad7b0bd412956bba8e6510438656b986260d82280c6e509ff140427f8034940f5ae45038373145d5ae61b7837b1425045e01e81169c1b04ec70656b786ea28baa51d40b1659392ea518bd29b5f392c09d8daead6b128c35d84d699bf076c66f56b39c7a0232701c3ed1f7d04060808e02a0a3144c82856b1ad6245c451656b18e36289ab57c49522b1407659196211769334e80e8c9b190215446364cc78856328a662ccc719a6073c6624ca7994e0e72a81c76f21a20d7a87ac4bb21e9339ea81861d0066339c05c8254923301fc48c4d3980ea34e2b56c1e9071e26aab55cb4716da10ac5af56a38e0a451c1fe821105ed5a6e7828d8f05663c4285cd0b90df15a661e5839f07295a0e14890e490e70d24439504fad06413ab3ec5610abe2a5a2e1d67d1dce170c9d45137a26e410272ec3491cb9550602f80432a8159f62e293a89ffb13e42a34df99bf2351a35acffd0d6a3eca9d8c03d01ae0acc08bc0f70336045a9a6c7030c821b3a90ad5330b8111462a990772762114285dd6010c591ff62ab84ef0b521ff2511c3a907624c8a1f5c3b10af2288c42d83eb16753d96324929687d715e4b3e885b14465a641d683a307523d945da941507d5411e3b887f1217642840f9854f02cd0fae382904707d6043cb4d43eb990e05cc88087950f3a1ea43b890ff07d642ea823cc8702e6141408a94cf0f2a1e7484587a90ee248527b2c71f144715e41d48a2310b62fe2511ca232cfa0ea42bc8bf1269a191c3694a238af2216c1d496ab17c21c145e5841b17a6131c20c842107460ec4b518a23055e411c0b98bff12c22594b4c967d237e573c5a093a32bea047c1258239032239d474f87591eca0b42511ca2f2182288ab55d6990af20ec41d482af2d565ab442d8a2ead5b045485087e90fe6422c3b993c310b6411a9e1c1732176172c9e156ab8a9e1bf428283a927551e963d290a0acf359e44cac86913295a6642d9698ad5306440c78103021600c406584350a993c2638287031e115a9e20d8af4ad4b07ac0c74b2b8f5a1ec43f687711012428459585c527855a8e1d4885b2d3f534497f50a7a586429cb3c52ad8e3e2ed290ad0ff255a0ed464391fd24295a6eae78c64ad1b1c7463152b597b21c6c5ef52198e3a2eca4d6c71d16411b4e38d8bee8af30ec41d493390e2e1c6495a969f2d365a34b3e83b1075a0e8c1d48bed02e618fc4aa8bed038e0c3437987052d4615e42a793ab1dfa309488087950f524bfc4d683828af31bcca0a830d22025a943ca86d321161ea42bc92190705)) (q (ReplayFast.packedGroup 6 0x30a42ac8c1aa477569cb0050bb8dbe1b8c85d4749aaf21d2291bc3cb2b5e1f449b482072447277c38651db87964ddc96d51d38e2e2be248cc82d031a0c8c9b94017802e24628e8c0172d85467e00b94c48a03005c28044ff802e13fa8c6c0172965461600b96a29117005c4454d3f802e34fa857c017215d460e00b95f49dbb005c76e5177802e57228b2c0172c653bf600b8efca2bf005caef4c43802e310a6d2c0171b49455e00b92f4a2ab005c9434125802e049289cc01723a1131600b84c48e93005c3a450e3802e438a89bc01723a5250600b894085ef005c17b5067802e419a895c01728c943ee00b9182a1cf005c96b5033802e54b26ecc0171bb140c600b94fca04f005c9d3501f802e530a7ffc01721f53f9e00b93a093bf005c4ef411b802e046a102c0170409048e00b81229b47005c6d14fbb802e4eb21e3c017078d3eb600b94369ecf005ca244f63802e51127a6c01727193d2600b91849e7f005c89c4d59802e3562775c01723b53b9e00b91649dcb005c8ab4237802e08da771c01720613b7e00b9032819f005c0674035802e00d227ac01709e93b1e413881c9cdf0c541eb83609cc323ac5e449878e3a261a72fc5e72689397618d83d72329396e2cd90829cab07f48bb4e51879e58ea66ec0170cf61a4c66e95eb1c7658dc14c90992c6938ee33d869308ce57ac1158e3785de5782717d2910d9538b6b4b85e12a9d36d61e7921c9b274b142cb4d739b6a0baa6abc61f0a99308e6118c1e99a344ac2c94c238e3630625e6c1732cf125d64ba87ad07092f0e37083172bc240643944b81876a43fa59bc017243619ec34986cb09b61364a6195e093df1c5c51a49e98bae488a4f0c2ad1bd60bbc38649dd8bc252ea4e7c3ab0b461e3a4e5c3cf13aa4f4a4dfc71b168d26c6475899d9792261e38f8c2c91d71c6c4754983aae630ea4bec04d037125de38a8d9291bf0bbc11588df2a1504ce72481330e5125d618886eb105524c638b8c229217242c5e587171785242e38f8719185d241e00b9655298923ce38a8c3891e3020c0df4383876a0e0a475c71d178523960178bcc91bf51bc6df8fac827704ec454cd931875220638d8c2290e71c6c61447b5853e2cdc766437186e20e44a7643718cea119c384866a852b46344e586df05290d361d2925a852b166c2338ec52a22164a101c6e503fb005c3da41c784260a52099c5e72269048614594aa818f19c443240c58b6a151a061c0171306462c14d84fe816b005c0998120814f175c5c04065869a21cc7178e3680c708fc340944e80c308fc16d405f9f923d6c02ac6091fbd009e33d8eb8804b1b8c2a440238406029c0fe4017838e1c6c00b837111e648dc483871713de01542e380c7016a13946684017a2e2071c38b88f306e248dc485801706d6237a00bc679038e1c5c1b8806100be0e9c0138881002e355c09894e311ca549c75c856b02c608fc4df8987136207cc45481730b5213bc0428f3e802f071c38b8027110219e403183710186008c4ce855d002e26fc0c68025021e42843f487f321161dcc9e1893107964a4a012c1c70e2e267433c8017137e13b4013888106e20e9c91b890b018a0194030805f004a05a4aee833b206a15c411f86e30dc224c415289dd0a9a1ca44f085a713d21bbc7a6402786e2018402f820d11d5005e1b88027002e49cc2114645810a0b02031c8f306e2018c02f81c70e2e1c6c4be897700aa48dc37d85a70b8e23c4322870b12ea35cc125923a91e723cc4e793fe91e723cc1b88063038e015438d85a70b8e25dc38592370df639346b988f1282225d26f0c3152d31332e5ee819d1955258624f842c92b71a04aa6494787620b4a49cc3b101321a0c16d48eb8252058a1b8d26306e122de7168f1a86e323ac45b93f306f2258442d837091d724e49f98de112b6031c05a806500c6018402f8e3b1ca24934475837312c215b44a381c709ca01542668ccb04ca3422728cde1016a24e49f980c700ca018c135827d1e8a11047a44e3b92724fcc03280631c7609ac13e95151e8938ee71d93f30bf2017c8aa825f1c8f09946764e3b80c6017c6524e2d8c123c92706c67d2999380e1a383451c7d379e72e8f669bc337849f98de727e637849268379116d379e1b988ea9bc73d8c72d83451c7537868b889608273178409c4dd784e6342a6d7c6e50726544a6c9c7171859235627788d49b1316e43604d3f9b1234fa5ebc6ab0c59189e37086e30c562f5c3134d89874e04c485890271b0f22540104d57874e04c485895dd204e355c69f80b302e243a40b44d3f8262577480f8053063234fca7d4d798cce19b417895129acb0bbcb3749158e362ef2472c1312bba014c81383a72162223c80f88b3063234fc20c8035122a2394498837311e5245648a80349ac74734b0a4d3f862e407a5e8c311061a2b3a452d20b1181222e9b692d69113191c9eb485790ae0d4a3dbc5df043617f23abc3df2a691d26b0494c30e191bfe1eb95e08cdf19bc6eb46b38d661af47dd46918c9a3e52337cd79033a065c6b2401183320042311cdc1033a3b6a1f6ceeb0b9a3ffa1adcc9b25ca318a112c1bf03564312045c40319ce003c02f808b06b6501421a80c1019a096c11282271c8657f2158c2b11b110d6e045804719ce003c02f946308060d6c312843309e215ac37f83ed0262) (q (ReplayFast.packedGroup 6 0x290e989855f0ab2290aaa7c67f0bf95456a8a846f019646ecaa757098d56467ab83c6e5077e144ca65435b8de60d6ab82c70926e55a26b44870e8d6b1c342de901e8d671acc35a5703ac222122b80c16b2dee56e2b7fcb710abe2d6ab7ec7152df552ce38a94b2929f04544a756fb8e2e2c82a60c4b329815be618596e4adef05b407d816aadeb0c2c599569983da1c3ab2ac5bf0e153f961d4867d2d3249b2031c3ad00c539961488592847b08f40969288846f0c5411b90349beb175c7f24b83875659543a4464f8c9e194422b828d170535eeaf7906e9a9335246fa8d7b1cc95bce22b8a1482ff05fc2da82d4ade30f6ca9a4b618dce2d82b77d6ad03d246ec19d40b5816a0cfab76c1f103da152a9dfc173277d5bae22a95aa8d1f03943475595809e00d29ddc7192b2928561888a149fff4eec7ff4b618dd21bac5b056e9828657d2b73d69905a55b9608a8612adb71c5c58e5491adb618fc38b9490adc703a416b5453a8a650fab70c4212dbf106401a56ddaa2a46b2b6ac6831d7124660f589189ac716841d590a9025608340e48d630385514e07582d6888f514c69684471f8d0b0e07582c2ad9f460cae756c988ae5b0e14680851b4149ce33f9272aae713f4771553f876a0fd29bad0df08454d861869464878f0e9c1e38fad84220ff25e2c0c926e915e620c8fac897f0f5c65341c1838222449b08bc5097e0c4c11d824309ea4edc69244bf978a0704448862f1a4a12fc97696d2897f18bc0e08bc51a4a17649b085791122432425f82512da52f169b081c129a210645e28679112218bcb6a823b2c692f1644881c10c5e10649b08bc525da090427a8f6323e317cc3724bc583824d8433c93c72a7e2f1434e83dd29a215e4ab991f0ad2717ccb6151f1a3e21c3c0a285c0aa7f17cca7d5361838215e4317842126c2349433c96c92c3944961d8926a97cb1ba4373871917c92e1e38c8b868c770f7c89241c1838254fc881863aac6f21c416f86a708d957f690582d2aa7f0704a9f8d24820f041c1b0553f8af254fc029862f248609441228e51038218eaa9fc1c12a7e3492921c5d92486100c25f553f8c5e340c0e087032c9e18ee38c863a83832244317867929a20704189953f047658d4b1b80312da947c68ff8366978b18bc36441c1aa7e2f141ee94d10c5e0f3cafe91f10382394486455fd912218bc02984171ec65b3aa9fd53f178b53445e2553f8c5e5344b0e85df0dc20f3ca9f5573879e2f127ddd0fb268915e6afe8579079e2244ab986f30be63eec97c55fdadb6349431796df2c3915e6b6d8d2511221c3cafe85f328723eec2bc831d0436415c29f8366abfb5b6c692862f2c3a1b842ef9692aae75b6c8df9572ab67377499c5573adb63494b508679064e1bcc31795fd277a468483994970af25b74b0e457987ba56cc4488053048a44dc2bc926b2ae60c6cb3789db2a4957f6b6d8d250eae22441ee86792bf92f1638c863f17895b7e2ef96dd8dc251daafec62f2bf90f761ee93f4ada71064b69463b8c7e18eab6dc71529a21c5c31f8c2ca29f16d48a756d981fa41ba030c68100c15b5e649855f18cd349631f86f31a4a18dc61956d5a9523b8a9b0c5d9112218bc210841926c253b231dc63b17915b4e2ec842129d90d6e2b1835a9c634bb494b8e30ada3482ca208668ad9f19e4a9f87b706bd5b3638b9414a3e3177c12a91f0925f0954a20892ead9705141b256c9912218bcb04814121f52e6e5cd855917395b1ea128168a6274c4c52241c18cf207042fe56c38a1e1b92b51c84f05215a6616182d6ac131b84b045675912218bc2fe842121f559263709632ac6f224489b553f86be5104a9f5635a8821b22b19d3c70bf958560b4969502cd45de4a8869722ee58eab04c36306c21edca3955fdabd61b3aafac5dd209d57ae26d84d9019d579605d80cb0425577e2eb85769be3175c1468df10fdd57262dd870eab6718bc063556b863655aaab9c62f0d2d55aeb2493c0949f0eac5275557a76a5462aa7c6c1097254520bfc4f902fd54feae986c8aa5b059c0b580432071478e8f18c2aaa2b13cc2cc9511ac7a03f42ca543ba8764534ad554fd809a0722a7dc4f30dc953b627a912aa9c70f740674f3f8e061b2220ed4cd1e7d10562cf841d0a3610548c1441d883a13d2a66c0510a3553160f880cea98703f40c854bb9c52130495252e386360f149719316a9671c5c52f54b1878a4972a54c31f295152ae2d3852a8d5b1ab435580cea8fb08bc87e546f876a3e0aa32c4eb022a59d42845463875a0c4ca3e8237846e0ce2a24c4fb22a928ae1178a2aa88b1e849d7543788d6199a815c67b2055504635186a5019d454eaa79152a7ff0f2caf092db23b641340f5931112f54fce18893d7851a4c229d6d20105554e9ea8c8366a7430c6c0f781eb207e0d9a099c6930ce204ccaf053998b820b527c4c3cb073e38a495295571f114e3638b8c18a6ef21a41c04a15851a2852984c45709de05cc984857ca42b3934af292149de73bcc2be48df8b6a1c3a099c8df026537ce6f9870ca69b13d428d4d738b6a35ca821c0b9208506161078207209a005c0c295aca5eb16f406752d785ba3cda666ce451c6a09cc66652c5879e56cc80f52938e1e4e643865291a90e54d4862528b9e9a1b92943cf6306c547ce16a91f30e1d498e0f6854ca49b) (ReplayFast.packedGroup 6 0x57d61d390d30ae25c041fb554b8682056c1fe52f1a6ae4bc444d83170dc60e9c1a0905b21a604b4a178c0f0bea027401093ad1fce105c47c8d91297f2b0c38d8aba813b0d04096905b112a0184169809d017256faa17d3570ae14eae44a841700423f9a978d357047e19241d383fd07ea5564881821121960084b8489b90e1612f497853a5a2324164b005273847625028afd69507f9451613e827704d63bba84fc3a70682457c37e4ef984d63be2802c33b1e6b57b40b14d13a28a349c3268d129a0f0304b84870b097a552a44ccf3511323d1a67eccfd1a0d036e06d82009a6301440298340888f111c6984ffb816603042724fdf9fbe34b421e8d289fbf111484f4fd7883613727e9c67f1d711ace35990051f721aec7fd4d319a623f642208fcc9f0f0a34553422ba6ae15c460783a72ab23e1c7eb822b185e29845da8c9b20120fd4b778ea124e605cc643422b8e3608aa7c3d4c1274908aeaac8571181e0e9c61d8a6b177a0fd4b778ea102e6323c11592731fae12be2638c5284570e9c26e93a50cfe225406684af096a08ac7e98fdf0c9a3e1a9abd3570df94e9696e83fc93d3470427586f1062227a29abc3a70df60ff40ae85f906814ace25e8433005a467a8afc15d07f9401e6508dcd8e3632626a8c4c908a13096215845086b74b941ad8c14979f43ec7b18e4292eb13cca3484050b2905fe6e6817e912b0eb444a46f78dee4eea3e3c07f00f60b5a062c4f901891bde95987190ded1cae1f5867b0e560b6603f807b05b11cae1f5867b2af25bc49fb957d019d1bdea0783732e4e1bdc3e38bcf184a1cac2cf949125ea1c5c99c8a89170a5344188828d17e6175c6a88975244135465c286eb0de635449d58bed0df213b4b81472ba81e1f1c6128bcf2e4e1bdc1b9859f062a0e84675867f0dd6524497a92212de2166c9fb95eb0e5641bc72986e50bda1b3a395c6f327561cacb9149758b362fb4276817312e9309637992ff0f8e40ac37b4bcfae4e1bdc3e383eb112b225411f8a27025a105c7b38338944f105c11f8895083e457a175c59b05d5167e2cf96588f8f503c37b949108361f1c37993ab2e721bac37986f9109242dcb9447c78dee106c3e386f303564eacb9286eb29225c323e3c6f3158a5c9c37b8a2708360fac3e394d10de64bd438b933925f22fb45f994e909da4d5a513d72707d61bdc2cd922092ab4e942a5486f97be2f24b208bee8def1c6443786f327565c9c4379007184a1c5c5e7854f0de6289c544965717da115c97f957908e21bdc0428955285e00740518db8a85f53442788419084233949a9c143006947c627696f2a00f1c6443786f3275621bc37b972709e21bcc38b8bcf2e762fb497f845729a255e45f988d308e25ad2612c71910de5c9c854900690df1c64b9386eb29221bcc612973f10de1c5c97f94d117e6175c1b986f9109a211c41087a127961a14386830f076a16941a7972b244121beb9f8c25285e5c9c27896590b3221bc20c8421024a3d9c8f84c25a85e5c9c37594910de606ac8548c25075e0dcc37c88490e2e4bfc95b8b8529a248845f9859d0bae57d45f64c25ae4e42a437594910de61c5c97f92f9256e3094a6895790df22fcc4f888470bae4d4c48294bea85f5c9c37594910de60faca17973f2e5e1c5c97f94d124420dcc5f985a50df2175c125830f2c522132b9fc6eb29221bcc38b92ff25f23094a6886f917e6213442385d7049620843d093af270e1832b9dc68107d6549aa17d73b047e50bab9ec68124b55ceeb9390a907d61baca4886f30e2e4bfc97c92b7184a534491086f917e6167442385d726a652fe2768bec82370fac34095792de24fdc667824104720814067811b012217749a281bf07260b5a667cccf297e033ab9cc71718495c9e38c9726ae5f04c4b975723a512043c286423d847e22541d6823d2512047420b80352a565c8a8b7d16f0e215cde6f58d650e195cd62b1855b18e95cce6958d330c9a3452b98cd3505b521be675886eae4f0dcca4886eb20221be442688210de61c5cb9392feae5f22548d4972d883210847b3572b87422e12b94d2b7267253a497c572792162f8ca688bf30bae5c4ab92c36d25f15c8e190829b073632b4af751cd83864734ac95721882e3b8c7a4571fa4424bfaa34c4f328d21b02b8ec1ab17395c6e37386f8ae331764721571785fe2aaa543c303150d5c568298290ae27092c215860eae2355ec365570f84b253aca46570d8df2212485b86f30e2e4be4544945917095c2e2d09220ad6b092c7ab56a1a1960bb44c256118bae5842b3ec67d017259bc169566d8e321c5459f55f589da584297ac6f3256d1a2e2df92f4849b175c345824ca7430a2c15f440facda103a962c5d92be9426633d909887ab0f549d049b987964b12061c9b90185039607296b4acd35a84a0255438972550a3c3c0e30f0d54c60719530906b036c41a4f49882e3d223dac3a30f694146203905088c7166c23154678062519a6b8c0751ae135961c68d64abdb0d64b3454c7abda19a2411c6ef10453b7618f8edc90f3017443c508d83d24232a41c0c9298d0a8601582a081c30384a41505583a64152aa1c4112a8515d60ec8574892f03a424b4787893e1e1aa98c1d32a6151361899476a89719cca255447a626511a813d39b204d029e37680a6a6275134b3e85631545)))) (q (q (ReplayFast.packedGroup 6 0x2e1a7e1c6a12a6e57fc3864b9b973615547e150db8b6a0314b4c82d4a0c316646b941338d2659c409950098d2604ce099870a9fcf1b9c375871516e93e8e5e38ef92bdd3e1e0fe94fa9ee30e6c76f95ee9df303241538ede9dc730e46068457184d3b7e1ca81e90735345e8db8d170ccd364eaf292dc9b0f31ac7c38ba09af7027c7d14d3198ba05cc5254d098a6e364a265d009099533f63398da31af127262c885970e023dc44e495c299eb10dca38913299ab00c42cc846b2c792f5e3538710931f1a9c9e648efad02321a44dc98f134227642a889b488cb11947d748998e36321a1e3cfb51ee609947ec427f84fe0f1a348c4cd16a10f1e7d983c68a97345c418442f851a287a1e3d0db10b6440c1e3842f21da152a341c691113223bc13e8cfc885f152c1e383a70d06226c217833a9137226c0278683074e100c11d8fe691371a0c1d3842f11351a0e03f807b19d60084a9286828a970f1c86d83a719aa2f5c1fe83f50a961c2484c86b497af33545eb8649078e0e9c67a833b06325c8267accd517ae19241e3811d2e4133566758d8697af436c1e383a717ae33d419d804f0476335267ac3c717ae17e4313409b8136377266ac33722ae04748aa468399d600843419224878f440c86d885b078d16ce2d982771df1271666a854c8137026c1358d488b6733d412f8d08878f0f1c1d38d3106823b7c86d83a71a620cec1a08243047e27147b385f90b6534c61e38d311af63b7e324929d194935ee324889b0dc6234c6524d31a1b60e9c08e812d1a620cdc6bd8ceb047e00826bdcedf22a934c609683a720b6226c18b8d311fce01fc03d82d1004134c644d86e321b60e9c21883fd02ba053c2a44cd582a615122d9c4310c4d152e2a5833b0dc644122a5c14f02ba152a217cd3128510f1e69f83c72bb60c4c88743c7874e0ff410890db078e56343a443c7874e0ff410883f503c6436c6758315078e40d482d811d02ba053c83085b3085e3b8a2d9c54b19aa13042d98695160a35ea830d0612886152a8e2c717156d46768d4823f0dc254e22bac0f70ae94016802809aa30b1b949a29572a0bb417441851778bc220f2665cccb12ad20f641e9449006943b633d919d091e1b3c93386caa1b7018c7d9c3a721b534866908fb308823e9a265cc3b181a132c61740639a7e018a84fd6070d95401633782611a913f7e38d8b7c9e973f7c7a54ffba2ee181a7e7c85523da23a2796c2ed2c0e21c26ebcdd71a012716675802087ef0fdc30186051f9d0fde7aa86011ec102766d182de80c709fc03189c507ee0474096809d0ce248ac10882091e5a48a42624f2d8c2a01fc0fe97212929271604e83a700c646e43388f2d138a226caee905b0dc20c5c096958d1fce0ff41088209098a199c942846b0b493cb61d386712456084410483f5245217b426286690d2a3baa031c063013a4a5c04e806311363cb433983172bba04b418c8da32d2e19227a5cfc921da34ba796c063213d375e7aa84411eb1261642a861911d1018eaac8dd70df626142b8809d074e08248f7811d00c608ec93982df11d23bee17882a4930b26146eb84e68c2b19a4335808103f9104620886149baf0e9c91583f5013a48a411d823f0bda17dc80c88af0cd219b425d918499ef1a844384cb79bae499465b8cf69baf3d2c6eb8efa845733dc79684411e5102761d3822b01390fde1d386fb07ee08242b891ee87ef0e9c80283f6813b02747fd91c504220e9c33c91b32442123ca1f5177a43645da8e2c98509ce3fee1d3822b074e3fec8e289c511361b8c1fa8c0f0ae2551461b51fb9e36110478f51efa16247ba8e2c09d1ff60e9c2b88c0f07ea30dc10d864128e5457e37285dd215d433e06a90ce9ff7191c04e4d1387a2419a348c69104ca099cb9946919a263de43488f9e9a2709ac6894f71890a4c62685cd0b1a1210f46824d0b888a112c7b44d0783b6003261bd1fb11e723cc132826b1a4123ce685827d1e951ace6858f6b08823dc213fc3a70455027604e83a72a9609fc04e41b78e2a1c5c64b409da85e02748e281b7138a226caee905b0d660c5c0968021042223cca14915e91e7416c4e2802111361b8437183a70c920fd4683919e836f4714a1781b7074e17e488186b3041247bc19b804f023a08ec7fd92b311e630da959d3a5106147bea648168a38b50bc37e409d847e226c37183a70d0202728afc6272197095c1314d438ec61912273c6fb0ae1094e83a8aaa845709fcaa541b7836e0e9caa5827f036f06dc273822b29221bcc607857104a63f720dbd1ef09ce226c8af822b0de60e9c1a082110dc21b8c3248d0717ae06dc03089b897af0e9c1a0812d11360c5c82d90d32755139e11594910de6139c5eb8c0f1fba58a46a14ffb89ba3fecb904bd7874e457c108910307ea08ac379823f0c9217b41d390cb17ae1864959870a97af2f5c4dc515f89ce261688186b3ae020fea273c22b0de615c2115c3a704560d0444d905b21a64bc49ab812d00c6513c01094290cfe139c1d383412bea057426e88311305139e0ad922a84a73cc413b8d4284570e9c8af93570ae2090c11d822b25e253e41418571181e018c2739549130a471412982f50d6547168e2814f2d711ace1d38253004203347f392dd08061acc4188c3aaa9308248819548a9f305ac1fd970129f23292b14c27d1f71) (q (ReplayFast.packedGroup 6 0x2d045e98be11522300c2eb84ed08ae1bbc50a412580c64bfc81583af20121bdc91085a129a24adc97e932121361c7c276845716e62ed464a8b3b285e2aea050c6a11f865a5c81e862c80c7018c8aa8125014216d4b38870f05aa07a48fb4125874e56347d687488143455405095110dee39342d38063218616fc1f080b9024a0ed495b8b8704423604ab796811a9508865b988ef1769049634c95790b3e596438094888143544403180a10b3e225437b8ab31e8e39245038b87220a55b409286850e1a1c2c1da85a717990496188909b0e3e05cc6fa8bfe81434554a8886f71e8e049455985a51c1a38dc7248b87140e0884ab680a10dae1a1438683b5179b5a0484d40a1940e169c16a9689016e02841468bcd010a172c6be4b878dee4c8a36bc2212ada0a345e6909b02e61b5a110cb99175a4f245ca4125aa221bdc03184f10262234c09280bd017e05c41dc8935121e22141f08220824b018cb2c81250be62e1a8fbc1ed23ee4aca767c6711d9d54468aa8a2d2bc21a4c1778870a9af48044f04e6b9b0a39aaa64c3d129ad35861888d60a89f0c0c54853df870a459c9e1c28b274b115416f44938cfa02e417796e705ae124c3654a278cee1a845139696a2ab09fc97f50598cee1a84b4b95370e1a12e41e985c0944f4554831406384fe5a7c03149e98e2a2eca285c50b1d8e4f3a031c27f00c506e637b956e80c706e4031905925fe1bdc9d2952b1e8e289c087871f13d14e961d6823f277a4a8412b9151188b303c2b88cb6979b2e645208c5117a62f3462252ad992a1c6c64f527b8e362cca031c1b920b24ab493d8cdd00c536c638b8b5680c71a4c4748db100c646648d4527ba4f606e29ccc71518c54ab60dc92ad24f54d069ef8c86922b24545da52ada0b206e470686930b4a1224474527b847e3d92559cab317c146663708a2d05321ca2882c71f17113d1e7a38bb4a0b35cbc0dc4f4797f2321c5308173299136069568b8897872f0c5b286ed16ed2f0e37786f118f92cee5b986ef19292656b288fad233d06e613f81b88667170438541b983720ccc18c83170dc6107c20b8da31ece416403e80bd22ba4e62199c1b9063226541998b3b0dee4bfc9108bc30b4a36040a695b92b91360619b85712c292f0e33c83332a4e24acb964b3b83722f0c97f499583720c6437189951b024bfc33c8f47268258f43828341021e2cec4f44f478dee4e9493d4d818dee5cb41aa892a932b2f0c7b241b984fe06e2231c3732b2d06e66c089950372043c97f8dc30dee27a459d8463086e55242b88c0f13d21bdc7e4871f121632542158c7a93d31bdc5fc8b4117fe2fac5c48be113d2300a59dc6f72a921bdca9e8b3b1e8e0bfc99080851b513d1e37b8eb29b8738eca4e4a2f8ce6095c79687b6932b360497f81b9021e26546e186f7181e426c95b90a10fd21fcc8458773274a2fe451793c31711392637b8b7b18063d1c5344dc38cf21a4c72484830d9526566c092ff20121bdc93d89951675360609881b89567513c5254a0795662a423a0c71b19290cee87d850083730cec3828703067a466411d82432a221d0488286f70ae2303cb0a8171229a281c27f85910372360449093229b0317e4a7c41b99a6a06e40b64a07981e15c4a47929d1b86281c37b954917e22a445c48c0302e63602aa4c36f2b21370e37b8dc31eb62d041258bfea20b1a4c2ed9105135e52723a0d511067a08ec19d87032332106c20c9549263e1d04b4991acaa93176c39482a50bf224a2a88d19925fd392671b8e48a9f335bc367549d8d2621c447493bf08d25272a64cb73192a59e45da549d8172137ca4e53bfa77a0a929d2c6f71b872cec956871f190e2dcc5e68c948e831bdc93d8ab3280a23e49df8dc314b229845208a5314761d045344dc38dee4e9484d93210e3e242c22b8085192a31ec2158dc2a77f2eb45cc8ba717762ed43a08b94a74b53245bd501b829a05927a3d4c9177526569de8d1d04ae2acc17f944f1e8e4efc18894c9203626549d253bf969a2d4c5b28b6b16f6154c9df54c9991a2f3464e4f4797722cd45d68b991776092c22b8f46956729e455f8a8313fe2f34559455194c2292c2a88a52a92b07dc4fe544f98ba2d746348bcd17415126535871b14c150deafb8c4ca85f175c50a5429849605cc73b5413a6f247aa882c5db20124414394949d23d5061e2dd8187282538de9328e3714594fcea6c86aea3775444237884f019646ec2c853cd98b231a42158c16a7571c7c63153a5a74a2ee2516c693145a57829d2ca6718fa322c62893d7157d28f626684c914794d5e63e8c690aa2325298cc66d0cce1aa48f5492b93d6221449a88ad131624ac4e152f1ac6e101416f52b38b6a13e486d82d50e1e15340f48d08a50b103c2a6527b952228bc5a08bd317d62e245f893f3180549ceab88bfea4cb1d2c868870ca4570f846f9401f803e007435486a7054a11b433652258cd219ac2f3846ca323063c0f495baa1131a9c3334a2d99b61c2a437c715145a464438c886e970f5cb47214a2d8e2a1c64b368b8717de28b418890889bef37e46fb51ef877e49ea5ebc46d2a1e2f5a30ac4f10ad604c469b41fd8c2a01fc0fe9437006945562c0870aa20b1a4c26c95e12aa21c2a858d1350e1534de69b90b0937b17044de50eda0520d841ef818e9f0f0d547c34b878e2a) (ReplayFast.packedGroup 6 0x41cc192949b0dee02849de867320e621bc19c86f3281e18b45628571008e089a437c7290dee4bc414f86f725e2028437b828b10de33163498cc5080a23a20fec71920210496588855b15f1028639486f722ea4a5c19c86f3014216640928ac51e5a19248dc95a9218e500a092c4f3084219cc67b86a11f86049459d829d03fa0424a7340a18e521bdc8ba8d370ce6176c0504d378dee10646628be09a471bcc3244cc58d2642c447447298e5223361a5940e8e531bdc66288cd06721ca2504ca0113f24cc450447298bb61ca434988e9091246e41d983872bc10e8634983a0919b0ce437986f7252e331446693bd2cfe41cc34988e907420c3c6d18571008e07860b6816903c20532670d13f01da059a466c6f70842106447c86730bb64a5c66283390de62b1491487290d260e84279952707660e2c1518f4d230646b446681572b65333e38a835a98cf319c62b842b1829007e33985db277a41cc0b586a9003e0a9404e4cc58dee2f863798f64919b0a8c1c5810d0069226e30c903d11d1185616992d501720ab22d8c5dd11dd02d61d786e10bba177c05a43e589061b0c47443a18ce6069436543398de6012a113cd2f1e4209cc7cc41a58d8640dc474416b90e223a415280cd221104b633e92410d15012e02588370259056e1eb8df2825b012c0ad8ceb07420f5c9a5905b206a590c99988c10312086c0968e492415056e8aa94d10096056c8aa9579028e575430a83dd062618ec881944d24fa482c7a8961f005600bc01982272336434c0c594630e5213e4381810f09d2034490581470a3a1ac49de87b708ee136c4668f09010643e48668e370d96153c298868506724c8c0b58bf115222fe45f08b891806069414681730b963a320b5c5b107ca05aa2d8c3e5113609dc6628d2319c216c468f489b9f263b047cb8e45106a34621f2c2ff1d5105ae7888f0d1d6205ac67643398e2e4adc97e8719110e2fb45f98b851be2212a0b5c8351c65056e8aa94d100960c4c0ad83ad047e0ce20adc04b220645541ee831302b6090c8ff823b29520d8c69b816b07ca0cec44d8ccf02a230da667c04b22060c4c8aa83e50c76062c1ee91eb0476012c18983270bf2333c89b4d3780960c4c8aa815b07ba47fca54910302d637841f2c23b048604c469b84f501660ee4874816c82d7012c2b883132d25056e8aa86790096440c1ee83130c76466c0988dc324160954706802b277a1edcb2895eb119a15c4607816b21f2056c6c88887157e2ab44ff8abb15222a742158ee082d7012c8cd8131181e15c4905810f220605ac09b9505029e1c3c2d383e51aea2ffc5f58bcb0a522f826bac717256e242c5f18bf3085635d20b5c04b233604c46078571220605ac8668d91110e303c2b88abf155a2a742158d21045609c47e44dc38096466c08e81312bb20c4c1b1815302a23d3c6e195031e8e43ec11685009e9f012c18991ef21f63d1e44d8cb69c9313fc89c4e37a1f24334a724e0da33604c48818e0d2a0a1c34a2088e5217d383618996b92c3e2394a394df5844e43ec05f8254999f01ec448889b199d37862f991ee9b03244c90b4d4b9a961b926abc0c907be37ca6a5c22d09e9333e7dc8e251f223abc9d88dd0873748a436b433f87be538a0a4c3df02920d9a11bc2c32a49069e03185c10182419a031c0b72721012e03183151f82012c0318315074233ac19f81a709f216d481a89c5223208da0d3c33f0096018c18a83a119d6333c1cd8395195a3dc408183d9031a006c6a595791c1a19f406782d7012a069c2b585a49a97018c6678de125fd19ae8db922f0cd5333e19f804b00c60c54675829b199e23bc2ee9344999f018c19f8315235117c636f8d570e250cfe0258063062a0e846758ccf07360cfc27c81890be2457c82d45f180c60c54025833f09f21b941d08ccf0736062467595e321f50cfe031955907420c546678edf0736012c6758f710206394c944833f0bda17c497f86c92e0a4a146214ccf80c6012c18a83a119d6416c81a804f043a455c372915f0bb65b62621ce530206151a4aac9550a89301625a84b30e21012e031955900952f4e38a8c4a970f452492a8d04834f45440d3816496b7166c149404b80c60c54675804b16b6310c12183a1047e2e1c837818921f61b925e6d06d22dd2e1e031831519d6012c5ad8c432d212d6e82d80628c5b1a4c0fe4617ad823014b60944e824b17843508f4f0c2e18b2025c06307420c5409293c5047e4bfc9ec867903561a4caf085db10e20f641c8812903560e8418a93c519d61a543658205009606fa59dc5db0ce61a848a94ab38ae219247dc48ef823a04b401a412591de018c11e806307420c540928f7115663e8c10e905a9567018c97f83a111de121633d84850e0d049603183a111de4bfc33d870725120c54675823d04762cec77c8ab316b60e541ec95eb02492d6e836916d019a1a7c9c94b3b8cf6121634988e9090a1b2a559cbc71df2394a503c42b1fd123be03192ff11de04c42d283a1244123be81a8062912b1c5c4fd4125a0fe46ca031c0631f66049403183af0b3a5c7a36bc6a90d4e033a092c0631f66049219fd185067d167e33e8cce874f1c6c5ad42218e2e2ae2092d2ff00c604a41d78679024a46a411f831723325cdc169412580c64bfc1d792210b42534481590090dee04945ff8bf11712))) (q (ReplayFast.packedGroup 6 0x93437b86790756496c0d5958d06960284a48828702264c4c99887950f521bcc607945b0e920a346f0936882271bac37c861110921c5c5518ab5155e044c53f4287802a09340509491238a4b9c308424d8cf24a5c1d0834d2939044e276961081430ce4b7e801501421bdc1d5970b06721bcc57a94910672028400a86f7075619e492d86eb0df221243f587172949028619c86f325f219cc00a83390142007c68687151619007e3398d0d003d028600a83390a0a007c050855f2715028619c80150a0a007c33983ab0dd6524437c88490fd6212c92d8b190e362c5a00fc3ab0bb64a5c339925b0d2606943338b05080a222c00f4015822600541268db101421d1446c89f5049a005419c889b0aaa1d141a58b59292228345248a47141227e412585d70f3608cc3bf8821050e183c2228a30941b0054126889b141a301c2b18c3c941b00543a2834b049a226c2aa94910de6511c99882330f361c5c3bf87d9182251fc1ca828693eb226c3a280150de6176c33c86930cce303c202924a913702843a2889b11b346048a8834b002a4ef446c489b8aaa1d141a58015049a2d64a4886f9109242dc99887171545155600a824d06724ca2126c555002a09343798b428aab00543a2834b277a095c050855523024544a0146d5822a226a2aac555049a1d141a594910da9226e66b92e10df11b5644d88490df21b5437396e51419226e85b87eb2c72141c9f589f48aab0ce4ac4824d802a0ce412686eb0e8a52442aa86f910921fac44d907510961c5c5889671162d226e05080150e8a0d2c12685551135236612b940291370ce458f96db29221bac37c88470f42213441083390bae4f2c342870d076a0f2c1a7871715ad155619c86f315e909363a2834b002a4ef412b867901421bcc12685db0d26199c202924b181e1552126c0150e8a0d2c9de8257014209342aad4910aaa460469a94028aab184437586f9109242dca748894849b0c2c37587450696005405094910de615842af855525ce303c51a8c2912e653a412585d70e921e6c3ca80d110421e84126968f0c1e4ebc1a986891a0d222e1e58bd68e8b005437993070e2a005419c94912df64b946ba401586721d1405080151116460469a926d05da500a445c0a1002a0ea434095270e2a1c5c6c286d120c6106421085150a220b4c9bc88d90e52480401a8143258a33942a495390dca222c44d966e91b34de417686f30d020ce459083a929221be442487ab11b2192cb98807f0d02108420c90630a2a1444a5385eb251656fa46cc28b192e4a5c14f864917663ce41da8e008fab51ac01a47458e2e561237ad64d0f35184637591af2661147e3498870802b0054089c37906720dccac44015945a0d2c00a854f0e2e044c53a8a97153e2ad42ad824b155213c4abc82312cae27c44698ab7155e115c7ab4113802a5244516834b02261bd438b854f046618446058c29168e28d4719824b26620c2c615879b0f2e175c3bf8821275e0d4caaa8859050a0a1c126860f03b61a2428f83010e8918460898233002a5244516834b0e2e156c3088b4f188e30fc998830b049608c43cd8797275e312441083b5128a5a3a308c0150ab6044c1199491145a0d2c38b854f014218448078a0b09e20214abc823111a62dbc4f8965716ce115c6c68ef721f22362308c2330a9e0d2c998879b0efe1d8c3ec861129ea2934118828714ba595c22586b914a918461a58085057e0e54143824b18ea08c4648828d175e11fe1cf8dc312f50e562258dda82270ce400a854f145a0d2c33c949115f62bcc0928a6d09e21c5c5678a032af2092c04288d302261f5c40f8231163e27c4b2b968f162e1a1422b8e2f1b3108c633c869311d259c4a404113810a153c3088b1f2cae2c5c22b847e802b28b41a5833929220e543ea871713f629d444f8a97156a312c185824b0df2212442390b70f420444960934f275e044c11883b5128a00523eac71714dd0e56516834b014252443ea82330e2e312c85c86f910921e3485b933126ca2d3c5058b31061202141cf83cb27420e52625c6e70dd62db23eac33923a60ce4516834b0cf2524438b8acf14062c0458e86eb010a092c37c8849109a1f544108611163e5a3c2eb86850c1e1b2c21584c3162211f41878457162d184669b8ece884f0f2caf040158496211c3d0884d104218449f48427002928b605083390e2e1c54a599597185a312c5908ab9010a4cc418582330f361f143b187d918f20afc516828b190a11fc22a845705be06da536ca6d0ac629ba71bc4c9273e2be2719d2971d9e130c0d28ddb235a1f5c0878799258138361d4926a9be31a0416d4de1876a3ce26e1c3cb25b61c342da89189aeb565c1b6924f109252cc85b836d0de653a49834d378986376a579cb010ac62bca57dcafb0ac62c7259dc5b529364b6c1924a2d8b3259cc437c5b525b50496092856327391ca638b87152cd6156c6164489841208441cd43e5873623a214cc7170e2a565c1b68b2081431bcc37b872901420f9494b867307d6105c2ed841f245218b443794c7053228b4324969709160b6a1f2c6f7252e1bcc0508f2d1676192434983e511d256a4244922090df0e8c14f94c68c5b119c762829d006a13fc84a915c814318b42a780a10dee1ca48ba86f310de436c607462d8dee1ca48ba80a10dee176c43793bd0672) (q (ReplayFast.packedGroup 6 0x7c33c94911462212441389131ec6032c36f85d521f640a40bd81a70e161a1438c92fd145a193c44340cb825642a41ee8d4b0dca143c06581a70e1e4364a82820502cd2926a338355084243eca7d84191ec5291e52388a30d4606ac00a8339003e52443799669149e41cc1ee854f181e54a4abc92910dc629248874a4f8de61c5c38c92f9110e2fcc5c282330dce42e2524c019040a52f2523d4911146007c35186f32ca227c44828c0f146221243f586f30e2e4adc38c907517c5228e351801513aa176c33983dd0a3e1a4caf086670e160f5c4518dbf224a544a518cbe50df1036606c910a940f049ca7e48d986f22baa1bbc37b15c104968088377024922ee1bd837911751a8e3518a31003e07f2351c6f3003e4bfc00f8a2d003e23645238339002a28c452489130cf250145368a4f003e23645238a310de61a8c68e87190e2e4bf44858be317e6281c5f64a6da80a1bcc1d988f92442145499c87170e32242c443808517c62fcc2158dc4940f115c5034a4f87ba108420c8a4f0a1e3d8c37285eb236638c479f40cb816e032c0a283df227e0594826870e949f488416985112b7d292618d8d1107ae4c5438683d509821704279930d26da108419d4a47802a236400f86f32452176c21084191ec61b94a7d84f525e20a8c14e900925fd28c600a91bf11b128b638b8ad8945341842da9682944b4bac8f149858b3206244ba48a587460f5c452933291b30ce400f89f9003e4bd400f88d917aa0ce400f88d92922261437484eb0df221243f58506930b1c644c2472389d61c8a4c2cae50daa289246cc01f0de64bfc514898507d6005434093bd145a0f5c46c4a2d87d61a04afe93c12ad659f48ac92a094531bcc7b2898507d649acb3885a4941b1c641bc8aee930b007c379898525fd28262da8e2a930b007c19c86f32d9a26124fcc6f32d99261600f833929221bcc4c28c0f13f12616a488339003e26149de801507ba0a9c3ab81471412153c9a492c50b4a50e49108ce507661b8c25f4a098de627e697c93390daa4ada4fac6e106be11a40a08df4930b4a5c00a898507ae2754a4e83a093ab007ca0749858de6007caf092fe8c4b45245c38cf088d31b7cb3b40a1826a05b200fc0151b6a1bcc00a801f08d20f3c95294bb130a38a42a780a107f61a8c8269363237e1894a1849858a9e303c0a3889b8f4e50c49da94dd0a91052e278841902961a962108419179d1a8eb6e91ad080a5452308c5a1149d1636a128cba88d3005423483cf254a0fecae98d030c360d940ab8155186d155618e964688d311a42aa858d0d0234322c6c55508d20eacb8585a1003e00540d583cf254a37cc3839265017e0bd420c84211ec610842f78d4a8aab11a400f801513aa15541e792a51c5252ec6f9914707f60bd48df904d06be108476e455588d20054819802b237e1552234c0151b6a11a22c2c15f1af515e61e2947a88d31bcc2348571292215e43248ab31e6209c47ee4579802a4ef4234855593aa0f741e78e29297640cc12a91470b8250b4a5b44698de6005423486490af2051c2aa4579802a157e1e795d28aab58242fe4469802a4ef433c816b0b4a379410888af28620954a20948a82d716d471440a1873e0f141fa401fa52e028400a801f0bb6106491484211ec6390c4c294ed0d4228a200fc0151b6a19cc23485a520c611a43798339002a007c0b5855f252d11a600f854f0ce60054379846907520b6c8a8966529ca303a234c6f30672005400f816b0a9e4a5c69193bd20e659fc234416b8a9e176c91486730d2a303cb3f89d5028e13140b3401f802a36d40b5801e849b05b42b8814702c505ae3398554803f4a5c379824d003e15e4aac816a8af319cc12683cd8756496a126d073277a4a5c00a83390de659fc47c80a10c82137412683cd0abf41cc2ed816b06364c5c372902303190f362ed9229252e19cc2af84690ae2526c27c89d513563b746bc8591008e551c1e689dd042250421e6d229079a0fec0799019282221c2234c673252e176c2af922913aa15e4108913f282205a4333946d13ba051c23484328af30fec0b69019008e02722afc31b078a4c5c46086e50c361634333424d8142005437985a50ce6176c94b824d20e64ef48a390190cda21c404e88a30b0a499c30d8047285632da262c85304221312050d2970de602843244361a7720d82262c4c50d9515561d482db2cca0ff2126c3c5228d05ae2ed86730c924ef40b586a30d4a4424152866c814357e400ac015067202841bc958881430dcc00ac015049a155437b83ab2e160284acb45558142565c00a80a1003e4eea126c0a12b2e005412686f7277a155412680a1002a1bdc1d5867924b634749de833903560aac38b8acf16de2d3c5b38a751ba62cc2126c0a1049a3314acb424d802a1674892801501420934acb435ba6f20aa2110c4210af1044e1888384814300540898221014242a439440a18442005408980a12922256c308855e84431c54089835b0e2a0884a4886eb0df221243f58113113523664f082d291371bcc38b930710963212445cba910962e72110c221002a1d161d8973c84431c5408980a1292208841ad86108abf1c541104113802a19e408995a30dee4a5c796869328060a1e86386ca822700549de8113050e1bdc2aad26d26f248dc156428787625cf46624113802a) (ReplayFast.packedGroup 6 0x17ac7544107820e1b922bbc5a90aed1876728804486f70dec5734251828e19fc681841f1d6242f4128861d23a110368e584b7086e10342c74adf986a31f483b8c6893eb1fd429746518466519213bd0f92bf63a8a022c04504ee19443d3cadf15fe0dd45e5465184ee194438b837915f119468198277008a260a13bc2770f4e38043288379164125d634995e10a3e1c2c47483df07ae542c25c85870b811e9e38b82779c02011413b8c9b0ca30114819941488733b1c3284277808a1e9c4ba827702d64be213bc975008a380459694d1164e1e9cb288a73162a10e42ab842b20662bc417f82770ae23e9a13bca8904ed25d670087a7008a25d40b584f90b6a502c86c8e4d23124d1ca4b960f034e39743ab9671081e357c4d58d0892eb0dd470087a7008a25d41ee965129a210e48198d49107645ec5ff8233085627d42b88f2923fe23045c491eb0a3e3e341468aec93eb2a246c58f0c92eb2b0ca058c8104660f3caac8d8d1b6a155c5de8a6b061a519463684f315e6335420d897508425b4c4d589f50a013c16320834b2486014ca4f4efd8b322b623d3ce01008a1e9c596903325f11e9e700804506ea1e9c1ee94d1206635249f28bff04663bf43ab95791cba051c0678b8908d250e48df94af1e0a3c4457693c906ee136c14980931e113c461ee8e5d1cc53c16b5b83e719765884823879c9dfb20ec8bd85a909de42cc3fb8803222640540b784551dfa2e2418687fd0bae25bc5764efd86360f5c46095e1207d1e9e022940b2c9e4a941e789cb0e06186ea1887a7232a5104370861b2c65398e5f381329c931a4c28f870b0a62544a717c1152142425c7314e018e2a3802704c41b003d38060228e010e3650545918abb18ca08cc7048db52ab205ac5308bb518f6303c9b04e09964608cc6328c8723fa36d4714955914c2169c5da811502e64d0c80e4e018d62011438d941516462aec1198e0109e636d4aac8a89176a2bcc20d8c99275a12bc26e828d1e09380671489cb113614dc9b14a8989e62a226a4ce4914e52b6656c91be95df1ba43738c749513014c9aa451b825613d420c851b1ec65a4a475c6a102724764a9b8351086245ca022cd49008a45c44758e00808b2a2437e885b0df6352402291710c8638bc5778b2514e23824a02842b1dfa09de786827704be346c7a28d35241636ac15a8f7a808b1bf442d86fb06ea45c43218e2f17fa2a3ca02842b04663c4442d86fd280a099413e8d8b21925b140228d049b17099413e8ef519e2482c69a8f010566362a544c71d1a92216c37e871b0df6190ca028ae917e62a245f1842b060608cc788cf0d1dfb4324b628f45008a48f210dc21b2da13bde01796d128ad2bce2ed94fb15e610847b14ec58bfa014c8c64d49a5523b12022c04502b24a1a337c66f04be3522149c5a305253b168198ec49dc3095447295189dbb0d740ac8ce89d8b1bf495283cf29763b1435782f507f6055c1b24ec5879e4a9424483fa9d63105c20f8f629d531084287841922553a8ea9e816c9c974ff445249a58f521a144d28f389c930dd45484e4794d204546354e4598d204545334b8182de2e02719caa7022a27fa718d58f165920e618988392d7138be5f48375162538ae38e8bd89c130c1c17f8a709c032bf41ba8bc89bf3186c9524df5aaae0d926f0cd471bf20adc7044ce999fe45147238ce899ff09c412f827719fd374e0b98b1a9b8705cc87f4db18e060ff2670d4bb19c136362dd8e289b0b1c745744d7b8aa6489a6bacee705ad056e18d88ff07464fc40ad4d3782e6293c87f4d2398f21c7c5f44c3b97fa1c7c6494bdfa7562f7a265c56d25fd12be2658c9b095e30ea683d20105a523fe18d83d711fd33862e08e289137051c95283cf1135337682683fa99ab0c7485f8ab2998b0de4b7e4c4b84a242f2624d735249905a6670816891b30dec46c4c1187be57aa605c03509ea0c7c0a0811f21d920e641c8362980f181c1088fe497cf1a4c76795e10e1607c4af54be587be5b2a460c3d711812f5e03f9686824f049c01a49afa6164312101c4f50405259e6d289668ceb16e4b0244618cea1b5c23044938d260facaf096552372124c1f042958d2633744d786df052a57824ead26d13aa46025eac7a92bad1ed62338ecd0f6a1b7c14a4bd3806206325e7c71717a52ea618696f495f70c8457d4b8787d60eca30ac61505b52d662b9903c965713c4a6b4b0588562af20dbc1b7200d2bee2f4962695e713cc66a4aeb84525cda4bac59912e917962cc946882930c7c0a445558bca1552030c3ad00c1179e36f954288cb179c232418589820612483c3a9120d2b963408e3095c31764b044ad98ad63bf2071c0e317cd2ace1e7835e955f1764b744a6d9f124c5a1b8c67124290a561b8829483ab0754751437786ee392a527c1151655170e2d385c2949308441fd4a4787a6344a518c5610da92826a8f870e93ab0f2c14b93112ab63b9c34e8c0516092336379804b2df9228e1e595af073e1d24443c21107f11a8e3cb834e8c9f0f14b1d424dab4e4242065c07d0102164a00fc01f119a032a102c3a52665069e2ce8a088197032c00f833913f1032e4ea80150d461bcc06594df224a0ec495084971a6a06f4126417b80c6005a065ca470d46007c85481fd148e1a8c09590a90832108445181ab002a1bcc52483dd0552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190ca9c484380960d0438194f288d3581c234483d99d2500a40ac053009a0b6a154c1ab05511a0e03d8081093119be645824b16d518c610e866f0c621a0c3388815107a424c2f6922100961a4c333859d21924774767483dabc21a0a40ac5a30d06488445395e08f6b14f442147a7a45e443436346838356523a318c631018e06aa337c6790c8e18c49ec81ab224e33cc21190ad219118c610e82a51252523a316d1930dc23b3230ec28b05bd15560258ad28a530faca0283eb16ca2ddc5a6842b0c720ea41d68ac507621c0c7e686490bf23c6c28d8f5507de55ec84f451b84ba3e4a232c7b50bb60a7c20f84651e9a464c6568e530dc9139691d843289974f3c40a8dec896302e405b83e0871f0e3c8ea44a98eaa1efc29384a9195e49c224dc8e520ad078e0f181e50e1d06f60de8a8717d1125e3508e2c88d31c34aff870a880f018ca2143f18cfa1b1416d43ef85da0b421bdd09108d90dde77c818d178d0d5e05c8dac84a3371479482b71f4d088621e8d1e837b0c1cb8b411dacb653ac3864045837a047441b80450626030405f80bd0166020403d801900fe01f41dc804b0dfa1bec820922922e2190c3578f5106c6054c04d868310f906f6881811d808a0474110885b0379088608e8045044245c40de4221823a01140de92a9008a030408e81bd245202fc05e86fb137a2424022802d0032108c02288b3037b22ec8d588e2823b011408e81bd003200ac90d8d52837b04749548e6b0089047602280c1017e02f40598f51023a0f3ca18411d808a006406080bd016602fc7a88081005a01f408e83cf19c250b48ae8422823b011405e835519c1011608e804510b6012a08ec11d008a4aa4025411d808a20dc08e8044828b12c48f686ca823b012c022831322e222cc88186fd0df6153c3178141021e054c0ae811d0c7639bc23483632c3e4a540c5824724165aec27488e52e0e57a422f84310d5e169c2c3814507de0fc475f8bf4828b398495a85090fde1fa441087f5028a2f8c9038bf2828b1c6c26541418df60c4c2fc833c825b0eb411f90d2824b0a6c2aa4045808a53440de4045808a05143408125028e2b84a9c824125da09448548141076251dc68486e30636100ca4b861d25fe0f7406394d7025905160a28641037b05045ff4145824a09440a08045076219243ab957907ba17e42cf414190b6049609285d9008a1a040de8d0304824bb430e814504a21e9c921800f02820ddc110910f20ba0d5c86184dc86ef340c2b885a10a35050620d8571028106f630e8145024a190497f4145a552049630e804504a2051497681bd1b1a505446c84e50dda0ec4a0287a7024a10ac1bb922129be1674571837b0b5242121bbd4150f4e0ddc2638a0d09ba18c47f641bd8df60516317861d008a09440a2941509ca23643d38649085652b41bb94df098e114457141458dfa0114128856f028a1a041d885eb0bf25cc424b83b112720b6c16993bd012e34242038b0928f6508c24d81bd02c5125e34083b1092e0b6a0a2c04504a217e434083b12bfa0d940a2874527a5133e2638c2484a30944a688251099e01141f586810eae0f74abc9221019e14a41f586812cd218b411c957d277918b6a3b8d8d0dc616942da91a68a53051c278841b231215aca8c94310e121b2c429952c899f0944a68825122e218b42b8861d024a1e9c2729415008a0abc46c842b07ba392c337801d005e00cc2ef8239063a4ef409a84370c7647bcaf58feb1e5238740c5859b08be133c1948ea7244214a408b8dc48cdf094430e917109ca1e9c092862d11b21bb42158ae30ae213ac6c69075107a1fa409b89f48c5b0944022862d0696176411c8241083253b2316c61d04a245c409287a709ca011446c842b1b1600cc2ef823925da0c7420d84370c5a5c1c70e8f2906524be2272d45f28c10946128831d008a4bb4272866f18961922337c3eb063a4bb411c85df0d02190cafe83630a6a1bf2272c04504a208e430e868109ca53cc97f462d95ce15c2272c251008a4bb432486fd008a0944976864909ca22cc9de44e5808a0944019831d0472177c017801d0d02106c09a88a50c761b948f7818b0b36117c31687070862161c2949269218e3e14272816301723b746f94529863a08e404a82c9019e093c9c444cb8e3e2f7c61d8bc90a522fa2218d3f30e15094633785d917ca051c2658251107a3bf49b18421167a10c4605483dacfe05a2128c14704a21054b0a96851079132e5f2861d09952b8e57191e686f70deca504141882e00d40a0942502d12f963378be526d62ffe30e92fe97cb2f9433792a90ae12f9630e88b325fd04963d39415024a155ca3048d991b251e45ff466f8c3a01146c5866f28ee0c7c65d92ff028e0faca91856d1a6a58546f8466f8c3a362c33794150f4e19246078571280a2f9412a8a0d099a38048638f6e9c0320c46c684dc941b2834a514be581720334272913f106119be022861d1b163634b5d94a9114a2f940c586fd0df659fc2fc8ce91a6a058433796b10e3e0dd45014d099ec634226c6c4171d62107c6844d8b89ea108420c80351ec60504b0f483d8bb2107c7b1883c9abf0ea46834d49a5da00d41208f48947b28d451e8a5e9a1300d40a09475295113d621084f49a0f5b8cb734c6da0ae341a5e5c59b19692bb649c801e8c5b176c20f862c95cf) (ReplayFast.packedGroup 6 0x10fc7ad844b1a023d0c21e8f5508923d7c9338f6105c6128c05d8403086614740768eb50b9a039c6cb80730d76034405b90a51c7201640e784d51846385423c85339bfe306c7ab444d97723d6421f8f5b087a3d542248f5f24ce1c2a21fcbb91eb202ec21f8c211ebe113468080e701da100c8ad90ab1e86365c75a84350a3a14ec2998f5d0d7a17240e98e3900b230b417082e305ba3d4c7b08f3722520e343144c2d97723d64250807301a213549ea847708f215cc612d03d1ead18a616e8f370d4218a2610c43f24ce30843854c23833a3df48984c21a15610fe5dc8f5901a2375c7aa80e701da017424f843f1e86365c75a8f5f00e6307439d8c151ec20b8c3a381cf02b238e260fc40521ea11bc79b864b0bf208547784c1d808e307c23b84791eae101460e84230a2e37fa60fd06902be37fa60ac0e71b2e01cc0768eb51e862ee47ac849f00ba057c0ac8dff1c7203d460e873d0e7243840709271182930768e48c1c97b72f6c7784c1d8bf23bc260dc195033239d407e91209833597c79b4c159eba2fee3848f5297eb034c6804bdb8bf226625dcc0ef16ef34047a18999164f17e441e4adfa0d237fa533c7b72d7903763ee877501ba1734100830723c927968d181aa939b2e1c2da935a914f29442158a6490bb154c42e4741a57a2cb2286cf4d2cdd0e0ea67879521161ea48b393c313c5067e939819f17720f2cb1d850c833f1d0464f89cd0a1a299c34083a907062ddc4f2804b164e0dac0cf8c692daa549c64a8c8b02e6229c3d687b10f32202487e907b045e31f493684f10ad6108420c8ce524024d4a453c9e3114e43fa0cfc38316ee2734286804b164e0dac340906314ce0c4408a94e90f361e543ce87d90f521dc456f8c8b0b363254628927f033e31f40b785b52b5630d422a92f295bf2734533838316ee0dac55fc115242527364e6850d041a2afc1da9310957f14343408d0d18d232543a28c8b130e31443a08c9f186a4f242ae8c9d1096147c5fd87e8914f0ed414588a68a1b143455f841b18a12afe4e68abf07062ddc9988adf14ce2afc5ed879b0fb2376a5edcc95098e30d237ac303266208cc37a450d8a1a27360258b268a1b31a456f8a67157e0e0c5bb830b0a1a31f49ab86508a1b2b7c7228c6917ea143464e8c95157e0e0c5bb89e5255a1d2461a90990aba1a14451836b26622ee43ce89cd13a5143655f8adf1c8a31a45338c9518a2021461a84c70aba2f6c2864bf595be39141938a67157e176c5fa8c5111f20214605c58d1a8d2fd64f292ad0e921a4c84c4adfa55a2fd46348adf193a32544c38c51075619e492d8c8b279230d256fcbf5157e012c593898707062ddc956842726621e743f8813315bd2fd62d095a125590e0e95689e52065067e1c1819e97bf0a2c9d2857c86cf49bc1ee8aeb297638a44f0926506ce07bc10e93111dce46020cfc19f034607cc0429311157d2f1e39980d29783284c08a8b5c97273f648f48fd501b23702565c37915952e3e1b595869697162c89a4b45833600f407b807500ba12ac17180b10e8e437439d8179011215cc23b846c95fb12cca62410d8dbe1b8408649478cfa251a2bbc4ef0aed2bde6f08df695c355747018de6958b342c3594a9b8332370254ace3314e528e63e8820f019d27d605d909908d926fe018803303560dda4cec417003d261e1d58292915301141bc89f490af23a458f43c3936209fc1e18af90e3605021e1c14106d601144df4141828222a21dbc30b0496215c998414182822e4c4c39559179105061db814116950ede616899d15fa0dac42d8a3307860ed41db8bc91166487460a8a39022a49fa1e1c6fb0c86267457e8c3306d60c341a787a3216e1eaca2c90fd07022a6c117828b0d02261c1e18bc8933b30b413f8a94828330b402286fd133a2bf413f8837025a05045e48a39153605740fb92ba933b216c51988b3182a30b4022927f022a28e46da899c952b1c7c5e44a33952a2bdc025827f17822b1460d86fb0c8e307c1838a33168a04741b7824b1e8528ce54a8af704fe012c37d8647008a2f0460f83070dfa20dc5198141183205740fb8ec0952b308c5e38bc117be2d149528685079e2b845628c1b2bf230742eb963b2ab22a5498e8b8e97bf2f7c5fa9171183d2fd65fa8a9515c22b145f28c1a87e30ea418583b507a60d3c4ef87970d96254411783f1003d208e185963b076a208c1a786850f2e42645ffc22f003d2fd65e38bc117ea2ffc1da83a90d022e3c1858ae1158a306c1a787a3216e1eac1958f39045e0a2c1694bff97fe1c343498c2297ff2f1c5e0870f075249ac34083f903c64f4c3a28bcb0afe535c6834bf5978e55645e04bf392f228225f2c6330606092c883933097bf4e346104bc78e3e30624e9c28d13a64402558c2ff15612cf61818ab095c7553c00f4ac5a9a22b12570c04506d62d12562cc1f25521c546104ab184661e0a115c22b1e4e112c21e8cf0950f33b478684451e25290e17f8ab0898b08242624a0d808a27d65a6836b15fd26f61208239006924e60228ac48aa3290c2a849299e9a0e72484c3b3278e0e7246cc21f2c5d09be13788d91a7609a468248d985023db2137cfa91a3609bc7a248bb8dca415c08489408e23578438842878cf20a1a388c4050e21229e6af93108e2311bc42784bb0e21229607d915e90fb)) (q (ReplayFast.packedGroup 6 0xe437086e3087e3d4c0018d9700763ad40768d011e860b8406e81d703b639d471c85431eaa034c39887bf1186037e7ab88bb10790376680805700e610fc06888190a7500ee7a9851d087e03440f981d11e860fec170803b1eb614dc29c8f55001a38e201dcf4307d20b840e880031b2e10fc5dc8f590b9a01cc49b90ce800710fc5dc8f5901a2039c0748d011e863ad41f481d100d63d6c01d800301b901ae29b84d51ea900ee2e68d82807310fc5dc8f5901a201ac2058f5b01f234040ff8d9701d23d0c75a85cd01c2037c01c803b2b023d4c39a83e903a2541a06fc4a3093e12747b08f551eae14f42459086807707fc6cb840b1eb603e468080e91d6a2ee47ac85cd1e8601ac01c80df0d76117201cc0e10a3a07fc6cb80e91d6a03e4680806b17723d640598039007637fc77884a51ec2134c7aa88351c7214fc45244d381f2499c65244a5800a002400180e10a3a102c7ad81ff1b2e03a475a8bb91eb217347a1806b087e0b8c07291110fc238e48758543085a3d52070c40b1eb603e468081ff1b2e03a475a8bb91eb217347a1805700d610fc06880b7016612947aa849f01c23d8417186bb01ca567c06f87dd1c72000c01c803b103237fc77881cd01f639d41df90af0b12236a070cbb91eb212947aa849f03fe365c2058f5b01f234040748eb51e8601ac21f84d32b02000c5fd80dd80ae074407080dc89a72ee47ac81ff1b2e102c7ad80e91d6a17347a1806b01a21cd43bd87092b8e3d4a252c0bb22b507fe0ff8f4301f23404219c43f19920adc5ed41ff80d63d0c07c8d01087e2ee47ac847708f23d5ca78864b03fe3d8425182e30d76034c3e6873083ff11dc0358bb91eb211e47ab8dbf210d05e660d8dfe81f303e47aa8f4300d610fc5dc8f590176100ca3884330f6a14f47af91290d7a1b340a040f981ce365c03980ed1d6a3d0c2058f5b00d62ee47ac80d1094a11dc23c8f57080a543c5a585731cea06640e681ff117a05e46ff80f909a507fe24f805d0b9a1d9c86e875f0fce02c43ba8d5505fa07fa252cbb91eb2127c0768eb501ce365c2058f5b00d610fc3c387e10fbe43ac3e7873b20d237fc2528009085a148c269c1511c7112960738d9701da3ad48348dff01a202dc04484a5032a06642b9844dabde39d21fbc70907ed102e5bb80ed1d6a3d0c2268d9700e62ee47ac840b1eaa127c02e806b01a202ec02384d308ee11e47ab84052a1e2d2c21185731cea145c0e68dff117a2d1486e8f610162187c96b44d396ee3d0c2268d9717723d642058f55093e10fc06885331de21c9c3a187e711ea134c7b086bd182a3d7a299cf43087e2ee47ac85f90bf63d7c35e86cf0281129606880b720d20224252853289ab147429c88351c71129e1da83e901c20fec49d445d8e123d82205c06b017614dcb00406b80d602367ae8bb91eb2172475a80ed16ed01ae5dc8f591eba10fc0358f55089a365c0468eb501da34047a1803708023d5c22482f901b110060768d011e8611745dc8f59094210fc068840109a21f7c41e873b10660abc1598c1888033d0c0768d01087e02ec23b861f1e6e1014237864b08022f1c3c24401842a2f6a046c45d00e601745dc8f59094210fc06880bb03a6023407190550e8e1f7487884d108ee11e47ab8f430d7a307c7af408d88ba2ee47ac84a1087e3d0c17082dd1ea63cdc20587e10fbe43ac3e7873b011a3d5c20084791186129c22d85271cea15cc71c83910325023606880b90cc6187c3938ef1043a45b4ae282af07221354046461f88ee101487a440b887e2ee47ac80d109a2135c9c0847708f21ac47af840b1ead11767b0845d1e8514ee39880d288bb01cc02e8bb91eb210fc17186bb01ca038c3f08eb50e6603b45fa444d81ce112e41e84118bf23292205d0f508224a3a035cf5d00d611347ab840b0896365c0738f4305c60b747b08f3721ea0254b2f883c88973d74035844d1eae2ee47ac84a108ba1d0c3f3844b1e8511767ae806b089a3d5c20580b308ba34040768f431d6a0b8c16e8f611e6e43d433184771a7a1c9c834859b1de237fca90821d2b2911762268f57015e2ee47ac84a1087e034422e87310e6e20343f384d108ee353a26ac1991ce9117621f80d2889b2ee47ac84a108ba1f7c39d8f4317723d6417182dd1ec23cdc2268d9708f21c9c778821d24ce014c4cc8d0101da135456f8eb489ab02ec0598403006a10d430f9424889b039c2268d0088bb10fc5dc8f591e860b8c22e406b97723d647ae84a1087e002c6cb80e701d23d0c03580e508b901ae6808eb517723d6421f80d100d5112e21f8bb91eb203442688477089501ae02b87e10fba1ccc82a800300d5112e81e843f17723d6407293811ec23d7c30c907d293612da005c00b1d6a03b4225445da7023d849338f5e889734047a1843f17723d644cc80d30e6e1f9c072844a889b2664225d2671ec11126680803700ae3d0c0398bb91eb2128421f80d1017211e406c84d1055e0acc3ee883d1e6e34e47c091eb1cea0e447a9400b80e62ee47ac8f5d094210fc05c84490a3a112c3de90550002002c7a188551eae11e406c845d055e0adc159864b1de245b479b444b887e2ee47ac80d10fba134423c88551ead11267ae81d300e62ee47ac84a1087e0344224881927aa1f742b984d108ee11e4612444992da10fe2268bb91eb2) (q (ReplayFast.packedGroup 6 0x251498e40e9a2e23194a488c6101ca2f645ce839f0796430c62f85d701d2593c5ab40e998ca03945ec83cb2186317c373804b160e0de4119933128fe0edc42c88a30f36315441085250c1d039e0728bd9055e2e74b8e847e81cb5a341f180e3a2e24ada070c0451e15037e49c8bf919322aec5da8ab116450376aac893881b7098cb0980db01ba35141398f3281bb0a0413a8cfa81b73ef4693827b1e2d03661f58df081a72c8c1b58b72815f170c1f693a8811b1ad438540899ee640043048fec810f3dd43028fee80d7415c2fe4057817a07ac086803480a30e44a3d40498cc61d2a01fc3b1284500ee36b8e548073215401c90a31ffa063201cd1b710aa0204017801b021604242a39177241900065bb8001227d00de81e854480271dd417d8200801b1efc3aa842d002604f2005d2012465000e88a905b031500060018d9701ce34047a180011eba002c75a8bb91eb210fc06880371e6e0034162883c806f015c0e985c9094201dc16e952f01c61dec1838200801b000c6cb80e71a02015c7a180011eba002c75a81d317723d642e484a100721b8437180d1017208a41528daf071a39d47a980752a11000e0008f5d00163ad40e98bb91eb21724250843f01a2003426887e30ef607ec01b8dff00163ad400180b7032a0664226403797723d640008f5d00163ad42e484a1087e034401e819d001a4f84044400d80062ee47ac80bb08ee11e48848f56801703b420880ed1079000e2b98003001639d40068d970332066c75a8dff01da00dc027883c806f00e42b98003001639d40068d97033637fc07f81991d6a03b400086c1032a04d419b883c801b000401c86e30ae6002c2c8859b0e0a1c0436085971cea000c0ca80b301d23ad40cb8dff01fe0124a9e8cc3066e0c547b3831708d61852005c003032a2ee47ac80011eba128401c80b702125ab40c58f530726077c79b800b1b2e039c0748d011e863ad4a9785c907d21dec06d400b9e8600e40018195021202dc0c583931e6e5ab47a982e700023d740ef8bb91eb20344159800b1a0203b475a85c9001a546a005cbb91eb200e437086e300ce015c01b884501bd000e00180010119000e01d8eb501da000c6cb80011eba00fc057800b08923d542008f56807f03445dc8f59087e00047ae84a10006365c01d8eb501da34047a18051007216b428e803f1c7257b47a982e101b9014601b880f10221cec3f180870606135a01fc0011eba02ec28e852722b63d5201dc0011eba074c5dc8f590b9203440fd800d80023d740e98bb91eb21724250965c80072ee47ac80011eba128401c843f01a2039c0748d011e863ad402b85c9000600347a983e92a62129c3ba400d83a657b428e85ad000f1eec3be81fa80072ee47ac80011eba03a475a85c91e86039c21f80d1017638e4b0587750efa12a43f38ca51eaa039481d86191ec1000601c800300a23ad407c843f17723d64068806b1a02039c0238f431b2e01cc0008f5b21563d5402e849f000e00ec0af8dff037e00f400680870e72129c40c80e11ea500ee0288eb500d6340402380e71b2e00047ad800721563d0c00180390dc210fc5dc8f5901a202dc05c803b2bda5ab471c8e751c7a30747af862b07ee28da01dcf431d6a3d4c1fd8a20800f00e405b81950332067473a8dff2282145c922400180d634040738d971e8600e400180511d6a03e421f8bb91eb2034405b85cd007606540cc80d31cea3d5c00689ab093a03641be83930002001c3a68f36807701ac68080e71b2e00e400180511d6a03e45dc8f5920f21df43f3803b007e100c2028f551eae11e43c3403b97723d640288eb50072000c07c90790eee1cec2e6806b1a02039c6cb8f4301a2450c044803b08f210147ab40f983a2073c7a995ed1c7100fe0738d9700721b8c059803f007a3bc46ff80ff29b5034e0ce817880d7019c2254051816602ec05c8f43016e3b9c6cb80ed1a0200e4371843f17723d6406987310f0210cc23b84791eae10145a5884f1cea192c01d8841033637fc07f8051006a42bc1148ef1042a3cda01dc039017202cc15782b705663bc479b821f00a63d34152400d80721b8437180b9055e0acc01d400397723d6400184a3093e3d847aa92671ebe00346528f53080610fc5dc8f5901da3d0c1fd8eb528e20fa435e90c3179100ee6d78f36801b2ee47ac800309461172001c51d00722ee47ac800300763d6c29b85391eaa38e40068d0100d61f0c75a905f2a2e39d410596ac801b3d5421f80d101da3d0c75a81cf001a0386171845c8077000c01d854f00721b8c21f8bb91eb203b47a18eb50b9a03842a4840328e217fc384868f1ec103860768eb501ce365c7a180470a3a00e4371843f17723d6405981050a863d540a88dff033a00f43e08f57080a368ca6d82292c060b4454b403b8a9e000c28e8039087e2ee47ac80b71a0200ec75a85cd01c238e41ac81050a8644f47aa80510f861dec3ff85670aca1bcc28280f9039a39d43b2838e81f341e40ca804b026903865dc8f590a9e00ec75a85cd01a2073c070875d21c21f9c3bc913b23c9038628e80392a2e463c73a403b8a3a00e421f80bb016e02e47738d9701a61cc43df8755007638e4a8b91d71ce900ee28e80390dc210fc5dc8f5901760d642a18f550422082c4b088c32be61c241ff8f57071a4a348f040038a3a) (ReplayFast.packedGroup 6 0x28bc00044a9924e03e2253cb85094b1c645da44a38e2a2ed2250d2191709029e05386fc88d70ea4a298696814f216c5d1854f0ade1bec5c8827f0c5e4aa42358baf0fde1f2c410845d0c8e2ecc0538bb10bb6509465d89cf1d922e5a235c54f002e13ac284810f08bb117413f8ad725522ebc2358b312cb611fe1b582a088d70f3c22ec85b17461bf45c8856f002e09fc56b92a9175e10ac22e8045243a286c08a94051c25117613f8ad716620dac5d7824b023a0002226c3312c42011459a4449809638c221fc0bd19c2563221cc00b2e2910ce25e91de885b530427144118d3a277c2dd8dd886b301141ac8b1e881713cc8d044018a4e308a1ffca6914b2115c52043f78e1e57b437243ed80962bfa1c6c0530bf90e2e5348a53140a296452093d114250e267528a9b1db50e0e025893886cf175c98e8b8886b30dac5bd433797822b4a18acb9518722a7457f82fb8bae4c7217ac5d70872182a173cd151ef209cc77f42a59f3e3c941398d32852b28ec5ca8aff21ee309a148d0c922364a6a04dc09b0c490a060b9838280233f147528edb1f163e740088dc0801719ec2cd926124420a5400593591cc9002e00585f92366002c140859b0cf649844f282910bf239ec0298245005653e420d962d22c2136c863914f25a6277caf5956307ba15c480d42918b36002c140867b24c227949108e7b052a4324b3092c9052217b43208647161206e649c86f7253a067c0dc82a184960002148c0bf05ce242205fc21d0549002e14a859b0cf639ec910935d24c20a44005818907121c3c1a586f700fa3d24323819f127219ec0dc824b0002095c84f80bf003a40e205fc2592086106c65d94508017166c33d8e7b05221bdc1a592611cca0a8449c819f001602fc36f85dd05ea234ca388315000102fe1a5859b0cf639ec37b8e650542067c49c961d082e107ca3882fb062a00043ac82592cb602fc494431584c222da17dd60722960002005c59b0cf639ec9308e65054248849ae82810836002c6b78683082e1b3c2f5841f12fa3d3493492c90dc90a86b1186df05ea45749188b0a8017166c33d92611cca39ec14886f726ba0d2c49c819f1cb60a8420682fb082e166c33d841f050e431c384869f0d0649a44948f4d2592002a17dcce319b232c4694819901350a861a5859b0cf639ec37b819f26ba0a0487c8cd921060a8217ac709230d0a86140935d21f2338c2cd867b069649842068d290136065c65e8cc30ae25bda148c59b0cf64d7414082f50542106c148849921f2453c8b88c4485230a8420f84170cf6166c341926105020a44b3092c906360f5c386937112510a8617a831b0b3648849188417083e0a84a5b915d071606249c480348543166c9109231082e107c17d84db09b20a0436f858907aa0a8456483dd054d0bee065931b0b26163c01a838b24690bd69ae834b24162b2498a834b105a0f74a8c42e78e121b22170c6fb12710b766c88eb2854b4a0c15342818b360e8c037427b808a155210fc5db0dc60c6467e4215898e1a4206bc0d501ae3b2a105c24b15a1080640287ad27bd043635094c9021a54da0ffc3cb17e507ee2eb8b2483bf0f5c18d8ca683af0f7433d86cb18221c320e8c6cb0e1a426426c901e839b03bc3674179aabe329209ec2f506c904363398cf713ba54cc3b795130a7a42ea072d0c72365026e529842b147500de67c8036802f005c0728bd8802f05e40e6810d16ae0dac5ab801728fe026c55181cd075204f400082570eb21d849de4017802e190c37d8016839b075c0e68e2b03a2318a0ebce2b18c6005c323809b154619f45ab8bd906de53cca3f955f0001074600b809b154619f49ee41cd97b22d5c94e836f28fe00020bcc09b1ca22a8a09ecb5728fe4a74000836b021b09fc58340e98cee422200bc09b1546005c074829f0a3e4c1a074d2b7173a005c04d8aa3132e4c1c07483b501f103a663280e916ae012c583836d0616026c5518b3729a2007c62f822f0d45005e63280e916ae012c583836d01362a8c4cb8c6129221bdc3408017173a4c1ca688c5f0bae03e441183f081f34c4410882092445005e0748c650dee0f2c04d8aa3075249ac96d870d01f216ec2c195ad07f2084400b40f981f203a463286f707961c3496d84c127fe4e6207cc0e918ca1bdc451939881d34adc0748b9d0136193c55140e981362a8c1be930318c6039e33e83a9079e52ec71483dd2bf24c440f283671ae9026e074930701f203945ec86fb0c5e1bf40739559173a01140748c63060609fc583830d26ca08cc3cd877f0ec64a941e78db52a760a2414282c10d5229140338247010637d4a0e914d02ae32ec04d40f981d203e4531930681f32d5c07380e918c603e4583830306d64cc41198be50f36317c3bf87630bc251749d98247051604e4475885506a1039e074930718c203a463180e517b2039c0229559173a440c59e8b0681cf2d5c07c8b0718c203a463180e517b20abc181836b266208cc37a8be5167a1e6c0418c5f173a5c74073876325b653241cf83cb12f629140f5870d105a19149e9937302ee30f43218583253219fcb3340f981ca09fc5ec40e981ca2f6407484272bf219c43498b9d16ae0c44ab185db18ca012c1b98b0728b22f543ca40e998c245c4632804b160e08cc1bc80e9061a43f43ca87a929a2524c62f83b50bae)))) (q (q (ReplayFast.packedGroup 6 0x19dc1d488d115f238dc26e84811b6a34343a28acf145e4ef41258f7317ee345c83985f908aa0c948fa973101d21b948f78dd91a1614c43594481960238dc57c80e1057a0d8458f81ff25522c7431985db27ce1f643e58677075223442858599002e4ef45fb848108aa020c33386a922ca02dc16d82410a0213fc4d585970b6a2c4494f8ec88a17038415e93e7116616921b0c0e106c2135e72882bc86c30d84253c71516450d8637d836109ae4ef45808017159e0af432184a7163a2be440e850b0fd6115c83b8b1720e617ac59d8b1089af03841b08017057a2f2c58b84ed159e2be431e92a9163a175c34386ef1ac21356aac801486c30af4070868107520d8475c8b0086c3038434082bd0752549c58b8af909921ae41b087d7103e5384253cacf0c86129a1b0c0e10d020af41d49527162e2c4427784570d721f4c845881b12b64d9c8108a0302e6005215ecd85164245c497c40e1857a176c07084a91b0a2c82070caf9057a14cc94b867309aa0e1459188d101c23cb490596d10dfa0b7c18e90bf1c522b9c1e7858706c22392070c2bd0ce6135468b8a6f09522c841818b1d070a2c8c29382bd0a66038433984d51a2e0e145918b1d04be135c28d4533870a138c59145279e8a135e21584d689c717e437d40e189522c8426a8b1d0c6629bc18182bd1e2a138c0708f2c8a4b47ec67744e394de12a4590830309aa2c74777824b01c22b3a26bc85b16210af615e84d5870a4aa459142bd89ae29bc2548b2106062c7c58e85d70c66135400a828d249237a4414882f045e207c3c993cb057a2b3c041804524ca3c1a26ac4d52ab22ba226bc4a916422c7c1c28b230d0e4aa458e44d5895226b2256c6ed10f512a61c2917116450e1626c84d7163a0e1497d96fd0a3e57e43ac82a1159d0e1637992f909c6135c58e8b1f0bae524426c84d514061b9c5378715164212b457c84a90df221244268385104229b44518acf2e262c42256c4e329222c7c26c84d51406135c58e86e70de629bc256838510925a9c37c44ad95f2135426b8b1d0de629b45aa88a3159e432494e8af5162215c421b824b247d0e1641387ab0bae1b9c00a84ad17a20a341c2883f0caa05bc0b984e908aa457458b44e391a229bc26b8b1d09aa280ca488b01003e1c5459086f325f24cfc0429033159e4a7412585f91b391366022958489ab1bcc38a8b2109b24be425684d489b31bcc28f8631003e261c97c410d8d424a9c08644d594de06ac00a8acf0dee2c7c26a8b1d09af53449c544d58dd61c542eb8b210cf2261cad183cd1602005c8f88b1689a70a342da830f0e1e1a141da83d329263e0c3d785d5104a526c32989ab2dd512b6b7e88d1206512a637996a7003d129e9e78b1c894b0114a7b8b3906ea2b3a251c28d008a44044e989a50f29128602280d2851352fc38d8b7308920dac5f292ad03b6245459e81b7051254da1e0cf0f06a3569c72f4289a5fe076c010828925fe076c48a8449061a00841a883c109420eac1fe44a1a5fe1c341da81db122a1124186802106a20f040258a6116e6326ca5f89150892034c18182330dea3b040cc90f28783169ca64820d04120844530868b019e1ab463d85b90e1a321c1da88d486a34bfc0ed8021297e112448a830d0e362df41e0870d076a0d4422ec7ad082f1e649984351a992524c1c08ca10516554c1a88db1042236921e0d2ff05131c241fd966304221ab2142c21124bd0776416959a83b7556497f41a78e36005205ac04506d62df2058c4171a91005600a8045166201a456b827f06de2e12034c015008a0dac598401581622ed44f480b1176a01a4a2d8b9129a22ebc31a86e70df221243f58017002a41dc5d14015816253445d7801501622ed4034945b172253445d786350dce1be442487eb002e02d456b86d51436069c44540b5809602c68b880b100d2005c5c89219170a09fc56b885b08ba2e8c087855309d632fa058c1dd045e02d456b80b103b619e4034902f0762007c5da8647245a013495041dd976602d456b80b1045e08cc53f902f003e2ed438e81dc816b02c4117892704fe0ce405a8bb52c4612820edc23314fd02c650d80b1176a1bec0ed81dd814e2e120edc647243102c6034801728b60ce4a4886d515ad01a64598bb500d208bc704406980d2128c0588e51170902c645984a480d302c456b88b3176a2e440ed84a307822ebc53f806905fe0c0c5c28bb30946249c81940698c7e011437386f9109242dc53f936506121b6c36c8331108e1fd442688210efe0d0c49282850512091c1248069217a2e8c21590b30c1614bc25681dd0e490f0645983c11769128e4598bb5172218fc0ed8b310dd60dcc37c8849216e382411780b1269e2b5a058c8b3016100565da801506722b5a0edc1db11662ed20edc54f1722156c5d181db07831c54a688bb283b7076c20d801f0de62ebc25183c10476005456b44a389e200c455781430dca33d44a543c1924e5b821a9d72d0649076e4938ad90e0a593cb4e40b184fe129a00ac4a7002a128c5d94015976a18dc598824b0dd60daca0c8923124a0f8c00a93af06a6076c2548a7f26621e6c3bf882128ba0c0417c83c10f72134c0588bb10d125a3a254cbb51662092ca0c836b0dd618dc00a93af076a12a200ac72d0f2e214411786f9002a106ca2d44d39662134612585ff06d6) (ReplayFast.packedGroup 6 0x2e5461381731d3904b63798c0f02f604b40ae855906721bdc0ff872882f705742ac855b152e04b40ae8559201e3824117833901d20db43748a250e52534462485d710b214841db415d825a1bdc19c94910e2e2d7c074836d1c1208bc99e966b0f3607fca6895a30efe1f645548a331892293420d8c3f072a5032096c12d021e0ce438b871901d2289439490112ca60f3cb1d9559189200542eb84a3114240ca096c1fd0a9e46b44e5412987464d2c1eb9333262a07ac0bd870c80c3440400a400f93be1b2a001c0031a6a018402586fd0006057c007903504fe1a1c0948843067a0c5c89f8047017202dc10f922a8253138c025400f8ce2003c8cd400382ba012c9548003005e5aeca54400380961bec2fc804b0dfa09fc343815d025a15b49549405062618ec0228343025222cc8cd800302a65ae4b0f836305e65aec9058ee1277a57a422f86af1ea210c42f380d1199a0b9c15282e9032e07247c98e91095607520e4c303060e2a320cbd4070c9a3e541398d2a82bb012c13f83af164e1bea094c04b0df6190c0948837008a012c37e8687028209fc2b686fb280a04b40ae81c92d622fa44af8bfd08563e4c768819702be054c694883904e63c6a0cbc837062601148cd8e130476090c2f68839032e14040818e9a83930724453826b03ee3b040de82ff160909ae649842b18f107267c98ed10d1e0bfca4a415d82ae057441c919a82531a1c025827f075e0724954812914ee2a3c3338abc82531a1c02586fd0ada09fc9549405075e050418c8b71167e0eb417f8f451f2609ac68d816102523b0c0fb8a1086334aa413f81410ada0c64351842b049619545f446a3a55209fc61d431984fe1a8c1258bfd05fe0c62351c27f00023d14138827d1dea3414874815902be02e405b8de3206a0f821d6cb7508562d8a18cc36f1f2507261d6827f075e08fc3409731107904a60258fc1063204a485686fd04fe058469a81c8875f0ebc02544698e362d8a1d7c6fb08d25a8482d41c9875e0722348c24b169d1a3e18382ff157107260e481bf23e61674ae8406f892a01ba343d171009519c61898cb28ccf092c32ac36f0001194e38d80e88c9f01ec20a91508c7f01145658b648c6f02ec06086a7011918d618593368c6701147ee463180560064122462ba8ce0eca314d5790eae0f74067461f87523f4a30cc71b002d18562f594248c17109c0d5443988725a8a06ec04b01b9170e1b58be48b5b581c533459f86ea2ac2286c07f0a19163e19388a887df4a741f74579979e50da2b3c00b1c75159651693208ac3011496c45558bb221f22a3cb611785150e02293a28a775bf4596438f83d20e3a29cc9192d4914deb5296a88a670ec42cf423da05e08f2293c6c3080e1c2a285ca7d13ee2a7498995cd1525135e19383c306f245c450644658ade46b2161c1ff094a4aa40ff82c308c9129e340926b13b60b5a232d2ed04ae000423286fb0941119606386f687e3176c9148ecd12f22504232959c858707fc0748647282a190432386810bf20b0c00083f109432dcc125819e87e31bdc704801f22ea005c817801529ea55d4ae642c38eb253ac1f789472e2107fe7fd86470c820b0c2508b7303fe067a161d4d11ff6149c16186e72b0a1a0407483f12c760ed426b822f0a66142ca048b470516129a1f8c52705861b9cac2921b0d0203a4b1d83b509ae08bc299850b246e2d1c1f880148a67282ca7a830b0f2e4eba26bc527058656149368aed0516282c4ea84d6894f0ed49a787950f523ce425345279ff618bc07482c32b0a58ec1da85270a66005ca74879504965112299c30b1c1208bc3cb824b275d149e1da8b4709020f2caf88e09002a2d9c262c22f21ed0b0e1b0958524361a0407484c512a21a5c97684b50a4e296c5728533002e106c20c943f10a60b0c8c180ef199514ce34b895115ca08bc5b6830b14b60cac3ce87f125da486c340894f18ea031c34f88a30e920ab426d846a8a4f13144a88697096a561490d868101d22bb490e822f076a0f2c00a90fd0f2a1ea479c828b2812407a262cb6d0dd630a42628a5b0a1718bcac283a901d248842d08aed243a005c11783cb0ac242e400a44c5985218bc0748b6d0616561424095f119063824117832b0f2a58ec3d483b50796370c00a44819462005a074c0e916425344240813716462c742629585057a038456781ff849607fa26bc01517a24ddc1a744c5826e2c8c07082bd01d22c8433e88d11326007c60386071ff658ec11c85ed0af21a54262448181c20af41d496d5026e2bd45918b1d0dce18dc2408acf2b0a1be442387a12c760ed41a784a787960052240c4d701c10d8694e875924d907feb1d965b000104de0749171164103a615e80e106c22c7c33b80e90f5e04dc58e85e11ca25894350801517a2575a09bc0e1057a394438a8b23057a2b3c1b08b1f01c2216c588824b0dde17fc51780e90ff61fbc1d48af91f9e10ac2408bcb139e559458b8a03002e13bc94f885d0a5e14242d38137021e1c2c0ff91910912564c65144818d622c0426e8e371ed103a625382bd06c22c7c07083a901d2559400b89cf14062f2c58b93e71ca22b3c95481ff163a28bc00a919115f218cc125817317a239f410087ed0bf2176c33b8d17091e5cc4685884a81d3038415e8361163e1ac40ff92a9163a18cc2ed8b010fb2)) (q (ReplayFast.packedGroup 6 0x45f435b899f0a42166483188aa8a4301e4993841b1311142e0018492830b000c1cf83cb165221bc4d9850b1106462c386818524bd142e470807500e61adca93899f022a4c3c8be445d88ba000c37d871b0c8e237222ec52109461174292807500e622ccaac850b127a0c343d687b10f321dc48be88f7008a4d92285c8b300ea01cc285445d8a4a01d403995591166117449e850b923604548be90970a151496292955910d5149649e830d0f5a1e649b29331008a219a290c0030d6e01c41e6852110be0ea44ca871b10fd1486459807500e614940d185210ed914960388115112e0ea44ca871b133514863f6807500e6068c3b487a9127a142e42d9559122e246c10f891c897f000c03a807313ae04dc2518877097e227c1d486b72a4e005c42d811522fa26a44b8876d0fda087a25fc003026e128c43b86fd0a9e08cc45984ab80ea01cc00b811522fa4b7c3b644a380060eac249c6b724b5117e096841d8a9e226a20ac00301d1081e1038a3887eb29a44ff8e27143d0f063028fc8875f1c6c5084353808a190c32385f7032e13742d942938ca62b42030c06101d109866ee8def1daa3b646bf8e690aea3b4a112cddd07fe28ec5208a61098e3f420a3d62b086900de01b822504c100de8608261028e00dc047849325fd023e1309229054a0a4c04784148527051c130803706a219dc1f595272aca0a4cb1b435180060d42149c35304c20fac33b92292aca549c1498637006e051c23680352d2e23a400184f10e12198408283c086a709841f59229110e0a9201bc26107d6559413086772a9a15ac278826122ea415c01b859929ce10748a7403784c20a7c33b898f141248941ed8709188600dc3164261a1820d4a110c22b158a09741308cb7044218921d6cc9304962dc21a9c147075a1bdc4ad840906a50eb685483ad0812485c1d683f508be0ebc20a81432dbd117e1fa83ad075e10542b584f10a92100c7a690e7276e413a20ac56b07d613c4a668701257110261f592db079616d49cd9483050a1a2a1fac07b0ad60eb41d7804d07ea00c455790e687eb01ec1d7804d2dbd0ebe278936c875b0fac278868118da051c59583ad00f615ac20a864f0006437c026966523061f521d6c68107d60b5a1a9c4f129ae1a0483195250d020facb6a915100f615ac0a384f11a0e5b9c169808f20ae0d4c0a1811f02c90d4e01a83531f750e568138bd307310d9e33e8d070c0d0d0e6e98adc867b447416d4319921e11fc4714293806619dc2f48292853b08441524293853a0a4a18bc70105a61c0416d82ad01725aba179d3fb29ad051e1798e43028e15ac9624313865614ea179c31f07d61a043e386a4852719a4b45866c844b19dcaa64223865603a2109c2bd21fa00520a5c5b52876269a078c13f2af20a4c11889f101e216d44d39315287503c609f8231042618a4a68867907ba052c07780eb04460bcc07885eb28721a949de8255107903c609f82130cf208c4314814b01d6088c17980f129a21d5c364961d0dc210243ed91bf1bca0892179c00300a643248b086a50845088e1f580d924d608e4a9285f90be63b1418d89e0829704fc10994d10eae0f74abc82f304460fac935853323661694573814a8447084c81991b3027e0bcc33c86cb003e000c09f82310c8e53440cf86850eae011411180df81be4be438f92fd06ce2a42112c00320e6532c11285a5244212fc1d942f38bf246ca149d4d12cd104fea689669042640cc1ee821329a219e43ab95eb0c5204fc36582230126000c5c3806e84470c6c1eb93c10446510209fc2f304260f743ab95eb2af204fc14985eb1d62526c7678f08827f04fc37f8312827f0bcc323800304260f743ab95eb062e04fc022841f083617e42f59439026a036418c926500062bdc81980df0e3e0f9a18cca8313fe29cc55394472b990c5eabc931500163c249a593330bd6077209fc31705e6084c1ee87572bd611dc31480d12af214740018045083e106c2fc85eb1d620364a1c949b225a499409a818d1e120c641fe8147027e377444a413f8d620d0c57b8d5b027e1d743f3833d04665a6c781871720910cf632392f88633036402280ed06322254292823305cd0c66317804505ce1c5c240431785e6191c10983dd0eae57aca6886792af2000c0228be70d961a1420f841b0bf217ac75880d92872526c09a818d1e124d2c3a5831513de0b9c022850b15ee04548198bbf1826167c5c64315862a067a189c0032bf22e1c24242f384260f743ab82e9abd646ca109cd11062e00a400c82e90836000ca5681350eae0c4c059821320820bcc6b686fb028e05942a7891312ca238c4ec89c3126a26847178884862f0bcc0598019005619e41ee8003208218c4681825504c50c4e90d83cf05e619e400186310bfa1b848ca42f385d219e417983cf254a366c8a3868285e70ba46b68d11008a244c323841b2452000c4b288e3138624d44f589a10b3e2afc45694ad11090ba66b680b32af2137c17486471b020f74015864104aa191c91480810006486c318801f13b2270c4f5898b12fe115c2638f2a85d302cc33c943e85cf1c5c07442a58c6e376404686a90d15081e10387d0837706ec907426b85da0b4a121c0b9223d082e1058b2484772d8c38d8b5e843f154c99741fd860619120e4d3db07f9065eb2d83f482f7111c5c9415d9dc6) (q (ReplayFast.packedGroup 6 0x4b441af86211be5025e026808f012e0c9c35b808f074645fc049871f11d9024e9a58583262901c60038877000e023c38f886c809b001c02680710e3e21da038c04d007601c40498075000603a40248525214e0114480409380e201d4039800301d245e400b40718e3e0132028c0031189013601d8007011e01d4039886d000622e449e87b10ee245f40d189430093043c2324041800e023c467403b811e00ea003c08f000e00ee4b1871f13ad001e04780490126013400380410132012401d871f00ea01e444f8901026e1adc8938051002d013638f89b68083001c01d81ab014a01041c8804d0cc61c32026c04500f201cc6dc80070082026435b83a507910106022807500f23a74022807500e635ac0558007063642440268093007606ac05286651612140c1518071006a02a402095228157001c1d281812695013601d800703560294151831b00e2013409180310405013602680070b420294022803b03560e9403c80731b72197438340a9800e024c02280a900ea01e40398e9d1b7205f446d40a98076001c0d580a5054601c418d90910cca509409340a5840a001a04cd0ad000d024e00180070d6e0d32028d167082e2012024c95322e21c6c4ae40078076065405280ad015201c403a8077000601449cb809901261c3c385804903ce3a3405584b1049a0bdc73380c3090e11d474485730b92001c2d740c383ce01d403b869309c23a2473f85c912a6227c18289d08157011403a80771d01024e04c8051007601d403b80ab01861c3474180cd01fa024a066c07700ea3a0c0f386592bc2402c08d8e668127000c126807500ee079c03880cd0b765914427900b0126399c4ef811b9cfe0fa40c240cd9802569c82940c3813200ec02880ab03ce4e5c001807103e2030c06685b51a3a44b4829809329c6569a066c07500ee026401d80510156079c06184871d121c2474781f1272e000c03885c10b3a03342098093091a402c0078e671cfe1aec2e889d0819b179c03a80770dca033407ec0451d01033603b80751d1e569caff8e73259a271c25b86091d09030e028803b013202ac384807700ea3a3c00180c3019a1adc33440cd80ea01dc2f085e9138e12dc742860928e639ca061c0ab03ce4e5c2da91c281574e5c03a80730ede499433286630e1a07c4a858eeb1b7e161c04985c11ace35dc29e88928133014401d809924ca198c385870d2bce542a04cc05101864e5c0ca80a5015a02ac03980770132162c84081eb051e064cae891d5135e0dec28e86e51aba03f432585a30f1e197c6a381a91b4e35f4898875b21c2204c3bc868d0e36582a04cc70f29b207a40d683e080a3000c01d8051013201e403a80771d0e00ec0669019043a39c43b7811b1ced06164ae871b12a5033601d807500f201dc38680cd1d0e1dbc77d8e77043a39c408dc25d1d25033601d80510187000c04cc1b3036a0682028c07900e601dc6d08d7124ca0144387870d051e196c3ed8d7880a301cc03c80771b4235c48e380451b7100ee03c807300ee00ec04c8051018603346d08d710e1e1c2ca6c9487071e00bc0858661055903369cb80c3013200ec06681e7205e1c3c1c7837a819b030c028809925d21c2a061c051013200ec03a807300ee030c0f581f11ae235a4974870c81870264028803b00ea01cc81780c309724e1489a85c100620d44ae880451ad5030e6b890c523aa0a3c01786e5019a1704860800301850336039807900ee368406684c1097a58c40c289c680a34d7401d807300f207cc03b8da105360a7c6b8805102fa0a5c04c811b27a637cc2b6936a823701cc03c80771b420a6c14f8d7100a205f41d880712b4a06c408d93d283e702644bc8d1c835b01cc03b80451b3d068635b8706830b372c12a8d9881330ec4285403b8762000c249803b0006061404c83b100ea01e403b80c30b425534a1182cb1a3a3a1a061c07500f2030c4db8015002e04dc8b3908f1279030e0d080c30e3e2532061c07500f2030c8b341a18e3e250a061c0c30e3e22e2061c80b0f6624f404bc71f122100ee0c28091012e02641d8807100ea01e403b934b0076030c68e8e87058a39c42aa8e930eb2097473b40c38122025c1d892d3069a030c16585b907320f64067403ba3260a7c191839907b600ea0c2c1ad036a0ec438382cf06821ada047c07500f201cc0c284a30a422704047899f22ce202c3b981a11266000c470917d272a220a0d0c07900ea061425185211382023c4cf916710161ecc49e800311c1023e0c284a30a42270403a807900e634fc47086b71a1a220c04781a10ed2422c3d4857b127a169c96d8932811f128c0c28521138234fc35b8d0d00ea01e403b81f30a6615f480b857b09d226cc2d385c50ad6023c96d870f2322542c7454533830a128c2908d3f11c2201440587990f6624f449983cb2962243499893111155148613f85208a4b465c49e45218dfa216c2b785211196268c4b589912ab2247c49e87ad0fda41da290c6fd0ade216c25f880b0f66148449e95590a49148625f88050ff2232445f85211189149625f88050ff2246c48e89170a4316a442e92aa897f01d403c9167202e2632251c18513ae26dc42d89a909de01d403c827f0afa04dc40587b3127a135222ec6b72a4d061603a8073000612fc22e88e1030a24cc49e87af0f621f643b884a31106) (ReplayFast.packedGroup 6 0x3615982b71e0100267839603056a3c2a002cd351b8244fc05980b70176034407780ed1fb23e74006806d0026057c0a88005055e0adc44e8f23043a446c20188ee800b001c76d8e59039e01647ee85cd1b8200140ca83892bde00e42b98fd5093a11e400487770fbe1d1c73682fd209100263e7873b08b60024b3d4005839e450cb0580050ef24384891915a802744fc036800d01da3b6c07780b91a6a37048f48e190446188c85a873d0ea643840098e5902ce03d489881190a3a141427340139b82386485a873f0ef63f640ac8fdd20f2074c8528fe0801b3f3489f80ef1fb2127c0768edb1f3a034405c8d3500da01747ee85cd087a008c0a88e590a46567c0e7800d0025008e76d85cd1f3a370470c82230c4642d439f87430ef61f9c01183071aa90176003913f00da03bc7ec849f00ba03b476d8f9d01a202e469a8dc102b2057c72c8e19039e08247f08223040a42d41f487391f8a206438482e31fc5088e7ce8dc1055e0adc44e8f23043a091481a91ea8413073c2e48400840b34d40af8dc123d207e470c4203875243fc79c8173051606140f9cbcb1a0d07c650989ff0b8629aa0f3c11524fe470459a92bf0fe507760749419044506d633988e90b021c1a0d9cba9062506c60cf866f094216a40d441ad8e2e03820d4cb6508fe2c52093cfe10c0a3f2a054c003008a025c0548127034702a40c9c003198902a6001808f0006025c49c80a9008a56c406990c314921d242a380ad2c76000c0c981a18aae28320c9c003011e0114001819f01a6283431c842b030a13bc2d48049216611543fb87fb12de1e3441083590bae12b4307864d04ca092c12f82bb14f106160228b6b06d62c6a0c0c70d0d86598c1fd8211001d025e8b88003012e4d7c38786fd015215b466e417d808a0c341b5946516b9049e06981238e3602d208dc045166a0dac56e4113808a2c0c1b58b52816b02d429d40fd81fa0dcc1b5844881fb0114acb80cd808a3f7c06940c386e60daca1040ad971e18fa054c0a9018602b40528211041203340b086fd0155033605280a9041202b410880cd01860114073c11d164d029600180a4815b000c0528019008a00b405680a92b62256421140c3815a011400186fb1272237c2b88c0f018601f403f88912b5e0dfc44740cda99219d406740c38e1e16e400186fb127202a41048211019e532405688df0ae21c3420892dd078644fc2a540ad8152011400188b306aa4f6c49c8211041202b438686ad29d63292056c20904220d54055c70d08221ab432440a980060fec052c93922e202660018097894a011404b871b0ac22b4204bc003094a0dac1b78656811f1c5c26c4079a5b6476c1cf839680ef063c0c6801b072901d60d582a9055602e49c14073a372147c4b783870e2101565818a05010a29ca028cc0d184e30e42bb8c2e809b01547e4404187fe50046638ee2804f2c3c4258b1a800f001c38c807300a2010400386f300ea0ce4a48804d0696271c3738e090df2153c607889b004d013600380750082007c19c804d00f226ec46e898710fe0264704899a80eb08bc0398041000e01d403b80030e2e03a45bf84d480e7001c19c807280f301e4003804d0d7d01e603c8003011e01ce003837300e5023e00180278082001c03a80770e2e07fc254889f004e08cc5bf801480f3001c0e0804500a20104afc965302d604b4b8d89c680e7001c022837911610146020804d2ab20142038c4050871009e00386f30c1619e473d839f00f201dc1e58427114625ec096808f004e15c4038870f21023e3a038c39f0cf239ec30583cb084e25ec047800b00f201cc1c989bf087201c2047c007003e4cfc38891612d7e0e4c10e8bcd0b060dda038c4951b8d0146424805100e224b4073808f116a1e340398077236a2232047c339000d01c60038339000e21243d5893d05cd01463d590b700ea01dc001805100e224f408988b080e3000c44688b52662239a028c00300e21a0400188030f5601d403c8d0d0e8a014449e891b22ce247a028c07500f20142038c7ab00ea01dc03888b1022622d2038c7ab127a42dc3b5800700ea01cc473886b267a45f41178e091235014646291671195013638a80068083254c38b8006807708cc3c44007800e010401d8003009900ee459803a8083023c003803b12a601c43b687ed000622cc45c885b12864b3c4a440078082001c38f889e80831c74020800300a208cc46e4051a2e200ea020c00300a201cc03b82ff05721e443b8804080a300ec03888b30dfa153c38f84aa809316a480b84ef0dda10ac2ab932c800f00ec45980030092001c047807500f201cc04b88cb1172218c074805109da07dc779409780e200ec024808f014a011442d80970156045404c8525123d02960388049011e02a40558099014a25341b488fc8157264400b8943097e20048b540a990b600ea052c07500e645f404c876d11fa1e64a74409980ea01e4039902c812f216c094404d800e023c03a807310da22e48be89428093012401d808f000622e438f813680930134047807500e60c9c0388097009224441d1845d128645f408a93250ed9012638f803b012e01c4047807500e6254c04c879d0ee245f400b8049034502661b492c329d2012400b4097809a001c04b801512020e8c9a5933307ae0c6c47f9315012616240ee829705e6))))) (q (q (q (ReplayFast.packedGroup 6 0x30e04b86b125fd025e3798049008a1c6c074827f26f50126022837506d6010c37d864700922cfc38d8b3880931bec323836b008a216c11d88b3064e009c42d809707961bec32392a909ae18bc37e854f06d60114024941916e2005cb558d51169e261c5e58a0b0ca229d2024c327004e22cc02292a9023a1bec32384d70dfa025c1b580490756261c2ce8745079a08542c2835280930dac02283af0796153c1b580450092097c138832919fe057c6fe4049a4f60c34a3283a680870c9c02280d3008a0dac2a18327008601245ae8a0d018629e41d4855d01520f2c1da8b3507fa08345098bc10d02080c8d287ac8187150c19380270a8601141b58049064e02a41e58b35061a0ed40618b7d0466243c5a1811314260cdc0be844d015a1e54b3887a929262dea089c3ab1329030e15780450d620a22053c23303f901261b58599008a012450990a907560834308812b239901260228d3f01a628341b585990092573c31f841b16a6131c38d8b7d1c1a534453c819f1bb618e43e49012809334fc1b5804501a61664279871b16fa02a41e983d1079605dc70692210cf206bc3608d890e1226e436586c901de2c9a013c28f00921bf4021836b004e02b427780a701d216a4147837306d6281405483cb076a0adc08d40a78086012437e8027015a1bc41b9836b041a029c587861102564092053c2b9015a0a3c05389871605029e07485570b524f248428b1f089210ac1b8819e804f012437e804306d60ae41b9828f008a029c50290a9161e03a457a89870226030c26393c90c5e009c58f87ef1e5a1f2c229806711e5029e053841b00921bf4021836b15ea0dac1b980270fd21ea405483cb076a046c1a19500814f065402486fd00860dcc1b582b9051e044c0538b0f01520f4c1e580e915ea063c1a184c727923aac58f823109b9029e278804306e6012437e8113032a0dac02280a907a60f2c01b83b52a8a063c08d834314e6015413b8d672a02099412f8d430f5d010e02486fd008a010c05680a7024605d45a1841b0dfa01148548a1316a613c414780a9114655e401b81332a162cd453c827708e25b245bd417580921bf40228123121e029c1478043015a02a44518b8329a2596c29b8b35142605cc73c82651d29048e02486fd019b1c5c14f40a7811e012437e80cc8087012437e829f0e2e0a3c02486fd053e16a40538a0d04f6048c0d0804302ea3502021c0ef208243a40218f2f0652388a0d0c5a90dfa01147fc84cd16fa46cc2d4851d0c82067c21594051fe105d613e8fb68247012437e8045121e2834053851d178a018c054901f15fa12f489f88310bf23484138822a814f1bf4022900d0342034a024c1230552216c317854f051e191c1e180a706d603a4024871b162501261b592a900921c6c59240498de216a4277824b0856012485984550ff620849f4860f0d0a175c42b40a78552048c323856f0c5e153c022829307864aa442d83e3051e011415580172d562d7c9be8b6d12061bb404b811d280a0f4c1e580a728320ab42d385ab0e161a1489785d716de1b5c24480d1056614bc0ba82010fda50f20bac17503aa3efc1248eb685671fdc3f5943c855b1bb484242ab808a11a4954804509de16a404b83cb076a1c6c5ba8b33175242cc02487fd0fee11542eb87ab16f2187479c41238552153c14782ab06d60de414f82ad015a15c42c7804501520f2c59a81230b5213bc32095a3033e284c85992f720f50ab6022837906d6243c2b58b5d01520f2c1da8b350e362df45c18d3714250aae14780e9056602b42b887170b5213bc155867f04f60a3c05483cb1d720ed415642ab84f60a3c2d484ef05550ae60228ac706e62832159c0e90e2e11242b5854f11c609ec14780270fd21ea405483cb17060ed456e961714090aa62a7828f008a0aa42b6856b011e034c159836b16ba3f7c0228ffb09da283428387ef0fb20ae45a984c727920aec23d42b9808a243c15c42bb88aa512c5bd42b981520f4c1e882e885670aa42b6808f141a0acc31c863d033e534429d42b3851e0aa42b6856b011e030c33f8449083e53447fd827b008a067caaf824b04f24f1c2f9911b0a6a3d0457083cb07a23924a2a40c3961e09ec02280d3141a044c26393c9163e19cc2ed838d1302108c9de944b1d9a569c9f18ffb125e030c26e83c68553023c15c82a90df602b4147804504f602a41e583b5166a0c342b8841b0566235450942b985520a3c37d80ad09de15c420d82ab81520a3c1b9836b076a0f2c56e82b305550ade1a188fa856701144ad8d62855b2b741d582ab91f60d0c502429f808a0a7a154c28f0df602b42d482a3808a0a6e14d829f89b22dca14dc36b01d10a3e14783730006061437d828f06d6000c1b9818501d2191c14bc71b16310a3e147804516d21c6c5b3428f808a45c45b5837906722b32111c2ff08563c320f1c1e307a64c420a3d579000654d4b7881472dd90826adf88e50559081638e815b80062c6408c8205008a22cc42d86fb18b6321463892a90c5e3224a02842b0412088c0ad8bab24fe045452b902f18121142111cbef14863e4a104c85b139508160018b1916d24aa401c8c88823322040a089310231074e34f86c882cf4bb433c8deb0d9104668b88c2680bb1c5c42490b703b9016638b81dc8073047423f40238e362fb2009c24d08d9) (ReplayFast.packedGroup 6 0x34340d7870503824a4c802809a838322bc79a41af8e0e14540d695ed02d106b694983f883430e7c1e59026833b17ac33c8d0d009a166473d817482fb19e498f4175883610642f2859929f65944084936f1c8104e6289812502721b0c86392a502ee2c9a09cc04d0cf2343420d86470c8217e470485191cf6106428991bb1256108405181390d3a1b2a09cc0030a32144c8dd8027024a145cb3485f9230604e489f901f19aa05dc386868504420c5209cd4c3024a0d6cb348003042240cc079817702a20fd40008ce520ca06c43f2404f809e045a094c211241d045e00193548093294ca00804880e706b485c8116809b01cc2138679009a25bc28f842108361c4480c802f04523e1ca404073809a25bc20286930836492c4ba80730742031a039c51f12de1c448e382ef0b321b040398cda809b04a409c896f009a109c28f8ecf09060d5c9df41398d26558c2b8404d800625d434995630a3e53443ac8939000225bc25b8139033e303c02641398d26558c607851f29a225d43ac800313f200043498f99050e099c697412992de101491486930a3e578492582ef17cd04961e893f4824743248b08502824304e409082af2ab2048c1938f05281d04860908123064e3c1409c955927f104862ec8121027256d418d81250a0204a2092c239024904e63798139181e05f409180450236212485b811721fa0c9c0ba902f1e0a04e43f582330e2a094c552417d8246011408d8849216e007c117832b0246011408d8849216e007c11790fd02721fac184817d0e2a2e7c5d29077028105f62ec86790c820e3488741758272048c08d88490fd642dc0228175003e08bc87e8b9b06561b6c283817c82eb04e43798c0f02e905f638b801682eb1bcc0aa822f069605d409c930682eb0554117841f133a048c08d88490fd6070402286d50bb2141c83a84e910ea44aa0aac1390246011408d8849216e43f419383310e2a534450e41398246382408d8849216e08bc0228133a1fa1c5c034412380060b9a090c241083e007a08dc12101e21c5c0e0804502361c645f186e920221be2090d40f02370704022811b249e1074394411b8e2e070402295f92ca603c40968aef0df1045e38b801482274adc15789a1260e1d2405c8113084e398a089d30700062c3c1578c6b00ee2e846c381130f5a1ebc3cc8825022e0f3c9988b5c822f1c34861868527da067a089c003161e0c344d08749016e02e4abc94932ad20ed446f8a391a6101de1cf92db12f60f2c43781ab290616fc0c68a0f00ed03d643782ea81af125416d4007800e1c82069d2c704a9033600a8717122902b60d4819e812f1ea4845817317be278a049caad0d02000c58a94d1033e02b463d8097174e412c96880cd2a4e024c62c8b650a8e045412586350e3e0ed4b1d8bea819b067c00181290352030e94e826a812f2ab4061809718e5030e0018b15061a02b49778beb2be2316460796e4812f2ab42b994d1033e025cac140a58bfe596c0d4409798e6000c58a8027012e0ed41e783cb16ca2e9c0b9834f10d243fa04bc9b501f1019e11994848093065463985ff079e0f4c1e5965b16ca063ca148ba6808704543d2832e804f012400180a9004e0114b2d80e9012e4aa4001938e804f025c02183730092009c4598448804f010c024809706e6009c42d8448804f012400180e90e36019c05280a90796012400180e900860ed404b80450a762c345898adb004e4cd418883c30b6e139409c8b2520ea1fbc3f488210f524fa4090838080cf029405483cb018601240018043076a019c04b8b1f019a14ec5868b1314e22b6c27586f10622524c3d6864303f620aa066c0030092194a061c0cd014a0ea406180d3041a1a040f940d38c0e0292066c0a50752000c054807f05de03341e983cb07fa435c1088d590dae365401340cd907a02941d481c881870294001802680cf010c033826d04ca0d147d280c304f203340019160819b09e414190e900ce09b414180ef078e02cc13280430692393c0f6809704f2092c1b980452b72056437d83c31f72067c21e85e31f521504a6d40c384f20abc021806706920d14132826d0092011406182c5058e0a0c7d28e4f1b6605540a880d71c22045c74b91c7241e418a061c0cd0086019c1a4826504da393c1d4828302aa36c4abf40678186019c65240c38186033600182e08187000c0618d0f00860dbc0248d351b3a033437e815902c2057c71f8ebd1c0e073c07a80d5033a00f43a840cd812e012429d804306e6238c01383c30186343c05483d307960f4407484cd1ee6137407790e3118e166c4c38cd08187025c021837300921bec001853b0c7a2bfa04bc04306e60dbc0248097000645c457840978086025c32383730c82067c125804904fe238c5068679004e0f3402280a90796596c06680c30b324184056840d08564d441388a891de9033633c86070422291a061c0970c820114054965b0086191c1b9819f049619e413f8027079a030c34985672ce241cc65d82870ae20782061c27f0092010c1b98a7315ea02a41e5811b06220d64a2a90d109a615c479e40978df63fec13f804306e601240228a0d01520f441e594d104b2031c0cf945521a2377a024c3790091010e022809700861bcc024800322e22b42021c383008609ec13f80cc812f025c061827f0e360a7a021c3790085)) (q (ReplayFast.packedGroup 6 0x3e480f83cb021504e690d8681295a48dc09c86cb1d9e1a7490e901f023e502209cc125243604e46028206827348dca568139023e069406341398d0249b42fc846a824f2f2c09391692be21d14094811f0267176c34a88530c0d04a611b926c824f2f2c3a295f1243645a434086970d963b3c32387090ae2047c93695251abe090411c85ed1a6a13fc2c683f702c9047e9de947a821708248e740e38e2e07fa06fc849216e04ca06dc59d2c9502fea6f800c814b3944005409f81c64ad204dd387279501e62df92632a6901b601382a080d7009c84e40638cf20394a68800b02f1013e4ef86c8803703a464c8abb0f060052005d1710136006c2fc80f1001a303c0058045044d002e69a8063009e006c026800b24ca000c078800d181e0f7402286790bf2011c2f5913f218e4f6c88786e5016603446c8903308ee01ac472822d16b649a41d992c924ae0654387835d1cae36f476b96b31d4101ae00d85eb01e217e469a800d181e013400592651b2244fc05d80b300c61b94023910f27b60efc86386790a02550401a94990216487c49089fb0e2e27fa031c01b01e2000c37180632a3a44fc05990331d6201aa031c0f100063c14371800d181e0f74a8c8c36809f03c40018f05001a303c1ee80b707be1c3c2dd81e503de3b8493c913f196e013ca1a401b8cf2000c04f964900360f7c65c401b80c619e403c83dd019e073433c83dd00161b243428063013e000c0788f05001a303c022804d00da006c8b0922d2bd6152c18a9491294d01b633c83dd00da1b24001806301e23c1400680a5219202fc1c684232bd6152c48540bf80da17cc052c6790d921a14026800300c6002c0788f05008a3d2400f80df033d01b68198063813e000c00c80b30c624104131400b81e2013400181ab14da01c4688931507ae0f5438689df0d3a018c005806c81471c5c109409f8cf21edca689634813703c4006857080db000c036800d0cf2468404d801f22c24f1c82b9136813719e4036809b001a01248d094d10006067c04f870d0d3e277ca8c91b301de242c60785710c7248e204fc571287e1b24367870910a603bca0d967f02d9026e05b943e80db5344024800d009a19e40018647280a24e42b88c0f00da137c00785bb0e1e0f7c0f686f71cae067c7ed80a480db01242fc806b817200343238c0f0ae2534402693bd003e0954153806b013e0b72035cc0f0ae2000c49c9416809319e407884f91ada237c0bf830f0e9e534434f81e92d5a033c1f0949b26da0624b0d833b009217b4036883c809301b40bc400d809a19e4001804108360034abc89f100921664a938905139901260268041001a03c437b806b242e106400684f100d6000c02080492152460c9b68519170e4882035c5691c2d0126006957929a210d4024804d0006106c4f8804101e21bdc278893900d6480c2a293ef084223e40818143006a48049b6809b1ade4f6c7a5815d07e9026e081913d218e0892035c56b0019012600684f10006415c8b09030801b106c020804d0cf2000c0068419287e02cc04d84f32a4e108402490fb00d600d204dc679001a1b3c20d943f01de1b2434c86850136587436f80da813719e4026800d017e1b3c20d943f01de03ac05b807910a601040019161278e10842f996932e0e045c7d5851124420ecc0ef81e0801b000c0268041083619e43208145111224e421084190bf2007c04d800d0146027c8d88f4b1215028e3208679028a108420c85f9003e026c0cf85eb1272028c14390390d0a047c18a80511e9a53ea08fc19f1d66047c15e8bf918f608cc111411f823e310458a8f7f17d5047e215855704a1028e00f819f0146482c4858eb31b2232a441d844505fe36ac7bd82b51e19028e00f890b01462c545568beb04660bfc54340a38856189204dc19f0bf200ac03f802900f602cc4bf88ad136a034c89f842b229232a2006c5eb0a1e1b94444804d083619042fc801f033e10642108003008219e40a2893915ce3d344699265000206a4485824b107a10ac53c809f1f2600346db40798d3a026a02dc2731f2501465198c390bae014202bc1b1024d01264c2862a8083010433c8421009a012402b80f100ee0084a6887490d921b3c34280ef022e036a02bc04d0082012420d86791a1a1064a6880570b32179473d817d229a39040ba90e5005e042436485f30d3e1c249d3825b04f1015e02b83cb0cf21084020804d0092106c02d807929a2049402b83cf07a6047c09486cf01de1b243428d0d2322028c00181172a32587400f85d5116640141c541298d9e03bc1e785172e01047e06789df013753043634057809a01e4020804908321084386870f0d3a17040f781172c3a177c87d811f00ad01e603e835512f610fa02dc05b016603041aa89b92525016e36486cf0d3e3ffa024c41b0cf21b7c37184f1081613dc828850f0bfa01e421f8d4d156603940f040418836108433c8d0d009a190432385eb0bf2382402086e309e213cc03c812506b624ac6a589cb04b1010609c86410c8e17e4704841b0cf2343402680030082228c51495cf125604a43a440418272190432385eb0bf238240cf9669083619e46868421014610640268003033a049468e86e52a3214340d0892b2322009c7b1809b050e4f6c82086850082018c18a805b0e1e175c0248cc70715026e0cf96690bf2) (q (ReplayFast.packedGroup 6 0x2040b5886f061e237c1e980b30156166c4c38d730bb246f2055c0ab003d02ce482874f029626ac207949a8157000c12684bb08de41f487a86730d42526c33588d9134d0206001808102d621bc18780c50b6a50ec055801f20fa2364a4d40ab930e03d204fc1b32df9020604080b3013e0f3437980bd079624fc38785bb050a02aa05ec12d0c5e014c00180bd00a2002c06ac717070a005c26c806917a21b544fd8a350f8a293205ec0530c5e04b40018193249e212405e94b281a7000c096805c8103034c059809f0de6020479684970c91034e028804c810348a43799033010102f63f586f32cd64c1c4a796fc8167014c3798c0f292202cc02886f3000603f47ee40b38c66027c1e680530006018c057d5970e2e1c54b7e94b306da12040a04073a922000c3688072813f19cca48812d0cfe007c2fb86330cf2118c7ee40938de6002c040c1210c91014e70485991c1a014c279811680bb0a64001805d249d01e6976823f233a16c42fe406f802e1c7c04f406d8dda1c8a027c0a300a227e437b811b003e2124117806e807b028c02b80e50022003c9768681055e3934078870f0e1643644f09635033e00a41da83df13e2013ca02803d01de03ac57282d72a4a08bc5118cd1052a024c215826e807b003c8d94029817a0394008800f25da01441578019005200b405980c111220ee4069843b208201e401e84df106202bc4b9403d9122020403d802900fe01f420d806d197600f203cc891018202cc040807b00fa15c420d851709be3f640bd82610b923f8201ecf771fe637447c88eaf20063ba47fb8e2501aa00f4172821703b203dc43c405780a2004472681b900a2028c03c86f701ca004400792ed069654e40cf82570dbe1774000870f05aa10dc0f489c900ad01e602886f70022028c00792ed0d0202f40cf825706321c3c258804f01b201e436f84fd09f626f42fe40d98146004405e95792ac2003c97686812b4e0c9408287a7248d02f60088e4c810f021c30186011ed1004600780a30d02059c00882d72442003c34089db0d9d0046051800f0762059c00880bd2af60b4205ec00f29dd00462f980bd0dca003c34086cf218e0fac7d0801100a20ec46b784b30d920b3412080bd25da0abc27a84ff020244dc5e285c10d32072c12a81490dee047c06c4011801e1a04364870900a20ec43678d6f059a028c0b3807d112202a400840bd801e1b8c07c870507d653bc25980ff017a3e6a07fc0f907d6003ca77870524620ec405180ff0dc60c7c758963d080d03fe00792ed0dc21a040288d6f218e17f419288d901fe058a08fc2c317ba255c655803d0e3e07e207cc0a315d6003c25391b281cb014449c40d9927215c4607819f00020f047ee40a39c961a0400786c90d3203940bc400f8bf2003a037d0b7014501b620d8c0e8057092c569400f8056003c11e802b08361a0400783a32e62191c02889390c82392c39580f900de0fbc6079416801f01b406c8647005603e420d806d001e303c0288003127219041f794b881b3191c01580f90836003c6078051000624e48178641012a34d40e380c904b2505a007c0f90056190434083eb028e036416c8095001d03e6015864701f20fac03780d8801f1b14007406d8056191c09f806d01f3106c2b8406d805603e409f8003205e191c32086810836303c03687050d06047c69a8eb10bd644fc9ed94d50dca1634ad492510516482c274892106be288c1da811b10921eac3f5850714023ce450c411f8056191c09f841b181e01440018939044d03e63618bd703ad01b6015813f08360f745ad848504121d82015c6470c82014403680f900560ec4b8587450ae25014293810b121601147a5410b9a6a37c2015c0f900da000c3208647003e067c317805100560f743868e4b280a5784342811f0dda042c15e8c2f002a3264215830d0bae0bd4897828b09d20b44a8c8d350c49042e32380511216191c00f80f9023e014408584c70ac9047e0289582821700ac036870d0d86190407c9405008a191c00f819f08563f1a015c10b00a2191c03683d7023e00ac485411fa45225bc3498af32a1e1c2a015c06d07ae03e4320810b083210dc022811f0056545428b85130a4e535c094402b8c82191c00f819f055e03e4511809308561c140858419086e01b4028802b026601f4093413388422b9c9a6412780f60ee4651402b8c82191c00f819f055e03e45118093085617ac03683df07ae042c20c8437008a0144015802f063a2b9c0c594fb0a4e049c094d4d51e95049e90582c919460884af295ca823f1a04910831705a61444900410b80da0f5c32093bd28e603e43238571181e011408589e129aa505a085c693050e32da07cc0f100db1a0432080f90c8e007c0cf8b272e6201b429440f9ac0e523412c40e38ac6157462e4051ac7601443a28bcb2be2000c1d483cb024e59c408f836680a3486c052868100a200dc3a480e3295a48dc9b49409023e25bc349835113e9038e90d80510e9200dc8b483a90d02169484c91cf012a0cf483580f880a3486c07c83cb00a2029400180e280a31a0408594d122d222cc05283610c3e0ea40cf81290d2e1b2c767868523da01442fc97310a2a0882094c10b22d21a04686861f024a04a409c813321ad04e6abd9180821704e48b485a5091e45a42d28b37024a486c34086cb0d3a) (ReplayFast.packedGroup 6 0x31400f8b1a81ab45c414b40c5818a45c40ad40c58e360312069c8b322e2186462d40c59166216c01c8003026e29545b3801718de0c2c08a821f0fe61e7c013832c817b45c463840b385da559a057c0ef208902ae07792748107110401c4079868e14b2027c15f02c234d46ee4039809e45c40a08039255221ca01cc04f0bfe45c40a0871b000604dc03c8039168d01e602780ab22e2050438d8003026e1bf41e185ff00f2556472892a51c520f3c6da8015152e28d41818233167a5164615879b0bb61aa43b18ef71bea0b04a7f815702a6020c6ee40ab809e45c44d8408f8bfe065c23f407980f21c0c3809221136101e634080790abe1c0c380804f011e4884339814116922a642e192a91861023e03c827f0ce62c7a03cc04f011e01e413f87011c1a194c35883c3167a586203cc04f00f2023e8b8814080f3157c13f87030e0249ac33f80792ab22cbc56a8a7d1716285c04286f480f31c0c380926b0c9606ac0d3404f809e02ac4bb800b009e01e404740ab809e02bc4bb407980e604ea027c983015601e448583c5243a02ac03c890b009e4b8a03cc0ab12fe01e4485804d0156013c1cf83cb00ee06b203cc679001e4bb403c805707e245d2058c07300ad02ae0558a9d015f014448540ab855e002c0258aff141a2e54157804f184e2d3448594d100e600340cf8c39182e175c3778abf09da285451d89871dc5013e1f6804f0b3a5684485404f809e5564485404f81562d341858a3b185e135c0278a9d172a242c039800d1872305c26981e7146502ae005804f87da036c193804f00e600f2027c97f0b3619f400780b103a6061c174402981561bcc00f809f25fe023c3798003001603c41ee800f0022013c014870f07be0ba2055c6f3003e01cc97f409f803e1bcc97f809f00e6023a050c67d07624904833409f813e1bcc00f92ff0e2e046c42490b7008a000c72594ad17fe084a04fc01f0de6002c97f4093a1aa405462b408f803e1bda044c00300c618bc2678afe810f2dec63f8e47283d0206344896880e7013400780c680bb1bf40b092a90dfa055c02e83cf254a04f46fa405da552039c37d40599bf21bea004cf0700120ac46d4401389124a94474870d0e164e5c1e583f3036a004a029c19f095e13743248087011100860019374803f007c01083a900a608bc085405380ba5244029807300b2008402880030532037c927405d8042014446640538042014439480532452007c01083a9054a03b41fe4053803e00841d4810b003e01cc0108e0d0472278469a9524808317b42c6401f804238341d486810082035c00f404180420ea402083fc8027000c0094041804208e41d486810f8e01041e983d100e6383402981bb041e241ca92896707ca2782029d49100e60084117805900a2014c001805c80a70104010823907521a043e383d300e60164001854f0102176c14e805309ea1b94af696c70649014e2ed80211c1a014c2d28211017902062a78021048208e41d486810f8e0f4c1e8807300b204b4a3d82d71dce10cc2de895480e701cc1e5805325264972039c3cb004248742044059879e0106b1d8021800601040498021079e4a9433f861a8043024c04f80410042016403980632af21b0c04040738082261c20d80a080b3000c020809f004252444c380ab08360164057867f00c60204384818080b3000c020898700b2027c02980210156106c20f8dd90422023c2a7807321f23c240e4408f8006023c0208987083619fc38585ad00021c5ca48800301d2005c36a94f529a202ba055c0410126261c00194912af2106c05740a180065244057409380b204b404f8041130e000ca4880ab0836028406a809315c502862ec80a10082261c02c841b013e000ca48812d01a9028602c805300160282055c041083608bc04f80592922014c05580d301b217b403140ab813e0164020898700a6055405280a19aae338204fc0590082261c029839f07964b6c4bd85390e1901663798003021a013402c804502364a9442486a91eca42dc11791ff01662aca02cc04d021a01044c380530de6000c02c839f07964b6c386853913ce19fc324964880b30164086804d17c10166026810d1fce000c0268cc500b21c3c1da80c5000604340268d25045e5bf4001804d0e2a027c5d4879f0f2e214492796d700d65bfa02cc0410142014c062849b0006176c086804d1a4a19fc10e887120ae13a498c8455045e1bcc2d3853d0e12068c02c81190c92120c05540c58836010202cc72f00b10286020841b0bb6014c06c85db008219fc050931909fa2502050c5db0006458c3724073adee0282020c99300a603140208073014a009c38b9491003e08bc00180e9002a005c0ee879d0fe20394240964114a9039600180e902322afc51a40738082031400f822f01d6118c072404180a6031400f941300064324b1b822f008203ac07a829900e503d600191610c6204b42789057206103ae029801f018a504c00190c92c6e08bc022845f00e50366001916101b10396667807281b3126c0919426818b007c06281ab021a176c33986f30c160f2c9af805300060a44324838c818b007c1e5870d25b656bc1cf80530a72279c4bd9071064619cc73d90310b49027e379809e817b0a9436b8461066502ce1848715062502ae002844681031c3484c901e80a71bcc02980810ae2)))) (q (q (ReplayFast.packedGroup 6 0x18c007803d26be007ca6885c100ca1b8c18488d3001a216c0078003009a00f4a68817d01c602a401c805f00020614015855d00864cea032c03d00361c348c393f7001e000c1ce86e51c860a9c298853f09fa007409a816880c7007c026803d0036003c00894d100fa040c41681eb031a57bc01780310646578482993f70e1a234c37282a713be45c407185ed01a201440548f1d1e3237ec0328eff1c6a116466f404d807a556400d403d8016003e00780118df6031c031801f009a006c02280030016004438783b5007a01a40aa403d809a006c063800b0006004438783df07ba19e434d82e9014200f2034d21117ae3a64262815c80c719e4026801b2ca2000c43286cf22e2002c0088745007a1c3c26d859b01960cfa026c0a300c5006e8b894d1023a000c058804d000653440be801b0056009c000401b8036014202bc70b0e1e1a14a37401ba9a205f400d80a4805316d400f401b804e53440be85d7003619ec0148153017e167c17d81250d0a0742014d4d102fa1bbc998879b0f2a20843d0806300d618bc04d401ba9a205f4001801b026e04ec23f94d10239006ea6886792e1e03c4001807300ae018c93294d102fa006c015817b0bf23bb200dc00300e6015c031803929a2003402f80f10c5e05f402885d700520a6c08580692832046c00d86ef1af65554033830105f202041db4029a9a2000c0398057001a017c01c8051279200a400f405f82fa04840918113049650140bc8571181e3daa014c00300e6015c006965113e2018c01c84c701e219e4a68817d0aba00a449c804924ee05142b886c300bd00a6001807300ae03c433c83cd004e00a495740f1800601cc02b8039001a014433c94d1277a095c071802701e208cc080811b288e048418693c90c26007c1e6802881e3000ca68817d00e6015c00693bd04ae00e4932805101d200ac0bd8af52656131c79e8f3b279215c491880f5003d038e001807300ae53440be8939000200ac11980a588fe029206fc42b0071035e81781950aca000c97f94df01ae4adc00f84ed00e6014407180df0292015c07883dd07be082405040e3a5fe537c95b819501ae007c2b280e300a10676263803883071eac85b90fd14563ce2044c183003d00a60148088832f00a4abb40df8052037a06bc02901ad00ae014802a803700a400d40ad805202b2089c029022500f6014803c832700a4a2440538052014a02ac02900a9062601481f0816b00a405a418780520a220c2c02909410606014844882ff00a43a0417d8052067a0bdc02928a905e601493cc82eb00a4a5f416d80524af20b5c029095d059e014861682bb00a4511415b80520f9a0abc0291315055601488e282a700a4487414b805222120a4c02913b1051e01489f2828700a44f641418052259209fc029190104f60148c7a827700a45a9413980522a8209bc029160504ce0148c52825b00a4626412980522982093c02914d504960148b40824700a45ae412180522a9a08fc0291585046e0148aba823300a445641178052326a085c02916e504160148b98820300a454140d980522ef205fc029166902960148a78810f00a45be405180524b2c60180512ab22eea028c1b70052021c0528b7b19324b2c6018003163e02fc02894d1001a067c01c8c6b1c8e1bbc2ae835924b2092c00f8635076a237a043c0292596300c043810101b23282043c029014a000c58f80bf193231ac1ac8086814b00a49658c03014a06da05fd2fd005202fc106937f13d606dc33e931103c6049468980a101ff435c8fa40bf836e00a41d580bf18d62b0407f8c9900062c7c9bf8bbb28b21e743f892210b3a4ac4425801e817f00a408080bf194104060148dcc81ff00a4001835881f313cc00f40f781ee2af41838a8a81ef0bfc1818bfc81db583400f40eb879a007a070c63d00710226b2889f101ea03b404480eb01c103d6a68800b02960c3cb15922e81130034a68819f01da03ac5818b0f01122c52075c00d01d64994a68800b022a13949e68571181e3e32076c00d29a2067c0058337149629a45028a530aa2175c185922681d72a546c39455022a10bc72340e5849a47e2071d3c90071037e861870f0e1a067c2d386852bbd036e08a911681af288c33e925a8043205401040d58e3a0316062917117d21c6c5f140c5ab322faa059c59b003d027e37290571ece3d3419288d92d8d008e33985ad0165007e0628027003e027c06a8b670e36008a00fc09f003e0eac06a91712552065c000824b19061c6c64440d5818a36d400f40c5818a027c5f691710da5031604f820522e2027e00f809f018a22646478051213503169a0801f018a034e03981aa818b0314a68819e818b2eb464389c3003e426c08c95a30006002c03980e318ba2c6c5b58c8d061a1bbc2eb9205170631ca05ec4c90071008e8b88b68803f008c8b8801f017a2fb438b8bf0817b1c7c38c8c86804702f4011815b191d008e38e801f004502f6a07801f817a007c06b40bd800602f406a80e8817b0314022955901b6037c42d80d3017a039493f811522e2295a072d1711755037e8b88c8481b700e442d80c52ab20114069871b14aa0054637811511ae533a06bc899191e0294062c0d7018a226438a80d781ae031400f8c8f018a321c5b5830b14b2000c06c8c5d0232038c0c296e481b3014400640d78006) (q (ReplayFast.packedGroup 6 0xc340068021001615e438d815b02aa051c01a805100861e6c3ca88250f52524c1da870d2a6a1c3c9b48121005100d60058124804700840058100800f008400580230202008c006800b000e0eac2d08d0d1b6a08340958611038a070c01c80f90112281c90e83d102ee256c90480bb22b617ec20c86730bde17d401a8075045a189c35780528073001c0068d0d0042002c2d0812b075608340e1816f2226201c3ec816b0ce601ac2bc4007804200dc005800f061a01cc00385790e36056c0aa93d7024a0142003c00f00e600341d484ef004216a401b830d001605ac069871b02b6050c83d817311aa593c402880b1012200c04387990ff21ecc40b86f10dba0ef41dd807913c6174c2958219022207d4024803901ea001a039c00d00e6383400580770af2056c042815480ef23e4010871b0016000c05a813680d71ae402840218016045c096800d00ee38343408037000603a418683a900d6014415180210046256c039813d0252115c2778173261215f4145880505a61e64a3e402180ee00341d4803706fa593c340802080ef01ac0288037000603a4031811a80d7000c151800d00d619dc01b837d00ee1a84a9d969700220d44925407780d60ea4b27817d000603a4268810a80d7003420a81490236176c339810d02fa01ac0758077083203e4210912b011501de08d812d025202140cb805480d7003420a811b006e01dc09e802302260a040948db500d501de0068415021a05f408d812d006e13bc03b81291b6a022e2e1810a80ef046c04b878b014d015600185db11f2302a01bc10300160332012c0b31969008e86080230836002c26e816b004a15acae7870100e6108420c8037252e17f40568051018e2abc7fa90fb08ae055a01bc037011601dc01184212b9e01cc382870121520094860841b001605ac26e814509e223e46e7809f04fe4584b24824500aa4edc0ae817d016e06240cd8eac813f059c7da408ba18213c444880370116038c0be97192e5a5472045c8910be61064210856b028a13c404f4077804643042b580250836002c0b584dd1c4201dc70f80f11c36022c70282691c1d02b601195cf0e0215ac01285fd155e59d203bccc11c3e035c71040258046573c2fc80252182106c0058578804b01dc01290c10096002c20d80ad0a7603cc01b811e81e705ac26e80850466363a056d0c1028a00dc0354077a18216840ad40258b42106c01b88f8804700dc01185fb0be617e409896491c85008e005841b21824bfc011856b258a390c01190c10ad644cc01284f1083252d4097827f215200dc01494c911f204345ac80510a1a01dc082819308ae0554b6180cc804742a407980fb028a04bc20c80ad245200d40118afa815b03cc097841b01f61464860805101fa177c87d807d015903f60798419025e03f403e8f4d1c8503f686080510a3203cc097841b01f613c49b680ad883243040a284f12d9e368c03f815302ae052c056845701fa046434083eb05a503f6083889100f602146e48db90bea0da473d814081e7106c85480f3025e0544b8c8335028a05c407d870321f617f432083eb029e43048a6953d1fae03f40b5813703263a7c0cc8ed482a343040a280f30e0605c407d90fb02ca17f2079c519244213c4210814502e203ec20c803501e61a0463640f389e203cc2de8433138903ce20d8fd7215254f40a8814f01e643040a28171233e00320b2c00b0c910576017832120e2087476f950c82b7002c0c94145916605120aac00b02e90516005856b11364bfa09dd56900a10496092800c826f05ac26e8dba824b0494aac80d8824b047c11981170266010c3cd87630fb2004c086817d024a049c04282bf05160b7c22a819d08f9049602187950f420eac6da8087009a0ed41fc408d828e040c06c80030a760c34145800d054a023402882f10d16015c09c812481270ec43408117205e036429d830d026601440a38e0d1a1a5024040930109da115c6da820d010e10b409b817d299204e42d3868b012604fc66988050fda41d209cc70b0d56376209bc5ff0bae1bbc12580c321de172c2e38eba824b175c0be4123821e1c1438090d5109611542a788e907365704b98816482431a1435686d702fa3ec40284105827204cc09b80630209041e67581548207556400641018e3604fa00fc0710052007a01cc425007103d6214803881e3110c01c40e38c7200e206ec4cd0071035e227803881a7155c01c40d18ae61692065c5730a05031e2b98472817f15cc0c740b78ae6064200fc591003d02c62c9801e815b165400f40a98b2e007a052c467003d028e2c3801e814316e400f409b8afe007a040c59d003d01ce2cc801e80e313e400f406b8d62061a034c00b1be5019e377806a80cb009c0334063804e2cf202fc00b08610136013834e8047008c5174049804e08d2021c02728b100f601384ca8057009c28d401b863e041a008ca2720b1003e0058180801b4bfc005c00d0016003c069400ba2e2013400680d70016006a006d1710072009c01e801b0022013400794d1000605f4039800d00e24fdcb288259009202b4a028571181e534a008d1710056013401e801b001e0044a688003001a17ac2fc965b01ba163407180011bf6061438f815a80571c3caf08063007a006c001870d230e00ac05b95c103ca010c2c6913f02c5010e007800c8057) (ReplayFast.packedGroup 6 0x82c1d6801702be058401181151bde07dc01f941f0079005e22580158006095c00a801c800b0034005804b002200140af80170056010412182588083000c65280411079005e0138011001a153c00180dd01d2005c9578cbb045e00bc30a90ca800b009c070804b00220034021854f00060074002800100560374074801729ea501470996f92d55012e008810f01c2009c001801d0002001401580dd01d2005c08a94f4800b009c005805302c600ec002401d84b2095c05c804b003a4a8a01dc0ab015e1c2a010c021153e1c7c01d4059806600bc065809b01461262018c0b30061015e51e819d01ba28fa02ac05501d1003e00780f680ab003c9294053801e364a028c00f0961013600781bc8097003c8214049801e0ee2003d5bd000d010e2b68006807f003c062403d801e2cfa01dc00f150900e60078a7a8057003c00580990056138c003402b9f2e001c007802b255245c478f827504ba09cc01c8fd9000234b407b8ce701be3f1a01cc00725523c7c12e8273000234b490594d48057003c003802b001a15b48b88d228057001c006856d001e0352014c56f000d0096007806e8047284423f8a64802b00740178134801f001c011802b001e1bec0058025004e0054552885b002250146338028806f17ac2c64015800e00ac01280150df618bcaac800b0dfa153c08a8cd7006e1b6436d8309061a2ea428492a515661fbc342824700b220843068bb6806f001c01280150dfa153cb724023806e001a00ac027000e1bec0058993004a005428e802b2552501453280df004627f4014c2330bf23c6a011c0070056002c4c98025255229941d48e51011e284200ac0150016264c011802880571c6c00a40298e36294200ac007132600e400a885b1499005600389930072009401392a914b600a4339851d1f9e037c00a8f1b046600ac4fd8001075239440614015800e264c0079559002a009c01c8025002e4aa452d80df0dda13ac01485db0ce60c3437e854f045e086c19580010f2a53d43fa94ab1c5100e6003800f002e009437e854f004e5564ae680148053001c0148037875201741fe4029800e003caac8015004a264c00b800b0dfa153c954803713f62ae455b8ab5022a009c2eb803d24b2533c53a87951c5201b40148aa8806f001c4c9800b001e556400a80252552499418680170dfa153c01b8a5d192e324408a85c3004e08cc5b7925928ca38a40148c76806f003caac8015004a264c00b800b04fe0a340318a5f022a009c1198e0b2c5a3bfa01acd35286500960088025000e003c13f91710ca62c32012c025000e008c37e827f01d2002c2a780dd2b162c9437680df006a38a42d39084806b002c0138034804b008c13f80e9280a002c38d8b13164a037c0138fc7004a38a401ac11d04160002012c00b004e3e4c05790451f0a34a405c8de504ce0964000402390b6001a010c19d017a2ae200fc6fb000d004e12c8257019200bc0a64011a552001a007c8b3000d003637e8007801a106c003400d801e00343588011019a003435881da8023004c00883270545004600f801306fa00dc193800d0d62001c0c9819700c22afc3ca879d01661ea43f88011027a13ac6078508803f4c1400640138e360036005800d2ab200dc09380d9022e001c980800d009614ec00983a9004a05cc527953f21fd004e06c804b0a760c3401b817f024e045c0039301023e004c028828d0042470409f801f02e6293cab4401f816600a400f807100ae1c3cb5685d50dc9008600980512602001c06c8037024e012c08f853b061a1fa43f987a90fea00d43cf94930166533c1da8011008a1c3c09f8cd3010e169c27580788027001c98080d9006e049c025800d02fe047c29d85db021a16340be80210fd200d4009813f19a650140114021809600dc0bf812701b2045c0039301028e00348e0813f002600841528173214208442e78dd4806f001c4c3800c806b1ea42768173012e04ea018c0a50931008e2b880df1c3900868a680b7017e00c427e810903d216fc2a686e50e2617c491740118052004400f4013805203b2003c0210e36001a008cb810e1d001e011851d000e003401b837d0016000c0088013006a4494049808113c2535c0178033019500d600680130042001c01b8003001614ec9808023006a083493f810f0022014408f828d00ca00ec0b788f0806b000c00580b48027008c0058007260200dc001853b00260082008c0230016001c9808021000614ec01b8011002705b405a927e8023000c00580b5001a004c00883b50fa10046011800b000e4c04001853b001a0eac01080372c9e021c28e8035007e02042d4801102fa004c93f8677009a1e8c85b87eb1006060c87e8091045e048a011c00d00460ea401c801307f900e60058039000602d401180370006002c01c837d0d02003470683a92c9e021c02180b90176221c1da804901fe024a024c00b000e00e4980813f000614ec01b837d024e034406d8071005205bc07280a88087008c00680370006002c01c853b000e4c04706813f028e010c09380d1299e00a43ca870f02721e841da806702f9010e0058039027e008c006803706fa000c046809280731c6c01040238016008c0c080210e3600e40ca8007001604cc0b6811f010a010c02a80508087002c0998039023e021401b828d007700ec0214039806e))) (q (ReplayFast.packedGroup 4 0x59a400080451a52346400780df0099000e00f800d0002001c5738011002a5aec9de85eb0086093c905800b000600ac2418faf00d20d7400c8ee502c6043c02a800d003e00040038ae700220054b5d93bd0bd6482c01584831f5e12442fc82d1008a0024127806907ae006c30c800d000201142a78613061a1c7401c401b801600040228ab915562a9493f8a8080331c2c25a805e802b007c2fc883d0016006426e802b001a007c000800715ce4ef400a80110bd6005c022913f02b2057c0b0804706ca02748468035009e015a00cc001001a007c00385f91d620d8c0ac883c802b0004460801f0bf2001c0058045001a112c00281591a6a00ac1b1801500123ac4a6a8020800f001c03d807f00fa007c0058001008a000cadb841b0bf2168ca928037001201246ee8860800f03040168019001a108c0089229000e017a00bc02f0002515ca39801a802b000493783631aca0d92009c08300b63c6a000c00d0086005422580110026000200ac00102b20032002c00b00750006008800101ce007a000c00d000a010c0af8161001634d40df913f017203bc12c802b004e000400a935d25020144381921f21021c3a00ac015002e03743488c46802f313c1258b50802b067405e83ac800b00340148011001600140128003001a010c01380150002) (q (ReplayFast.packedGroup 2 0x42fc9de8003000a34d402180cb001d000e006801f0002001c5738011002a5aec9de824f217e0c7401985eb002e17d4021863b019602cc00184c3001240bc007963f0316002a007c0b30062126402c939700bd002e059848b012a02c405080ce8013000c008801f2cd217e400080450026002c00680430022) (ReplayFast.packedGroup 0 0x7c000800d000e00442f585f515ce005c00a96bb0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35855 : (runProg 6 (evenMask 217) (s35855,get4 s35855 0) p35855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h88 h92 h98 h100 h112 h114 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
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
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7848,(R u1 Z3 1)⟩,⟨(R Z783 u12 12),Z4942,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),Z5647,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z7100,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4114,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z989 20),Z5232,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z5814,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7333 u92 92),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4343 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1194 20),(R Z5366 u112 112),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2128 121),(R Z6808 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z7505,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z631,(R Z4528 u112 112),Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),Z5512,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2323,Z6937,Z2323,Z2323⟩,⟨Z3517,(R Z7641 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z4979 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 (R u98 Z1758 98) 114),(R Z5678 u100 100),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2652,Z7165,Z2652,Z2652⟩⟩,⟨⟨Z297,(R Z4228 u112 112),Z297,Z297⟩,⟨Z1060,Z5266,Z1060,Z1060⟩,⟨(R u7 Z1986 7),Z5869,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2862 127),(R Z7358 u92 92),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z472,Z4392,Z472,Z472⟩,⟨(R u121 Z1279 121),(R Z5400 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,(R Z6835 u88 88),Z2193,Z2193⟩,⟨Z3319,(R Z7527 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4584,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5549,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2393 126),Z6976,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z7699 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z909 114),Z5010,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1825,Z5723,Z1825,Z1825⟩,⟨(R u114 Z2693 114),(R Z7227 u88 88),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u71 Z326 71),Z4271,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5308,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2901 u54 54),(R (R Z7434 u88 88) u92 92),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u76 Z522 76),Z4430,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5441,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2230,Z6878,Z2230,Z2230⟩,⟨Z3378,Z7576,Z3378,Z3378⟩⟩,⟨⟨Z700,Z4643,Z700,Z700⟩,⟨(R Z1577 u63 63),(R Z5589 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2449 u112 112),(R Z6999 u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3644,(R Z7735 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z973 20),(R Z5040 u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1900,(R Z5770 u112 112),Z1900,Z1900⟩,⟨Z2758,Z7288,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),Z4307,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5341,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u100 100),(R Z6782 u88 88),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2962 121),Z7470,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4462,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1390 u92 92) u123 123),Z5476,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2256,Z6914,Z2256,Z2256⟩,⟨Z3443,(R Z7596 u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),Z4702,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,Z5615,Z1600,Z1600⟩,⟨(R u121 Z2544 121),Z7061,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3691,(R Z7766 u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),Z4956,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5655 u100 100),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2632,(R Z7107 u88 88),Z2632,Z2632⟩⟩,⟨⟨Z269,Z4192,Z269,Z269⟩,⟨(R u20 Z996 20),(R Z5240 u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u98 Z1955 98),Z5829,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2837,Z7338,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z430 65),Z4360,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5377,Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),Z6813,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 Z3257 127),Z7510,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z644,Z4547,Z644,Z644⟩,⟨Z1476,Z5519,Z1476,Z1476⟩,⟨Z2334,(R Z6949 u92 92),Z2334,Z2334⟩,⟨Z3524,(R Z7649 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4986,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,(R (R Z5688 u100 100) u112 112),Z1770,Z1770⟩,⟨(R Z2661 u123 123),Z7176,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z308 7),Z4246,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1073,(R Z5278 u112 112),Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z6717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2866 127),Z7384,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z478 76),Z4404,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1302,Z5412,Z1302,Z1302⟩,⟨Z2209,(R Z6841 u92 92),Z2209,Z2209⟩,⟨Z3335,Z7548,Z3335,Z3335⟩⟩,⟨⟨Z681,(R Z4595 u112 112),Z681,Z681⟩,⟨(R u126 Z1541 126),(R Z5559 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,(R (R Z6982 u88 88) u92 92),Z2402,Z2402⟩,⟨Z3589,(R Z7716 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z924 20),Z5017,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1835,(R Z5734 u112 112),Z1835,Z1835⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7242 u88 88),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z330 71),Z4279,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1110,Z5317,Z1110,Z1110⟩,⟨Z2042,Z6751,Z2042,Z2042⟩,⟨(R (R Z2926 u88 88) u128 128),(R Z7440 u88 88),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨Z531,Z4435,Z531,Z531⟩,⟨Z1349,(R Z5450 u100 100),Z1349,Z1349⟩,⟨(R Z2239 u123 123),Z6888,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3385,(R Z7583 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z704,(R Z4656 u112 112),Z704,Z704⟩,⟨Z1582,(R Z5595 u100 100),Z1582,Z1582⟩,⟨Z2463,Z7025,Z2463,Z2463⟩,⟨Z3653,(R Z7750 u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4064,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z977 20),Z5052,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1911,Z5781,Z1911,Z1911⟩,⟨(R Z2767 u125 125),(R Z7297 u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4316,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5345 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7484,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4478 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1395,Z5485,Z1395,Z1395⟩,⟨Z2271,Z6920,Z2271,Z2271⟩,⟨Z3451,Z7613,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z745 71),Z4714,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z5622,Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z7068,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,Z7819,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z801 76),Z4963,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1703 65),(R (R Z5665 u100 100) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2638,(R Z7126 u88 88),Z2638,Z2638⟩⟩,⟨⟨Z287,Z4204,Z287,Z287⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨(R u98 Z1963 98),(R Z5843 u112 112),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2852,(R (R Z7343 u88 88) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z446,Z4371,Z446,Z446⟩,⟨(R u57 Z1248 57),(R Z5383 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u98 Z2167 98),Z6817,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7517 u88 88),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z650,Z4559,Z650,Z650⟩,⟨Z1487,(R (R Z5525 u100 100) u112 112),Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z6955,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3533,Z7683,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z866 20),(R Z4992 u100 100),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1805,(R Z5698 u100 100),Z1805,Z1805⟩,⟨Z2672,Z7203,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z317 7),Z4255,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5289,Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z6721 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,(R Z7400 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z482 76),Z4414,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5424 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2216,(R Z6846 u92 92),Z2216,Z2216⟩,⟨Z3351,Z7562,Z3351,Z3351⟩⟩,⟨⟨Z685,Z4614,Z685,Z685⟩,⟨(R u126 Z1546 126),(R Z5568 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2426 u63 63),(R Z6988 u88 88),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3595,(R Z7722 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3864,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z958,Z5026,Z958,Z958⟩,⟨(R Z1839 u34 34),Z5745,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7250 u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4288 u112 112),Z334,Z334⟩,⟨(R Z1123 u88 88),Z5324,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2052,Z6759,Z2052,Z2052⟩,⟨(R u57 Z2939 57),(R Z7446 u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4442 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1364,Z5461,Z1364,Z1364⟩,⟨Z2243,Z6892,Z2243,Z2243⟩,⟨Z3413,(R Z7587 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),(R Z4663 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1588 127),Z5605,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u64 Z2474 64),Z7032,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3670,(R Z7754 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,(R Z4074 u100 100),Z194,Z194⟩,⟨(R u20 Z981 20),Z5205,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1921,Z5793,Z1921,Z1921⟩,⟨(R u126 Z2800 126),Z7314,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4322 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5350,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6799,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),(R Z7491 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z603,(R (R Z4487 u100 100) u112 112),Z603,Z603⟩,⟨Z1401,(R Z5491 u112 112),Z1401,Z1401⟩,⟨(R (R Z2289 u100 100) u112 112),Z6926,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3456,Z7623,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),Z4723,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u64 Z1625 64),Z5630,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u114 Z2593 114),Z7073,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3713,Z7827,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),Z4969,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R (R Z5673 u100 100) u112 112),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2645,(R Z7135 u92 92),Z2645,Z2645⟩⟩,⟨⟨Z293,Z4216,Z293,Z293⟩,⟨Z1053,(R Z5254 u100 100),Z1053,Z1053⟩,⟨Z1974,(R Z5848 u112 112),Z1974,Z1974⟩,⟨(R u127 Z2856 127),(R Z7353 u92 92),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4379,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1271 121),Z5394,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u98 Z2180 98),(R (R Z6829 u88 88) u92 92),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7522 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z654,Z4578,Z654,Z654⟩,⟨(R Z1497 u125 125),Z5540,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2380 126),Z6965,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,(R (R Z7693 u88 88) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z897 114),(R Z4999 u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1816 u100 100),(R Z5703 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u20 Z2676 20),(R Z7217 u92 92),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4263,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1097 u30 30),(R Z5295 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),Z6735,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z2887 64),Z7417,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z512,(R Z4422 u100 100),Z512,Z512⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5436 u112 112),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2222,Z6865,Z2222,Z2222⟩,⟨Z3372,Z7572,Z3372,Z3372⟩⟩,⟨⟨Z692,(R Z4624 u112 112),Z692,Z692⟩,⟨Z1558,Z5579,Z1558,Z1558⟩,⟨(R u127 Z2441 127),(R Z6995 u92 92),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3610,(R Z7728 u88 88),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z5034,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨Z2748,(R Z7255 u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z338 7),Z4299,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1127,Z5335,Z1127,Z1127⟩,⟨Z2059,(R Z6769 u92 92),Z2059,Z2059⟩,⟨(R u57 Z2946 57),(R Z7450 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4456,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1379,Z5468,Z1379,Z1379⟩,⟨Z2248,Z6901,Z2248,Z2248⟩,⟨Z3427,(R Z7592 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),(R Z4668 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1594 127),(R Z5610 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7055,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3675,(R Z7761 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4096 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z985 20),Z5220,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1928,(R Z5799 u112 112),Z1928,Z1928⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7328,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4332,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1183 20),(R (R Z5356 u100 100) u112 112),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2121 121),Z6804,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3095 u58 58),Z7496,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z621,(R Z4503 u100 100),Z621,Z621⟩,⟨(R u20 Z1409 20),Z5503,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6932,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,(R (R Z7633 u88 88) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R Z779 u12 12),Z4927,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5636 u112 112),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u114 (R u98 Z2602 98) 114),(R Z7084 u88 88),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩,⟨Z3719,Z7843,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7849,(R u1 Z4 1)⟩,⟨(R Z784 u12 12),(R Z4945 u112 112),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5648,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2620,Z7101,Z2620,Z2620⟩⟩,⟨⟨Z247,Z4115,Z247,Z247⟩,⟨(R u20 Z990 20),Z5233,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u98 Z1951 98),(R Z5818 u112 112),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u126 Z2818 126),Z7334,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4344 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1195 20),Z5371,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2131,Z6809,Z2131,Z2131⟩,⟨(R u126 Z3208 126),Z7506,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z632,Z4539,Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),Z5513,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,Z6939,Z2325,Z2325⟩,⟨Z3519,(R Z7643 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4981,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u98 Z1760 98) u100 100),(R (R Z5680 u100 100) u112 112),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2655,Z7167,Z2655,Z2655⟩⟩,⟨⟨Z298,Z4236,Z298,Z298⟩,⟨Z1067,(R Z5270 u112 112),Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,(R Z7359 u92 92),Z2863,Z2863⟩⟩,⟨⟨Z473,(R Z4393 u112 112),Z473,Z473⟩,⟨(R u121 Z1280 121),(R Z5401 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R Z6836 u88 88),Z2198,Z2198⟩,⟨Z3323,(R Z7529 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4591,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z5552 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),Z6978,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3574,(R Z7701 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 Z910 114),Z5012,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1826,Z5729,Z1826,Z1826⟩,⟨(R u114 Z2694 114),Z7235,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z327 71),Z4274,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1107,Z5310,Z1107,Z1107⟩,⟨Z2030,Z6746,Z2030,Z2030⟩,⟨Z2910,(R Z7437 u88 88),Z2910,Z2910⟩⟩,⟨⟨(R u76 Z523 76),Z4431,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1341,(R Z5444 u100 100),Z1341,Z1341⟩,⟨Z2233,Z6879,Z2233,Z2233⟩,⟨Z3380,(R (R Z7578 u88 88) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z701,Z4644,Z701,Z701⟩,⟨(R Z1579 u63 63),(R (R Z5591 u100 100) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2459,Z7016,Z2459,Z2459⟩,⟨Z3645,(R Z7737 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z974 20),Z5047,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1902,(R Z5771 u112 112),Z1902,Z1902⟩,⟨Z2761,Z7293,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4308,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5342,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u112 112),(R Z6783 u92 92),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2963 121),Z7472,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4463,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5478,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2259,Z6915,Z2259,Z2259⟩,⟨Z3446,Z7598,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R Z5618 u112 112),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z7063,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3692,(R Z7768 u92 92),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z795 76),(R Z4959 u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1698 65),(R (R Z5656 u100 100) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z7108 u92 92),Z2634,Z2634⟩⟩,⟨⟨Z270,Z4196,Z270,Z270⟩,⟨Z1023,Z5242,Z1023,Z1023⟩,⟨(R u98 Z1957 98),Z5830,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2838,Z7339,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5378,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6814,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7512 u88 88) u92 92),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z646,Z4548,Z646,Z646⟩,⟨Z1481,(R Z5521 u100 100),Z1481,Z1481⟩,⟨Z2336,Z6952,Z2336,Z2336⟩,⟨Z3527,(R Z7650 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4987,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R (R Z5689 u100 100) u112 112),Z1773,Z1773⟩,⟨(R Z2663 u123 123),Z7185,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z309 7),Z4247,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,Z5282,Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z6718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2868 127),Z7388,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4408,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5413,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2210,(R Z6842 u92 92),Z2210,Z2210⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩,⟨⟨Z682,(R Z4596 u112 112),Z682,Z682⟩,⟨(R u126 Z1542 126),Z5563,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2412,(R Z6985 u88 88),Z2412,Z2412⟩,⟨Z3591,(R Z7718 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z926 20),Z5019,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1836,(R Z5735 u112 112),Z1836,Z1836⟩,⟨Z2719,(R Z7243 u88 88),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),Z4283,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,Z5318,Z1112,Z1112⟩,⟨Z2044,(R Z6753 u88 88),Z2044,Z2044⟩,⟨(R (R Z2928 u88 88) u128 128),(R Z7442 u88 88),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨Z535,Z4438,Z535,Z535⟩,⟨Z1355,(R Z5451 u100 100),Z1355,Z1355⟩,⟨(R Z2240 u123 123),Z6889,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3386,(R Z7584 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z705,(R Z4659 u112 112),Z705,Z705⟩,⟨(R u127 Z1583 127),(R Z5596 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u64 Z2464 64),Z7026,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3656,(R Z7751 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4067,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z978 20),Z5054,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1914,Z5784,Z1914,Z1914⟩,⟨(R Z2769 u125 125),Z7298,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4318,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5347,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6794,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7486,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4483 u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u20 Z1396 20),Z5486,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u76 Z2272 76),(R Z6922 u92 92),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3452,Z7614,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z746 71),Z4716,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u64 Z1616 64),Z5623,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u114 (R u98 Z2589 98) 114),Z7069,(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩,⟨Z3708,Z7823,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z808 u112 112),Z4964,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1704 65),(R Z5668 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2639,(R Z7130 u92 92),Z2639,Z2639⟩⟩,⟨⟨Z288,(R Z4207 u100 100),Z288,Z288⟩,⟨Z1047,(R Z5248 u100 100),Z1047,Z1047⟩,⟨Z1965,(R Z5844 u112 112),Z1965,Z1965⟩,⟨(R u127 Z2853 127),(R Z7347 u88 88),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z457,Z4372,Z457,Z457⟩,⟨(R u121 Z1265 121),Z5387,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u98 Z2171 98),(R Z6818 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7518 u88 88),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z651,Z4560,Z651,Z651⟩,⟨Z1490,(R Z5529 u100 100),Z1490,Z1490⟩,⟨(R Z2345 u125 125),Z6957,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3534,(R (R Z7690 u88 88) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z875 20),(R Z4993 u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1813 u100 100),(R Z5699 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2673 20),(R Z7204 u88 88),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4256,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6729,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2884,(R Z7412 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z483,Z4415,Z483,Z483⟩,⟨Z1319,Z5428,Z1319,Z1319⟩,⟨Z2217,(R Z6847 u92 92),Z2217,Z2217⟩,⟨Z3353,Z7566,Z3353,Z3353⟩⟩,⟨⟨Z686,Z4615,Z686,Z686⟩,⟨Z1547,(R Z5569 u112 112),Z1547,Z1547⟩,⟨Z2438,(R Z6990 u88 88),Z2438,Z2438⟩,⟨Z3596,(R Z7723 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3866,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z964 u84 84),Z5027,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1844 u34 34),Z5750,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7251 u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4294,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u88 88),Z5325,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2053,Z6764,Z2053,Z2053⟩,⟨(R u57 Z2940 57),(R Z7447 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4443 u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1365,Z5462,Z1365,Z1365⟩,⟨Z2244,Z6894,Z2244,Z2244⟩,⟨Z3415,(R Z7588 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),(R Z4664 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1589 127),Z5606,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2476 u46 46),Z7037,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3671,(R Z7755 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4084,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z982 20),Z5206,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1922,Z5794,Z1922,Z1922⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7320,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R Z386 u88 88),Z4326,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u71 Z1172 71),(R Z5352 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6800,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7492,Z3071,Z3071⟩⟩,⟨⟨Z609,(R (R Z4488 u100 100) u112 112),Z609,Z609⟩,⟨(R u20 Z1403 20),(R Z5492 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2295,Z6927,Z2295,Z2295⟩,⟨Z3458,Z7625,Z3458,Z3458⟩⟩,⟨⟨Z758,Z4724,Z758,Z758⟩,⟨Z1635,(R Z5633 u112 112),Z1635,Z1635⟩,⟨(R u114 (R u98 Z2596 98) 114),Z7075,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩,⟨Z3715,Z7828,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4972 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z5675 u100 100),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2646,Z7153,Z2646,Z2646⟩⟩,⟨⟨Z294,Z4220,Z294,Z294⟩,⟨Z1054,(R Z5255 u100 100),Z1054,Z1054⟩,⟨Z1977,(R Z5850 u112 112),Z1977,Z1977⟩,⟨Z2858,(R Z7355 u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z467 76),Z4383,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),Z5395,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u122 122),(R Z6832 u88 88),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7524 u92 92),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z657,Z4579,Z657,Z657⟩,⟨(R Z1498 u125 125),Z5542,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2382 126),Z6968,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3568,(R (R Z7694 u88 88) u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z899 114),(R Z5000 u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1817,(R Z5705 u100 100),Z1817,Z1817⟩,⟨(R u20 Z2684 20),Z7220,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4264,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5296 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z6737 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z7418,Z2888,Z2888⟩⟩,⟨⟨(R Z514 u12 12),(R Z4423 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5438,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2224,Z6867,Z2224,Z2224⟩,⟨Z3373,Z7573,Z3373,Z3373⟩⟩,⟨⟨Z693,Z4639,Z693,Z693⟩,⟨Z1564,Z5582,Z1564,Z1564⟩,⟨(R u127 Z2443 127),(R Z6996 u92 92),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3613,(R Z7729 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3918,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z5037 u112 112),Z969,Z969⟩,⟨Z1893,Z5765,Z1893,Z1893⟩,⟨Z2749,Z7258,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z339 7),Z4302,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u88 88),Z5337,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2072,Z6773,Z2072,Z2072⟩,⟨(R u57 Z2947 57),(R Z7451 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4458,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1381,Z5470,Z1381,Z1381⟩,⟨Z2250,Z6903,Z2250,Z2250⟩,⟨Z3428,(R Z7593 u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),Z4696,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1595 127),Z5612,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7056,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3677,(R Z7763 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4106,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z986 20),Z5222,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5800 u112 112),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z7329,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4334,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1187 20),(R Z5358 u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2123 121),Z6805,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z7497,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z626,(R Z4504 u100 100),Z626,Z626⟩,⟨(R u20 Z1412 20),Z5504,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6933,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,(R Z7636 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u12 12),(R Z4930 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z5643,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u114 (R u98 Z2605 98) 114),(R Z7085 u92 92),(R u114 (R u98 Z2605 98) 114),(R u114 (R u98 Z2605 98) 114)⟩,⟨Z3721,Z7844,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7851,(R u1 Z5 1)⟩,⟨(R u76 Z785 76),Z4950,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5650,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2623,Z7102,Z2623,Z2623⟩⟩,⟨⟨Z267,Z4116,Z267,Z267⟩,⟨(R u20 Z992 20),Z5236,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1952,(R Z5820 u112 112),Z1952,Z1952⟩,⟨Z2825,Z7336,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,Z5373,Z1197,Z1197⟩,⟨Z2136,Z6811,Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z7507,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z635,Z4543,Z635,Z635⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5514 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2326,Z6942,Z2326,Z2326⟩,⟨Z3521,(R Z7646 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4982,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,(R Z5684 u100 100),Z1767,Z1767⟩,⟨Z2658,Z7168,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z302 7),Z4240,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1070,Z5274,Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z6715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2864,(R Z7360 u92 92),Z2864,Z2864⟩⟩,⟨⟨Z476,(R Z4395 u112 112),Z476,Z476⟩,⟨Z1282,Z5409,Z1282,Z1282⟩,⟨Z2204,(R Z6837 u88 88),Z2204,Z2204⟩,⟨Z3324,(R Z7530 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4592,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z5556,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2396 u112 112),Z6980,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3575,(R Z7703 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z911 u84 84),(R Z5014 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1827,Z5730,Z1827,Z1827⟩,⟨Z2697,(R (R Z7238 u88 88) u92 92),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z328 71),Z4275,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,Z5314,Z1108,Z1108⟩,⟨Z2032,Z6748,Z2032,Z2032⟩,⟨Z2916,(R Z7438 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z525 76),Z4432,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1346,(R Z5445 u100 100),Z1346,Z1346⟩,⟨(R Z2236 u123 123),Z6883,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3382,(R Z7581 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z702,(R Z4654 u112 112),Z702,Z702⟩,⟨Z1580,(R Z5593 u100 100),Z1580,Z1580⟩,⟨Z2461,Z7018,Z2461,Z2461⟩,⟨Z3647,(R Z7739 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4062,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z975 20),Z5048,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1903,(R Z5772 u112 112),Z1903,Z1903⟩,⟨Z2764,Z7294,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),Z4314,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5343,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6787,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7477,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u76 Z594 76),Z4464,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5479,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R Z2264 u12 12),Z6918,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3447,Z7599,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1611,Z5620,Z1611,Z1611⟩,⟨(R u121 Z2548 121),Z7064,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3694,Z7783,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z796 76),Z4961,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1700 65),(R Z5661 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z7121 u88 88),Z2635,Z2635⟩⟩,⟨⟨Z271,Z4199,Z271,Z271⟩,⟨Z1032,Z5243,Z1032,Z1032⟩,⟨Z1960,Z5833,Z1960,Z1960⟩,⟨(R Z2849 u63 63),Z7340,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z436,Z4363,Z436,Z436⟩,⟨(R u57 Z1242 57),Z5379,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),Z6815,(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7515 u88 88),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z647,Z4555,Z647,Z647⟩,⟨Z1484,(R Z5522 u100 100),Z1484,Z1484⟩,⟨Z2339,Z6953,Z2339,Z2339⟩,⟨Z3528,Z7669,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z4988,Z859,Z859⟩,⟨Z1787,(R (R Z5690 u100 100) u112 112),Z1787,Z1787⟩,⟨(R Z2665 u123 123),Z7200,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1075,Z5283,Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z6719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2869 127),Z7390,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z480 76),Z4411,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5415,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2212,(R Z6843 u92 92),Z2212,Z2212⟩,⟨Z3339,Z7557,Z3339,Z3339⟩⟩,⟨⟨Z683,Z4608,Z683,Z683⟩,⟨(R u126 Z1544 126),Z5564,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,(R Z6986 u88 88),Z2423,Z2423⟩,⟨Z3593,(R Z7719 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3862,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z935,(R Z5022 u112 112),Z935,Z935⟩,⟨Z1837,(R Z5736 u112 112),Z1837,Z1837⟩,⟨Z2735,(R Z7245 u88 88),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4286 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,Z5319,Z1119,Z1119⟩,⟨Z2047,(R Z6754 u92 92),Z2047,Z2047⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7443 u88 88),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨Z545,Z4439,Z545,Z545⟩,⟨Z1358,(R Z5452 u100 100),Z1358,Z1358⟩,⟨(R Z2241 u123 123),(R Z6890 u88 88),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3388,(R Z7585 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R Z4660 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1585,Z5598,Z1585,Z1585⟩,⟨Z2472,Z7028,Z2472,Z2472⟩,⟨Z3661,(R Z7752 u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4071,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z979 20),(R Z5196 u100 100),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1919,Z5786,Z1919,Z1919⟩,⟨(R Z2770 u125 125),Z7300,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4319,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5348,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z6795 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7489,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4485 u100 100) u112 112),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1398,(R Z5489 u112 112),Z1398,Z1398⟩,⟨(R u76 Z2278 76),Z6923,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3454,Z7616,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),Z4721,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1623,(R Z5625 u112 112),Z1623,Z1623⟩,⟨(R u114 Z2590 114),Z7070,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3710,Z7825,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4966,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1743 98),(R Z5669 u100 100),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2640,(R Z7131 u92 92),Z2640,Z2640⟩⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨Z1049,(R Z5249 u100 100),Z1049,Z1049⟩,⟨(R u98 Z1968 98),(R Z5845 u112 112),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2854,(R Z7349 u88 88),Z2854,Z2854⟩⟩,⟨⟨Z459,(R Z4374 u100 100),Z459,Z459⟩,⟨(R u121 Z1268 121),Z5388,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u98 Z2173 98),(R Z6819 u92 92),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7520 u88 88),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z652,(R Z4562 u112 112),Z652,Z652⟩,⟨(R Z1495 u125 125),(R Z5530 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2346 u125 125),(R Z6960 u88 88),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3563,(R (R Z7691 u88 88) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z878 20),(R (R Z4995 u100 100) u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1814 u100 100),(R Z5700 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2674,(R Z7205 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z319 71),Z4259,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5293 u112 112),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z6732,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2885,(R Z7413 u92 92),Z2885,Z2885⟩⟩,⟨⟨Z491,Z4416,Z491,Z491⟩,⟨Z1320,Z5429,Z1320,Z1320⟩,⟨Z2219,Z6850,Z2219,Z2219⟩,⟨Z3355,(R Z7567 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z687,Z4616,Z687,Z687⟩,⟨Z1553,(R Z5570 u112 112),Z1553,Z1553⟩,⟨(R u127 Z2439 127),(R Z6992 u92 92),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3608,(R Z7725 u88 88),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R Z966 u84 84),(R Z5029 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z5754 u112 112),Z1871,Z1871⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7252 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4296,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1125 u88 88),(R Z5328 u100 100),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2054,Z6766,Z2054,Z2054⟩,⟨(R u57 Z2941 57),(R Z7448 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4444 u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1367,Z5464,Z1367,Z1367⟩,⟨Z2245,Z6897,Z2245,Z2245⟩,⟨Z3422,(R Z7590 u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R Z4666 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,Z5608,Z1591,Z1591⟩,⟨Z2507,Z7053,Z2507,Z2507⟩,⟨Z3672,(R Z7757 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4088,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z983 20),(R Z5215 u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1923,(R Z5797 u112 112),Z1923,Z1923⟩,⟨(R u126 Z2806 126),(R Z7322 u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5353 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6801,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3077 64),Z7494,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z618,(R Z4494 u100 100),Z618,Z618⟩,⟨(R u20 Z1405 20),Z5500,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2310,Z6928,Z2310,Z2310⟩,⟨Z3469,Z7626,Z3469,Z3469⟩⟩,⟨⟨Z773,Z4922,Z773,Z773⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z5634 u112 112),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u114 (R u98 Z2598 98) 114),Z7078,(R u114 (R u98 Z2598 98) 114),(R u114 (R u98 Z2598 98) 114)⟩,⟨Z3716,Z7835,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4976,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1756 98),(R Z5676 u100 100),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2649,Z7154,Z2649,Z2649⟩⟩,⟨⟨Z295,Z4224,Z295,Z295⟩,⟨Z1056,(R Z5256 u100 100),Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z5864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2859 127),(R Z7356 u92 92),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u76 Z469 76),Z4387,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1276 121),(R Z5398 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z6833 u88 88),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7525 u92 92),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨(R Z1499 u125 125),(R Z5544 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2384 126),Z6969,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,(R (R Z7695 u88 88) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,(R Z5005 u112 112),Z907,Z907⟩,⟨Z1823,(R Z5710 u112 112),Z1823,Z1823⟩,⟨(R u20 Z2685 20),Z7221,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4266 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5304,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6738 u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2897,Z7421,Z2897,Z2897⟩⟩,⟨⟨(R Z515 u12 12),Z4427,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5439,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2226,Z6874,Z2226,Z2226⟩,⟨Z3375,Z7574,Z3375,Z3375⟩⟩,⟨⟨Z696,Z4640,Z696,Z696⟩,⟨Z1565,Z5584,Z1565,Z1565⟩,⟨(R u127 Z2444 127),(R Z6997 u92 92),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3620,(R Z7732 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3927 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z971 20),(R Z5038 u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1894,Z5766,Z1894,Z1894⟩,⟨Z2755,Z7263,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z340 7),Z4303,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5338,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6775,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7457,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z585 76),Z4459,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1384,Z5471,Z1384,Z1384⟩,⟨Z2253,Z6905,Z2253,Z2253⟩,⟨Z3430,(R Z7594 u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z4698,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1597 127),Z5613,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7058 u92 92),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3689,(R Z7764 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4108,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z987 20),(R Z5223 u100 100),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5809,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z7330,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4339,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1191,(R Z5360 u100 100),Z1191,Z1191⟩,⟨(R u121 Z2125 121),Z6806,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7499,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z628,(R Z4506 u100 100),Z628,Z628⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z6934,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3475,(R Z7637 u88 88),Z3475,Z3475⟩⟩,⟨⟨(R Z781 u12 12),Z4934,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R (R Z1658 u88 88) u92 92) u128 128),Z5644,(R (R (R Z1658 u88 88) u92 92) u128 128),(R (R (R Z1658 u88 88) u92 92) u128 128)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7096 u88 88),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3722,Z7845,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z4953,Z787,Z787⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5653 u100 100),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2625,Z7105,Z2625,Z2625⟩⟩,⟨⟨Z268,Z4191,Z268,Z268⟩,⟨(R u20 Z994 20),Z5238,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1954,(R Z5821 u112 112),Z1954,Z1954⟩,⟨Z2826,Z7337,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),Z4358,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1200 20),(R Z5375 u112 112),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z6812,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),Z7508,(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z638,Z4546,Z638,Z638⟩,⟨Z1475,Z5518,Z1475,Z1475⟩,⟨Z2332,Z6944,Z2332,Z2332⟩,⟨Z3522,(R Z7648 u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4984 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,(R Z5685 u100 100),Z1768,Z1768⟩,⟨(R Z2660 u123 123),Z7173,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z304 7),Z4243,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,Z5275,Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z6716,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2865 127),Z7379,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4396 u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨Z2207,(R Z6838 u88 88),Z2207,Z2207⟩,⟨Z3328,Z7547,Z3328,Z3328⟩⟩,⟨⟨Z680,(R Z4594 u112 112),Z680,Z680⟩,⟨(R u126 Z1539 126),Z5557,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2401,Z6981,Z2401,Z2401⟩,⟨Z3579,(R Z7714 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3858,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z917,Z5016,Z917,Z917⟩,⟨Z1828,(R Z5733 u112 112),Z1828,Z1828⟩,⟨(R u114 Z2703 114),(R Z7241 u88 88),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z329 71),Z4278,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,(R Z5315 u100 100),Z1109,Z1109⟩,⟨Z2041,Z6749,Z2041,Z2041⟩,⟨(R Z2925 u128 128),(R Z7439 u88 88),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4434,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1347,(R (R Z5447 u100 100) u112 112),Z1347,Z1347⟩,⟨(R Z2238 u123 123),Z6887,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3384,(R Z7582 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z703,(R Z4655 u112 112),Z703,Z703⟩,⟨Z1581,(R Z5594 u100 100),Z1581,Z1581⟩,⟨(R u64 Z2462 64),Z7023,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3651,(R Z7749 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,⟨(R u20 Z976 20),Z5049,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1905,Z5780,Z1905,Z1905⟩,⟨(R Z2766 u125 125),Z7295,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4315,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5344,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6791,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u57 Z3020 57),Z7481,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4474 u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1393 u123 123),(R Z5481 u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2267 u12 12),Z6919,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3449,Z7603,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z742 71),Z4711,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1612,Z5621,Z1612,Z1612⟩,⟨(R u121 Z2550 121),Z7066,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,Z7792,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z798,Z4962,Z798,Z798⟩,⟨(R u65 Z1701 65),(R Z5663 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z7123 u88 88),Z2637,Z2637⟩⟩,⟨⟨Z285,Z4200,Z285,Z285⟩,⟨Z1044,Z5244,Z1044,Z1044⟩,⟨(R u98 Z1961 98),Z5835,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R Z2850 u63 63),Z7342,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z440,Z4364,Z440,Z440⟩,⟨(R u57 Z1245 57),Z5380,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u98 Z2164 98),Z6816,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7516 u88 88),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z649,Z4556,Z649,Z649⟩,⟨Z1485,(R Z5523 u100 100),Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z6954,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3531,Z7674,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4989,Z864,Z864⟩,⟨Z1802,(R (R Z5691 u100 100) u112 112),Z1802,Z1802⟩,⟨Z2666,Z7202,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z314 7),Z4254,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5285 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z6720 u88 88),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2874,Z7393,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z481 76),Z4412,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5419 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2213,(R Z6844 u92 92),Z2213,Z2213⟩,⟨Z3341,Z7561,Z3341,Z3341⟩⟩,⟨⟨Z684,Z4610,Z684,Z684⟩,⟨(R u126 Z1545 126),(R Z5567 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2425 u63 63),(R Z6987 u88 88),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3594,(R Z7720 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z5025,Z954,Z954⟩,⟨Z1838,Z5744,Z1838,Z1838⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7246 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4287 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1121,(R Z5320 u112 112),Z1121,Z1121⟩,⟨Z2048,Z6758,Z2048,Z2048⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z7444 u92 92),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4440,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1363,(R Z5457 u112 112),Z1363,Z1363⟩,⟨Z2242,(R Z6891 u92 92),Z2242,Z2242⟩,⟨Z3390,(R Z7586 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R Z4662 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1586 127),(R Z5601 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u64 Z2473 64),Z7029,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3663,(R Z7753 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4072,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z980 20),(R Z5201 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1920,(R Z5789 u112 112),Z1920,Z1920⟩,⟨(R Z2771 u125 125),Z7303,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4320,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z5349,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6796 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z7490 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,(R (R Z4486 u100 100) u112 112),Z599,Z599⟩,⟨(R u20 Z1399 20),(R Z5490 u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u76 Z2284 76),Z6925,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3455,Z7618,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z749 71),Z4722,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u64 Z1624 64),Z5629,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u114 (R u98 Z2592 98) 114),(R Z7072 u92 92),(R u114 (R u98 Z2592 98) 114),(R u114 (R u98 Z2592 98) 114)⟩,⟨Z3712,Z7826,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4967 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z5670 u100 100),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2642,(R Z7133 u92 92),Z2642,Z2642⟩⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨Z1051,(R (R Z5251 u100 100) u112 112),Z1051,Z1051⟩,⟨(R u98 Z1969 98),(R Z5847 u112 112),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2855,(R Z7351 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z461 u12 12),(R Z4375 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),(R Z5390 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u98 Z2177 98),Z6823,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7521 u88 88),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z653,(R Z4564 u112 112),Z653,Z653⟩,⟨(R Z1496 u125 125),(R Z5535 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2347 u125 125),(R Z6961 u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3564,(R (R Z7692 u88 88) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R Z4997 u100 100),Z895,Z895⟩,⟨(R Z1815 u100 100),(R Z5702 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2675 20),Z7206,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4262,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5294 u112 112),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2886 64),Z7416,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z493,(R Z4421 u100 100),Z493,Z493⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨Z2220,Z6864,Z2220,Z2220⟩,⟨Z3359,(R Z7568 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z689,(R Z4623 u112 112),Z689,Z689⟩,⟨Z1554,Z5578,Z1554,Z1554⟩,⟨Z2440,(R Z6994 u92 92),Z2440,Z2440⟩,⟨Z3609,(R Z7727 u88 88),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z5033,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,Z5758,Z1879,Z1879⟩,⟨(R Z2745 u61 61),(R Z7253 u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4298,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u88 88),(R Z5333 u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2055,(R Z6768 u88 88),Z2055,Z2055⟩,⟨(R u57 Z2945 57),(R Z7449 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4452,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1378,(R Z5466 u112 112),Z1378,Z1378⟩,⟨Z2247,Z6899,Z2247,Z2247⟩,⟨Z3425,(R Z7591 u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),(R Z4667 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1592 127),Z5609,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2518 57),Z7054,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3674,(R Z7759 u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4095 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z984 20),Z5219,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1924,(R Z5798 u112 112),Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z7326,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4331,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5354 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6802,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3090 64),Z7495,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z620,(R Z4502 u100 100),Z620,Z620⟩,⟨Z1407,Z5501,Z1407,Z1407⟩,⟨(R (R Z2316 u46 46) u61 61),Z6931,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,Z7628,Z3470,Z3470⟩⟩,⟨⟨Z774,(R Z4925 u100 100),Z774,Z774⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z5635 u112 112),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R u114 Z2599 114),Z7083,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3718,Z7838,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4977,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5677 u100 100),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2651,Z7163,Z2651,Z2651⟩⟩,⟨⟨Z296,(R Z4227 u112 112),Z296,Z296⟩,⟨Z1058,(R Z5261 u112 112),Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z5866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2860 127),(R Z7357 u92 92),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4391,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5399 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2191,(R Z6834 u88 88),Z2191,Z2191⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7526 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4583,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z5548,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2391 126),(R Z6972 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,(R (R Z7696 u88 88) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u114 Z908 114),Z5009,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1824,(R Z5718 u112 112),Z1824,Z1824⟩,⟨(R u20 Z2686 20),Z7225,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4267 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5305,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z2898 64),(R Z7423 u88 88),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4428,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1339 u122 122),Z5440,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2228,Z6876,Z2228,Z2228⟩,⟨Z3376,Z7575,Z3376,Z3376⟩⟩,⟨⟨Z699,Z4642,Z699,Z699⟩,⟨Z1574,(R Z5588 u100 100),Z1574,Z1574⟩,⟨(R u127 Z2446 127),(R Z6998 u92 92),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3642,(R Z7734 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z972 20),(R Z5039 u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1899,(R Z5769 u112 112),Z1899,Z1899⟩,⟨Z2757,Z7285,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z4306,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z5340 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6780,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z2961 121),Z7459,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4460,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5474 u112 112),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2254,(R Z6906 u88 88),Z2254,Z2254⟩,⟨Z3441,(R Z7595 u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z725 7),Z4699,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1598 127),Z5614,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7059,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3690,(R Z7765 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4111,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z988 20),(R Z5228 u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5812,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7332 u88 88),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4342 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1193 20),(R Z5361 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2126 121),(R Z6807 u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7502 u92 92),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z629,(R Z4508 u100 100),Z629,Z629⟩,⟨Z1461,Z5511,Z1461,Z1461⟩,⟨Z2322,(R Z6936 u92 92),Z2322,Z2322⟩,⟨Z3512,(R Z7639 u88 88),Z3512,Z3512⟩⟩,⟨⟨Z782,Z4935,Z782,Z782⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨Z2613,(R Z7097 u92 92),Z2613,Z2613⟩,⟨Z3729,Z7846,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35855 ok35855)
