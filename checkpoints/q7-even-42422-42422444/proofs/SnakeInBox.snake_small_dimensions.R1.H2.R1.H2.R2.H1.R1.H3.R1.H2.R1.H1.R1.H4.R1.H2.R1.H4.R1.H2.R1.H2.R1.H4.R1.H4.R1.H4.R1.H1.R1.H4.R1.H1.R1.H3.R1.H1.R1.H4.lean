import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s16554 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043681241621995257920) (lf 155653) (lf 155653)) (node (lf 103916265447573) (lf 936823495592640520) (lf 103916265447573) (lf 103916265447573)) (lf 14832738461) (lf 3408231)) (node (node (lf 3288473613) (lf 1117002667207360584) (lf 3288473613) (lf 3288473613)) (node (lf 12953551032) (lf 90165859565604) (lf 12953551032) (lf 12953551032)) (lf 15906726117) (lf 8265105198911463276568)) (node (node (lf 15944730714125) (lf 1117019159881777254) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399367) (lf 1071965570348023878) (lf 14027399367) (lf 14027399367)) (lf 2056411) (lf 8633895976193365557292)) (node (node (lf 12416589961) (lf 1130514568285077542) (lf 12416589961) (lf 12416589961)) (lf 14295916739) (lf 3522861) (lf 7379562420672666271798))) (node (node (node (lf 1409392645) (lf 8634058116775067467840) (lf 1409392645) (lf 1409392645)) (node (lf 66524279136281) (lf 666609716973174796) (lf 66524279136281) (lf 66524279136281)) (lf 1843420) (lf 3383707)) (node (node (lf 46732801155093) (lf 1008922872280514644) (lf 46732801155093) (lf 46732801155093)) (node (lf 55530236715075) (lf 7305793449980110340134) (lf 55530236715075) (lf 55530236715075)) (lf 16040935654) (lf 1116976278928293912)) (node (node (lf 2617548835) (lf 137998104739852) (lf 2617548835) (lf 2617548835)) (lf 128657491853515) (lf 991329) (lf 94566456623148)) (node (node (lf 26941055131685) (lf 1130514568956166192) (lf 26941055131685) (lf 26941055131685)) (lf 1098995421161226388) (lf 3211583) (lf 954863184077553718))) (node (node (node (lf 319495) (lf 1053947873438023744) (lf 319495) (lf 319495)) (node (lf 136901614280857) (lf 891789697939456012) (lf 136901614280857) (lf 136901614280857)) (lf 195719848542244) (lf 702645113209454616)) (node (node (lf 7822122132367603810436) (lf 1008923971792142422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7822338331541218279556) (lf 1071953475719905328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023603) (lf 864776898818342940)) (node (node (lf 15369281699) (lf 138000520839194) (lf 15369281699) (lf 15369281699)) (lf 8707854109071898083468) (lf 3178765) (lf 900818889037381684)) (node (node (lf 3154468903) (lf 1130534361910591562) (lf 3154468903) (lf 3154468903)) (lf 66526426882121) (lf 3178833) (lf 900825483422728250))) (node (node (node (lf 42334217805837) (lf 9150548940839411433544) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356244535) (lf 1071938082557329428) (lf 35738356244535) (lf 35738356244535)) (lf 16711999717) (lf 7527172385566955733016)) (node (node (lf 31338296188937) (lf 1117012562812010586) (lf 31338296188937) (lf 31338296188937)) (node (lf 1646665) (lf 891820483057057854) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 963856090620674076)) (node (node (lf 12282290339) (lf 138002265882656) (lf 12282290339) (lf 12282290339)) (lf 101553310987325458780586000) (lf 3244315) (lf 1026919679543509044)) (node (node (lf 3557187619) (lf 7305739390291907379208) (lf 3557187619) (lf 3557187619)) (lf 1794139) (lf 3342681) (lf 116556688949306)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822338327135587500096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9002839869819446395028) (lf 666609712812425228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 52232909938767) (lf 3482023)) (node (node (lf 5435957257) (lf 1026932872743518284) (lf 5435957257) (lf 5435957257)) (node (lf 1597507) (lf 6789167522324991524902) (lf 1597507) (lf 1597507)) (lf 15906676909) (lf 963853891597418520)) (node (node (lf 120958896808084) (lf 136347898544240) (lf 120958896808084) (lf 120958896808084)) (node (lf 114912455598217) (lf 1071971067906162768) (lf 114912455598217) (lf 114912455598217)) (lf 2007261) (lf 1053936877918699564)) (node (node (lf 828759099600830600) (lf 1130500274902138922) (lf 828759099600830600) (lf 828759099600830600)) (lf 1744981) (lf 3309873) (lf 8412580088802280210486))) (node (node (node (lf 9463472261) (lf 8412724209487914467392) (lf 9463472261) (lf 9463472261)) (node (lf 66524816023577) (lf 828739301008474124) (lf 66524816023577) (lf 66524816023577)) (lf 1859683) (lf 105561572507655)) (node (node (lf 99516071190675) (lf 1026937271729553492) (lf 99516071190675) (lf 99516071190675)) (node (lf 55530236715013) (lf 792726998811541546) (lf 55530236715013) (lf 55530236715013)) (lf 7584211025) (lf 8486313007608072929308)) (node (node (lf 11476967587) (lf 137998105034764) (lf 11476967587) (lf 11476967587)) (lf 44535388921869) (lf 794689) (lf 819754096684089396)) (node (node (lf 1351106279510458404) (lf 138001997414462) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 52232775721031) (lf 3178821) (lf 981884782781349942))) (node (node (node (lf 79791760533807327459983364) (lf 1116998269160849472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16711622809) (lf 828743699054985236) (lf 16711622809) (lf 16711622809)) (lf 15369789637) (lf 8486313005409049673752)) (node (node (lf 7822230220957885309060) (lf 1026938371241181270) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8412670172896167501956) (lf 882806686598283320) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1859795) (lf 7822338307344378200092)) (node (node (lf 11611185285) (lf 138001997414426) (lf 11611185285) (lf 11611185285)) (lf 7449747535) (lf 3162383) (lf 8486457135990288580660)) (node (node (lf 7449600047) (lf 138004682096734) (lf 7449600047) (lf 7449600047)) (lf 66526963769429) (lf 3342673) (lf 1026926274868150330))) (node (node (node (lf 95118293049477) (lf 1008916275210747976) (lf 95118293049477) (lf 95118293049477)) (node (lf 11732417495893935570990) (lf 828755793682972698) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 2040037) (lf 8412616101106624823320)) (node (node (lf 12416393365) (lf 1035951068054077536) (lf 12416393365) (lf 12416393365)) (node (lf 48933703852103) (lf 130849266401342) (lf 48933703852103) (lf 48933703852103)) (lf 7986798679) (lf 9150593952646429409308)) (node (node (lf 12416508069) (lf 1130496975964553252) (lf 12416508069) (lf 12416508069)) (lf 123709085556937) (lf 3178785) (lf 1053941277307781172)) (node (node (lf 12148170915) (lf 891787497708175368) (lf 12148170915) (lf 12148170915)) (lf 1558295504352788506) (lf 3490139) (lf 1053962166686400570)))) (node (node (node (node (lf 1335443) (lf 954868681635692608) (lf 1335443) (lf 1335443)) (node (lf 34638441930791) (lf 6493920523659648335884) (lf 34638441930791) (lf 34638441930791)) (lf 12913288357932668993614) (lf 3375481)) (node (node (lf 1812111379) (lf 1117004866230616140) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 7305739406784581795878) (lf 13356277955) (lf 13356277955)) (lf 62129856929871) (lf 1008889886931681304)) (node (node (lf 53328528777241) (lf 1130496974085505032) (lf 53328528777241) (lf 53328528777241)) (lf 58829979623499) (lf 8523735135) (lf 864785694911365164)) (node (node (lf 90068884478223274941366282) (lf 1130512369530224682) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1531272257522515988) (lf 3473717) (lf 9150449851752004452406))) (node (node (node (lf 10000375941) (lf 9150593972437638709312) (lf 10000375941) (lf 10000375941)) (node (lf 106115288719513) (lf 765688908372852748) (lf 106115288719513) (lf 106115288719513)) (lf 7181492323) (lf 8456634379)) (node (node (lf 117108525703317) (lf 1035944470984310868) (lf 117108525703317) (lf 117108525703317)) (node (lf 125908377182403) (lf 1071950177185021994) (lf 125908377182403) (lf 125908377182403)) (lf 974899) (lf 819740901605031964)) (node (node (lf 12013887651) (lf 1130534357749841932) (lf 12013887651) (lf 12013887651)) (lf 114912724082829) (lf 3293443) (lf 8265006135112823734324)) (node (node (lf 130303739076749) (lf 138004682096702) (lf 130303739076749) (lf 130303739076749)) (lf 135254360342726) (lf 3162439) (lf 1026920778115612726))) (node (node (node (lf 13490004101) (lf 7896161336625625464904) (lf 13490004101) (lf 13490004101)) (node (lf 1414162721943142426) (lf 747678907909849108) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61029808136231) (lf 8264961083723387158552)) (node (node (lf 1761433) (lf 117656200806486) (lf 1761433) (lf 1761433)) (node (lf 98531217785703672605851654) (lf 7674728341350577111096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2040053) (lf 8486457122796149047324)) (node (node (lf 15369281669) (lf 138004682096666) (lf 15369281669) (lf 15369281669)) (lf 6375989319) (lf 3293455) (lf 963869283820683316)) (node (node (lf 11216124826914795126800) (lf 7305649318299359805448) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526426865689) (lf 3473749) (lf 1116998268757737530))) (node (node (node (lf 112160656171140) (lf 1026930674659786824) (lf 112160656171140) (lf 112160656171140)) (node (lf 35738356228145) (lf 828753594659684384) (lf 35738356228145) (lf 35738356228145)) (lf 1925227) (lf 7822338305145354944536)) (node (node (lf 50031738724379) (lf 1035953267077333092) (lf 50031738724379) (lf 50031738724379)) (node (lf 44535120437257) (lf 8781541999571487998020) (lf 44535120437257) (lf 44535120437257)) (lf 16712130743) (lf 1035913683719208988)) (node (node (lf 12416508041) (lf 1130534359360454692) (lf 12416508041) (lf 12416508041)) (lf 15034097868) (lf 3162407) (lf 900819985864540214)) (node (node (lf 1482805) (lf 882780299661443080) (lf 1482805) (lf 1482805)) (lf 14832853205) (lf 3318163) (lf 123153758814266)))) (node (node (node (node (lf 872488965) (lf 963875881829974080) (lf 872488965) (lf 872488965)) (node (lf 35737953558581) (lf 7305577262904345001996) (lf 35737953558581) (lf 35737953558581)) (lf 53332690018337) (lf 3539321)) (node (node (lf 1728659) (lf 963886876946251860) (lf 1728659) (lf 1728659)) (node (lf 13624729795) (lf 828753597209968678) (lf 13624729795) (lf 13624729795)) (lf 69826438324327) (lf 1026904286380720152)) (node (node (lf 10625756950164750401552) (lf 137997836812296) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 129206375243971) (lf 1040497) (lf 1008900882047959084)) (node (node (lf 15704883371) (lf 1130534359763107882) (lf 15704883371) (lf 15704883371)) (lf 117112149942421) (lf 3359035) (lf 7822338321638029361206))) (node (node (node (lf 13221666949) (lf 1026926276613275712) (lf 13221666949) (lf 13221666949)) (node (lf 136901614297241) (lf 7674674273965792755724) (lf 136901614297241) (lf 136901614297241)) (lf 15772442819) (lf 8412417942723020161048)) (node (node (lf 117108525670533) (lf 116556689178708) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289221) (lf 8781541985277836836906) (lf 117111747289221) (lf 117111747289221)) (lf 1666396739890462770) (lf 8043645193033766928412)) (node (node (lf 55528894341157) (lf 16844587034) (lf 55528894341157) (lf 55528894341157)) (lf 121510062301325) (lf 3211529) (lf 9150449850652492824628)) (node (node (lf 8707709976289488437388) (lf 138001997611078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48934106603545) (lf 3457353) (lf 1053942376819408950))) (node (node (node (lf 221195) (lf 954873080621727816) (lf 221195) (lf 221195)) (node (lf 12685058221) (lf 828743701202665492) (lf 12685058221) (lf 12685058221)) (lf 16040911047) (lf 8412580072309605793816)) (node (node (lf 117659959230610) (lf 9150593986731289870426) (lf 117659959230610) (lf 117659959230610)) (node (lf 126457260597442) (lf 7674755362948341383224) (lf 126457260597442) (lf 126457260597442)) (lf 2023543) (lf 8265105201110486532124)) (node (node (lf 1368103) (lf 138000520839200) (lf 1368103) (lf 1368103)) (lf 53331750395977) (lf 3227925) (lf 9150593965840568942644)) (node (node (lf 12886352044) (lf 747672310840082440) (lf 12886352044) (lf 12886352044)) (lf 66526426767385) (lf 3178841) (lf 109959619084346))) (node (node (node (lf 647215) (lf 1053952271484534856) (lf 647215) (lf 647215)) (node (lf 4362592289) (lf 5906087968) (lf 4362592289) (lf 4362592289)) (lf 131407411765419) (lf 8486457120597125791768)) (node (node (lf 10404369013426366930954) (lf 1117018060370149476) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12101460469257547055112) (lf 1071964470836396100) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2039929) (lf 85770363600924)) (node (node (lf 1450149) (lf 1130504672680280102) (lf 1450149) (lf 1450149)) (lf 6107603027) (lf 3309863) (lf 1026920777309962294)) (node (node (lf 1387137825643986964) (lf 891787498916200456) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101305037) (lf 3457381) (lf 128651317035066))))) (node (node (node (node (node (lf 286725) (lf 8265042170506912530496) (lf 286725) (lf 286725)) (node (lf 103915996881045) (lf 74773099642888) (lf 103915996881045) (lf 103915996881045)) (lf 53332690034775) (lf 3359083)) (node (node (lf 5435957261) (lf 954875278705459276) (lf 5435957261) (lf 5435957261)) (node (lf 12953551024) (lf 7305793448880598712356) (lf 12953551024) (lf 12953551024)) (lf 15906726093) (lf 8634040080386325397528)) (node (node (lf 18143888187405) (lf 1117021358502314090) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912455614601) (lf 8781587038866296668234) (lf 114912455614601) (lf 114912455614601)) (lf 2056429) (lf 819749697698054188)) (node (node (lf 1515697) (lf 1130517866820010022) (lf 1515697) (lf 1515697)) (lf 14295916691) (lf 3178801) (lf 7822284278442500816950))) (node (node (node (lf 2483134469) (lf 981890279399964736) (lf 2483134469) (lf 2483134469)) (node (lf 35737953542169) (lf 8781316788803793485836) (lf 35737953542169) (lf 35737953542169)) (lf 15101296848) (lf 981890277923356679)) (node (node (lf 46732801187861) (lf 9150593983432754987092) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 882796792335859750) (lf 46734412161093) (lf 46734412161093)) (lf 1958122) (lf 774704905331245084)) (node (node (lf 2885984291) (lf 137998104789004) (lf 2885984291) (lf 2885984291)) (lf 128657491845314) (lf 991297) (lf 1116987274044571692)) (node (node (lf 26941055131661) (lf 138000521216048) (lf 26941055131661) (lf 26941055131661)) (lf 9003002017000365523092) (lf 3277119) (lf 954863185017077814))) (node (node (node (lf 581639) (lf 1053947874377547840) (lf 581639) (lf 581639)) (node (lf 12953526425) (lf 828743699054936084) (lf 12953526425) (lf 12953526425)) (lf 1603336999258325028) (lf 7379508360984463310872)) (node (node (lf 7822230220957885309074) (lf 9150593984532266614870) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8412634141899923931268) (lf 7305793455477668479024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056419) (lf 7822320292945868685340)) (node (node (lf 99517413499043) (lf 138001057775642) (lf 99517413499043) (lf 99517413499043)) (lf 5436465227) (lf 3195149) (lf 900818889976905780)) (node (node (lf 4228243499) (lf 138002668699728) (lf 4228243499) (lf 4228243499)) (lf 48934106505241) (lf 3211601) (lf 954868679756480570))) (node (node (node (lf 80999653353768227677749252) (lf 963880279876485192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 69823350956091) (lf 101158828113946) (lf 69823350956091) (lf 69823350956091)) (lf 1892581) (lf 7822320290746845429784)) (node (node (lf 48930482233353) (lf 1026943867859796064) (lf 48930482233353) (lf 48930482233353)) (node (lf 44535120453701) (lf 107758045659198) (lf 44535120453701) (lf 44535120453701)) (lf 8523800679) (lf 8265123215508996046876)) (node (node (lf 15503646887) (lf 138002668584992) (lf 15503646887) (lf 15503646887)) (lf 101553901283135817486237712) (lf 3440925) (lf 1035926877858742324)) (node (node (lf 3557187603) (lf 7674674271766769500168) (lf 3557187603) (lf 3557187603)) (lf 52232909840411) (lf 3359067) (lf 117655261069370)))) (node (node (node (node (lf 1204357) (lf 918839884616663104) (lf 1204357) (lf 1204357)) (node (lf 9002857884217955877012) (lf 6051198665889813790732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 69825364451415) (lf 3359091)) (node (node (lf 3288604689) (lf 9150621000632472748108) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 6789194543922755797030) (lf 4765294659) (lf 4765294659)) (lf 15906480301) (lf 8265123213309972791320)) (node (node (lf 120958896808076) (lf 1130480481410842632) (lf 120958896808076) (lf 120958896808076)) (node (lf 13490495625) (lf 130849266450520) (lf 13490495625) (lf 13490495625)) (lf 1941693) (lf 94566456180780)) (node (node (lf 1400875) (lf 1130504672948715562) (lf 1400875) (lf 1400875)) (lf 48933972369477) (lf 3375413) (lf 8486367065097252634678))) (node (node (node (lf 10000343173) (lf 8486511185782886891584) (lf 10000343173) (lf 10000343173)) (node (lf 106115288719541) (lf 76971719786508) (lf 106115288719541) (lf 106115288719541)) (lf 6913040483) (lf 105561572507659)) (node (node (lf 99516339626131) (lf 8634112170965712289876) (lf 99516339626131) (lf 99516339626131)) (node (lf 55531042086981) (lf 7231952432688632627242) (lf 55531042086981) (lf 55531042086981)) (lf 62129856716849) (lf 810733702350274588)) (node (node (lf 12013838499) (lf 1130512367516958732) (lf 12013838499) (lf 12013838499)) (lf 42336231399437) (lf 3187075) (lf 98964502691892)) (node (node (lf 1351104630041640972) (lf 138002265882686) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 103367511432038939215151174) (lf 3195205) (lf 1008906379606097974))) (node (node (node (lf 9740205138888510980100) (lf 918844282663174216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638576050203) (lf 81369766297620) (lf 34638576050203) (lf 34638576050203)) (lf 15369543845) (lf 810731503327019032)) (node (node (lf 12282175635) (lf 1035945570495938646) (lf 12282175635) (lf 12282175635)) (node (lf 47833655337027) (lf 101160975843384) (lf 47833655337027) (lf 47833655337027)) (lf 1859763) (lf 7896161312436369653788)) (node (node (lf 15369347237) (lf 138002265882650) (lf 15369347237) (lf 15369347237)) (lf 5302214727) (lf 3211535) (lf 954862084565925940)) (node (node (lf 1450033) (lf 5460866824533992112136) (lf 1450033) (lf 1450033)) (lf 53332287332377) (lf 3375445) (lf 1035933474257109050))) (node (node (node (lf 112711552835717) (lf 9150593976835685220424) (lf 112711552835717) (lf 112711552835717)) (node (lf 11732696719620923932718) (lf 1071950177184858138) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 1876169) (lf 900803495874592792)) (node (node (lf 12416393353) (lf 1117015860944175200) (lf 12416393353) (lf 12416393353)) (node (lf 44535120453641) (lf 7674737355146901635140) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575) (lf 1008892086894460956)) (node (node (lf 1368229) (lf 1130500274499485732) (lf 1368229) (lf 1368229)) (lf 123159329734856) (lf 3211553) (lf 1116991671688364084)) (node (node (lf 12148170899) (lf 74772696776712) (lf 12148170899) (lf 12148170899)) (lf 1126020867820241098) (lf 3162463) (lf 119855223881786)))) (node (node (node (node (lf 1597587) (lf 9150539929242110165056) (lf 1597587) (lf 1597587)) (node (lf 11437512784544570728498) (lf 6789068428839538032652) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 12913288357382577635406) (lf 3408249)) (node (node (lf 1220755) (lf 8265105231896812109908) (lf 1220755) (lf 1220755)) (node (lf 13624713411) (lf 7453313359374526644262) (lf 13624713411) (lf 13624713411)) (lf 62129856929839) (lf 9150593950447406153752)) (node (node (lf 53330676293661) (lf 1130500272620437512) (lf 53330676293661) (lf 53330676293661)) (lf 58829979639883) (lf 8523735103) (lf 900814490990870572)) (node (node (lf 90068884532267569981440010) (lf 1130514568553513002) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1531270608053633044) (lf 3506485) (lf 864791192469504054))) (node (node (node (lf 11074117765) (lf 1008911878103760960) (lf 11074117765) (lf 11074117765)) (node (lf 136902151184567) (lf 792710506137124876) (lf 136902151184567) (lf 136902151184567)) (lf 15772459235) (lf 136347898544139)) (node (node (lf 99516071190661) (lf 1053958868554301524) (lf 99516071190661) (lf 99516071190661)) (node (lf 117111747322053) (lf 7305793452179133595690) (lf 117111747322053) (lf 117111747322053)) (lf 811091) (lf 819740902544556060)) (node (node (lf 15235113123) (lf 137998641610772) (lf 15235113123) (lf 15235113123)) (lf 121509793849541) (lf 3318163) (lf 8412580087702768582708)) (node (node (lf 8707709976289488486564) (lf 138001863393348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287348821) (lf 3211591) (lf 1026920779055136822))) (node (node (node (lf 13490135177) (lf 8265096218100487585864) (lf 13490135177) (lf 13490135177)) (node (lf 12953559221) (lf 6789167512429386874900) (lf 12953559221) (lf 12953559221)) (lf 13208400242012121219142) (lf 819738702581776408)) (node (node (lf 14429905049) (lf 1117010363788755030) (lf 14429905049) (lf 14429905049)) (node (lf 98531217821735768226848774) (lf 882806687940509752) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007269) (lf 954848890426392604)) (node (node (lf 99517413499013) (lf 137999715434528) (lf 99517413499013) (lf 99517413499013)) (lf 7449731143) (lf 3326223) (lf 963869284760207412)) (node (node (lf 91882494649641645491191824) (lf 6789149491433807593480) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 66526963769417) (lf 3490133) (lf 105561572507706))) (node (node (node (lf 112161729912964) (lf 8634112164368642523208) (lf 112161729912964) (lf 112161729912964)) (node (lf 35738356228129) (lf 891809487940616224) (lf 35738356228129) (lf 35738356228129)) (lf 61030076604459) (lf 7896161310237346398232)) (node (node (lf 50031738707987) (lf 1053967665586847844) (lf 50031738707987) (lf 50031738707987)) (node (lf 48933166948361) (lf 936856480538820676) (lf 48933166948361) (lf 48933166948361)) (lf 16577781975) (lf 1035913684658733084)) (node (node (lf 1515687) (lf 1130496976098770982) (lf 1515687) (lf 1515687)) (lf 15034097864) (lf 3211559) (lf 954863182198292534)) (node (node (lf 29140480991253) (lf 882780300064096264) (lf 29140480991253) (lf 29140480991253)) (lf 14832853197) (lf 3514795) (lf 125352782102586)))) (node (node (node (node (lf 1409359877) (lf 8265123235300205346880) (lf 1409359877) (lf 1409359877)) (node (lf 31339772813337) (lf 7453151215494289850380) (lf 31339772813337) (lf 31339772813337)) (lf 53332689952801) (lf 3187075)) (node (node (lf 1220629) (lf 8265123246295321624660) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 8781478932684030279718) (lf 14161600707) (lf 14161600707)) (lf 69826438324303) (lf 1035911485635477528)) (node (node (lf 10625756967207516209168) (lf 137997836861448) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 129207314784459) (lf 1040481) (lf 1008900882987483180)) (node (node (lf 128654404575394) (lf 1130504673351368752) (lf 128654404575394) (lf 128654404575394)) (lf 121510330671253) (lf 3391803) (lf 918834387058524214))) (node (node (node (lf 13221798021) (lf 8634112159970596012096) (lf 13221798021) (lf 13221798021)) (node (lf 12953526453) (lf 882782497342472204) (lf 12953526453) (lf 12953526453)) (lf 15772442787) (lf 8486204919017992585240)) (node (node (lf 117110136348821) (lf 1117009264277127252) (lf 117110136348821) (lf 117110136348821)) (node (lf 125907840311429) (lf 828759094365454384) (lf 125907840311429) (lf 125907840311429)) (lf 2056439) (lf 8265006121918684200988)) (node (node (lf 55528894275589) (lf 137999715434522) (lf 55528894275589) (lf 55528894275589)) (lf 121509793800333) (lf 3227913) (lf 864790092957876276)) (node (node (lf 3288719403) (lf 1130534361642156102) (lf 3288719403) (lf 3288719403)) (lf 53332287348809) (lf 3490121) (lf 1116992771199991862))) (node (node (node (lf 352267) (lf 8043744296414825070664) (lf 352267) (lf 352267)) (node (lf 12685058205) (lf 882786896731209748) (lf 12685058205) (lf 12685058205)) (lf 16040911015) (lf 864774698855563288)) (node (node (lf 1253401) (lf 1053962168028708954) (lf 1253401) (lf 1253401)) (node (lf 1035945575462789314) (lf 936849883469054008) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8523817079) (lf 8634040082585348653084)) (node (node (lf 10846928735012479320070) (lf 16844832800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 62127843418185) (lf 3326229) (lf 1008905281033994292)) (node (node (lf 1466419) (lf 7305676339897124077576) (lf 1466419) (lf 1466419)) (lf 103971162662587912732344344) (lf 3211609) (lf 954875276826345530))) (node (node (node (lf 9961593105863934033926) (lf 1053952272424058952) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 35737953509409) (lf 6789149506826970382372) (lf 35737953509409) (lf 35737953509409)) (lf 9224444023324234498250) (lf 954846691403137048)) (node (node (lf 1286173) (lf 9150639029324633423974) (lf 1286173) (lf 1286173)) (node (lf 114912455614661) (lf 936857580050448454) (lf 114912455614661) (lf 114912455614661)) (lf 1693419988264353848) (lf 1116978477951549468)) (node (node (lf 12416491657) (lf 137999849865254) (lf 12416491657) (lf 12416491657)) (lf 6107619411) (lf 3162411) (lf 1035927976698921014)) (node (node (lf 1387139475112755220) (lf 891787499318853640) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15101304989) (lf 3506533) (lf 136347495825466))))) (node (node (node (node (node (lf 548869) (lf 900825486107148352) (lf 548869) (lf 548869)) (node (lf 9002857885867424759972) (lf 1071931485487562760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825498701915) (lf 3391851)) (node (node (lf 2214731785) (lf 9150548943038434689100) (lf 2214731785) (lf 2214731785)) (node (lf 12953518256) (lf 882795692824231972) (lf 12953518256) (lf 12953518256)) (lf 15906726061) (lf 963853890657894424)) (node (node (lf 1279039888305635348) (lf 128651317084266) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13490512009) (lf 111056983359562) (lf 13490512009) (lf 13490512009)) (lf 2056413) (lf 819749698637578284)) (node (node (lf 1450121) (lf 137999850127398) (lf 1450121) (lf 1450121)) (lf 14698602707) (lf 3211569) (lf 8043645207327418089526))) (node (node (node (lf 4630618117) (lf 9150566950839874437184) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023605) (lf 828739301008424972) (lf 66524816023605) (lf 66524816023605)) (lf 1843408) (lf 1053947873035026443)) (node (node (lf 83417800140907063963435012) (lf 1008922873220038740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 55530505183301) (lf 891803991590617126) (lf 55530505183301) (lf 55530505183301)) (lf 1958118) (lf 7379508363183486566428)) (node (node (lf 2886000675) (lf 1130493675819008012) (lf 2886000675) (lf 2886000675)) (lf 1679437) (lf 925793) (lf 7084369478396991160372)) (node (node (lf 24741897609229) (lf 1130534360165761072) (lf 24741897609229) (lf 24741897609229)) (lf 1098999269653250196) (lf 3350935) (lf 963870383332311094))) (node (node (node (lf 1122313) (lf 1116998268758130752) (lf 1122313) (lf 1122313)) (node (lf 16711688377) (lf 81369766248468) (lf 16711688377) (lf 16711688377)) (lf 1603336999258325028) (lf 7896017195049270280216)) (node (node (lf 7822230218758660702340) (lf 1008923972731666518) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8412670170696942895236) (lf 882802289893998640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056403) (lf 900805694897848348)) (node (node (lf 125906229436579) (lf 16844832794) (lf 125906229436579) (lf 125906229436579)) (lf 5436465223) (lf 3244301) (lf 7822338320538517733428)) (node (node (lf 4228243495) (lf 1130534362313244752) (lf 4228243495) (lf 4228243495)) (lf 66526426882073) (lf 3244369) (lf 963875879145439290))) (node (node (node (lf 81000833945388945089052676) (lf 8265123239698251857992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 69823350956087) (lf 5905842202) (lf 69823350956087) (lf 69823350956087)) (lf 2040039) (lf 7896107267041817853976)) (node (node (lf 48932092911641) (lf 1026943868799320160) (lf 48932092911641) (lf 48932092911641)) (node (lf 48933166964805) (lf 108857557303358) (lf 48933166964805) (lf 48933166964805)) (lf 8523800663) (lf 981870489130188828)) (node (node (lf 126456052375714) (lf 16845094944) (lf 126456052375714) (lf 126456052375714)) (lf 101553901350691461298487312) (lf 3490077) (lf 1035926878798266420)) (node (node (lf 3959873587) (lf 828737104132898824) (lf 3959873587) (lf 3959873587)) (lf 1558297154224275530) (lf 3391835) (lf 117656200593466)))) (node (node (node (node (lf 1335429) (lf 8043735284817523802176) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424645268) (lf 6124985642184786214924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12913153249393756520526) (lf 3391859)) (node (node (lf 5436088337) (lf 1117004865827897420) (lf 5436088337) (lf 5436088337)) (node (lf 5033730115) (lf 828753595062485030) (lf 5033730115) (lf 5033730115)) (lf 62129856929895) (lf 981868290106933272)) (node (node (lf 990895282651824268) (lf 137997836304392) (lf 990895282651824268) (lf 990895282651824268)) (lf 14027399305) (lf 1810621) (lf 8633941012189639344172)) (node (node (lf 58827831877675) (lf 138000118300714) (lf 58827831877675) (lf 58827831877675)) (lf 48933972254741) (lf 3391797) (lf 8633941017687197483062))) (node (node (node (lf 11074084997) (lf 8634085138372831739968) (lf 11074084997) (lf 11074084997)) (node (lf 12416639157) (lf 738667310608580620) (lf 12416639157) (lf 12416639157)) (lf 7181475939) (lf 123152819290119)) (node (node (lf 117108525670547) (lf 1035944470044786772) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926090784102505085681668) (lf 828755795830571050) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974947) (lf 9150395794262824747036)) (node (node (lf 15235063971) (lf 1130514566540247052) (lf 15235063971) (lf 15235063971)) (lf 44535388872717) (lf 3195139) (lf 7822284277342989189172)) (node (node (lf 97318390292645) (lf 138002668585022) (lf 97318390292645) (lf 97318390292645)) (lf 12618104419557713788998) (lf 3227973) (lf 9150593966940080570422))) (node (node (node (lf 9740205143286557491204) (lf 9150503904843137646664) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1414164371814629418) (lf 738671708655091732) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9003074083391570215076) (lf 9150395792063801491480)) (node (node (lf 14429659283) (lf 1053959969005453398) (lf 14429659283) (lf 14429659283)) (node (lf 56630687899719) (lf 7305793459875714990136) (lf 56630687899719) (lf 56630687899719)) (lf 1728691) (lf 8265096193911231774748)) (node (node (lf 12148056197) (lf 138002668584986) (lf 12148056197) (lf 12148056197)) (lf 6375989323) (lf 3244303) (lf 9150539922645040398388)) (node (node (lf 62126769446957) (lf 666607517547266056) (lf 62126769446957) (lf 62126769446957)) (lf 66526426865737) (lf 3391829) (lf 1053947873035026490))) (node (node (node (lf 112711552966797) (lf 1008916276150272072) (lf 112711552966797) (lf 112711552966797)) (node (lf 11732696719620923899950) (lf 101160975794202) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 2040009) (lf 9150485864056349065240)) (node (node (lf 101715094446217) (lf 123153758945376) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933166964745) (lf 891820484265033796) (lf 48933166964745) (lf 48933166964745)) (lf 16712130791) (lf 1026906484464451612)) (node (node (lf 12416589991) (lf 137999715647524) (lf 12416589991) (lf 12416589991)) (lf 123159329734856) (lf 3244321) (lf 98964503134260)) (node (node (lf 12282388643) (lf 7305793433487435923464) (lf 12282388643) (lf 12282388643)) (lf 137453719216338) (lf 3211615) (lf 123152819290170)))) (node (node (node (node (lf 1597603) (lf 954868682575216704) (lf 1597603) (lf 1597603)) (node (lf 1107986675685277862) (lf 666609714825691148) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1843297) (lf 3449251)) (node (node (lf 12013707411) (lf 963886876006727764) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 7674674288259443916838) (lf 14161584323) (lf 14161584323)) (lf 69826572574823) (lf 1026904285441196056)) (node (node (lf 35736342700049) (lf 137997836599304) (lf 35736342700049) (lf 35736342700049)) (lf 99739700883462732043010058) (lf 69826438225983) (lf 900814491930394668)) (node (node (lf 129204227498147) (lf 138000118513706) (lf 129204227498147) (lf 129204227498147)) (lf 1531272257522401300) (lf 3522869) (lf 900819988549009462))) (node (node (node (lf 13221601413) (lf 1026926275673751616) (lf 13221601413) (lf 13221601413)) (node (lf 12416639129) (lf 7231952416195958210572) (lf 12416639129) (lf 12416639129)) (lf 15369789635) (lf 7379400274593406222360)) (node (node (lf 117110136316053) (lf 1053958869493825620) (lf 117110136316053) (lf 117110136316053)) (node (lf 117111478853765) (lf 882798991359115306) (lf 117111478853765) (lf 117111478853765)) (lf 811059) (lf 1008892084880883740)) (node (node (lf 8338730055520019054755) (lf 137998641659924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 112713566560397) (lf 3350935) (lf 8486367063997741006900)) (node (node (lf 8707709976289488486540) (lf 1130534361507938372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 48934106603593) (lf 3227975) (lf 1035927977370370102))) (node (node (node (lf 109961364447364) (lf 954873079682203720) (lf 109961364447364) (lf 109961364447364)) (node (lf 12953559213) (lf 792714904183635988) (lf 12953559213) (lf 12953559213)) (lf 13208400238163494748198) (lf 819738703521300504)) (node (node (lf 14429905043) (lf 8412724223781565628506) (lf 14429905043) (lf 14429905043)) (node (lf 127008023044291) (lf 7674737348549831868472) (lf 127008023044291) (lf 127008023044291)) (lf 2007253) (lf 9150539909450900865052)) (node (node (lf 125906229436549) (lf 137999849668640) (lf 125906229436549) (lf 125906229436549)) (lf 7449862223) (lf 3178773) (lf 981883683269722164)) (node (node (lf 11216124835161333678096) (lf 7231871349203642138632) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 53332287234073) (lf 3539285) (lf 1008916274136809530))) (node (node (node (lf 112161730035853) (lf 1035937872975020104) (lf 112161730035853) (lf 112161730035853)) (node (lf 35738356162593) (lf 96762929217568) (lf 35738356162593) (lf 35738356162593)) (lf 1630363545429098538) (lf 8265096191712208519192)) (node (node (lf 10404224881745549475850) (lf 1117018059967430756) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 48933703852041) (lf 936856480941473860) (lf 48933703852041) (lf 48933703852041)) (lf 16577781943) (lf 1053928083168247836)) (node (node (lf 1368201) (lf 1130500274633703462) (lf 1368201) (lf 1368201)) (lf 1728595) (lf 3227943) (lf 981884780365168694)) (node (node (lf 1387139475112869924) (lf 8781532959386884407304) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14832853149) (lf 3375461) (lf 126452293746746)))) (node (node (node (node (lf 2483101701) (lf 8412697187890150195264) (lf 2483101701) (lf 2483101701)) (node (lf 66524279136309) (lf 7674512144379207122956) (lf 66524279136309) (lf 66524279136309)) (lf 6510338081) (lf 3219847)) (node (node (lf 29139004497941) (lf 9150566961834990714964) (lf 29139004497941) (lf 29139004497941)) (node (lf 15235342531) (lf 882796790993633318) (lf 15235342531) (lf 15235342531)) (lf 69826438291535) (lf 1116976278525575192)) (node (node (lf 10625756967207516176400) (lf 1130534357481406472) (lf 10625756967207516176400) (lf 10625756967207516176400)) (lf 119860459299010) (lf 1040449) (lf 1053936879261270060)) (node (node (lf 15704875170) (lf 138000520953904) (lf 15704875170) (lf 15704875170)) (lf 1098999269653364932) (lf 3440955) (lf 918834387998048310))) (node (node (node (lf 7231862348606289805445) (lf 1035933474928508992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416622745) (lf 76971720032268) (lf 12416622745) (lf 12416622745)) (lf 1876069) (lf 702645112269930520)) (node (node (lf 117110136283269) (lf 981902374027870294) (lf 117110136283269) (lf 117110136283269)) (node (lf 125908377182341) (lf 882802288551772208) (lf 125908377182341) (lf 125908377182341)) (lf 2023651) (lf 864776897878818844)) (node (node (lf 11611185315) (lf 137999849668634) (lf 11611185315) (lf 11611185315)) (lf 8707854109071898132676) (lf 3260681) (lf 7822320306140008218676)) (node (node (lf 3288719399) (lf 138002265997386) (lf 3288719399) (lf 3288719399)) (lf 66526963769431) (lf 3162443) (lf 100064014762038))) (node (node (node (lf 614411) (lf 8265105225299742343240) (lf 614411) (lf 614411)) (node (lf 12684992669) (lf 891794095985967124) (lf 12684992669) (lf 12684992669)) (lf 16577781959) (lf 9150449835259330035736)) (node (node (lf 18143619751945) (lf 1117012562409291866) (lf 18143619751945) (lf 18143619751945)) (node (lf 126458200129735) (lf 101161378709560) (lf 126458200129735) (lf 126458200129735)) (lf 8121147495) (lf 963856089681149980)) (node (node (lf 10847144907794593103878) (lf 138001863180320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62128917192781) (lf 3162395) (lf 1026919678603984948)) (node (node (lf 3691421747) (lf 7305703361494888349704) (lf 3691421747) (lf 3691421747)) (lf 103972048137830297584074776) (lf 3227993) (lf 1008922871206674490))) (node (node (node (lf 1140957193) (lf 1117002666804641864) (lf 1140957193) (lf 1140957193)) (node (lf 4362543153) (lf 765702102512386084) (lf 4362543153) (lf 4362543153)) (lf 9224444023324234498218) (lf 9150539907251877609496)) (node (node (lf 18143888236565) (lf 1117019159479058534) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 936857580453101638) (lf 13490512069) (lf 13490512069)) (lf 136905708437688) (lf 819749694074175532)) (node (node (lf 1515685) (lf 1130511269750145062) (lf 1515685) (lf 1515685)) (lf 14430150867) (lf 3195179) (lf 1053942375476838454)) (node (node (lf 103915996995749) (lf 8781541966586139164680) (lf 103915996995749) (lf 103915996995749)) (lf 14832804045) (lf 3539301) (lf 8456634426))))) (node (node (node (node (node (lf 548883) (lf 900825487046672448) (lf 548883) (lf 548883)) (node (lf 9002857885867424759956) (lf 666609712409772044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825498701911) (lf 3285391)) (node (node (lf 3288473609) (lf 9150593979034708475980) (lf 3288473609) (lf 3288473609)) (node (lf 106115490054320) (lf 891802892078989348) (lf 106115490054320) (lf 106115490054320)) (lf 15906676941) (lf 9150548914451132366872)) (node (node (lf 1279038238836817932) (lf 1117021358905032810) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14027399365) (lf 114355518242896) (lf 14027399365) (lf 14027399365)) (lf 2056381) (lf 864785690750566444)) (node (node (lf 1515657) (lf 1130534359494672422) (lf 1515657) (lf 1515657)) (lf 14430134419) (lf 3244337) (lf 8265006136212335362102))) (node (node (node (lf 4630683653) (lf 981890280339488832) (lf 4630683653) (lf 4630683653)) (node (lf 66524279119897) (lf 76971719737356) (lf 66524279119897) (lf 66524279119897)) (lf 15101296848) (lf 105560632983563)) (node (node (lf 83418980732527781374738436) (lf 1026937270790029396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55531042054213) (lf 6789194546121779052586) (lf 55531042054213) (lf 55531042054213)) (lf 16040935654) (lf 8412526031313100505116)) (node (node (lf 3422871587) (lf 1130494775330652172) (lf 3422871587) (lf 3422871587)) (lf 44535388921925) (lf 925761) (lf 819754095744565300)) (node (node (lf 26941055082509) (lf 138001057824824) (lf 26941055082509) (lf 26941055082509)) (lf 1761367) (lf 3547567) (lf 963870384271835190))) (node (node (node (lf 9739988966106397196292) (lf 105561572900928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 136902151184537) (lf 1071938082556821524) (lf 136902151184537) (lf 136902151184537)) (lf 195719848296484) (lf 8412526029114077249560)) (node (node (lf 7822230220957683957892) (lf 1026938370301657174) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8412670172895966150788) (lf 891809489148756016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056371) (lf 900805695837372444)) (node (node (lf 12148121765) (lf 138001863180314) (lf 12148121765) (lf 12148121765)) (lf 6376005711) (lf 3326221) (lf 8412670159695316156468)) (node (node (lf 7449468967) (lf 138004682096728) (lf 7449468967) (lf 7449468967)) (lf 53332287332425) (lf 3260753) (lf 981890277923356730))) (node (node (node (lf 81000834017446539126980612) (lf 981894678385999944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823216705591) (lf 828753594659684378) (lf 69823216705591) (lf 69823216705591)) (lf 1892553) (lf 8265042148516679974936)) (node (node (lf 10268876937) (lf 1035951067114553440) (lf 10268876937) (lf 10268876937)) (node (lf 40136939708425) (lf 111056580591678) (lf 40136939708425) (lf 40136939708425)) (lf 8523800631) (lf 1008892085954936860)) (node (node (lf 11879637157) (lf 138004682096672) (lf 11879637157) (lf 11879637157)) (lf 101553901350691461298454544) (lf 3522845) (lf 1053941276368257076)) (node (node (lf 12282405043) (lf 882780298319216648) (lf 12282405043) (lf 12282405043)) (lf 1558297154224275482) (lf 3440987) (lf 1008926169741606970)))) (node (node (node (node (lf 1597573) (lf 8265096213702441074752) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 6272559594774731063308) (lf 1499191) (lf 1499191)) (lf 12913288357932669026382) (lf 3252619)) (node (node (lf 5436219409) (lf 112158642667596) (lf 5436219409) (lf 5436219409)) (node (lf 5033746499) (lf 7231952430489609371686) (lf 5033746499) (lf 5033746499)) (lf 69826572574827) (lf 8486511163792654336024)) (node (node (lf 35736342732825) (lf 137997836353544) (lf 35736342732825) (lf 35736342732825)) (lf 1663051) (lf 1126034063100707004) (lf 864785693971841068)) (node (node (lf 90067113590792198824411146) (lf 1130511270018580522) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1531272257522516036) (lf 3424565) (lf 864791191529979958))) (node (node (node (lf 13221568645) (lf 1008911877164236864) (lf 13221568645) (lf 13221568645)) (node (lf 12953526455) (lf 6789149493632830849036) (lf 12953526455) (lf 12953526455)) (lf 6778806339) (lf 136347495825419)) (node (node (lf 117110136283283) (lf 9150621005030519259220) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747289283) (lf 93464394448938) (lf 117111747289283) (lf 117111747289283)) (lf 974931) (lf 810733703289798684)) (node (node (lf 11476983971) (lf 137998105296908) (lf 11476983971) (lf 11476983971)) (lf 114912724082885) (lf 3252619) (lf 7896071253637961613364)) (node (node (lf 97318390292621) (lf 16845094974) (lf 97318390292621) (lf 97318390292621)) (lf 14430134471) (lf 3342661) (lf 1008906380545622070))) (node (node (node (lf 9740205143287027277830) (lf 918844283602698312) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1414164371814629402) (lf 6789149498030877360148) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1892455) (lf 810731504266543128)) (node (node (lf 1499289) (lf 1117010363386036310) (lf 1499289) (lf 1499289)) (node (lf 98530627489893313900199942) (lf 7453367412465659838520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224480056518695862450) (lf 8412670146501176623132)) (node (node (lf 15369412773) (lf 16845094938) (lf 15369412773) (lf 15369412773)) (lf 7449731147) (lf 3260687) (lf 954862085505450036)) (node (node (lf 11215908654132681342992) (lf 891787497707929608) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 48933972287513) (lf 3424597) (lf 105560632983610))) (node (node (node (lf 94568470126724) (lf 1026930673720262728) (lf 94568470126724) (lf 94568470126724)) (node (lf 1581121) (lf 5906087962) (lf 1581121) (lf 1581121)) (lf 136354878750920) (lf 900803496814116888)) (node (node (lf 101165338624136) (lf 1117015861346893920) (lf 101165338624136) (lf 101165338624136)) (node (lf 48933703852101) (lf 891820484667686980) (lf 48933703852101) (lf 48933703852101)) (lf 16712130775) (lf 1026906485403975708)) (node (node (lf 1450151) (lf 137999715909668) (lf 1450151) (lf 1450151)) (lf 14027423944) (lf 3277089) (lf 1116991672091082804)) (node (node (lf 12282388627) (lf 7674728314962298044424) (lf 12282388627) (lf 12282388627)) (lf 15101305051) (lf 3277151) (lf 1117015860944044090)))) (node (node (node (node (lf 106663500726404) (lf 963875880890449984) (lf 106663500726404) (lf 106663500726404)) (node (lf 1515577) (lf 7231790286609372577804) (lf 1515577) (lf 1515577)) (lf 53332690018385) (lf 3473785)) (node (node (lf 14161191059) (lf 9150548947436481200212) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 828753596807315494) (lf 15235326147) (lf 15235326147)) (lf 69826572574799) (lf 9150611964845915668504)) (node (node (lf 53330676293657) (lf 1130514566271811592) (lf 53330676293657) (lf 53330676293657)) (lf 99740291179273090748661770) (lf 1040505) (lf 963864885774172204)) (node (node (lf 11544125602) (lf 138000118562858) (lf 11544125602) (lf 11544125602)) (lf 121510330785941) (lf 3359031) (lf 900819989488533558))) (node (node (node (lf 11074183301) (lf 9150611986836148224064) (lf 11074183301) (lf 11074183301)) (node (lf 16711622839) (lf 7453313345080875483148) (lf 16711622839) (lf 16711622839)) (lf 15369789603) (lf 7895909108658213191704)) (node (node (lf 99516339626117) (lf 1117009263874408532) (lf 99516339626117) (lf 99516339626117)) (node (lf 125908377247941) (lf 891806190613872682) (lf 125908377247941) (lf 125908377247941)) (lf 679987) (lf 85770363158556)) (node (node (lf 1351717) (lf 1130534358286712852) (lf 1351717) (lf 1351717)) (lf 114912724033677) (lf 3178761) (lf 864790092018352180)) (node (node (lf 8707709974640019669132) (lf 1130517868967493702) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 66526426882133) (lf 3260743) (lf 1035927978309894198))) (node (node (node (lf 106507) (lf 9150539933640156676168) (lf 106507) (lf 106507)) (node (lf 12953559197) (lf 7231952420594004721684) (lf 12953559197) (lf 12953559197)) (lf 15504007367) (lf 1008889885857628184)) (node (node (lf 1761463) (lf 1008926170815397978) (lf 1761463) (lf 1761463)) (node (lf 117661167575234) (lf 891813887195267128) (lf 117661167575234) (lf 117661167575234)) (lf 2007221) (lf 954848891365916700)) (node (node (lf 8412526040113556504708) (lf 138000118136864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1712209) (lf 3195157) (lf 1008905280094470196)) (node (node (lf 12953460909) (lf 7305658325498614562824) (lf 12953460909) (lf 12953460909)) (lf 66526963769369) (lf 3359063) (lf 109958679560250))) (node (node (node (lf 918828892453707908) (lf 1035937873914544200) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362592305) (lf 101160975794208) (lf 4362592305) (lf 4362592305)) (lf 1630361895557480490) (lf 8412670144302153367576)) (node (node (lf 10404368996933625331722) (lf 125352782200932) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12101460473106039095364) (lf 107758448476228) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16577650871) (lf 1116978477548830748)) (node (node (lf 11879620745) (lf 1103483074916057126) (lf 11879620745) (lf 11879620745)) (lf 5839167571) (lf 3260711) (lf 1008906378532044854)) (node (node (lf 1387139475112869908) (lf 7674737322161552801800) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15101305045) (lf 3391845) (lf 128650377510970)))) (node (node (node (node (lf 4630585349) (lf 8486484164185122619456) (lf 4630585349) (lf 4630585349)) (node (lf 35737953558553) (lf 666609716570521612) (lf 35737953558553) (lf 35737953558553)) (lf 53332287299617) (lf 3416479)) (node (node (lf 46731190542357) (lf 8486511196778003169364) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 91265371193382) (lf 1613893) (lf 1613893)) (lf 69826438291503) (lf 83571340345368)) (node (node (lf 1335331) (lf 1130484879725854732) (lf 1335331) (lf 1335331)) (lf 128656552321218) (lf 991345) (lf 1116987273641852972)) (node (node (lf 1417261) (lf 1130512369932877872) (lf 1417261) (lf 1417261)) (lf 1098999269653364884) (lf 3506491) (lf 8265096208204882935862))) (node (node (node (lf 73735) (lf 1035933475868033088) (lf 73735) (lf 73735)) (node (lf 16711622837) (lf 1071933684510605324) (lf 16711622837) (lf 16711622837)) (lf 195719848542276) (lf 9150287705672744402968)) (node (node (lf 6641530511650192507012) (lf 9150566962934502342742) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8412670172896167502018) (lf 96762929332272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023635) (lf 9150449837458353291292)) (node (node (lf 12148056227) (lf 138000118136858) (lf 12148056227) (lf 12148056227)) (lf 8707854107422429315212) (lf 3326217) (lf 8265042163909842763828)) (node (node (lf 4228259887) (lf 138002266046538) (lf 4228259887) (lf 4228259887)) (lf 53332287348761) (lf 3195211) (lf 1116992771602710582))) (node (node (node (lf 1155085) (lf 963880278936961096) (lf 1155085) (lf 1155085)) (node (lf 864795044384964764) (lf 81370169409556) (lf 864795044384964764) (lf 864795044384964764)) (lf 9076870067985174806694) (lf 864774699795087384)) (node (node (lf 48930482233365) (lf 119855224062042) (lf 48930482233365) (lf 48930482233365)) (node (lf 126458200121538) (lf 1071957873766629432) (lf 126458200121538) (lf 126458200121538)) (lf 8121147479) (lf 9150548916650155622428)) (node (node (lf 10847144912193109417990) (lf 138001997414432) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 62128917192777) (lf 3195163) (lf 9150611980239078457396)) (node (node (lf 3959857203) (lf 7231952413996934955016) (lf 3959857203) (lf 3959857203)) (lf 103972048137830297449857048) (lf 3277145) (lf 1053958868151468090))) (node (node (node (lf 2214731789) (lf 109959619412040) (lf 2214731789) (lf 2214731789)) (node (lf 106115490054320) (lf 792723700276658212) (lf 106115490054320) (lf 106115490054320)) (lf 9224435015574619766954) (lf 954846692342661144)) (node (node (lf 18143888236557) (lf 126452293828710) (lf 18143888236557) (lf 18143888236557)) (node (lf 110514274869385) (lf 108857960104006) (lf 110514274869385) (lf 110514274869385)) (lf 2056427) (lf 7084369473998944649260)) (node (node (lf 1351817) (lf 1130512369261789222) (lf 1351817) (lf 1351817)) (lf 14698586323) (lf 3457325) (lf 1116992771199549494)) (node (node (lf 99517816152213) (lf 936823495189987336) (lf 99517816152213) (lf 99517816152213)) (lf 14832803997) (lf 3359079) (lf 136347898544186))))))
set_option maxRecDepth 524288 in
private def p16554 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfc02c807b0a9e181c2d1851106420c9459885490c3617042a089ad0a2a092c13587f50fe2044c20d8b8308a2260a4d6c9ad1352106c17583608a23140427f87e9173614444d54b9b8a2a092c13c826a8fd3140427f87e912b52e6628084ff010a021c03e80891272256c4b2896712b2248c4b181af16b6255c3f4c961049611cc1f187e896af2d5c0ae451187c611cc2884b778a0213fc1a7835316ed2e5e0e3803f010e01ec2a4854d0c36183c2c1857503aa0574246844f0a65187e16c82e10095183630f860d09711dd6280877504c209943f547858a021e1441382670f8d2e5601f8b8e972714ec2c3449d89fe047c092849c809f00fc0274b8f803a011a5c4c01901fe018a5c3c1c303762672253c2e705a1116e27f845b094d2dc627f8b5502b62dc44ab47a986aa2d323bac5010f52098c3ba4b7792c22cc44af496b8c0e168a4a9c957035a254a2d8c4ff12d616c44c44b2f965e25420d6c12903592cbe12589988b5b183c2d641af89fe06bc0cc4b2b96ee01ea0d6c4ff035a066a479c51711ed233601f807d00c601243dcc53b0a891e3602d818e8b37187c2cd477d8a2e233238ec5c90b4a151a2f8c519108514d629a85c88a6317c4298470d8c0e153a2f2c61f0bc915462a8807a8b9b187c2e6470983be07da380c1df049d15ee0b989a6893b06744c641698af62cac0e7416789fe1df20acc70102ce05a40ac893c82d3251428384ff16ce05a424e87090e3a098c5ae870c893b141c281816b036505a64a089450a0e140c27f849d036605a44a1827f04e21df63c687cc893b13fc3dc870882b31c0428381590506127449c4625808213fc5aa815b16e224fa24ec93d00821c044a08945037e059c27f827501161f343128843039e2d4c13385870c1e15d40af8933093a2542380c1670efa131c25d89450e02075c3c68183170d1c064a2877d098e12ec27f871d04c6099c3868701045e2e1a3dcc71d04ce1c023c6c4ff0f1a098413388428f1b13fc3dc82630f191fe629389048efb13fc38481d70f9a060c3fc894482cf2e4c4798183128a13fc0cf89430ff21f340cc893f02ce2cbc108893b171e24f20b3c4ff033e25143fc8199127e131c25d877d1712059c10a47f98ff2131c25d84ff04ca2e1c3be4b93928223cc27f85070fee073414187cc9723147c4824b8f834205bc4a04b8d83be07d20b6c16902da25b40d0899c907720ec4d54b8b93560d3c4d84b8582d625b2479c94511e6067c27f8199127d23ce4798b8504c62e240be8b8902f22e2428384c7097613fc13f878d02d608525c4c4c7097624ec0d0894103062e1c28384ff05021e325c2c4ff0f722e1449d81a11282060c26384bb170f05bc10a4b858a0e131c25d84ff02fa08544a18167128209fc138884291e713fc1338261108623cc0be8b2f8a0e09fc4a18167042224f2479c4c709fe24ec59781a10ed2250409c88f3030611a44a1821d120d2c8e49f8473129524d6591890c926713fc251491f926a24cc48f80fd124124ce08180ff126524d649a89390202248a4c8c50109fe264c59889909707140427f832110760c9400c80649703183c2ba49b78ada14ee307853a92ff140427f834f06a62604598897e8b3318842cc483b8a0213fc598832112560cc44db453389fe20ec29984951085150e30e854296a32d440e84b7f8a0213fc49e894b08a22cc44a44b5f8882236e25c8b5f0be9144628888da96fb15cc5bdc61d0af92de607f807b00ca2dde2a4861b0a81154e014806e8a6b01ec29a855296eb153403d4b738c1e16d25b8c11f03392dbe092815c96b7140427f8b5a96db1144168499f8a0213fc1a7835313422cc44cf4b6b966226e22c4c9491662252a0e9c1d300f5161603181cf0a8618742c2453389fe211c42084991079074e2a881d30a6616225b4c05900b624fa5a5c04700f62d2c29b4b6789fe04be097819c96cb18742af45b182520672297c61b0b6114ae1a2804300f615242a6852b0a5e17042da836108060b3a5b1c0e700a92d862b585578c3a155a5afc6210c152d76117828696b70cc41904b598a6615e2302c61f0c092d5e2bc807b0a6615425aac12502b52d4e0e78b5180f6160c5a5c61b0a91023e28084ff011e073c2c1852b0a9201ec1a18345169524de07d80fd01fe24dc4988b4f806201ba5a6c50109fe0d441a68b4b93762cc44e04b49968a2d1e39185190e3d2d1628b851f0e412d0e26a82b307fa0e7259ecb3d0b312d0626a84fc967f03c4082458d8c3e1632119c4f109a208cc27e45978c42165a59ec6210b1518561bc83908b9f18542e745e38c42178a1d5c3ab0baf172c31085d68ac7158c2c7c6150b1d2cee1bd83e69673095c2874b37876a2cd61bb838e96670a6418e4b3185320c8a597c4d70476094c1024b2d812602fa2b8c1d10ae22cae30d858296530954287445785b204b622b845d099d04ae095812d099d2c9e1a183648bd7186c2f54b25812603021a0c3f906811fe627f87f88287050c00b4b23922e0f8c48d4b1b85262c6a590c2fb163f0a4416c4b1d8612015258dc32f06392c6618182d6962f0c0c1b9414582aa051400b4b15880209742874b13825e065a2fbc61f0bed2c461fc850e961f0e041c1801689271244249807a961b04bc0b243e586f60f92443c3bb06b20bda1adc35b06be221a17bc2cd05ed) (q (ReplayFast.packedGroup 6 0x71e13a815d069e03ac49780ff0a261b020aec501139224c41f180ff0d71045e000891d121e071c48d411580820572075c15900b214041f18515035a209c075868d022e0454207807b0e1a17ba209c54f00f50c4e00085011222244c487893504960c4a0d7c3e3030e06b628384c70976085413f82d0823f13fc0e88945129624f402e8041038a24cc08f8951035a06bc0cc834f127624840cf80230826108c03f893888270004486832506560ca44a3894d06120dba0e8c1d10002104a0e8c00103a2061448b41d19266061400085070a0a247449a891b121e074448881af0216071e0e3890a88472cac0334413830a2452190c52f0a6d0c4e13a87c685a31dd43c2428984ea1e1213bc235042909ae4cf89a483a7114c306860083a3140412585150fd507360e08b54838f03fc08841b58c3a16fa0cec03f00f6152430d85370096000c5ab416d8a0213fc191416785e20d820acc1bf038a25d2047c1c900f6152430d808e81f30064033408f8b0609dc0ea400189fe023c03e8089000224844a68b5b09460562000c08f010a01f4491808912c62d6c0008b6712ae03e44b387e912c9023e000816f011d05660008b67023f056459189508223140428a83e30dc9038629d85c4811f023c4ce8001011e03844cf845b134903860008b6716d2023c4c481c3007e01ec2a786070b46023c4a0800108b626944ac89a316ce26240e1824b0a2a09ac13981731335023e000845b011e256c08f800116ce04440478b69007e141c27f896716ee01ec2a6893912ae0a0c307824b0fa61f342da847301c1047e047827712b503865bb803f0a0213fc24c896116620c8c4af828905260b44173895c811f0004047827504f615ea047c00109fe128c283828302da03845b3811116d200fc2808503033a059c4a88999165e047c3e387cd036a2d4c0478313138a2d6c4e0416780022d9c5b4803f02cd06760008b6716d200fc4d8816796a613fc2488497108503860008b6701c226340d08b8481c3073427f84a300022d9c07087cd02ce2cbc0b1853281c3073427f84a300022d9c07087d3091e26640d0816b12e1038627f84a300022d9c5b4803f165e0634249854902e605ac30d898b12d214dc0708b8e82db141c00084ff09460a0c5b3819d02da211c3e78841031a26644c68515132d05b65b3827504f626340b689a6833b00045b384ff094604442838283007e141428181c704ea06744a2805f01fe042c0da86a2838f2da427f81d3108e1f3c420849b165e26c20cec275136206741a4834f06a620ea0cec00116ce2da401f8b50831f152403d411f84ea092c3834111970e06fc4c640f988b6000627f84a3000103d628084ff069a0d442c44001800203d40e381c912f503d64c381c5136100065cc803f09fe04444c3895112ce26c44e48b4d00b201ec2a4861b0a6e00044cc819d025225c45ca80e3138d00064a88059007e2d3403d854b0c3a15f42af850109fe092c092818f033e24dc07a80f9000e00041f189c116620c8419189bb064a0a4c5bc89b512620b9c5ad852b138904465cc850109fe04444c289af129e047c4cb824b03a20d3c1a98b6b137d074608f8997024a253c02c803f0a0213fc03d854b0a9a1874307857d0b6a064c23989bf16620c8c4dc82890526114425389b2823f253c02c803f0a0213fc0ce8015023e04a4191896f137e00741a78b5700f6113c22885491372186c2e04111973200fc283850106aa044414184230c3e016403d854d0c1e16d428881d112aa25ec4c089750a2a104a0e8c1d10a0e0a0c28084ff023e048424e819d0b6214544ab8993082709d41f1882683a30d5401f805900f6153c30385ef0a9a183c2ba85490c36160c283828316ae056c228820f03a21454492892712c20f8c3ba41d1889e0d5427f89ab135226344ce83e3033a066400a819f05be07441d384950825249628a892704ea24943ba492780b20d542808827172e24961f189a08c3f141c141835509fe24f44a28939128224fc28a8275033a18ac08f8b968847141c088828306aa016c211893d128a24e44a0812504ea2e5a088c355173200fc28084ff0222056449e861f16d224fc591807b08e62cc4191854d16fe252414482930c1e251c2da84a68c3f00fc27f819d035e005408f892100ae006403d8b570a92113c228861b1292170629b861e82230d545cc803f09fe016403d85490a9a153c30d860f0c0e14dc2da85750bde108c288811112aa256c4b0895712a614541f1819d172a104c0088b7101b60e9c10780d882230d545cc803f00b201ec2a6860f0b6a108c288854f0c0e17bc2a4861b0a6e150427f85c10a2a04441f18993033206bc0cf8b891259170602c84ff131a06640d7819f171224a2088cb99081e10644ca85070a0a14040d781ad02161b9408880ff172a2492288c03f0a0213fc1878323002a0a24149819d131e25cc2e0899088470d545cc803f00b201ec2a786070b46153430785750b6a152430d85410a02130c25d84ff0a222cc4190832308be0c94144842305260d5c5ad8983124e26b449580ff1705249e02c897d124e007c07f8064935b00fc2288b6e930700fc4aa895f12ba170622884a68847140427f8355007e016403d854f0c0e168c288832305122cc42a6860f0b6a108c4aa896312be0bac5b644238a0a108c27f850106aa) (ReplayFast.packedGroup 6 0x40c07e8a2692670cbc58d89318b6a0b02497c10300fe01922b0c3ff0b5d14d6253856086cb14d41b2492d8242056a495c49508a524a649489e105e62b32494c2ed05ca277a493c13903f624963c2844684030804287492388c60b12490c58d03f5247e1fe85ae8a230484288491d8272111a48dc42b087d2466244850e922f02841ca491589e208e40d645e184ba1782312c6250e11244e29e85b705d60b3c00280488a2306f4288491185160b94167490f87fe0832486c3610097012c2e2490b80520152466c29306391d1e15e803705111b3e24e861909f519de3a386770c7202843674677813a028c33b47478c8e1a9c04f8746908b13c411b81ac908710b421f44af895e12c4346483b854a10fa410c4f707611fae01a80768fd310b422085b98b7217f23e6c4bf03591f1e1b484268f53292452180ff14251e1622f85908eeb077404e81f68e1b07740fb46e587ee16ba360c42d08811a8e27582128baf175c1c84311862211da346c3910c5307dc312c49d0ba9188e124860a8c43091c305461f88be10fa30eca6f14f203fc51e461b84ae0a02307c50d050d18360808a2a8c1713bc0d64133826204cc267455f8522157a228c45105a5182618f832307e60322303c05d069a063a301c0b3038d17fe09481968bf300b402a45f38a3e145c43f45ef8bd217bc28c851d108917be4848527109117a628f85170a46211a031c7b900c50a5601382948bc31004036810c848309040e845df87ee10822eec42b0881113622685f48ba710ac5af45c987f610822e0c3f7041903261c2833c8187032400580c28b7f0dfc10645bd848e06b2164c29905b10afe15f800f059116ee01a833505260b022dcc49d03e916d61f8837f069d12ce2e685f7087e12cc1c745b186fa08b22d7c37d069d16ae12981d08b4f0adc14442d187e60c6c16845a5886e10d400b45a386fe0b422cac0bb04151626058834e820f028c0834585829e06ba128c1df04a109fe0eb827e8b070de41f44581806a01c22bfc57f158e0bcc561457f85ce0bb4562457d805201c22bdc48b067d15e61c283ef05a114b6240852c8aeb0ffc287456f853a0a6c267456784b606ba2b2c37d041909a64b5826883cf079c0d7455f85fa0b622aec347031d15663dc806481d303a405f454f89060c4a222c42b0889153603e8019008d152e1be8b428a93107c1b0454385160b3a299c30b058114c608c80650a8615aa02bc057058914b62198312809f013c07083608a570bd420f804f136e046228ac1df0499144e196806482bb0ddc0ae4297883e046214ac38d014d06ee1fe850e825704ac0ab404b8a76012a0aec3a10b15048e14882c480b7016c0d0812302b9015e14b8295099d008e0de80810046069c02b415d8376057202bc0570b0914460208b5682cf02240b344fd80ae233207cc05701f1012e01f804a808f00fc023404d807e0132024c03f0091056e020815a80cf015c033419180b6064207bc05901ed018e02b8062862f017418b42cf80860b3a169c04305a5057e020815e862b017418a406580ae01920c9c05b032512e630785dc894f183c2ac418f8c36063a251c61b0b7912762d385948937169c2c044978b4e159a249c5f30bd112462f985d288ff17cc2dd447d8be6159223dc6090b71117e30485f8874318841d0445b8c42180a226c6210bfd108e2d285e0881f16942e443ed8b4a16ba1f5c6070bbd0e96303856e8013187400443a38c3a16aa1d0c60b09710026296800884d3092c0e18268839b01040e6439f89de2d02104c4d70411082e26b820a873b13fc23e434f89aa0e7a19ec50107d90c4e27f847e85a314041f5428989a61132135c4d5074908b626a83a0841b13541ce420789aa0e8a102c4ff08f5074626b8206838f135c10641af89ae08120d6c4d109f905ee14c82d68003000448c4169800224320aec169032105660718118823f1644304857e8237122c0d9411789160cf2088c61b0ab903d600485310af1023e293811c80f7000403d808f02ea2432076c015058d023e03d808f000205d448a408f80f60744283828302ea2d9c189407b823e023c4a089390116251449e8041129601740ac894f01ea01ec2a6860f0aea03b44a182110c4903b60008187121903ae0178b1c811f023c08f893312b601644ce808b12f601040de8b8b00f6152430d85831362141c14189ab0002245428084ff135e0f8c0bf818712da269c090827b16ae07542468820811f24cc08f81590a0e0a0c0478981134225840208275011603b44df408f8a0e047c14189330002023c489897512b209ac4d289a3008203aa076c9611382016428087a90a2a01ec41387d30a9203c430d8569023610644de408f8a0e047c14189330a0203b4088811704ea023c4c3897f130a0f8c31180ea822f06bc4b2408f8052141c141811700b2022c0208159069e01ec2a4861b0ad2141c14180eb04ea0574047830300aa036c08e8415162d023e1a7804100b2270c255808e82bb130c25d845f13721144289883e822f022c020815900b227243d483e300f606b4144854d041e183c2ba817b02b604844b841118002140448e890f126a246c13a8515104d03b628382830a0a042c08b80ed04ea071c0ae80410c5214544c240ed8a0e141408581170506259c4b283e3022206b4168891f005603b4049822d017d))) (q (q (ReplayFast.packedGroup 6 0x964287485180720b020d1cab1147e068c560427b90a22afc13d8a78913b2d9429c44f79656145c59b44dd935213dc46c415592a61372055c15501551eb60c681a88ee30b3446941a7834e2aa451981a514fd069e3b881a1034e28c23b8ca2d034629f237ec26504c61bf2126c18d0499144e0128512825304a40cd416d82da01ea055c25b0155179e3d68722828b27844d0889c815705143c880aa812f025c2f340ab81560742332c2630ee10cfe332833e8f5b241c0c687fe8f2307a40f5801687af1e4433183d710a51e461e883c90ccd14ae071852a8bcf1f44133879089ef101c45f43878f5a179c4df88a283df13dc1c381ef099d2566266821491432b2c55d827514ed2146138827314e91f0e4ac88508f07228446083b510d11dfe3e182670f05025e13282630efd025604a8097099d232e24284ff0a1d15ee200857a8eef077c0ee877689bb13744654b3796822cdc1e783b50d112d0644c867f0786216259bc863077219ba597c2450c15197e46883c110fd196e32d85270a3a1a7a32dc65b0a32197a595cb2f16560f3c1dc886096632cc428e85190e1d2cc639085270e212cbe44b867d0786215a595c66d076a1a1a492c92503e92c8e28f87bc84431ca4110864e963b10b441d4b1789b6137c4684afd89b613843de48418a3e210223bc18b08ed018e0d3806288ef0c3c23b4acd85220b6a563c4f912cd2b1630984fa8fd307743f449c7938e06ba561c5190e8529be43f851d1009299638f81390ed5290e440851910f928ae470851911b9170e0da85c2944f147429388de9047209c28c882293c30de41bd889693bf0ffc1a744b1896211024e4c2af040d271e09f814d002d27162f189b492c7258c28d852511ed1eae28c87aa93870dd44d1484b85560a9c42549c188fe17ea2b2c3ff0ac922f62028407117906ae09c891d0356126c2fe47e982721fa24bec39312fa210a410c139104126ee234875a8d1b0de43464851937621441df8662937b26f442e83b90ccd26fe1ea88568b67155c2d949bd876a0f3c34049bb87760f5433949b9848603ba4dac37907cd26ce006801505811eb63d685e6935f0f241e683d10ccd256e21b814105111eb61e583cf10d5179e349866d078e19f22dcc5b90f5911d64d7895b0bce11d24d7c9b5136626ba4dac89311460f0442949b3876e0f3442e49af90d60ed44614475912e0eec42b44318862123423a466587ae0ef41e98664867f0cfc1e283d910b90cfe33383c10d010c8e191833e8f5b1eb410c8830928f089c4a3478787fe26ba2dcc21d044a1e1a258c4b10b7126c657a8afd05ce28024d7c0b104d525a604e89688b7f0fc42df49ad856e08324d5c4b503f126a620584051185269e01c82c2934b14a437449a3853e08324d0c377117d05960b28188933f026c0fc499d9102146c435475992561d62259c2ab0965266e04f864e8c5318a41ca495792ae17ea4ccc243050d2586218849912c120860ee81f4870b0e144104635814218d24cbc2a7072926560ee821d03e924ae290892a9327145c45a46eb8a421baa4c8c78503f126362fd85fd093a12444c681f8931f052c0d9498d896e0e4a4abc491072922ee4ab851b0a4222ea3b7c2ab087d1d663b7851b0eb1262e2c689688db30edc36c497f84aa25fa4c4c21d0f61261e1fc8420916f261c28c8517116d261e45c851f1175229645285190a362282452c8b90a4a22924afc9870a3a257a4c3c8150a4622ea3adc75b130e146428b88ea930f1d6c476851f11dd1d6e28d85250a4224223abc9870eae14643ad49878a3614943b649839306261629085230a2e20ca4c1c9830a3a14a447749839092146c418473193061484291873093071d6429487389303004c00780c49083148c420497f83ae06e24bec4910bf525ee309858d0b9a07dc25b83909167075c0a581b8915722cc24a88aa92eb123c24c8874915b123c24c88ac8c83028c050864092b30f2c4ac45e7877a0f4c428458f8b1e179a4b9c973102a146440849738a3a149c45c4971891a22c24b0c2cd08a5211e13187e2905f20bc293852912c120be423851b0a3220ba423c8470a4a20ca4b7c7e30a4e1f1243cc2a7166d1fe629385290ead1cde39885250e6d17c62f8851d0ff121ce43988788be317c4420496d842e06b24b5c2190e1925a610e870c92cf259c28c85171205259e5c889068e77259c28c85270e75259e3b6851d0e6d259628b851f0ed925764ae85190a3e1dba4b1c8e50a32238a4b0c8ed0a3a20ba089c1130209257e28b881292bb1db428b876a92b70f1c1e483b310c125661e383b30cc9255e451851711491bae28b86ea9257145c3ad490d81122432295c0890a550eb626f83ac9227138c49544518112244a0acc08502b10d4e1a984508a27020c28944fd803213f24a2c343128924be010892e81f301f407c462b8a32149c3154935853e17022ebc037018d0eb61bb83ad076e175a1d6c3b706ee0eb2306c9350c1a29924aac3f7069d254e27484df09ca24024a8c87310ee123443d4873892a123c43940638032018a4a7c121038a056a4a6c02b0126039c060494b86fe0cf24a4c29105ad251e32a864f043a1a824a2c28d064e0c524a0c45905b124fe23c860880c701f40318046927b00bc185805492770ff4103493985c628021c7c379071d24de2b9815a926b) (ReplayFast.packedGroup 6 0x12fc2628397040206b2072c48101c90fb601282ad07da01923c5c1390bee16344d584408f1304e42fb858d0e97292c22042398472182a3a4c84b10aa0a94441471189f21d6a33cc9150bdd192606f829481bb037444e456f83be2492060c56f05ad00360068011018118ee31d8679013e028c32446798cf202743a4435186a210641d482cf14620f6a369c26104ce201a312c30106d918261798a33136e0162303c0df052e2d8414a4431831a10c22cac03100e115ae26e88ee8abf00540cb42b9857224ea2aec50d08411546009800f017d150e2a1809f01421aaa2a1c6d3013a1d2a288c6f7013a1daa209c36906810f5e20188d086ab235c45e88de86a7134c48c430d87a60bc44fc42d3814618941ca427589ae22fa139c489051109c612d85948497054c05e820a838b132c25e8214837f095c14141a1811a15720cec41b08210606180817a8097007c178804a82e311942f7416d860e2aa2072c433051101e614883d680b302140718048800728840ce89cb03020b840018a1d037e05b450c80e5141a0d1c02c80db0bf20154505800f05b2113c0b885110e2101660018a1d033a272c504841b068e06fc0728a0d0082285450381c500b2104c1d28079023906760c08003143a0bd450f4181800628740c083471441060650a8003143a06fc0c089cb02e228240728a0d0082071420983a51442106c03c87a9023901e613a827300f228420c0c171000628740df818101ca28340d0819c837f02345044181889e05b450c818113960c140b68a1905b20b7400780d100a906060c080e5141a06860e28a148303113c0b68a190302157c50b4181803e06fa0b6c16d0301063e17185428303000c50e8a091442106c50f84250f520ba41d4866701a221720b6c003143a0d14503805901ca28340208a09011a28540e28b7516e628841708a1f07520b4c1a9844f094a288a03cc1811425000e00189cb141203945068185142206f4045800313960c34510807902e205b203cc35100f228620b6c003139605fc50580e5141a01042a88b5901ca283450a81871426084449640038006285203cc355069a288c0b68a1a8007039450681c5140e28845048059010a1e2c0018a1100f2063c2b481a0831f039450680410c0e063c50d835506a2288c50c830102db0a644a0407984e6060c50940038f1628240428a2104ea06843c58a09010a281c02c8a2101ca28340e280410ad615a41d28b7b031e000c0b68351089e288c03c8a18837f1e2c0728a0d00822d2c0b8c059140d05b61aa8a2080f301e40728a0d069a286c14c82df140e182449f8471141e049412540e5941205b40df89cb02e2284c0728a1e837f1e2c0b641a1823a106450f416d82d6282c3c48175139628540b68173142505b60438271037e05b40cf81a11626283a3d4ca1f0f16272c50480e5030e284a3c5ca1f01c628223c4c16f14211dee2b78b188ef30c0416b4711830a28421ebc2fd12810f4e1e989f105d62bca1e9c2e305ce27fa1c3c38707ae26bc1ec83d30ce9040608087a88e171e2c3fa82610f6d1c1e3d9883904c21fca382c7050f12099c3e4470584ca098c3bc46ff8f160994131877a8dfb1bf437f870704ce1c4237ec6fd0e0a09843854739902a20cc1e4884887eb204c35f80a30e710d8e320867e867b0fd419e427b84f62282125c24b0325012e044804b06c51b4601880c68d5300e40634363864e0d8a1b3c08905ea0d9c07080488c7718ec36880a10d511906320899b0d5d199613286648fcb1e8c3f08261102918363f287a704c2206207fc60d01fd1ee624488b28f5b122c58a411f823e1eb207cc7b901f108a61148732824f145c40c41218242049c0fa4a638a3e1b72525c4b503e928c629785d886430c841a5464f8c96146432748db91b610fa2d4c52f0b51289619b8580822b022408a46ad91ea146447c4673845e0852284c5090841191636a80a10d5918de3228637014619ca4d6c027146115d626a825d0ae9073e1fe89ac82db073c5ca407b82da0a4c03d40e986fa16bc074820c92b31b941fb803904190eae59a8377075504064ac8a250202298a522c3ff040d25660818a2482bf07140af47cb897e25623c5c83f0f96099c3c54a2987fa09aa423c817108e234207fca1f148a03fc5254a25945203f45124b43802202fa5a0c5171657147c34f4b038a2e2b0628f86f8826704cc0cb41cf9726073a074c03901d1252617d894881d3024c0744ab180320122127c6a10a321a720f2c1e5049d2aa6197836e87db0fb42a34297811a0a5a53fc02b165929f601580c485bf0a6416f454985d2152253cc24304ff095413f45ed92160622258c09301b112b6051870c82af12b425840ed807603b40ab436386860d8a054c791002e02a40e8440d881a03dc5b285ec83cf094c0f3423184a6053c0f3422b84620a120f3c22b03cd29de1a6834706aa2c0a53ac3e314cd227600d809101fa021407b889d009124461a8891086970d2c14782ce947f024407b4a3388320562518c28b05ca28b61c682ac92970fc44a549e18ac6041223cc479063d253e0ef83a081eb048407a894e916709544594451868a11422bdc06d0af51f1e1fc87c68b130ffc2c445a7890e169a4dfc3ef01910456178801f0091000e2bb853d008e000c08a49a987ee109a4d0c5f7088d254e0518708917f)) (q (ReplayFast.packedGroup 6 0x2f626680bc8a930fbc210419d868e067205bc08d016d141610d87748217141408544778702216a07ac04101e902de1a28548815702ac05b41b7836e11dc2bd45d5854210bc21f43c98baa0f241de86ca8b9f1484416431f863e0fc2258c2a7054a19c21ecc3cd07b219fa1e0c5170b9d0b5615382a50fb50ae627c8517116e0edc468423d8a2e08f443183b710b108f61e083cd113107a616a8644817b07a405e82b90f21004611e8791002102a61c089c6802302a400889c68133036425880988caf024c07746558dfe1c2a325c0a10ca9191e45483d10d310ec61be83b08c8b13341d845678f5e0f243d140b784b6159c0e380b70f21049e29181268c87028c31442b1856207a405e45d18ba20b541d846418186000a31ec51d106918d64c4875c8c2b148c3e745f3870605022f6c4f9116d0fee1fd8b38846306340788a6a82a3257411885ee828305440a0801683df134c27f843303dd175636c86cc8b730fbc28742078056081a05ec0bd0b71174626d82c3104d173e3f983b7078a19fa2dcc0af002d167e28f88f28b3b028c493440590661014205885c8b27146c434457d83ae17b44bf456387f20dba13ac3f904e915062f98a4286c70d8c3c083630da61f021b1c36304c219943cb420b813a1b3a0a9c2430509050e12c820704160e0c1c0815302850cae195854106520c9c51a4541959e0cb451b432b94722b641958ad0836f09740db452989d218d21e5c3cb133913a6051809f0c8512ce155866084eb122c13a43cb8a3e0f2a15ec4b3158906de245806d036d044e15e8747040d00ce03b87eb00660392082c1130209125e15787c889270a2c156425384a60a02208c257050d082e208820a891f0a9c215876888fb13344aa441d868a0b3a208c4cd040d0fd61bb84e908560a9c46d43e788560b3421f844d12250f2e2908868826704cc18941178afa154c1fc8116877f145c43e439f961e081a1cac5170a3e223a1c9c8170a3a23421bcc255050d0b4e19d85808323238c463840711ed049609281c1032107960f288370d2e088c3af4279880a100c43141bb89aa06ea11cc5190d6108de2a1863d0146192a114c6fb0a321bda112c46d0bdd079611282290c8d044e1d3833f10d60efc336410f891e1fd2083c2ab12ae1dba082c33f0d0e21841ea88c281d310ac41d4097839e13242d3406784ba1574320809700ce26942ae86410e0e019c04b849304aa03a43f78105044616e40698692820b1434082810701361d3a083c8d901e21c242c585930b3211f43808279167d041646c80f10146254c2c585930b3211f408940e98a52025a033c0970a521c1c2ae825d0a1a096407480970926067c03386e311361f9c2368865020a188c345410584460f3c169846911a9019e28680e900ce188c35a87dd0146030c32b8223021e292423682370faa1ddc1e7868c80cf1b5c0788067020a02743118674820b07943cf82390cea088c322406781e20e9c1bc80a3073e158c4a9858b0b26178c2cc847d0922160c1f38659020e0e4c1a6832b004a019c20885eb0a81025e24988930c821574383825d04b20954286809710361aec418882b01d2203c1bc80a3020a11a44144105885611b440182a70ba20e4a04bc70704aa097424988930c8209642868097104a1ae440f80e9101a041440e839508da20021cac42b01460f1c15385d10729041604b870704aa19042348824812f09543ec85250a1a095412c825d012e03a440840978926097412a8525012e1af429280a30c2a172c2ea85e3092e1f3c0788b3f083a26d204bc5250926097412a80970c16085c35e87cf01e2158c4a98419138a162a04bc3cb0c82095432e80d304aa19043e8849304ba1afc078838904b20fd408287010aba025c39c44938aba096412a873704b215743fc41058b3a167c2e7847d0926185408284191369224e12a84650fb315744c141e592d62cf40f241138cb2044c477474f8b5e228a36bc5270dcd1b3e36787088c8309542ae898486c719943ec40138c820d8c36b809d0e9d003e009800f018d158e07889530ac60412443c2550bdd1ade39586b701461f82413c37d0b811d3651388268cfb136c06a80be8c9b136c59686e48c8b1c2408789e08c7f18fc322809f013a1d3231fc67d0c7e028c32645118a221a72033c07f00cd079613081e48e0f26fc12a882e85a70a9c169439f842e182a074c0e9073d1c1638287068cb3098c3804225844a089c32c48838a42147c460486789ba2382304c01f0c11063e1a2818e84970964125485b87fa2722429c0e714fd212e03e8ab090930ea448845a381fa28fa0aac4f902a90fc61f885a289b70df44ac426b87ee09aa085c5070215055626d81549067216c433840710c9204e17d836c8b870d34193841b128a170c0b343d387f2109a186c30d07a60bb417482e513dd0c36186881305e60bbc4fb481395d60bd44f6430d861a2bb23b3c9c1110d187e30f87668ed3174443c409981322552084c09b021113b627685bc8c3f14643b445d18c3e1742186c30d15f50d7e244825503ae263a082c0a302090bde1af82f6893311043c281de891f123c47e84991205123e247849511f51fd64808909091a241a3f9c89907a21a22102c4a504091f0e3e189bd10a619d41e188928f930ff410641df83be07e23d4c1af072f13040d6420189a2) (ReplayFast.packedGroup 6 0x8ac0d38225001a09840aa851f0a2e1a7c37c876d0ffa089c105422b84560892130c67d0dc9069e11281a704b708bc20841a7844a069c2858b5c834f098412d82250512132c25e81a704aa06cc0978672834f098403a825b051210dc0d34261837e0894130825b0fd626cc0d3c19b034d096e38885df044a096c0eb8261845e0de212dc48108660394235846313661b32112c4f90eb6172411242598146094e257897b09f5080e28f84f9116e15044ae83cd040509362a8831e844b11ac11242038a2e080c37c87bd0c26028c4c54241801a259211fc55d05010896112822109f217b41e68540844b0884006851f0a2e22e444786f90f7a1db443f82a303ba0874321422189f208262ef875a8407145c27d87bd043a1db2100c4f9128e08820fec4330d9903e607c854c83d30c6c10241bb8a2e2cac1e881ba838f145c1ec885907a219ba0ddc51f117106be1e6838e8347147c28b88b703460f4434f41a38a3e22e415e839482ff0b341d64179899e04d45874125839a2df409241718a3e1fda0b2c36b15b5053e37486d507661b7a006c00d108a19820a6c7711101051e2f183e481670b34059413f912e22bc16688568253147c30a40bd890606ea006c00d047e198205ac039006207a203bc663096619a2011c02f00a9003605e823b001a006653785190023149c403400d82e208ec0068259002204fc0a7814d00460064250819b08de182c0d78077058a0a4c2f880b505a901de11d81710022053c011846f0c1606bc0bf82dd00ad0066011800d002207f40a6814f02e208ec12c85070a16135c0a380190bde182c0d7817f00af08240bc86fe8033015c00c82be804700440a7800d040605c4371846f0f9a2552008c66104021b8c330860b02e20044234823b001a096412d803900ee1afc0d7801500de05940ba8185004602d605a85270a3204a205ac393076a25ca03bc60b016a0262008c66104021b8c330800d04b6068c4a6823b001a05c433084690dc6182c0d181af038e0b74104801100ed082657089e705da2b8a008c4a102f20a9c0088ae8838f19840e38201872e08220e3c6e30cc205c411d800d04b2096c28581a3129a12940e384bd0359071e1ce8b1303b206220d7c7050caa071c24782608347142c10085c082f30bcc17289e880330b1425e8018828f0b2416c829d040904a640c8839102a123c41f400d8dc6172400640b38856114c22684408023004445688aa815f10e400cc55f0631004645c89711169003600681470f521982006c23b026600343718019002202bc0d7823b02e2198430587a908da06b409b812902f21304120809b00de01dc25080b312e62cc42f886c10bea17ec2cc8491044a0f540d14225854e21e44be896f096e0932059c6fd0caa071c1b185dd0bea0abc2f8845b076a25bc2188846802306bc36b80b3002204fc21c8252803308ec00c813388d217ba00cc23b003201de03b88f70a4e20e203bc5190c79006611d822502e200340d780770dc602bc11d80db057e198430587a9035a05fc0b581790982090416e809b12e604cc1318ae314762b244f38ae1157a2a7400c82ed04fa06f42a186ba84c71d2415382ab0d2504ce1b18133076a09863068519108d071e3f2877f04c609943b94171847605c2057c0b5015d06be0a68602826709841b140b389fe071c0d780b3099a1304265813284a7065c2a741eb86b60cfa099c4d70dae120c09941e986d2120c1a041d18ad622c2006c00d017b08ec112402384f62a0451e8a9f157e1874011400d84a60032054c5270a3a21fa006c23b017a00340e884c1035a00340e381d1029a1e440a781eb01b207a4237400d8152003433042d595ce2abc2398ae8856314042dc42618e0a1954157842b087e03a415382d50f32098440442af8bf612444cb8972817b051c3d485ee81531b8c05480af88fa0742054c6e307ee02bc054820d055e02f404c42af85621612054c4cd015102f605786e30c16209c05e852908dd02f615780bc8cc308ec2f741e9898207a2006c00d047619840ff846502c906ee27f81ba8dff27ac1738ae482cb07640b246e3847620ba366c1970d9919c60878b0a86330c642a7456b8a36227a26ec51b0d35100e26e856b10ce100c46945f988da1d6a129c5f900aa00ac0e3423b8476094a32cc695054e19ea19fc87d109a0d74435404b95ee2c140258b06820b0cfc08243d58ce2196219fc33f07a91b661fb8b288daf0c6400846d38a322252367c9d705ca2752366c4a507391b2e4f9893913f51afe01c82c4834b29ec51781a51511101620289d88d77021c0ea8b93008d069e0d38b44880b2a8c1738aa484f31014419827910d919c64a886708d271464427411d810a0472343c5191121102e46788dd081624221eac69307aa0eec34346938d260f0c46140bd817a271a35cc48703751ad629288c487af14943d7435587ae0d52346c8c10a362342345c5190f7d197632e8ad28ceb14643cb44e589ca2582338c97510fd0d661ac888c86ab2304476840b06a90f5e45e83d706a9199628c886c8cc306bc0e880371649174608785d08cbb27941738ad68cb321cc43d43b791520edc4644645885a10fc4e183a087170e2c42145438a32201a056c0b9015a169211bc2370a8619ea2e8c4a115bd14a6279837d0ba113a627485290d4915ee16d829b0419)))) (q (q (q (ReplayFast.packedGroup 6 0x39612680e482cb11a41178003020a0b540a6c17702c905160a68144832f08f41e08a5882ff05bc0d3416388062b720a2c5f90289057e5818228828b05140a6c22f047d0516119810508de08bc0018163152e13d40d9844f04de083c565828502be075c0cb857714da09a4556413f846e004c24a863a821f015449e82068007003400140e5821e12845a3822903b6259c1188a2a806726c436582eb05e22bba001c033000629e433c4033800600cc234821704fe17ba057c4890296134c1af857d16ce2ca2019c03302fe096c0f2403382fe08cc072803311e9000e067820b000500ce3ae82270d29000e12f8203042e04fc0a2846b0b92182c231822b01a618fc06180af045208040f480030066043c2508a2b029a291a0f4cb4700c2066e343888c815f1724231822b01a6030c305863f040202bc08784a1148e28ac114814d81e2076a057c3f9090e10cc0f780af040a256c1978426828b04fc10b860b028904fe09f846b027e11b40bf88f5019e11b40bf80e58a32039209fc0cf027d052627f848107f505160bf86ac827f080c155846908c6066c2e480c309ee18fc0a382dd14ba053409f81450066000c5a38541045201840a44147821e12845304145890e10cc0f48205028a0c3c1c885190b96233c46e840b028d066e10b861b055611a44ae82ab031a01d4231846903fa220439188d30d42240437d8891059a0f0c04e819a83fb063403a846908c6146443e871f119e1a7437b851111fa223416683c303370184001855105b629020c6c46908c6121c15b82b112b60b6c0fe810f0942066c0c685191102234c48085e7059a2ae20c6c87d0e3e233c47e87fb12060b340c641fd890e0adc4ad81fc855705fc119875f11ea146415540e585561d82057c0af002e050415d80e485ab0ae404b85f3039d0aae34c822711f106360c68ab8815b112405642598a321b7210ac6ef0ec2028c454417f84be085c30d825f042e09fc0bf41db8ffe14643fd417f84b6033c00680b912ba05fc28885190d42027437d417f801a085c0bf825b12ba02e45a381db116e085423381390a820a9c16a4215801a02e412c41db801a25745a38139055613d40b1821503b607e42c8845f09ea058c10a84cd07ee268c22342ab801a09664ae8b470272096428c87fb11fa10ac15542598ffe0964480417f82fe097a162c9910bb90af628c86b4856b137434742b18aa211da155c76b14ca1262143c4a10ce109862e48260816704e4059427d8d1219bc33f848f0d3509ee15381be84bf17bc12dc4f112d903a6152876701d109662158498840705fc41741eb8a3223120f3c71502721d0a0dfc3c709c60b3420383aa82ff08cc3ad417783d623ac1ac887c829b05344804149910a0b3444540b9801a082c00682170bd202e438885df084214341fc8287034605dc0f380ee8173172438840698b52124a028c06902fd00f6034814900a20ad405c803c836707b40b08214831306cc097818882d3075c12b89988213042438440bd89f202f43ad415783ae06fa05ec5c9016b003428b821d0bd2003427c875b04be02f426a80b508e2145c0ab848b04aa1b6415881690a3e29e412d41698d5e1cac3aa80f102d2061c4a1415792ca02d428b851f0f7a1fa439040bd840602d427c82591176145c0ab80bd0dd5096649582038bda259405a85171582145c12f827b017b0774270842d095a09642c8858b08be0e2c1d040b589f2259c10180b504be095405e41578d66159c12c87a2816b1c441018965158e145c12f8b4509061e2409c81570a3e184c3fe84fb0ade0a7c4138a290cbe02d4037841282af04e40ab42038e22147c57e825f0f8e080a13dc7a3055e1f1c3cb425f801a097a0d7c2a7035d097e1ca851704be08764b2821d1645097e28b89650e22177c0d1813709f209f20f3c6570bad06ee033825e834717a438881bb019e068a0ddc1a303ce06ec105c965044e2d0203bc4b100ed08062bc82c9070906ee0d181e702a206ec2ef827a8377068c0dd8a7903ce177c27c820112b906ee0dd81a303ce19344b285170a3e1a7c46883c5162e1ff434f820b0df106ee0d1822f03ce030c28b80130376296213dc51704f5090e121823e8347177c00682bd02a20b1415e8241043a068c53c851f0f421e6c358870305560c66051813905ab263448e42c58a3e18d215ec1510b3e068c1208a790403147c28b88b9111e1be439082ab0b39068e00682010345096e1fb8afd04b624143de85910b16077422f864484b71a7c3b686f912d21ef20d1c151037600340d1825a8403145c10042b98702125a095c00d0255096e28b825b11510abe1e6825884fb22dc0f882ab088e17f424e827c834713e428f8afd03450a7626a84ff090a1b6213ecb8d0d6e07ea13dc6ef0ec222a412c864701a60eda132c7851239098e155844684b71bbc12c876084a70f3445b423d8a3e08da115c0d304c108961bd894e82a305442f440ad899202b452241c78a3e0ae20a8c46b0e22177c0a881c702a20894069823c82ff0ffc05c810c82a30544112822f0c350546231815082ab145c27c822a82a308841128155001a2d0427c851f02a222dc11b822704a505560aa8225030a13e44dc80d30136145c28f88b70a8223fc0bf88d08457147c4ae88b704b21be20aac46302aa096c11241a7845e0a120aac4f90eb6) (ReplayFast.packedGroup 6 0x51c0298004823b043c547800501560c0454882e1145e036442585370a5e2a5c063c849153100c654b806901ce274c54980ab000a0b8406c8301152200c4517814d03c900c60878a8f00d2039c4e9803101f629c43048a98806300c40348093018d01364e980d90099043e05583070009013e192833515260d0c02740ab952e2a5403480ab01f6039c4e9852b14e102ae0878a8f00d202aa087ca97152a01a406c8a99082e0d1c53880e713a60454304853f01f6103c062816681cf024c01580e702850316192832d0b2a28ba00ec1ff0bad00160028a8f152e007406289d305e60f2a062c069003a2a5c0738386803b2a6430584f9152e29c40028a8f01b210640e28a9102f62a4c146834d003a274c00f82f3010a012413c853707c2128c2e18315152a0c941b6401d80d2039c3e1400580d200745488005152e2a641d48a71083207ac3c14005874e00745488a97018a274c0878325023a2a54538834505da02dc2e28b730a760b3c0028058823b036419b832f145e079c549410f803a2a44176806901b221441498a9303ce0d2c51785b70b020e9453880fb14662a62062c03916c50076034801d0157024c04ac00d0d51007600e80690072048c224897712f2025422e8b1e803b01a401c8123052202ac16080c501ce043c03c8a7b152e0c944e9801d08c60dcc1648a99152a29dc20b81de821f0a440a0406980d22a5c0f78a95023a0bbc17a8a8f13a60e641cd80e7021d047654b81ef152a01a40dc8a911532105c06c866701ce06744e9811d02f506765498a9907e229d4432411d952e07bc54a82f5071203641d38a99082e0f6c2ec84b914e217ac2b6819d0a3a04720dcca9703de2a5410081b9074e2a5c0f78a9505d201a41c480d90cce0f6c07383eb08a2274a0dcca9703de2a5417481b900d32a5c0f78a9500d2081454785bf04062a440a681fc8407036418289d3022a14fc207820102ca2a4c16f8b3308b20c9454d834902cd07f61028a8f05c22a5c0f78a95071203641018a91060a274c0fe81148407081454782e1152e07bc54a838901b2063c10185b6840b01a41708a9703de2a541c480d905660e6418582fd13a62a441028a2f0b2a29c42c4841f029a1a02102c14d01b2212c0fec2030a7901a61708a9703de2a541c480d9074e0df40fe8a9100d216242b2893d040901a60f781fd1522152c1d382e1152e2a541c480d90b2a28bc0348a8f061608164e9845104070fac1ed8201883e29c2034c18f004a0cb403441fd8a960b8454a838901b20c1417e89d3151e16fc2b2801f022a2ccc2ca853915260cac1d181fc83df0dc40f78a9104020acc1b9420185721f241be877883fb0a3415641ef952e0e2406c8a7103de2a3c172828b03d107be5388a97071203641978a93051e03ac4e982ed03d30d4454c40eb81ce03aa0f3c2ed03cb0c8442541b9836605361d48a9881b3036453840e393a60bd454b40df865a0fb206cc0d9149e037c54b40d981b6038c4e9893d0126036c07189d30056003405f8a7d07fe159406c87cb0419051e00680c28287003406240dd81ba299a063c00d018d04ce1a18a92823f0ea454b40e381c62a5a085c11f1719033627486630d86027439e407b88d6042c231800d00f612242698469028610cc0dc813304aa1ee4287814d0d7201ac1f985a503ca03340a341e5880611d41434147818618fc1c38146837301ec0dc8067029a26ea0dcc14b012e118c2358143086a0b6c224843308d201ec24484d3037212842f782550f72143c0a683f3067211d45848af916022c2c1718278837306e43dc85e88373118c0a1843308d60f5421a82db089211a403d848909a606e41868339110e143a0dcc90b14f217a20a1c469029601ec24484d304e6050c443850f067606e20efc2f51219050e0eb813280f7131425d84c3098e052c03d81de8217134c036810b0f5902ee1ff80bb02850526269814883bf134c1448503099d07161d482e5109216dc1f583dc819f02441f1840c815f035c067800d015d00662a08019038a02a411d8ac2838b085c0e2860b0365071623280a90a4a071405485df0cc9071605481c5015200640ef81e503ba13ac1bb8519047621dc337846914f221c40f385d283cb000c33a41df8006086c33a41c58a322162054c87f077e21fc2c9846910de21fc0548805047621143a0879503ba139c0e286210b7a13b40d984bf10ea29e438981390ba617741bb85fd10aa12744cf8954838b172436280a9100a08ec3a088450f2a07740ef866b038a14142c585970d462cbc0d941df90fe21143ca82670fad076e1238280838b000c10d87948367218c28c885e829f0f240a741a78a3619420ccc1bd1259065e2ff852c831b028c07881df0b1e160a0bfc13908890536269814c82cb0d0c193816682c721bc28c8870829b121c58841138cf60ed4342410592521972072c66f0d360b3434440af828a11ac1178003015e041408985c901c9044e1178105028a02bc0bf87cb0226112c2e04113845e05440e285a6820b26ec0a240e58186065a057c22f028a05fc3e580e5000611a405784f70b92030c31f8a5881cb11a41178003020a118c0a6816305a21742057c22f028a05fc0b2846907ee02bc30d818d045208bc231861b00ea11a41fb87cb034e044c0cc80e4822710cc24086cd02262d0a0d3c0030201)) (q (ReplayFast.packedGroup 6 0x2dcc20e404781f61602012c01f152600945478a99000a293c54b8a67012203f41f186490a6a168a018c11f153100a654d81c915190096012801f15262a641a68005149e2a5c20c8029019e299a014c3a707522524548401b803601644db8158804b001452780fb02062894517402181f601a42c04007800a293c0818006803f00140108a2f008e00a400f8025151e0cd417f8064804b009407d801f0532299c0028a4f012200845178a9701b20a542aa811101ee0f8418e8331152a181c5384025804228bc02380291532299c54b8005149e03640388331066a28a454a8a8f05de105c1c6802507b60f7c1d384f9084a01240a74025800a293c04880d90bb6155c0248294803f0084517804700522a6454b8005149e2a441d4801f00e20c941988335152a2a3c0c785a91359007e54c8a9715220ea40238005149e299c0488021145e036407d801f151e02240188a95004a014a023ca99061e011a024c0fd14e1011e4e98047010a29c2010ca7115320c3c0248005149e008454b80d900fe040c20c8531000e046419280310ada2a3c5b9884915220c0c1b7404993a601f4023ca971526001452789d3003603640238a9505ea105c1a380490a6e14fc297840f06c20c9402f8a8f10922a440268b3280bf2a5c0238a95082e274c17a834701b20014527801b009214fc2078361064a2334026c3e1000a293c06e8a70808f2a5c0028a4f13a6006c06c8047009a0db417080490a6e14bc1838a97151e21243128a90809b0014527801b01b20c94198832f145e2a3c179804d0281011e20a8a97000a293c4e9801b01b2011c29b853d0a5e0fac0b68a8f05e60e3442483db15220e9c0c0404d820629c201dc3f7057d001e0028a4f000e02445334007800e2a540028a4f0042017c06c8a97012a0a4c012804d13a6050442584fd064a14e40cf8557014e02941c481f100762a441a2808314f6018c0d2813908f22a6c0ec80ab057e11b405b852109520d9a05bc9b90d2d02ae0a8846908d603bc3364083889603b201dc005149e008406c8a95000e2a5c04a8025009a274c42585390aae029c1c4853d07d6050417e83250152019415f817b06ba00ec1d3815107b901360038095000a00bc02682ff02f60b24032891f08c6048a032c29312622cca026ca95000e2a5c04a8025000a293c01080d915220134053855b08462a641d4841707b501360268325000e00bc04a8293071214ca026ca95000e02540418005149e008406c80650a8a129c053838906160132012c2e9004a2a4204aca97000e2a540418005149e008406c8a93065201942a28547094e103c053809513a602ac17483c715222c9c0c28079151612ac54d40ab800a293c0108a95152e2a4c194808300ca151c207834304020d8204ac2f50281001e54a8a8f000e024e1778a96800f2a5454780d9000a293c54b85130a8a129c041838d052a001c06f406393a629ec06c80631515022619a8581000a15840028089006a0cd4149846b058d022619a85810ac216ea026c5bb145e0a4c5488005149e00bc1608325152e29c4497871d016d00e61748a96804b0b840bd82c90526001401c8025066616bc0178922804b0b8401c832f004900e6164829302f62ccc4df894b10260b0415f8a95007611840a8817680630a4c01783091265007e42485b3052900761928329058200d4517400f822a03840b24005800a00c401c8a8f001e2a544d4894d13a6038c055400f81122a4401c8a8f000a25dc4bc800f003a0fdc413820d097e13343bd80c113a60b8400f804c803b024c01c8a8f152e00c44a689d305e60252007c089152200e45478a970062001420a80d90a7a0fac062800f05ae0e9c413894d13a60bcc1ee8039006200140448a9105ae209c1d7809312ee25e422b801d130e068a007c089152200e401880050536170400740c581120c0454840bf801a02fa04ac031000a03644bc884b145e2d3c06285948113022401c8389151e0a2c54b82e501b207a45384089806200144bc8095011228bc5a78093018b09d43684095806216545178089952e00e454782e5006203644a689d3109614dc29780c68073001401c83ef012a2a440448a931636109204ac00500720fe41cd829105fa2142044c0390736039c018803905a628bc54b80d9019100e654b803101b200e45488089152a28945178095152603144e980c9829a079a062c08901d62a5204ac089152a00e45488a97012a274c1768089152a02544e98293065e00c45128a2f00722a4406c884b0a7a0fac0628389060e2142062ca97000a105406c814d07b502561848aa881130d5c044400f801a003a029c30b036500e601c805313a60bfc5b14053818a28bc0498291007200c406c897712f2032454a8949164213cc04a839900a60c940e780f9033e04ac0d2812d0262005a064c0c5145e0a44087832506522a4c59982fd01920b5a087c0d9152e0bd4425853f081e01f4002841506c2038e1a38a98818b00c45128089884e0012027c0d905c20bfc4e98089009d02ae0188005082a0364062811501c2059a034c325066a04cc1b0405385f60dba018c5c9000900960718a94800b0364034800505c202ac0878a8f0062014c07d811d064a0cc451780250282039e07389d28283212c03e8558823b0dc40554053806202ac02983310b29014e08e89d300d2) (ReplayFast.packedGroup 6 0x182c11980390f8600d459b85c90186012452b821b0225012605480490cb20a9c1e186d28073009423680a908d2009c0f88007046600e42e480c314b2296c02d865904361ec201cc02508da02a4234802703e2001c0d684bf08ca182c119803900ae0644026805b94b2296c32c82a704361e8202bc007035a12fc52f804d867a030a01cc0a903e20d5457b8a5f15ba19644c0821b05b601a457f40358f4a194c1dc87a0804f009c012846911ee08fc28d88e2804f0a7c0128013000e06b426c84650c1608cc137842b004e1ef413f87030f1604e448e84990c0217f424e81f903c224742fe849b02721e94215846d015201a405984e508aa127c0ad857317022dec2c38193035606a404081d4804f0774009842b053e001c01389910885009e012813904fe1c8411f851b0e31009628c8525004a08fc003801303ba11a447282c5027209fc38d402588d2182c11987a7004a0a7c00987b3085610fc2fd847f08da1e5c11f87af07760bda012c013035a12fc3058233004a14643d384690f66009c2368796804f009c3d785c1091e1e8a013c0e90f3a123c3e487a2804b14942368025043614640138019002606b425f860b003a08fc462804d08d2239200ec1850039009e00c801308ca182c1198035004e125424682dd003200e402e821100ad00e61378b0d02d605bc031807913a227744ed803900b501e60a980e480c705bc0b580630afe0bb41738087156a016c542406382d605bc2bf808700c60bcc559805b1505018e55b805b150d017620286cf05e60bb4550403588ca1292013c2dd004e2c0457c82e71409009e0138af105da27d2013c2e505e627f2012c4650c16018c01281ad097e004c234800709b2182c0b181b3085614640ee886d0b8221640ae870c804b0b74082401d8c1e0832009c23f08ca004c474851911cd004e28d8012800f001c0d684c1013616ac232801d006a1d9200ec025000e119402e801d00f201ea00ec025003a2294051805d000e119403c8026803b017404d801c80f71bcc05188b080bb009400381ad0982026c2d584650c76172415a80a103a100d628c8762804f146437840138a4a23fa003c60b0026001c0d6809b097e009c4aa82bd0d19009e36988988027004c00388a5004b026c0d684bf069e1434140401388d211b40d684c1013616ac25f85c912aa261c00e8237019a19dc02e83e70025007607781850c1e1082003c007003a028c05080250c161b8403c8688804b0e2400e80a10146001c0d684c1013616ac232860b08da11a401380790049009e1c486c7091e085200ec007035a130404d85ab0c161d4c23684690e86123c3b04007800e007401385c9035a130404d85ab08da11a401a809f0c9e03bc53c8553020203fc1da8018806b1aac35286a7054e0f9a003c01d06ee009c2e48389000e06b4260809b0b561364232860b03ba028c050846d08d201ec31c813f006a10ac0e9407b81de018e0c28284803b009c2e4801d0146182c12c401d835a130404d85ab0c160072013c1ad0982026c2d58757004e182c05180a10a321b7403c8684804f146401380a30142018c236846900f202a4373827b0dd9018e1c4846d00c611a43488659037d009e0d684c1013616ac3ab400780f608cc03f8007004e028c11c402780fa01ec119802680ff01f42e488a50b9201e4003807b046602840d3407d835a12fc04d823312aa01ec28d87aa800f08cc0d684c1013616ac003807b835a130404d85ab04661ca425f87bd00f61acc05187a312aa0f5a03dc1ad0982026c2d582330e5212fc4ef80790c961e8a03cc25703b501de0e385df11060ef428b851f11d901ce384804280d31ed416687a480cb1b0430f406380a619ba02fc09702a1017633b82e1054a0a9c03b86c9013a1d12028c25d00a101660a5807b02a1014e28c80a8809f0abc452404d891e2292024c695079e229a021c0430fe1011e0508106808714643f6403f8b4e054201cc039139e022c4ee4039810e02145394035819a18ec1668636806300344ae4029801a1c9a013c5190f41009613e8698803f007c3dd40218c7e190200fc0030d15007628c87508037000c05e400f8a4e1ef2003c5190e4d001653880d91532009454a8007011a106c517800f151e0014192858101f604642b68021004a2a540038a2f001e2a3c00283250b0200d4039825d0036007c54989790522007416183ff06a50016012800f151e2a6454a841b000a00fc02189d3152210940c2807915162a6c255862c800b2a640128a950836023400f8a93069a017406c800503420d942b4808e800b003c5478005004201e40144021804a2a545488039003e2a4c1478b73004a2a54018841c800b009454c8a95083602340028a4f01b215b408c80fd14cd003e00d8025000e28bc54c8a950836007c549834d000a293c06c828d064e003c4e98093001a009c14f808d06c217142e385ad074a0ab408c80a301f6045c39f401b9532009454a841b011a007c549834d000a293c170801b151e009c146832706c217142d68a2d152d006e0108a9105c200940038a2f15322a5420d8005149e0bfc54b89d30036013c023402185c200940038a2f15322a5420d808d003e2a4c06c828f00922a3c54b83a9083a16dc5b983a50b8a008414b4049803e2a4c1478a99004a2a5420d808d069a0c9c1b085c50062))) (q (q (ReplayFast.packedGroup 6 0x17dc029800b10821c4449a8842803f04dc00f808d0016013409b800b016a016c30985f7088e0a7c2e080b500b6184c2fb8441096a1634006804a803f003405e805b0c2617dc00ec58d0111005e0b48028801702f42f6805b0c2617dc002808d0bd20024131813702ae068a004c395000b00141f98501011a122c033800b0012024c3be400b801200141f98501048207c405e805b0c2618142fb808d091610b442186c1053e04dc0db852300e609540dd80808013145c002808d001214042918521008601ec3e94009817a016c309858d04821c2404d805f0022173443c800507e60234245850100e609542da8972800b024c12080bd00b6184c2f2859b0b1a18441078325011a00c4002801f0012022c1bd842d085e145c29186f501e22cec128870107d210240e1826d062e06d42d04009848202f402d86130b1a0014046801f01ae298c28b8241017a016c309858d0e12027406b8689017a023406b8a79024d001612080bd00b6184c005809b124204dc049808d01ae0014245852300121f14117808e8013005c005809b017a0024120805b0c2617dc421829f085a248400e87c8802f024c0b8400b817a016c30980930bee002c00b8009012624ec0b8842d017a035c00e851f0fc500762628375048207c405e805b0c261634308808d09be0e840f9852100ba01ec0944017817a016c30980930bee1b040b8400580be090405e805b0c261634002809b00561c2400480170162015200bc241000a07c4429400b853e210c0b84009817a016c30985cd00be004401881af00dd001602f80050016015405e80cb000b0114018805f002202f402d861708f6184c2fb8009053e00bc42189a1002e035c03b82f9048204ec049805f002202f4046817102c207b409b805b0c26166c2c686110bc21c240028135085212f404586db013a09dc341400582c2083c0c582510a2a024407886db059600740c38004802f02f402d86130bee210c2e6805f002200c40d78093132611dc00b4009817a016c30985cd00be004401881af012609042c685f7011a002409b802d027a1b045c680950fbd002602780bd041e016c309858d0482017c0088093121608d40c28031001204bc002812101a601dc01981f703c60102019c235000a00441078ad314da0244019404195a600ce02082a1055201a40de8aba801302f402f890b046a0234036806b00b6184c00882410b1a17dc107819f006601dc0ba8005008204840048aab14a62a9c53482a1055206f404880688013010409281c1039a210c2b985d505522dec004878d01e629b2027c24103e2017c008809708020fe41fe804e812f023402f8093091625fc05e805b0c2617340088031035e13e4191847712bd02561fe839e812713e42f784ff011a01ec388408f83ae09540c4408d968a02f4001805b0c261e24120408b89be0892044c74b00c9021e1518010810b0ed4008407b89160fe403d406780ce01ca041c13903f500ee1e9803b084d02060408816803f007c38440818a322062029c053119501fe029817880fb014c3d6407b80a62ca2039c0530a1d017e236805e80e300d4417405f8f8e1d6a01fc07300be01c4056803e80e317a4039805f00f60034008815109f2145c28f895d116e2bf41e687fd09f601c4309405f80e6017c03d800d002213e41298154809f13e43ac804f0dd501ee00685170439018e15380108063289c4118063006a237428b803080f31a7c05088b880e702f42cf405389a214243ad40118152014c00880350a8101c62c6840104ae0422037c5170fc1016e27c875b00b6034c28f800300dd016e28f800300b601be58b807709f5016e28b851f0d3e01bc1e885c911721b9426d805a80df000c28b851f0d3e13ec006896500de098445c406f814212ba034c009126d007600e80f48013007400440638a3200c2028c24b161d00c646f80310a3e2382018c0350e9900a606b8144803f026c2f0401d803a145c28f8630803b007c00e862b0c61007e28e801d0c4e18ac00ec0350c5e146431940198a3220f2009c38306fe0e0400a8051002d001e06d8217000e086c01887570c16087c001846d08d20064009801d0e661cbc04c848f0e590076003821b00c5004e003821b0062119410b821f00261cd2003c01f0052007411180030f26036c10b8006803b085c11180030a3200743c7401f8052089c001801e805300a4031c217003a00c2014c0030e4a149c014405d80e61d5a02bc291134d005600a84850876065402b405b81aa02fa02bc31d0625013624284ff0ae9012e0fa87568093021c0de8571033100e61328820806b091400e4027963e0ec2012c027004900ce037807100ce046a013c55105b100961d880c2803b003411f87570c160094003801d08da11a401380a9118e225415380330b9229e436e83190e2d00ce30580250d1a009e00e8027047e2292013c013004a11b40548469004e07741fa823f12c5009e00e8027004a119430582330f4a1e84236846901521ec403483b5054e0b74576401d804e00940d684bf08ca182c00e846d015100762e085bf06aa1f24170801d06d600cc16480350096280a01ac03505e60bbc500403595ea0bd44f94007804e00940f881ad097e1194305846d0152001c2e0822d0f9216fc487801d06d60d542a882db0065001e012846d015211a401381f1000e) (ReplayFast.packedGroup 5 0x54003801b0016020416e8afb003e005400c4007800a005400d800b107e11a441c80210102007c57d8acd000e2bcc03189728043182c002400b803600143058015010202144b9800b084e0022008c00508da001423280210022034416e4021800a2b54234801515b60084568803b105d004656d802715aa004401089e300462b42013c0050026182c16e40078016001c566857a804b005439d401d802a25ca00dc46d0009005e2348004802b00d4002401388ca0012005c005006a0fdc417400980e200162f780050eb5001e104800908da1194003400988d213bc23683b10016002402b400b8c4611b400684ef0aca1194012400986fa1f2427783b108da119458f40078b6213bc01340058486261c01a80050b9201d40048007001a00d42e485df0039002601a815e800b001412a8282800f2d24030801a800b02bc006803512ba00240068035000a001c28c800a800f001c01684e703ba1c342c585970426099c28c8012801300342ef8183130e075c01a8017002a186c03a801d00c20022016c035001a25742e4802d0146057a016c5df116d00ae041878502fd0046176801080530f3c008402185ca004200fc2cd00210016002824e803b0014010401b800a066a00bc0050e4500560028890802700143fd400b800a1eea004c6fb000b088400480590009002638885170a3e00140058009026e17b412080b915fa1ef439087fd132a127430c80130bd2241427d810b07a2072c0a9869e802700143fe800b001204dc2f68241032e0c3c2f481490df206342a48030801717b412080b900b6184c2c6851f0ffa254c38486f900f208d427c861b0bdd0026235803e800b167c00d808d09f200140058017099a02f402d86130bee163400481a3026e111c220829f096a0074009801500a22c3c01b81f504d61cc2009c0bd00b6184c2fb80050012068c09b8441096a16340068012803b003405e805b0c2617dc0028009034604dc22084b50b1a002c046801d053a012a00ec0bd00b6184c2fb80050012068c09b801c802707d40324009817a016c30985f70016005c002808d04ba0ffc009802b0012111c14f80bb00ca248404d802903620432004c137003e00b405e805b0c2618142fb800b002e0dfc01884cd0992131425f8009011a10b458e83110022062c01e8b0f02c201fa016c0170016023400280131081007e0468169003d00ae0468017098a15d40054029802e13340058271011a001400980bd00b6184c2fb86c1088e019414f89210a46026c3c3826b0b9e007e05e843d005100562df8014802f0014046843d003e068c05e80170016001400f81a307fe023412e805b0c26)) (q (ReplayFast.packedGroup 4 0x9400088f10f6e000c34d400f806222c2005c01300160004004400b8002004c00f4003814200a40ee803a800300c400b8005005a009400d8003006600bc01a803d0002003c00a80110f621e8421580a100c6041c005879b0e0601f40618a55149a27340248a50802300c400a800f000600f4000801b002e00940ee8027005600740108063007200dc008807d004500ae0ee851d11ee00ac050803b80c600ea013c031004a077400a800f007a006c00b8027114e222405080870075009e0188015001e00f4012842b007e00740238026807f00c4012801b001e1d240ee803d005a147445c80790075003e28c803d0036009401f80170a4e003a01fc031003a018c48d85fb0922245c00a403d803600ac0148014805700c400e4015805a0052005c00b005500e600580388077002c31440378016190a001c187000500d60be80028067060c001402f82e6000a016c02d0005002e10b80038036000a004c5190015000e01780030012158c21040318bbe0022017c357084a002200ac0150cb500164228004805b09240024027802a202a011c0150d79008600a8834803f005441e401988c20012008c0150e1d003e00a88388017005441f40078a3a23fa001c015000e000c006801104321cea001c0070022000c007851d000f001423280050c16) (ReplayFast.packedGroup 1 0x1b001a00040018019000a001c00f40058006006400085270011000e009800b0002000c28e800e80070014005851d005a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16554 : (runProg 6 (evenMask 217) (s16554,get4 s16554 0) p16554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h75 h79 h80 h84 h93 h108 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u11 := (R u75 Z493 75)
  have u15 := (R u79 Z705 79)
  have u77 := (R u79 (R u75 (R u71 Z742 71) 75) 79)
  have u95 := (R u79 (R u75 (R u71 Z748 71) 75) 79)
  have u111 := (R u79 (R u75 (R u71 Z749 71) 75) 79)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s16554 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5590,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1326,(R Z6875 u111 111),Z1326,Z1326⟩,(R u126 Z2394 126),Z3786⟩,⟨⟨(R u7 Z337 7),(R Z5707 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z7535 u95 95) u108 108),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,(R u126 Z2803 126),Z4869⟩,⟨⟨Z657,(R Z5868 u127 127),Z657,Z657⟩,⟨(R u116 Z1850 116),(R Z7829 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u126 (R u121 Z3156 121) 126),Z5218⟩,⟨⟨(R u84 Z1013 84),Z6428,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 Z2117 121),Z3534,Z5431⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5628,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1404,(R Z6898 u111 111),Z1404,Z1404⟩,(R (R (R (R Z2503 u80 80) u108 108) u111 111) u128 128),Z3881⟩,⟨⟨Z456,(R Z5771 u120 120),Z456,Z456⟩,⟨Z1715,Z7605,Z1715,Z1715⟩,(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z4903 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6040 u77 77),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1921 u69 69) u103 103),(R u64 (R u62 Z3276 62) 64),(R (R Z5311 u120 120) u127 127)⟩,⟨⟨Z1077,Z6512,Z1077,Z1077⟩,(R Z2186 u108 108),Z3608,(R Z5470 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5647 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1436,(R Z7018 u108 108),Z1436,Z1436⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4750 u127 127)⟩,⟨⟨Z488,(R Z5799 u120 120),Z488,Z488⟩,⟨Z1760,(R Z7704 u95 95),Z1760,Z1760⟩,(R u121 Z2957 121),(R Z4990 u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z6252 u77 77),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1976,Z3372,(R Z5360 u120 120)⟩,⟨⟨(R u7 Z1141 7),Z6672,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2250,Z3689,(R Z5509 u93 93)⟩⟩,⟨⟨⟨Z267,Z5678,Z267,Z267⟩,⟨Z1554,(R Z7169 u108 108),Z1554,Z1554⟩,(R u116 Z2694 116),Z4838⟩,⟨⟨Z563,(R Z5837 u127 127),Z563,Z563⟩,⟨Z1818,(R Z7769 u95 95),Z1818,Z1818⟩,(R u57 Z3022 57),(R Z5028 u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z6328 u80 80),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2052,Z3445,(R Z5407 u127 127)⟩,⟨⟨(R u57 Z1244 57),Z6841,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2295,Z3732,(R (R Z5550 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5598,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1338,(R Z6886 u80 80),Z1338,Z1338⟩,Z2412,Z3830⟩,⟨⟨(R u7 Z341 7),(R Z5740 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1659,Z7568,Z1659,Z1659⟩,(R u126 Z2816 126),(R Z4875 u127 127)⟩,⟨⟨(R (R Z701 u77 77) u80 80),(R (R Z5872 u120 120) u127 127),(R (R Z701 u77 77) u80 80),(R (R Z701 u77 77) u80 80)⟩,⟨Z1857,(R Z7845 u108 108),Z1857,Z1857⟩,(R u126 Z3205 126),(R Z5231 u93 93)⟩,⟨⟨(R u84 Z1017 84),Z6452,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2136,Z3550,Z5437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1413,(R Z6936 u80 80),Z1413,Z1413⟩,Z2507,(R Z4465 u127 127)⟩,⟨⟨Z469,(R Z5778 u127 127),Z469,Z469⟩,⟨Z1728,(R Z7639 u108 108),Z1728,Z1728⟩,(R u64 Z2886 64),Z4947⟩,⟨⟨(R u65 Z843 65),(R Z6068 u95 95),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1928,(R u64 (R u62 Z3280 62) 64),(R Z5326 u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6576 u95 95),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2194,Z3632,(R Z5487 u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5652 u127 127),Z163,Z163⟩,⟨(R u84 Z1440 84),(R Z7072 u80 80),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u116 Z2589 116),Z4794⟩,⟨⟨Z492,(R Z5806 u127 127),Z492,Z492⟩,⟨Z1764,(R Z7733 u95 95),Z1764,Z1764⟩,(R u121 Z2961 121),Z5002⟩,⟨⟨(R u84 Z902 84),(R Z6268 u77 77),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1987 7),Z3382,Z5377⟩,⟨⟨(R u7 Z1149 7),(R Z6708 u111 111),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2254,Z3696,(R Z5515 u93 93)⟩⟩,⟨⟨⟨Z290,(R Z5690 u120 120),Z290,Z290⟩,⟨(R Z1574 u15 15),(R Z7333 u77 77),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u116 (R u84 Z2707 84) 116),Z4843⟩,⟨⟨(R u75 Z575 75),(R Z5846 u127 127),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1823,(R (R Z7793 u95 95) u108 108),Z1823,Z1823⟩,(R u57 Z3032 57),Z5040⟩,⟨⟨(R u84 Z998 84),Z6356,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2067,Z3469,(R Z5414 u127 127)⟩,⟨⟨(R u121 Z1270 121),(R Z6849 u95 95),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2320 u46 46) u61 61),Z3739,(R Z5562 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5614 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1346,Z6890,Z1346,Z1346⟩,(R Z2426 u15 15),Z3858⟩,⟨⟨(R u1 Z392 1),(R Z5752 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),Z7590,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2828,(R Z4886 u120 120)⟩,⟨⟨Z771,Z5984,Z771,Z771⟩,Z1879,(R u64 Z3219 64),(R Z5246 u127 127)⟩,⟨⟨Z1046,Z6468,Z1046,Z1046⟩,(R (R Z2159 u46 46) u58 58),Z3568,Z5441⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5636,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1426,(R Z6978 u108 108),Z1426,Z1426⟩,(R u57 Z2518 57),(R (R Z4727 u120 120) u127 127)⟩,⟨⟨Z479,(R Z5782 u127 127),Z479,Z479⟩,⟨Z1746,(R Z7659 u95 95),Z1746,Z1746⟩,(R u57 Z2941 57),(R Z4963 u120 120)⟩,⟨⟨(R u65 Z854 65),Z6100,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1954,Z3325,Z5345⟩,⟨⟨Z1121,(R Z6600 u95 95),Z1121,Z1121⟩,(R (R Z2236 u108 108) u111 111),Z3642,(R Z5496 u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5663,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7103 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2632,Z4806⟩,⟨⟨(R u79 (R u75 Z526 75) 79),(R (R Z5815 u120 120) u127 127),(R u79 (R u75 Z526 75) 79),(R u79 (R u75 Z526 75) 79)⟩,⟨Z1788,Z7743,Z1788,Z1788⟩,(R u126 (R u121 Z2992 121) 126),Z5016⟩,⟨⟨(R u84 Z906 84),(R Z6292 u77 77),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1995 7),Z3388,(R Z5387 u120 120)⟩,⟨⟨(R Z1205 u20 20),Z6799,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2258,Z3712,(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5697 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1611,(R Z7413 u80 80),Z1611,Z1611⟩,Z2719,Z4849⟩,⟨⟨Z609,(R Z5856 u127 127),Z609,Z609⟩,⟨Z1831,Z7802,Z1831,Z1831⟩,(R u121 Z3048 121),(R Z5048 u120 120)⟩,⟨⟨(R u84 Z1004 84),Z6400,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3498,(R Z5419 u93 93)⟩,⟨⟨Z1288,(R Z6859 u108 108),Z1288,Z1288⟩,(R u126 Z2380 126),Z3756,(R (R Z5571 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5624 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1395,Z6894,Z1395,Z1395⟩,Z2461,Z3864⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5760 u127 127),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u65 Z1698 65),(R Z7594 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2836,(R Z4893 u127 127)⟩,⟨⟨(R Z780 u15 15),(R Z6016 u108 108),(R Z780 u15 15),(R Z780 u15 15)⟩,Z1903,(R u64 (R u62 Z3266 62) 64),(R Z5295 u120 120)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),Z6492,(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,Z2171,Z3589,Z5454⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5642 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1430,Z6996,Z1430,Z1430⟩,(R u121 Z2550 121),Z4745⟩,⟨⟨Z484,(R (R Z5787 u120 120) u127 127),Z484,Z484⟩,⟨Z1756,Z7672,Z1756,Z1756⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4983⟩,⟨⟨Z882,(R (R Z6236 u77 77) u80 80),Z882,Z882⟩,Z1965,Z3352,Z5350⟩,⟨⟨Z1128,(R Z6644 u111 111),Z1128,Z1128⟩,Z2246,Z3656,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5671 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1544 126),(R Z7133 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u116 Z2645 116),Z4832⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z5821,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R (R Z1814 u67 67) u103 103),Z7754,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,Z3018,Z5022⟩,⟨⟨Z917,(R Z6308 u80 80),Z917,Z917⟩,Z2041,Z3415,Z5401⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z6814 u108 108),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,Z2262,Z3725,(R (R Z5531 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5702 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u64 Z1616 64),(R (R (R Z7457 u80 80) u95 95) u108 108),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2761,Z4863⟩,⟨⟨(R Z623 u15 15),(R Z5862 u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1842 u52 52),(R Z7814 u108 108),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3071,(R (R Z5055 u120 120) u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z6412,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u57 Z2089 57),Z3505,(R Z5425 u93 93)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z6865 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u126 Z2388 126),Z3780,(R (R Z5583 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1331,(R (R Z6878 u108 108) u111 111),Z1331,Z1331⟩,Z2402,Z3801⟩,⟨⟨(R u7 Z338 7),(R Z5714 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z7539,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,(R u126 Z2806 126),Z4872⟩,⟨⟨Z663,(R Z5869 u120 120),Z663,Z663⟩,⟨Z1851,Z7836,Z1851,Z1851⟩,(R u126 Z3197 126),(R Z5219 u120 120)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6432,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u121 Z2119 121),Z3545,Z5433⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5629 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1406,Z6900,Z1406,Z1406⟩,(R (R (R Z2504 u80 80) u111 111) u128 128),Z4437⟩,⟨⟨Z459,Z5772,Z459,Z459⟩,⟨Z1723,(R Z7608 u108 108),Z1723,Z1723⟩,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R Z4934 u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z6044 u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1923 u69 69) u103 103),(R u64 (R u62 Z3277 62) 64),(R Z5312 u127 127)⟩,⟨⟨Z1079,(R Z6524 u111 111),Z1079,Z1079⟩,Z2187,Z3610,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5649 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1437 84),(R Z7058 u77 77),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z2584 u52 52) u58 58),Z4787⟩,⟨⟨Z489,Z5800,Z489,Z489⟩,⟨Z1761,Z7705,Z1761,Z1761⟩,(R u121 Z2958 121),Z4992⟩,⟨⟨Z895,(R Z6256 u77 77),Z895,Z895⟩,(R u7 Z1981 7),Z3373,(R Z5362 u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z6680 u111 111),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2251,Z3690,(R Z5511 u93 93)⟩⟩,⟨⟨⟨Z268,(R Z5679 u127 127),Z268,Z268⟩,⟨Z1557,(R (R Z7297 u77 77) u80 80),Z1557,Z1557⟩,(R u116 (R u84 Z2696 84) 116),Z4839⟩,⟨⟨Z564,(R Z5840 u120 120),Z564,Z564⟩,⟨Z1819,(R (R Z7772 u95 95) u108 108),Z1819,Z1819⟩,(R u57 Z3029 57),Z5029⟩,⟨⟨(R u84 Z952 84),(R Z6332 u80 80),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2053,Z3454,(R Z5409 u120 120)⟩,⟨⟨(R u57 Z1245 57),Z6843,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2310,Z3733,(R (R Z5556 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5605 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1339,Z6887,Z1339,Z1339⟩,Z2413,Z3833⟩,⟨⟨(R u7 Z342 7),Z5745,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1663 1),Z7578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2818 126),Z4876⟩,⟨⟨(R (R Z702 u77 77) u80 80),Z5956,(R (R Z702 u77 77) u80 80),(R (R Z702 u77 77) u80 80)⟩,⟨(R u116 Z1860 116),(R (R Z7850 u108 108) u111 111),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z3208 126),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨Z1023,Z6456,Z1023,Z1023⟩,Z2138,Z3563,Z5438⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1421,(R (R Z6942 u80 80) u108 108),Z1421,Z1421⟩,(R u57 Z2509 57),(R Z4467 u127 127)⟩,⟨⟨Z472,Z5779,Z472,Z472⟩,⟨Z1729,Z7644,Z1729,Z1729⟩,Z2888,(R Z4949 u120 120)⟩,⟨⟨(R u65 Z845 65),Z6076,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1931,Z3318,(R (R Z5339 u93 93) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z6580 u95 95),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2210,Z3633,(R Z5491 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5660 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1461,(R (R Z7078 u80 80) u108 108),Z1461,Z1461⟩,(R u116 Z2602 116),(R Z4796 u120 120)⟩,⟨⟨(R u75 Z522 75),(R Z5810 u127 127),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1767,(R (R Z7737 u95 95) u108 108),Z1767,Z1767⟩,(R u121 Z2962 121),Z5012⟩,⟨⟨(R u84 Z903 84),(R Z6272 u77 77),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1990 7),Z3384,(R Z5379 u120 120)⟩,⟨⟨Z1182,Z6713,Z1182,Z1182⟩,Z2255,Z3707,(R Z5516 u93 93)⟩⟩,⟨⟨⟨Z292,Z5691,Z292,Z292⟩,⟨(R Z1577 u15 15),(R Z7342 u77 77),(R Z1577 u15 15),(R Z1577 u15 15)⟩,(R u116 (R u84 Z2708 84) 116),(R Z4846 u120 120)⟩,⟨⟨(R u75 Z580 75),(R Z5850 u120 120),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1825,Z7798,Z1825,Z1825⟩,(R u57 Z3034 57),(R Z5041 u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6360,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z2077 u103 103) u120 120),Z3470,(R Z5415 u120 120)⟩,⟨⟨(R u121 Z1271 121),(R (R Z6852 u95 95) u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2342 u111 111),Z3750,(R (R Z5565 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1364 u11 11),Z6891,(R Z1364 u11 11),(R Z1364 u11 11)⟩,(R Z2427 u15 15),Z3859⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z5754,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u65 Z1692 65),Z7591,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2829,Z4887⟩,⟨⟨Z774,Z5988,Z774,Z774⟩,Z1885,(R u64 Z3220 64),(R Z5255 u120 120)⟩,⟨⟨Z1049,Z6472,Z1049,Z1049⟩,(R (R Z2161 u46 46) u58 58),Z3569,(R Z5442 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5637 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1427,(R Z6988 u108 108),Z1427,Z1427⟩,(R u121 Z2538 121),(R Z4731 u127 127)⟩,⟨⟨Z480,(R Z5783 u120 120),Z480,Z480⟩,⟨Z1749,Z7660,Z1749,Z1749⟩,(R u57 Z2945 57),(R Z4965 u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z6108 u77 77),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1955,Z3326,Z5346⟩,⟨⟨Z1124,(R Z6620 u111 111),Z1124,Z1124⟩,Z2243,Z3644,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5665,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u126 Z1539 126),Z7108,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2634 u52 52),(R Z4810 u120 120)⟩,⟨⟨(R u75 Z529 75),(R Z5816 u127 127),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1790,(R Z7744 u108 108),Z1790,Z1790⟩,(R u126 (R u121 Z2996 121) 126),(R Z5018 u120 120)⟩,⟨⟨Z907,(R Z6296 u80 80),Z907,Z907⟩,(R u7 Z1996 7),Z3390,(R Z5389 u127 127)⟩,⟨⟨Z1206,Z6808,Z1206,Z1206⟩,Z2259,Z3713,(R (R Z5520 u93 93) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5698,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1612,(R Z7437 u80 80),Z1612,Z1612⟩,Z2735,Z4859⟩,⟨⟨Z618,(R Z5859 u127 127),Z618,Z618⟩,⟨Z1833,(R Z7808 u108 108),Z1833,Z1833⟩,(R u121 Z3058 121),(R Z5050 u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6404,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3500,(R Z5421 u93 93)⟩,⟨⟨Z1296,(R Z6860 u111 111),Z1296,Z1296⟩,(R u126 Z2382 126),Z3763,(R (R Z5576 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5625,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1397,Z6895,Z1397,Z1397⟩,Z2463,Z3866⟩,⟨⟨Z440,Z5761,Z440,Z440⟩,⟨(R u65 Z1700 65),Z7596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2839,(R Z4897 u127 127)⟩,⟨⟨(R Z782 u15 15),(R Z6020 u111 111),(R Z782 u15 15),(R Z782 u15 15)⟩,Z1905,(R u64 (R u62 Z3267 62) 64),(R Z5297 u127 127)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z6496,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,Z2180,Z3591,(R Z5461 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5643,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1431 84),(R Z7001 u95 95),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2551 121),Z4746⟩,⟨⟨Z485,(R Z5788 u127 127),Z485,Z485⟩,⟨Z1757,(R Z7693 u108 108),Z1757,Z1757⟩,(R u121 Z2954 121),Z4984⟩,⟨⟨Z884,(R Z6240 u77 77),Z884,Z884⟩,Z1968,Z3353,(R Z5351 u127 127)⟩,⟨⟨(R u7 Z1132 7),Z6652,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2247,Z3658,(R Z5506 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5672,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1545 126),(R Z7148 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u116 Z2646 116),(R Z4835 u120 120)⟩,⟨⟨Z546,(R Z5834 u127 127),Z546,Z546⟩,⟨(R Z1815 u67 67),(R Z7759 u108 108),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u57 Z3019 57),Z5025⟩,⟨⟨(R Z938 u20 20),(R (R Z6316 u80 80) u95 95),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2042,Z3420,(R Z5402 u127 127)⟩,⟨⟨Z1235,Z6822,Z1235,Z1235⟩,Z2264,Z3726,(R Z5532 u93 93)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5704 u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1623,Z7491,Z1623,Z1623⟩,Z2766,(R Z4865 u120 120)⟩,⟨⟨Z652,Z5864,Z652,Z652⟩,⟨Z1845,(R Z7823 u108 108),Z1845,Z1845⟩,(R (R Z3095 u52 52) u58 58),(R Z5056 u127 127)⟩,⟨⟨(R u84 Z1010 84),(R Z6416 u95 95),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u57 Z2095 57),Z3517,(R Z5426 u93 93)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z6866 u111 111),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u126 Z2390 126),Z3782,(R (R Z5584 u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5595 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1336,(R Z6880 u108 108),Z1336,Z1336⟩,Z2404,Z3803⟩,⟨⟨(R u7 Z339 7),Z5723,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z7542 u108 108),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,(R u126 Z2807 126),(R Z4873 u120 120)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5870 u120 120) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u116 Z1854 116),(R (R Z7837 u108 108) u111 111),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u126 Z3198 126),(R Z5221 u127 127)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z6440 u111 111),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u121 Z2121 121),Z3546,Z5435⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5630,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1407,(R Z6922 u77 77),Z1407,Z1407⟩,(R (R (R (R Z2505 u80 80) u108 108) u111 111) u128 128),Z4455⟩,⟨⟨Z461,(R Z5773 u127 127),Z461,Z461⟩,⟨Z1724,(R Z7614 u108 108),Z1724,Z1724⟩,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),Z4940⟩,⟨⟨(R u1 Z823 1),Z6048,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1924,(R u64 (R u62 Z3278 62) 64),Z5314⟩,⟨⟨Z1082,Z6532,Z1082,Z1082⟩,(R Z2188 u108 108),Z3613,(R Z5478 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5650 u120 120),Z141,Z141⟩,⟨(R u84 Z1438 84),(R (R Z7064 u77 77) u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2585 u54 54) u58 58),Z4790⟩,⟨⟨Z490,(R Z5801 u127 127),Z490,Z490⟩,⟨Z1762,(R Z7708 u108 108),Z1762,Z1762⟩,(R u121 Z2959 121),(R Z4999 u120 120)⟩,⟨⟨Z899,(R (R Z6260 u77 77) u95 95),Z899,Z899⟩,(R u7 Z1984 7),Z3375,Z5363⟩,⟨⟨(R u7 Z1146 7),Z6688,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2252,Z3691,(R Z5512 u93 93)⟩⟩,⟨⟨⟨Z269,Z5680,Z269,Z269⟩,⟨Z1560,(R (R (R Z7303 u77 77) u80 80) u108 108),Z1560,Z1560⟩,(R u116 (R u84 Z2701 84) 116),Z4840⟩,⟨⟨Z565,(R Z5842 u127 127),Z565,Z565⟩,⟨Z1820,(R (R Z7778 u95 95) u108 108),Z1820,Z1820⟩,(R u57 Z3030 57),(R Z5035 u127 127)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z6340 u80 80) u111 111),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2054,Z3456,(R Z5411 u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z6844 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2316 u46 46) u61 61),Z3735,(R (R Z5558 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1340,Z6888,Z1340,Z1340⟩,(R Z2423 u15 15),Z3835⟩,⟨⟨(R u7 Z343 7),(R Z5750 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1666 1),(R Z7588 u95 95),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2826,(R Z4882 u127 127)⟩,⟨⟨(R Z704 u80 80),(R Z5968 u77 77),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u116 Z1863 116),(R u126 Z3209 126),Z5243⟩,⟨⟨Z1032,(R Z6460 u95 95),Z1032,Z1032⟩,Z2151,Z3564,Z5439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5634,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1422 84),(R Z6955 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2512 57),(R Z4661 u120 120)⟩,⟨⟨Z473,(R Z5780 u120 120),Z473,Z473⟩,⟨Z1734,(R Z7648 u108 108),Z1734,Z1734⟩,(R u57 Z2939 57),Z4950⟩,⟨⟨(R u65 Z847 65),Z6080,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1937,Z3319,Z5342⟩,⟨⟨Z1103,(R Z6584 u95 95),Z1103,Z1103⟩,(R Z2213 u11 11),Z3635,Z5492⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5661,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7091 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2611,Z4797⟩,⟨⟨(R u75 Z523 75),(R Z5813 u127 127),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1773,Z7741,Z1773,Z1773⟩,(R u121 Z2963 121),Z5014⟩,⟨⟨(R u84 Z904 84),(R Z6276 u77 77),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u7 Z1992 7),Z3385,Z5380⟩,⟨⟨Z1197,(R Z6744 u108 108),Z1197,Z1197⟩,Z2256,Z3708,(R Z5517 u93 93)⟩⟩,⟨⟨⟨Z293,(R Z5692 u127 127),Z293,Z293⟩,⟨(R Z1578 u15 15),(R (R Z7358 u77 77) u108 108),(R Z1578 u15 15),(R Z1578 u15 15)⟩,(R u116 (R u84 Z2712 84) 116),Z4847⟩,⟨⟨Z586,(R (R Z5851 u120 120) u127 127),Z586,Z586⟩,⟨Z1827,(R Z7799 u108 108),Z1827,Z1827⟩,(R u121 Z3046 121),(R Z5044 u120 120)⟩,⟨⟨(R u84 Z1001 84),(R Z6368 u95 95),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z2078 u72 72) u103 103),Z3471,(R (R Z5416 u120 120) u127 127)⟩,⟨⟨(R u121 Z1276 121),Z6856,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2344 u77 77) u111 111),Z3752,(R (R Z5569 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5616 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1389 u95 95),(R Z6892 u95 95),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2454,Z3861⟩,⟨⟨(R u65 Z421 65),(R Z5758 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),Z7592,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2830,(R Z4891 u120 120)⟩,⟨⟨Z775,(R Z5996 u95 95),Z775,Z775⟩,Z1893,Z3231,(R Z5257 u127 127)⟩,⟨⟨Z1056,(R Z6480 u108 108),Z1056,Z1056⟩,(R (R Z2162 u46 46) u58 58),Z3570,(R Z5451 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5640 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1428 84),Z6993,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2541 121),Z4739⟩,⟨⟨Z482,(R Z5785 u127 127),Z482,Z482⟩,⟨Z1753,(R Z7663 u108 108),Z1753,Z1753⟩,(R u57 Z2946 57),(R Z4972 u93 93)⟩,⟨⟨Z859,(R Z6112 u80 80),Z859,Z859⟩,Z1957,Z3328,Z5347⟩,⟨⟨Z1126,Z6628,Z1126,Z1126⟩,Z2244,Z3645,(R Z5500 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z5669 u120 120),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u126 Z1541 126),(R Z7124 u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2637 u52 52),(R Z4812 u127 127)⟩,⟨⟨(R u75 Z535 75),Z5817,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1805,Z7749,Z1805,Z1805⟩,(R u126 (R u121 Z2997 121) 126),Z5019⟩,⟨⟨Z910,(R Z6300 u80 80),Z910,Z910⟩,(R u7 Z1997 7),Z3412,(R Z5396 u127 127)⟩,⟨⟨(R Z1207 u20 20),Z6810,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2260,Z3715,(R Z5525 u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5699 u120 120),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1614,(R (R Z7440 u80 80) u108 108),Z1614,Z1614⟩,(R (R Z2741 u54 54) u61 61),Z4861⟩,⟨⟨(R Z620 u15 15),(R Z5860 u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1836,(R Z7809 u111 111),Z1836,Z1836⟩,(R u121 Z3059 121),(R Z5053 u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6408,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2083,Z3501,(R Z5423 u93 93)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),Z6862,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u126 Z2384 126),Z3775,(R (R Z5580 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5626,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1398,Z6896,Z1398,Z1398⟩,(R u64 Z2464 64),Z3868⟩,⟨⟨Z452,Z5766,Z452,Z452⟩,⟨(R u65 Z1701 65),(R Z7597 u95 95),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2842,(R Z4901 u120 120)⟩,⟨⟨(R Z783 u15 15),Z6028,(R Z783 u15 15),(R Z783 u15 15)⟩,(R (R Z1919 u69 69) u103 103),(R u64 (R u62 Z3268 62) 64),(R Z5309 u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z6500 u95 95),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,(R Z2183 u108 108),Z3593,(R Z5463 u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5644 u120 120),Z87,Z87⟩,⟨(R u84 Z1434 84),(R (R Z7005 u95 95) u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2560,(R Z4748 u120 120)⟩,⟨⟨Z486,(R Z5793 u120 120),Z486,Z486⟩,⟨Z1758,(R Z7697 u95 95),Z1758,Z1758⟩,(R u121 Z2955 121),(R Z4988 u120 120)⟩,⟨⟨(R u84 Z891 84),(R Z6244 u77 77),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1971,Z3355,Z5353⟩,⟨⟨(R u7 Z1135 7),(R Z6660 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2248,Z3661,(R (R Z5507 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5673,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1546 126),(R Z7154 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2647 116),Z4836⟩,⟨⟨Z557,(R Z5835 u120 120),Z557,Z557⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z7763 u108 108) u111 111),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u57 Z3020 57),(R Z5026 u120 120)⟩,⟨⟨(R Z940 u20 20),(R Z6320 u80 80),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2044,Z3441,(R Z5405 u120 120)⟩,⟨⟨(R u57 Z1239 57),Z6832,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2267,Z3727,(R Z5544 u93 93)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5705 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u64 Z1624 64),(R Z7508 u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2767,Z4866⟩,⟨⟨Z653,(R Z5866 u120 120),Z653,Z653⟩,⟨(R u116 Z1847 116),(R Z7824 u111 111),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z3120 u108 108) u128 128),(R Z5208 u93 93)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6420,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u121 Z2112 121),Z3519,(R Z5427 u93 93)⟩,⟨⟨Z1319,Z6868,Z1319,Z1319⟩,(R u126 Z2391 126),Z3783,(R (R (R Z5585 u93 93) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5597 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1337,(R Z6885 u77 77),Z1337,Z1337⟩,Z2407,Z3823⟩,⟨⟨(R u7 Z340 7),Z5736,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z7548 u108 108),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u126 Z2815 126),Z4874⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5871 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u116 Z1856 116),(R (R Z7843 u108 108) u111 111),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 Z3199 126),(R Z5222 u93 93)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6448,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u121 Z2125 121),Z3547,Z5436⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5631 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1410,(R (R Z6928 u77 77) u108 108),Z1410,Z1410⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),(R Z4459 u120 120)⟩,⟨⟨Z462,(R Z5776 u120 120),Z462,Z462⟩,⟨Z1726,Z7633,Z1726,Z1726⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),Z4946⟩,⟨⟨(R u1 Z825 1),Z6052,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1925,(R u64 (R u62 Z3279 62) 64),(R Z5324 u120 120)⟩,⟨⟨Z1088,(R Z6536 u95 95),Z1088,Z1088⟩,Z2189,Z3620,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5651 u120 120) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1439,(R Z7067 u77 77),Z1439,Z1439⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4793⟩,⟨⟨Z491,(R Z5804 u120 120),Z491,Z491⟩,⟨Z1763,(R Z7714 u108 108),Z1763,Z1763⟩,(R u121 Z2960 121),(R Z5001 u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z6264 u77 77),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1986 7),Z3380,Z5376⟩,⟨⟨(R u7 Z1148 7),(R Z6700 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2253,Z3692,(R Z5513 u93 93)⟩⟩,⟨⟨⟨Z270,(R Z5686 u127 127),Z270,Z270⟩,⟨Z1566,(R Z7322 u77 77),Z1566,Z1566⟩,(R u116 (R u84 Z2702 84) 116),Z4842⟩,⟨⟨(R u75 Z574 75),(R Z5844 u120 120),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1822,(R (R Z7783 u95 95) u108 108),Z1822,Z1822⟩,(R u57 Z3031 57),(R Z5039 u120 120)⟩,⟨⟨(R u84 Z997 84),(R Z6348 u80 80),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2055,Z3458,(R Z5412 u120 120)⟩,⟨⟨(R u121 Z1265 121),(R Z6848 u95 95),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2318 u46 46) u61 61),Z3737,(R Z5559 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,Z6889,Z1341,Z1341⟩,(R Z2425 u15 15),Z3854⟩,⟨⟨(R u7 Z344 7),(R (R Z5751 u120 120) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1672 1),Z7589,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2827,Z4884⟩,⟨⟨Z770,(R Z5972 u80 80),Z770,Z770⟩,Z1871,(R (R u126 Z3210 126) u128 128),(R Z5244 u120 120)⟩,⟨⟨Z1044,Z6464,Z1044,Z1044⟩,(R (R Z2157 u46 46) u58 58),Z3566,(R Z5440 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5635 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1425 84),Z6961,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2515 57),(R Z4723 u120 120)⟩,⟨⟨Z476,Z5781,Z476,Z476⟩,⟨Z1743,(R (R Z7656 u95 95) u108 108),Z1743,Z1743⟩,(R u57 Z2940 57),(R Z4951 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6092 u111 111),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1951,Z3322,Z5343⟩,⟨⟨Z1105,(R (R Z6592 u95 95) u111 111),Z1105,Z1105⟩,(R u75 Z2230 75),Z3641,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5662 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7097,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2613,(R Z4798 u127 127)⟩,⟨⟨(R u79 (R u75 Z525 75) 79),(R Z5814 u120 120),(R u79 (R u75 Z525 75) 79),(R u79 (R u75 Z525 75) 79)⟩,⟨Z1787,Z7742,Z1787,Z1787⟩,(R u121 Z2964 121),Z5015⟩,⟨⟨(R u84 Z905 84),(R (R Z6284 u77 77) u111 111),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1993 7),Z3386,(R Z5381 u127 127)⟩,⟨⟨(R Z1203 u20 20),(R Z6786 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2257,Z3710,(R (R Z5518 u93 93) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5695 u120 120),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1606,(R (R (R Z7366 u77 77) u95 95) u108 108),Z1606,Z1606⟩,(R (R u116 Z2713 116) u120 120),(R Z4848 u127 127)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5852 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1829,(R Z7800 u111 111),Z1829,Z1829⟩,(R u121 Z3047 121),(R Z5046 u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z6392 u111 111),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3472,(R Z5417 u127 127)⟩,⟨⟨(R u121 Z1277 121),Z6858,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2377 126),Z3754,(R Z5570 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5622 u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1394,Z6893,Z1394,Z1394⟩,Z2459,Z3862⟩,⟨⟨(R u65 Z422 65),Z5759,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),(R Z7593 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2833,Z4892⟩,⟨⟨Z777,Z6008,Z777,Z777⟩,Z1894,(R u64 (R u62 Z3265 62) 64),(R Z5282 u120 120)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z6484 u111 111),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,Z2169,Z3572,(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1429 84),Z6995,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2542 121),Z4742⟩,⟨⟨Z483,(R Z5786 u120 120),Z483,Z483⟩,⟨Z1755,(R Z7669 u108 108),Z1755,Z1755⟩,(R u57 Z2947 57),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z864,Z6168,Z864,Z864⟩,Z1963,Z3351,(R Z5349 u120 120)⟩,⟨⟨Z1127,Z6636,Z1127,Z1127⟩,Z2245,Z3647,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5670,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 Z1542 126),Z7129,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u116 Z2642 116),(R Z4819 u93 93)⟩,⟨⟨(R u79 (R u75 Z538 75) 79),(R Z5820 u120 120),(R u79 (R u75 Z538 75) 79),(R u79 (R u75 Z538 75) 79)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z7750 u108 108),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5020 u127 127)⟩,⟨⟨Z915,(R Z6304 u80 80),Z915,Z915⟩,Z2030,Z3413,(R Z5400 u120 120)⟩,⟨⟨(R u84 Z1219 84),Z6811,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2261,Z3716,(R (R Z5529 u93 93) u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5701 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u64 Z1615 64),(R (R Z7449 u80 80) u108 108),(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R (R Z2744 u54 54) u61 61),Z4862⟩,⟨⟨(R Z621 u15 15),(R (R Z5861 u120 120) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1839 u52 52),(R (R Z7812 u108 108) u111 111),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z3060 121),(R Z5054 u120 120)⟩,⟨⟨(R u84 Z1008 84),Z6410,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2086 57),Z3503,(R Z5424 u93 93)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),Z6864,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u126 Z2386 126),Z3776,(R (R Z5581 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5627,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1400,(R Z6897 u108 108),Z1400,Z1400⟩,Z2472,Z3875⟩,⟨⟨Z453,Z5769,Z453,Z453⟩,⟨Z1712,(R (R Z7601 u95 95) u108 108),Z1712,Z1712⟩,Z2843,(R (R Z4902 u120 120) u127 127)⟩,⟨⟨Z811,Z6032,Z811,Z811⟩,(R (R Z1920 u69 69) u103 103),(R u64 (R u62 Z3275 62) 64),(R Z5310 u120 120)⟩,⟨⟨Z1076,Z6508,Z1076,Z1076⟩,(R Z2185 u108 108),Z3595,Z5466⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5646 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1435 84),(R Z7008 u95 95),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4749⟩,⟨⟨Z487,Z5794,Z487,Z487⟩,⟨Z1759,(R (R Z7701 u95 95) u108 108),Z1759,Z1759⟩,(R u121 Z2956 121),Z4989⟩,⟨⟨(R u84 Z892 84),(R Z6248 u77 77),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1975,Z3359,Z5356⟩,⟨⟨(R u7 Z1137 7),(R Z6664 u111 111),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2249,Z3663,(R Z5508 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5677 u120 120),Z247,Z247⟩,⟨(R Z1547 u93 93),(R (R Z7167 u108 108) u111 111),(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2665,(R Z4837 u127 127)⟩,⟨⟨Z559,(R (R Z5836 u120 120) u127 127),Z559,Z559⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7765 u108 108),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u57 Z3021 57),Z5027⟩,⟨⟨(R Z942 u20 20),(R Z6324 u80 80),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2047,Z3443,Z5406⟩,⟨⟨(R u57 Z1242 57),Z6840,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2268,Z3729,(R Z5547 u93 93)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5706 u120 120) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z7518 u108 108),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2770,(R Z4867 u127 127)⟩,⟨⟨Z654,(R (R Z5867 u120 120) u127 127),Z654,Z654⟩,⟨Z1848,(R (R Z7827 u108 108) u111 111),Z1848,Z1848⟩,(R u126 (R u121 Z3155 121) 126),Z5209⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6424,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u121 Z2115 121),Z3531,(R Z5429 u93 93)⟩,⟨⟨Z1322,(R Z6874 u108 108),Z1322,Z1322⟩,(R u126 Z2393 126),Z3784,(R (R Z5586 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16554 ok16554)
